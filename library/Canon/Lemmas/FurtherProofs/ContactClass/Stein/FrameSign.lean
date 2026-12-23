/-
Signs of frames in complex surfaces.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.CarrySmooth
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity

/-!
# Signs of frames in complex surfaces

The differential of a complex chart has a positive real determinant.  Hence a family of local
diffeomorphisms of a complex surface that contains the identity keeps the signs of frames.

## Main definitions

* `FurtherProofs.ContactClass.realBasis`: the real basis of the complex plane.
* `FurtherProofs.ContactClass.jacobian`: the real determinant of a differential.

## Main results

* `FurtherProofs.ContactClass.isPositiveFrame_iff`: the sign of a frame as a determinant.
* `FurtherProofs.ContactClass.jacobian_pos_of_mem_maximalAtlas`: the determinant of a chart.
* `FurtherProofs.ContactClass.jacobian_pos_of_family`: the determinants in a family.
* `FurtherProofs.ContactClass.IsRadialFlow.jacobian_pos`,
  `FurtherProofs.ContactClass.LefschetzFlow.jacobian_turn_pos`: radial flows and turns.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Filter Module Manifold3 Function

noncomputable section

namespace FurtherProofs.ContactClass

/-- The real basis of the complex plane in the order of the coordinates. -/
def realBasis : Basis (Fin 4) ℝ (ℂ × ℂ) :=
  (Complex.basisOneI.prod Complex.basisOneI).reindex finSumFinEquiv

/-- A frame is positive if its determinant is. -/
theorem isPositiveFrame_iff (u : Fin 4 → ℂ × ℂ) :
    IsSteinFillable.IsPositiveFrame u ↔ 0 < realBasis.det u := by
  rw [IsSteinFillable.IsPositiveFrame, Basis.det_apply, ← Matrix.det_transpose]
  have h : (Matrix.of fun i => ![(u i).1.re, (u i).1.im, (u i).2.re, (u i).2.im])ᵀ =
      realBasis.toMatrix u := by
    ext i j
    rw [Basis.toMatrix_apply, realBasis, Basis.repr_reindex_apply]
    fin_cases i <;> rfl
  rw [h]

/-- Turning round the last vector of a positive frame. -/
theorem not_isPositiveFrame_neg {u : Fin 4 → ℂ × ℂ}
    (h : IsSteinFillable.IsPositiveFrame u) {v : Fin 4 → ℂ × ℂ} (h0 : v 0 = u 0) (h1 : v 1 = u 1)
    (h2 : v 2 = u 2) (h3 : v 3 = -u 3) : ¬IsSteinFillable.IsPositiveFrame v := by
  have hv : v = update u 3 (-u 3) := by
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  rw [isPositiveFrame_iff] at h ⊢
  rw [hv, AlternatingMap.map_update_neg, update_eq_self]
  linarith

variable {V W W' : Type*} [TopologicalSpace V] [ChartedSpace (ℂ × ℂ) V]
  [TopologicalSpace W] [ChartedSpace (ℂ × ℂ) W] [TopologicalSpace W'] [ChartedSpace (ℂ × ℂ) W']

/-- The real determinant of the differential of a map between complex surfaces, in the coordinates
of the preferred charts. -/
def jacobian (f : V → W) (x : V) : ℝ :=
  (show (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) from mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) f x).det

/-- The determinant of a composition. -/
theorem jacobian_comp {g : W → W'} {f : V → W} (x : V)
    (hg : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) g (f x))
    (hf : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) f x) :
    jacobian (g ∘ f) x = jacobian g (f x) * jacobian f x := by
  rw [jacobian, mfderiv_comp x hg hf]
  exact LinearMap.det_comp _ _

/-- The determinant of the identity. -/
theorem jacobian_of_eventuallyEq_id {f : V → V} {x : V} (h : f =ᶠ[𝓝 x] id) :
    jacobian f x = 1 :=
  (congrArg ContinuousLinearMap.det
    ((h.mfderiv_eq (I := 𝓘(ℝ, ℂ × ℂ)) (I' := 𝓘(ℝ, ℂ × ℂ))).trans mfderiv_id)).trans
      LinearMap.det_id

/-- The differential of a complex chart has a positive determinant. -/
theorem jacobian_pos_of_mem_maximalAtlas {φ : OpenPartialHomeomorph V (ℂ × ℂ)}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ × ℂ) ω V) {x : V} (hx : x ∈ φ.source) :
    0 < jacobian φ x := by
  have he : φ.MDifferentiable 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas hφ).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas hφ).mdifferentiableOn (by simp)⟩
  have h := (he.1.mdifferentiableAt (φ.open_source.mem_nhds hx)).hasMFDerivAt
  have hb := he.mfderiv_bijective hx
  generalize hL : (mfderiv 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) φ x) = L at h hb
  change (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) at L
  have h' : HasMFDerivAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) φ x (L.restrictScalars ℝ) :=
    ⟨h.1, h.2.restrictScalars ℝ⟩
  rw [jacobian, h'.mfderiv]
  show 0 < LinearMap.det (L.toLinearMap.restrictScalars ℝ)
  rw [LinearMap.det_restrictScalars, Algebra.norm_complex_apply, Complex.normSq_pos]
  exact (LinearEquiv.isUnit_det' (LinearEquiv.ofBijective L.toLinearMap hb)).ne_zero

/-- Complex charts are smooth. -/
theorem contMDiffAt_of_mem_maximalAtlas {φ : OpenPartialHomeomorph V (ℂ × ℂ)}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ × ℂ) ω V) {x : V} (hx : x ∈ φ.source) :
    ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ φ x := by
  have h := (contMDiffOn_of_mem_maximalAtlas hφ).contMDiffAt (φ.open_source.mem_nhds hx)
  exact ⟨h.1, (h.2.restrict_scalars ℝ).of_le le_top⟩

variable [IsManifold 𝓘(ℂ, ℂ × ℂ) ω V] {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold J ∞ N]

/-- The differentials of a family of local diffeomorphisms that contains the identity have positive
determinants. -/
theorem jacobian_pos_of_family [PreconnectedSpace N] {Ψ : N → V → V} {x : V}
    (hΨ : ∀ q, ContMDiffAt (J.prod 𝓘(ℝ, ℂ × ℂ)) 𝓘(ℝ, ℂ × ℂ) ∞ (uncurry Ψ) (q, x))
    (hinv : ∀ q, ∃ g : V → V, MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) g (Ψ q x) ∧
      ∀ᶠ y in 𝓝 x, g (Ψ q y) = y) {q₀ : N} (h0 : Ψ q₀ =ᶠ[𝓝 x] id) (q : N) :
    0 < jacobian (Ψ q) x := by
  have hΨd : ∀ q, MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (Ψ q) x := fun q =>
    ((hΨ q).comp x (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
  have hne : ∀ q, jacobian (Ψ q) x ≠ 0 := fun q h => by
    obtain ⟨g, hg, hgΨ⟩ := hinv q
    have h1 := jacobian_comp x hg (hΨd q)
    rw [h, mul_zero] at h1
    exact one_ne_zero ((jacobian_of_eventuallyEq_id hgΨ).symm.trans h1)
  have hloc : ∀ q₁, ∀ᶠ q in 𝓝 q₁, (0 < jacobian (Ψ q) x ↔ 0 < jacobian (Ψ q₁) x) := by
    intro q₁
    set c := chartAt (ℂ × ℂ) (Ψ q₁ x)
    have hcm : c ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ × ℂ) ω V := IsManifold.chart_mem_maximalAtlas _
    have hcx : Ψ q₁ x ∈ c.source := mem_chart_source _ _
    have hder := ContMDiffAt.mfderiv (J := J) (m := 0) (fun q x' => c (Ψ q x')) (fun _ => x)
      ((contMDiffAt_of_mem_maximalAtlas hcm hcx).comp (q₁, x) (hΨ q₁) :
        ContMDiffAt (J.prod 𝓘(ℝ, ℂ × ℂ)) 𝓘(ℝ, ℂ × ℂ) ∞ (uncurry fun q x' => c (Ψ q x')) (q₁, x))
      contMDiffAt_const (by simp)
    have hcont : ContinuousAt (fun q => jacobian (c ∘ Ψ q) x) q₁ := by
      refine (ContinuousLinearMap.continuous_det.continuousAt.comp hder.continuousAt).congr
        (Eventually.of_forall fun q => congrArg ContinuousLinearMap.det ?_)
      refine (inTangentCoordinates_eq (I := 𝓘(ℝ, ℂ × ℂ)) (I' := 𝓘(ℝ, ℂ × ℂ)) (fun _ : N => x)
        (fun q => c (Ψ q x)) (fun q => mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (fun x' => c (Ψ q x')) x)
        (x₀ := q₁) (mem_chart_source (ℂ × ℂ) x) (mem_chart_source (ℂ × ℂ) (c (Ψ q x)))).trans ?_
      rw [tangentBundleCore_coordChange_model_space]
      exact ContinuousLinearMap.ext fun v =>
        congrArg (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (fun x' => c (Ψ q x')) x)
          ((tangentBundleCore 𝓘(ℝ, ℂ × ℂ) V).coordChange_self (achart (ℂ × ℂ) x) x
            (mem_chart_source _ x) v)
    have hev : ∀ᶠ q in 𝓝 q₁, Ψ q x ∈ c.source := by
      have : ContinuousAt (fun q => Ψ q x) q₁ :=
        (hΨ q₁).continuousAt.comp (f := fun q => (q, x)) (by fun_prop)
      exact this.eventually (c.open_source.mem_nhds hcx)
    have hiff : ∀ q, Ψ q x ∈ c.source → (0 < jacobian (c ∘ Ψ q) x ↔ 0 < jacobian (Ψ q) x) :=
      fun q hq => by
        rw [jacobian_comp x ((contMDiffAt_of_mem_maximalAtlas hcm hq).mdifferentiableAt (by simp))
          (hΨd q), mul_pos_iff_of_pos_left (jacobian_pos_of_mem_maximalAtlas hcm hq)]
    have hne' : jacobian (c ∘ Ψ q₁) x ≠ 0 := by
      rw [jacobian_comp x ((contMDiffAt_of_mem_maximalAtlas hcm hcx).mdifferentiableAt (by simp))
        (hΨd q₁)]
      exact mul_ne_zero (jacobian_pos_of_mem_maximalAtlas hcm hcx).ne' (hne q₁)
    rcases hne'.lt_or_gt with h | h
    · filter_upwards [hev, hcont.eventually (gt_mem_nhds h)] with q hq hlt
      rw [← hiff q hq, ← hiff q₁ hcx]
      exact iff_of_false hlt.not_gt h.not_gt
    · filter_upwards [hev, hcont.eventually (lt_mem_nhds h)] with q hq hlt
      rw [← hiff q hq, ← hiff q₁ hcx]
      exact iff_of_true hlt h
  have hclopen : IsClopen {q | 0 < jacobian (Ψ q) x} := by
    refine ⟨isOpen_compl_iff.1 (isOpen_iff_eventually.2 fun q₁ hq₁ => ?_),
      isOpen_iff_eventually.2 fun q₁ hq₁ => ?_⟩
    · exact (hloc q₁).mono fun q hq h => hq₁ (hq.1 h)
    · exact (hloc q₁).mono fun q hq => hq.2 hq₁
  have hq₀ : 0 < jacobian (Ψ q₀) x := zero_lt_one.trans_eq (jacobian_of_eventuallyEq_id h0).symm
  exact (Set.ext_iff.1 (hclopen.eq_univ ⟨q₀, hq₀⟩) q).2 (mem_univ q)

/-! ### Radial flows and turns -/

variable {ρ : V → ℝ} {c : ℝ} {F : V → ℂ}

/-- The differentials of a radial flow have positive determinants. -/
theorem IsRadialFlow.jacobian_pos {C : Set V} {Θ : ℝ → V → V} (h : IsRadialFlow ρ c F C Θ)
    (t : ℝ) (x : V) : 0 < jacobian (Θ t) x := by
  have hs : ∀ t, ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (Θ t) := fun t =>
    h.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  exact jacobian_pos_of_family (J := 𝓘(ℝ, ℝ)) (Ψ := Θ) (q₀ := 0)
    (fun q => h.contMDiff.contMDiffAt) (fun q => ⟨Θ (-q), (hs _).mdifferentiableAt (by simp),
      Eventually.of_forall fun y => by rw [← h.map_add, neg_add_cancel, h.map_zero]⟩)
    (Eventually.of_forall h.map_zero) t

namespace LefschetzFlow

variable {C : Finset V} {f : LefschetzFlow ρ c F C}

omit [IsManifold 𝓘(ℂ, ℂ × ℂ) ω V] in
/-- Turning back in the union of the discs. -/
theorem turn_inv_turn {x : V} (hx : x ∈ f.tube.domain) {l : ℂ} (hl : ‖l‖ = 1) :
    f.turn l⁻¹ (f.turn l x) = x := by
  have h1 : ‖l * F x‖ < f.tube.radius := by
    rw [norm_mul, hl, one_mul]
    exact f.tube.norm_lt x hx
  have h2 := f.tube.centre_mem x hx
  have h3 := f.tube.apply_centre x hx
  rw [turn, turn, f.tube.centre_toFun _ h2 h3 _ h1, f.tube.apply_toFun _ h2 h3 _ h1,
    inv_mul_cancel_left₀ (norm_ne_zero_iff.1 (hl ▸ one_ne_zero)), f.tube.toFun_centre x hx]

/-- The differentials of the turns have positive determinants. -/
theorem jacobian_turn_pos (hF : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) ∞ F) {x : V}
    (hx : x ∈ f.tube.domain) {l : ℂ} (hl : ‖l‖ = 1) : 0 < jacobian (f.turn l) x := by
  have hl' : Complex.exp (l.arg * Complex.I) = l := by
    rw [← one_mul (Complex.exp _), ← Complex.ofReal_one, ← hl, Complex.norm_mul_exp_arg_mul_I]
  have hn : ∀ q : ℝ, ‖Complex.exp (q * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I
  have hd := f.tube.isOpen_domain.mem_nhds hx
  have h := jacobian_pos_of_family (J := 𝓘(ℝ, ℝ)) (x := x) (q₀ := 0)
    (Ψ := fun q : ℝ => f.turn (Complex.exp (q * Complex.I))) (fun q => ?_) (fun q => ?_) ?_ l.arg
  · rwa [hl'] at h
  · refine contMDiffAt_turn hF contMDiffAt_snd ?_
    have : ContDiff ℝ ∞ fun q : ℝ => Complex.exp (q * Complex.I) :=
      (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
    exact this.contMDiff.contMDiffAt.comp (q, x) contMDiffAt_fst
  · exact ⟨_, (contMDiffAt_turn hF contMDiffAt_id contMDiffAt_const).mdifferentiableAt (by simp),
      (eventually_mem_set.2 hd).mono fun y hy => turn_inv_turn hy (hn q)⟩
  · filter_upwards [hd] with y hy
    simp [turn, f.tube.toFun_centre y hy]

end LefschetzFlow

end FurtherProofs.ContactClass
