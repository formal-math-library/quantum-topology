/-
The side of a field at an embedded surface in a trivialisation.
-/
import Canon.Geometry.Manifold.RiemannSurface
import Canon.Lemmas.FloerAnalysis.SpinClass.GradientFlow
import Canon.Lemmas.HeegaardFloer.SmoothEmbedding
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.NotConstantClass

/-!
# The side of a field at a Riemann surface

A Riemann surface embedded in a three-manifold as a level of a function, and a field along which
the function changes, give a determinant in a trivialisation: of the field and the images of `1`
and `i` in a chart.  Its sign is one on a connected surface, and it is the same for two fields
along which the function increases.  A differentiable map into the surface is read in a chart.

## Main results

* `FloerAnalysis.SpinClass.exists_surfaceSign`: one sign on a connected surface.
* `FloerAnalysis.SpinClass.surfaceTriple_mul_pos`: one sign for two fields.
* `FloerAnalysis.SpinClass.exists_chart_reading`: maps into the surface read in a chart.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function ComplexConjugate PoleDegree

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass

open _root_.FloerAnalysis.SpinClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace R3 M]
  {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  (ι : S → M) (L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ)

/-- The image of a vector of the plane in a chart of the surface. -/
def chartVel (φ : OpenPartialHomeomorph S ℂ) (u v : ℂ) : ℝ × ℂ :=
  L (ι (φ.symm u)) (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun u => ι (φ.symm u)) u v)

/-- The determinant of a field and the images of `1` and `i`. -/
def surfaceTriple (V : ∀ q : M, TangentSpace (𝓡 3) q) (φ : OpenPartialHomeomorph S ℂ) (u : ℂ) :
    ℝ :=
  triple (L (ι (φ.symm u)) (V (ι (φ.symm u)))) (chartVel ι L φ u 1) (chartVel ι L φ u Complex.I)

/-- A change of the last two vectors among themselves multiplies by its determinant. -/
theorem triple_change (N : ℝ × ℂ) (A : ℂ →ₗ[ℝ] ℝ × ℂ) (a b : ℂ) :
    triple N (A a) (A b) = (conj a * b).im * triple N (A 1) (A Complex.I) := by
  have e : ∀ c : ℂ, A c = c.re • A 1 + c.im • A Complex.I := fun c => by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    apply Complex.ext <;> simp
  rw [e a, e b]
  simp [triple]
  ring

variable [IsManifold (𝓡 3) ∞ M]

omit [IsManifold (𝓡 3) ∞ M] in
/-- The map of a chart into the manifold is smooth. -/
theorem contMDiffOn_chart_inclusion [RiemannSurface S]
    (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι) (p₀ : S) :
    ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ (fun u => ι ((chartAt ℂ p₀).symm u)) (chartAt ℂ p₀).target :=
  have := HeegaardFloer.SmoothEmbedding.isManifold_real S
  hι.comp_contMDiffOn contMDiffOn_chart_symm

variable {ι} {L} [RiemannSurface S] {f : M → ℝ} {c : ℝ}

omit [IsManifold (𝓡 3) ∞ M] in
/-- **No zero.**  Along a level of a function a field along which it changes gives no zero. -/
theorem surfaceTriple_ne_zero (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι)
    (hdι : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι x)) (hLi : ∀ q, Injective (L q))
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (hfc : ∀ p, f (ι p) = c)
    {V : ∀ q : M, TangentSpace (𝓡 3) q}
    (hV : ∀ p, (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f (ι p) (V (ι p))) ≠ 0) (p₀ : S) {u : ℂ}
    (hu : u ∈ (chartAt ℂ p₀).target) : surfaceTriple ι L V (chartAt ℂ p₀) u ≠ 0 := by
  have := HeegaardFloer.SmoothEmbedding.isManifold_real S
  set φ := chartAt ℂ p₀
  set j : ℂ → M := fun u => ι (φ.symm u) with hj
  have hjd : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 3) j u :=
    ((contMDiffOn_chart_inclusion ι hι p₀).contMDiffAt
      (φ.open_target.mem_nhds hu)).mdifferentiableAt
      (by simp)
  set D := mfderiv 𝓘(ℝ, ℂ) (𝓡 3) j u with hD
  have hker : ∀ v, (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f (j u) (D v)) = 0 := fun v => by
    have h := mfderiv_comp_apply (f := j) (g := f) u
      ((hf _).mdifferentiableAt (by simp)) hjd v
    rw [show f ∘ j = fun _ => c from funext fun w => hfc _, mfderiv_const] at h
    exact h.symm
  have hDi : Injective D := fun a b hab => by
    have hd := (mdifferentiable_chart (I := 𝓘(ℝ, ℂ)) p₀)
    refine hd.symm.mfderiv_injective hu (hdι (φ.symm u) ?_)
    rw [← mfderiv_comp_apply (f := φ.symm) (g := ι) u ((hι _).mdifferentiableAt (by simp))
      (hd.mdifferentiableAt_symm hu), ← mfderiv_comp_apply (f := φ.symm) (g := ι) u
      ((hι _).mdifferentiableAt (by simp)) (hd.mdifferentiableAt_symm hu)]
    exact hab
  set A : ℂ →ₗ[ℝ] ℝ × ℂ := (L (j u)).comp D.toLinearMap
  let Φ : ℝ × ℝ × ℝ →ₗ[ℝ] ℝ × ℂ :=
    (LinearMap.fst ℝ ℝ (ℝ × ℝ)).smulRight (L (j u) (V (j u))) +
      A.comp (((LinearMap.fst ℝ ℝ ℝ).smulRight (1 : ℂ) +
        (LinearMap.snd ℝ ℝ ℝ).smulRight Complex.I).comp (LinearMap.snd ℝ ℝ (ℝ × ℝ)))
  have hΦ : ∀ x, Φ x = L (j u) (x.1 • V (j u) + D (x.2.1 • (1 : ℂ) + x.2.2 • Complex.I)) :=
    fun x => by
      rw [map_add, map_smul]
      rfl
  have hΦi : Injective Φ := (injective_iff_map_eq_zero Φ).2 fun x hx => by
    rw [hΦ] at hx
    have h0 := hLi _ (hx.trans (map_zero _).symm)
    have h1 := congrArg (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f (j u)) h0
    rw [map_add, map_smul, map_zero] at h1
    have h2 : x.1 * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f (j u) (V (j u))) = 0 := by
      have h3 : x.1 * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f (j u) (V (j u))) +
          (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f (j u)
            (D (x.2.1 • (1 : ℂ) + x.2.2 • Complex.I))) = 0 := h1
      have key : ∀ a b : ℝ, a + b = 0 → b = 0 → a = 0 := fun a b h h' => by linarith
      exact key _ _ h3 (hker _)
    have hx1 := (mul_eq_zero.1 h2).resolve_right (hV _)
    rw [hx1, zero_smul, zero_add] at h0
    have h4 := hDi (h0.trans (map_zero D).symm)
    have h5 := congrArg Complex.re h4
    have h6 := congrArg Complex.im h4
    simp at h5 h6
    exact Prod.ext hx1 (Prod.ext h5 h6)
  have h := triple_ne_zero Φ hΦi
  simp only [Φ, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smulRight_apply,
    LinearMap.fst_apply, LinearMap.snd_apply, one_smul, zero_smul, zero_add, add_zero,
    map_zero] at h
  exact h

omit [IsManifold (𝓡 3) ∞ M] in
/-- The change of charts. -/
theorem exists_surfaceTriple_change (hι : ∀ u ∈ (Set.univ : Set S), MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 3)
    ι u)
    (V : ∀ q : M, TangentSpace (𝓡 3) q) {p₀ p₁ : S} {u : ℂ} (hu : u ∈ (chartAt ℂ p₀).target)
    (h₁ : (chartAt ℂ p₀).symm u ∈ (chartAt ℂ p₁).source) :
    ∃ a : ℂ, surfaceTriple ι L V (chartAt ℂ p₀) u =
      Complex.normSq a * surfaceTriple ι L V (chartAt ℂ p₁)
        (chartAt ℂ p₁ ((chartAt ℂ p₀).symm u)) := by
  have := HeegaardFloer.SmoothEmbedding.isManifold_real S
  set φ := chartAt ℂ p₀
  set ψ := chartAt ℂ p₁
  have hT : DifferentiableAt ℂ (ψ ∘ φ.symm) u := by
    rw [← mdifferentiableAt_iff_differentiableAt]
    exact (mdifferentiableAt_atlas (I := 𝓘(ℂ)) (chart_mem_atlas ℂ p₁) h₁).comp u
      (mdifferentiableAt_atlas_symm (I := 𝓘(ℂ)) (chart_mem_atlas ℂ p₀) hu)
  set v := (ψ ∘ φ.symm) u with hv
  have hvt : v ∈ ψ.target := ψ.map_source h₁
  have hleft : ψ.symm v = φ.symm u := ψ.left_inv h₁
  refine ⟨deriv (ψ ∘ φ.symm) u, ?_⟩
  have hTR : HasFDerivAt (ψ ∘ φ.symm)
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv (ψ ∘ φ.symm) u)).restrictScalars ℝ)
        u :=
    hT.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have hjψ : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 3) (fun u => ι (ψ.symm u)) v :=
    (hι _ (mem_univ _)).comp v
      ((mdifferentiable_chart (I := 𝓘(ℝ, ℂ)) p₁).mdifferentiableAt_symm hvt)
  have hev : (fun u => ι (φ.symm u)) =ᶠ[𝓝 u] (fun u => ι (ψ.symm u)) ∘ (ψ ∘ φ.symm) := by
    filter_upwards [(φ.continuousAt_symm hu).eventually_mem (ψ.open_source.mem_nhds h₁)] with w hw
    simp only [comp_apply, ψ.left_inv hw]
  have hvel : ∀ b : ℂ, chartVel ι L φ u b =
      chartVel ι L ψ v (b * deriv (ψ ∘ φ.symm) u) := fun b => by
    have h1 : mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun u => ι (φ.symm u)) u =
        (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun u => ι (ψ.symm u)) v).comp
          ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
            (deriv (ψ ∘ φ.symm) u)).restrictScalars ℝ) := by
      rw [hev.mfderiv_eq]
      exact (hjψ.hasMFDerivAt.comp u hTR.hasMFDerivAt).mfderiv
    have key : ∀ q, q = ι (φ.symm u) → ∀ X : R3,
        L q X = L (ι (φ.symm u)) X := by rintro q rfl X; rfl
    show L _ (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun u => ι (φ.symm u)) u b) = _
    rw [h1]
    exact (key _ (congrArg ι hleft) _).symm
  have hN : ∀ q, q = ι (φ.symm u) → L q (V q) = L (ι (φ.symm u)) (V (ι (φ.symm u))) := by
    rintro q rfl
    rfl
  show triple (L (ι (φ.symm u)) (V (ι (φ.symm u)))) (chartVel ι L φ u 1)
      (chartVel ι L φ u Complex.I) = _ * triple (L (ι (ψ.symm v)) (V (ι (ψ.symm v))))
      (chartVel ι L ψ v 1) (chartVel ι L ψ v Complex.I)
  rw [hN _ (congrArg ι hleft), hvel, hvel]
  exact (triple_change _ ((L (ι (ψ.symm v))).comp
    (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun u => ι (ψ.symm u)) v).toLinearMap) _ _).trans (by
      congr 1
      simp [Complex.normSq_apply])

/-- **One sign on a connected surface.** -/
theorem exists_surfaceSign [PreconnectedSpace S] [Nonempty S] (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι)
    (hdι : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι x))
    (hLc : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2) (hLi : ∀ q, Injective (L q))
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (hfc : ∀ p, f (ι p) = c)
    {V : ∀ q : M, TangentSpace (𝓡 3) q} (hVc : Continuous fun q => L q (V q))
    (hV : ∀ p, (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f (ι p) (V (ι p))) ≠ 0) :
    ∃ τ : ℤ, (τ = 1 ∨ τ = -1) ∧ ∀ (p₀ : S), ∀ u ∈ (chartAt ℂ p₀).target,
      0 < (τ : ℝ) * surfaceTriple ι L V (chartAt ℂ p₀) u := by
  have hne := fun p₀ u (hu : u ∈ (chartAt ℂ p₀).target) =>
    surfaceTriple_ne_zero (V := V) hι hdι hLi hf hfc hV p₀ hu
  have hιd : ∀ u ∈ (Set.univ : Set S), MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 3) ι u := fun u _ =>
    (hι u).mdifferentiableAt (by simp)
  set σ : S → Prop := fun x => 0 < surfaceTriple ι L V (chartAt ℂ x) (chartAt ℂ x x)
  -- the sign at a point is that of every chart there
  have hsame : ∀ p₀, ∀ u ∈ (chartAt ℂ p₀).target,
      (0 < surfaceTriple ι L V (chartAt ℂ p₀) u ↔ σ ((chartAt ℂ p₀).symm u)) := fun p₀ u hu => by
    obtain ⟨a, ha⟩ := exists_surfaceTriple_change hιd V hu
      (mem_chart_source ℂ ((chartAt ℂ p₀).symm u))
    have hne0 := hne p₀ u hu
    rw [ha] at hne0 ⊢
    exact mul_pos_iff_of_pos_left ((Complex.normSq_nonneg a).lt_of_ne
      fun e => hne0 (by rw [← e, zero_mul]))
  have hcont : ∀ p₀, ContinuousOn (surfaceTriple ι L V (chartAt ℂ p₀)) (chartAt ℂ p₀).target := by
    intro p₀
    set φ := chartAt ℂ p₀
    have hj := contMDiffOn_chart_inclusion ι hι p₀
    have htan := (hj.continuousOn_tangentMapWithin (by simp) φ.open_target.uniqueMDiffOn).congr
      (g := tangentMap 𝓘(ℝ, ℂ) (𝓡 3) fun u => ι (φ.symm u)) fun a ha =>
        (tangentMapWithin_eq_tangentMap (φ.open_target.uniqueMDiffWithinAt ha)
          ((hj.contMDiffAt (φ.open_target.mem_nhds ha)).mdifferentiableAt (by simp))).symm
    have hvec : ∀ b : ℂ, ContinuousOn (fun u => chartVel ι L φ u b) φ.target := fun b =>
      hLc.comp_continuousOn (htan.comp
        ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ)).symm.continuous.comp
          (continuous_id.prodMk continuous_const)).continuousOn fun u hu => hu)
    have hN : ContinuousOn (fun u => L (ι (φ.symm u)) (V (ι (φ.symm u)))) φ.target :=
      hVc.comp_continuousOn hj.continuousOn
    have h1 := hvec 1
    have h2 := hvec Complex.I
    unfold surfaceTriple triple
    fun_prop
  have hloc : IsLocallyConstant σ := (IsLocallyConstant.iff_eventually_eq σ).2 fun x => by
    have hx := mem_chart_target ℂ x
    have hsign : ∀ᶠ u in 𝓝 (chartAt ℂ x x), (0 < surfaceTriple ι L V (chartAt ℂ x) u ↔ σ x) := by
      have hc := (hcont x).continuousAt ((chartAt ℂ x).open_target.mem_nhds hx)
      rcases lt_or_gt_of_ne (hne x _ hx) with h | h
      · exact (hc.eventually_mem (Iio_mem_nhds h)).mono fun u hu =>
          iff_of_false (not_lt.2 (le_of_lt hu)) (not_lt.2 h.le)
      · exact (hc.eventually_mem (Ioi_mem_nhds h)).mono fun u hu => iff_of_true hu h
    filter_upwards [((chartAt ℂ x).continuousAt (mem_chart_source ℂ x)).eventually hsign,
      (chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x)] with y hy hys
    rw [hsame x _ ((chartAt ℂ x).map_source hys), (chartAt ℂ x).left_inv hys] at hy
    exact propext hy
  obtain ⟨x₀⟩ := ‹Nonempty S›
  by_cases h : σ x₀
  · refine ⟨1, Or.inl rfl, fun p₀ u hu => ?_⟩
    rw [Int.cast_one, one_mul, hsame p₀ u hu, hloc.apply_eq_of_preconnectedSpace _ x₀]
    exact h
  · refine ⟨-1, Or.inr rfl, fun p₀ u hu => ?_⟩
    have h' : ¬0 < surfaceTriple ι L V (chartAt ℂ p₀) u := by
      rw [hsame p₀ u hu, hloc.apply_eq_of_preconnectedSpace _ x₀]
      exact h
    push_cast
    linarith [lt_of_le_of_ne (not_lt.1 h') (hne p₀ u hu)]

omit [IsManifold (𝓡 3) ∞ M] in
/-- **One sign for two fields.** -/
theorem surfaceTriple_mul_pos (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι)
    (hdι : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι x)) (hLi : ∀ q, Injective (L q))
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (hfc : ∀ p, f (ι p) = c)
    {V V' : ∀ q : M, TangentSpace (𝓡 3) q}
    (hV : ∀ p, 0 < (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f (ι p) (V (ι p))))
    (hV' : ∀ p, 0 < (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f (ι p) (V' (ι p)))) (p₀ : S) {u : ℂ}
    (hu : u ∈ (chartAt ℂ p₀).target) :
    0 < surfaceTriple ι L V (chartAt ℂ p₀) u * surfaceTriple ι L V' (chartAt ℂ p₀) u := by
  set A := surfaceTriple ι L V (chartAt ℂ p₀) u with hA
  set B := surfaceTriple ι L V' (chartAt ℂ p₀) u with hB
  by_contra hle
  have hA0 : A ≠ 0 := surfaceTriple_ne_zero hι hdι hLi hf hfc (fun p => (hV p).ne') p₀ hu
  have hB0 : B ≠ 0 := surfaceTriple_ne_zero hι hdι hLi hf hfc (fun p => (hV' p).ne') p₀ hu
  have hAB : A * B < 0 := lt_of_le_of_ne (not_lt.1 hle) (mul_ne_zero hA0 hB0)
  set t := A / (A - B)
  have hd : A - B ≠ 0 := fun e => by
    rw [sub_eq_zero.1 e] at hAB
    nlinarith [mul_self_nonneg B]
  have ht : 0 < t ∧ t < 1 := by
    rcases lt_or_gt_of_ne hA0 with hn | hp
    · have hBp : 0 < B := by nlinarith
      exact ⟨div_pos_of_neg_of_neg hn (by linarith),
        (div_lt_one_of_neg (by linarith)).2 (by linarith)⟩
    · have hBn : B < 0 := by nlinarith
      exact ⟨div_pos hp (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩
  have hW : ∀ p, (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f (ι p)
      ((1 - t) • V (ι p) + t • V' (ι p))) ≠ 0 := fun p => by
    have h : (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f (ι p)
        ((1 - t) • V (ι p) + t • V' (ι p))) =
        (1 - t) * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f (ι p) (V (ι p))) +
          t * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f (ι p) (V' (ι p))) := by
      rw [map_add, map_smul, map_smul]
      rfl
    rw [h]
    exact (add_pos (mul_pos (by linarith [ht.2]) (hV p)) (mul_pos ht.1 (hV' p))).ne'
  refine surfaceTriple_ne_zero (V := fun q => (1 - t) • V q + t • V' q) hι hdι hLi hf hfc hW p₀ hu
    ?_
  have hlin : surfaceTriple ι L (fun q => (1 - t) • V q + t • V' q) (chartAt ℂ p₀) u =
      (1 - t) * A + t * B := by
    simp only [hA, hB, surfaceTriple, map_add, map_smul]
    simp [triple]
    ring
  rw [hlin]
  simp only [t]
  field_simp
  ring

/-- **Reading in a chart.**  A differentiable map into the surface is a differentiable map in a
chart followed by the inclusion. -/
theorem exists_chart_reading (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι) (hemb : Topology.IsEmbedding ι)
    (hdι : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι x)) {T : ℂ → M} {z₀ : ℂ} {p : S}
    (hT : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 3) T z₀) (hp : T z₀ = ι p)
    (hr : ∀ᶠ z in 𝓝 z₀, T z ∈ range ι) :
    ∃ (G : ℂ → ℂ) (A : ℂ →L[ℝ] ℂ), G z₀ = chartAt ℂ p p ∧ HasFDerivAt G A z₀ ∧
      (∀ᶠ z in 𝓝 z₀, G z ∈ (chartAt ℂ p).target ∧ ι ((chartAt ℂ p).symm (G z)) = T z) ∧
      ∀ v, L (T z₀) (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) T z₀ v) = chartVel ι L (chartAt ℂ p) (chartAt ℂ p p)
        (A v) := by
  have := HeegaardFloer.SmoothEmbedding.isManifold_real S
  set φ := chartAt ℂ p
  set u₀ := φ p
  have hu₀ : u₀ ∈ φ.target := mem_chart_target ℂ p
  set j : ℂ → M := fun u => ι (φ.symm u)
  have hj0 : j u₀ = ι p := congrArg ι (φ.left_inv (mem_chart_source ℂ p))
  have hjs : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ j u₀ :=
    (contMDiffOn_chart_inclusion ι hι p).contMDiffAt (φ.open_target.mem_nhds hu₀)
  set e := chartAt R3 (ι p)
  have hes : ι p ∈ e.source := mem_chart_source R3 _
  set J : ℂ → R3 := e ∘ j
  have hJ : ContDiffAt ℝ ∞ J u₀ := by
    rw [← contMDiffAt_iff_contDiffAt]
    exact ContMDiffAt.comp u₀
      ((contMDiffOn_chart (x := ι p)).contMDiffAt (e.open_source.mem_nhds (by rwa [hj0]))) hjs
  -- the derivative is injective
  have hJd : Injective (fderiv ℝ J u₀) := by
    have hd := mdifferentiable_chart (I := 𝓘(ℝ, ℂ)) p
    have hed := mdifferentiable_chart (I := 𝓡 3) (ι p)
    have hjd := hjs.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
    have key : fderiv ℝ J u₀ =
        (mfderiv (𝓡 3) (𝓡 3) e (j u₀)).comp (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) j u₀) :=
      mfderiv_eq_fderiv.symm.trans
        (mfderiv_comp u₀ (hed.mdifferentiableAt (by rwa [hj0])) hjd)
    have key2 : mfderiv 𝓘(ℝ, ℂ) (𝓡 3) j u₀ = (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι (φ.symm u₀)).comp
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm u₀) :=
      mfderiv_comp u₀ ((hι _).mdifferentiableAt (by simp)) (hd.mdifferentiableAt_symm hu₀)
    intro a b hab
    rw [key] at hab
    have h1 := hed.mfderiv_injective (show j u₀ ∈ e.source by rwa [hj0]) hab
    rw [key2] at h1
    exact hd.symm.mfderiv_injective hu₀ (hdι _ h1)
  obtain ⟨π₀, hπ⟩ := (fderiv ℝ J u₀).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hJd)
  set P : R3 →L[ℝ] ℂ := LinearMap.toContinuousLinearMap π₀
  have hst : HasStrictFDerivAt (P ∘ J) ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ)
      u₀ := by
    refine (P.hasStrictFDerivAt.comp u₀ (hJ.hasStrictFDerivAt (by simp))).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v => ?_
    exact congrArg (fun l => l v) hπ
  set G : ℂ → ℂ := fun z => hst.localInverse (P ∘ J) _ u₀ (P (e (T z))) with hG
  have hG0 : G z₀ = u₀ := by
    have h := hst.localInverse_apply_image
    simp only [hG, hp, ← hj0]
    exact h
  -- the points of the surface near
  have : Nonempty S := ⟨p⟩
  set q : ℂ → S := fun z => invFun ι (T z) with hq
  have hqe : ∀ᶠ z in 𝓝 z₀, ι (q z) = T z := hr.mono fun z hz => invFun_eq hz
  have hqt : Tendsto q (𝓝 z₀) (𝓝 p) := by
    rw [hemb.tendsto_nhds_iff]
    exact (hp ▸ hT.continuousAt.tendsto).congr' (hqe.mono fun z hz => hz.symm)
  have hGd : ∀ᶠ z in 𝓝 z₀, G z = φ (q z) ∧ q z ∈ φ.source ∧ ι (q z) = T z := by
    filter_upwards [hqe, hqt.eventually_mem (φ.open_source.mem_nhds (mem_chart_source ℂ p)),
      ((φ.continuousAt (mem_chart_source ℂ p)).tendsto.comp hqt).eventually
        hst.eventually_left_inverse] with z h1 h2 h3
    refine ⟨?_, h2, h1⟩
    simp only [comp_apply] at h3
    rw [← h3]
    simp only [hG, J, j, comp_apply, φ.left_inv h2, h1]
  have hTe : HasFDerivAt (fun z => e (T z)) (fderiv ℝ (fun z => e (T z)) z₀) z₀ :=
    (mdifferentiableAt_iff_differentiableAt.1 (((mdifferentiable_chart (I := 𝓡 3)
      (ι p)).mdifferentiableAt (show T z₀ ∈ e.source by rw [hp]; exact hes)).comp z₀
        hT)).hasFDerivAt
  have hinv : HasFDerivAt (hst.localInverse (P ∘ J) _ u₀)
      ((ContinuousLinearEquiv.refl ℝ ℂ).symm : ℂ →L[ℝ] ℂ) (P (e (T z₀))) := by
    rw [hp, ← hj0]
    exact hst.to_localInverse.hasFDerivAt
  obtain ⟨A, hA⟩ : ∃ A : ℂ →L[ℝ] ℂ, HasFDerivAt G A z₀ :=
    ⟨_, hinv.comp z₀ (P.hasFDerivAt.comp z₀ hTe)⟩
  refine ⟨G, A, hG0, hA, hGd.mono fun z hz => ⟨hz.1 ▸ φ.map_source hz.2.1,
    by rw [hz.1, φ.left_inv hz.2.1, hz.2.2]⟩, fun v => ?_⟩
  have hev : T =ᶠ[𝓝 z₀] j ∘ G := hGd.mono fun z hz => by
    simp only [j, comp_apply, hz.1, φ.left_inv hz.2.1, hz.2.2]
  have h1 : mfderiv 𝓘(ℝ, ℂ) (𝓡 3) T z₀ = (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) j (G z₀)).comp A := by
    rw [hev.mfderiv_eq]
    exact ((hG0.symm ▸ hjs.mdifferentiableAt (by simp) : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 3) j
      (G z₀)).hasMFDerivAt.comp z₀ hA.hasMFDerivAt).mfderiv
  have key : ∀ q u, q = ι (φ.symm u₀) → u = u₀ → ∀ b : ℂ,
      L q (show R3 from mfderiv 𝓘(ℝ, ℂ) (𝓡 3) j u b) = chartVel ι L φ u₀ b := by
    rintro q u rfl rfl b
    rfl
  rw [h1]
  exact key _ _ (hp.trans hj0.symm) hG0 _

end FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass
