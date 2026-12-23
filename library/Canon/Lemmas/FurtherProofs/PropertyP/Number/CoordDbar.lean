/-
The operators of Cauchy and Riemann on the product of the plane and the covering of the curve.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Number.CoordPullback
import Canon.Lemmas.FurtherProofs.PropertyP.Number.LineField
import Canon.Lemmas.FurtherProofs.PropertyP.Number.SliceGauge
import Canon.Lemmas.FurtherProofs.PropertyP.Puncture.Average

/-!
# The operators of Cauchy and Riemann in coordinates

An anti-self-dual connection on the product of the plane and the covering of the curve of genus two
gives two operators of Cauchy and Riemann, one for each coordinate.  They commute.  A self-dual form
without component along the Kähler form in the kernel of the formal adjoint of the deformation
operator is holomorphic in the coordinate of the covering.

## Main results

* `FurtherProofs.PropertyP.lineDbar_comm`: the two operators commute.
* `FurtherProofs.PropertyP.fderiv_coordRe_add`: the form in the kernel of the adjoint.
-/

open scoped ContDiff Manifold Quaternion Topology
open Filter Manifold Set
open Complex (I)
open FloerAnalysis.Diag.Hyperelliptic
open FurtherProofs.PropertyP.Local (formCurvature)

noncomputable section

namespace FurtherProofs.PropertyP

/-! ### Covariant derivatives -/

section Derivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : E → E →L[ℝ] ℍ[ℝ]}
  {s t : E → ℍ[ℝ]} {x : E}

/-- The derivative of a covariant derivative. -/
private theorem exists_hasFDerivAt_leftCovDeriv (ha : DifferentiableAt ℝ a x)
    (hs : ContDiffAt ℝ 2 s x) (w : E) : ∃ L : E →L[ℝ] ℍ[ℝ],
      HasFDerivAt (fun y => leftCovDeriv a s y w) L x ∧ ∀ v, L v = fderiv ℝ (fderiv ℝ s) x v w +
        (a x w * fderiv ℝ s x v + fderiv ℝ a x v w * s x) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ s) x :=
    (hs.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have h1 : HasFDerivAt (fun y => a y w) ((fderiv ℝ a x).flip w) x := by
    simpa using ha.hasFDerivAt.clm_apply (hasFDerivAt_const w x)
  have h2 : HasFDerivAt (fun y => fderiv ℝ s y w) ((fderiv ℝ (fderiv ℝ s) x).flip w) x := by
    simpa using hd.hasFDerivAt.clm_apply (hasFDerivAt_const w x)
  exact ⟨_, h2.add (h1.mul' (hs.differentiableAt two_ne_zero).hasFDerivAt), fun v => by simp⟩

/-- **The commutator of the covariant derivatives** is the curvature. -/
theorem leftCovDeriv_leftCovDeriv_sub (ha : DifferentiableAt ℝ a x) (hs : ContDiffAt ℝ 2 s x)
    (v w : E) : leftCovDeriv a (fun y => leftCovDeriv a s y w) x v -
      leftCovDeriv a (fun y => leftCovDeriv a s y v) x w = formCurvature a x v w * s x := by
  have h1 : ∀ v w, leftCovDeriv a (fun y => leftCovDeriv a s y w) x v =
      fderiv ℝ (fderiv ℝ s) x v w + (a x w * fderiv ℝ s x v + fderiv ℝ a x v w * s x) +
        a x v * leftCovDeriv a s x w := fun v w => by
    obtain ⟨L, hL, hL'⟩ := exists_hasFDerivAt_leftCovDeriv ha hs w
    rw [leftCovDeriv_apply, hL.fderiv, hL']
  rw [h1, h1, (hs.isSymmSndFDerivAt (by simp)).eq v w, leftCovDeriv_apply, leftCovDeriv_apply,
    formCurvature, Ring.lie_def]
  noncomm_ring

private theorem leftCovDeriv_congr (h : s =ᶠ[𝓝 x] t) : leftCovDeriv a s x = leftCovDeriv a t x := by
  rw [leftCovDeriv, leftCovDeriv, h.fderiv_eq, h.eq_of_nhds]

private theorem leftCovDeriv_add_mul (hs : DifferentiableAt ℝ s x) (ht : DifferentiableAt ℝ t x)
    (v : E) (c : ℍ[ℝ]) : leftCovDeriv a (fun y => s y + t y * c) x v =
      leftCovDeriv a s x v + leftCovDeriv a t x v * c := by
  rw [← leftCovDeriv_mul_const_apply ht, leftCovDeriv_apply, leftCovDeriv_apply, leftCovDeriv_apply,
    fderiv_fun_add hs (ht.mul_const c), mul_add]
  exact add_add_add_comm _ _ _ _

end Derivative

/-! ### Sections over the product of two planes -/

section Plane

variable {a : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℍ[ℝ]} {s : ℂ × ℂ → ℍ[ℝ]} {x : ℂ × ℂ}

/-- The operator of the first coordinate. -/
private theorem lineDbar_fst (hs : DifferentiableAt ℝ s x) :
    lineDbar (fun z => a (z, x.2) (1, 0)) (fun z => a (z, x.2) (I, 0)) (fun z => s (z, x.2)) x.1 =
      leftCovDeriv a s x (1, 0) + leftCovDeriv a s x (I, 0) * (I : ℂ) := by
  have h1 : HasFDerivAt (fun z => s (z, x.2)) ((fderiv ℝ s x).comp (.inl ℝ ℂ ℂ)) x.1 :=
    hs.hasFDerivAt.comp x.1 (hasFDerivAt_prodMk_left x.1 x.2)
  simp [lineDbar, leftCovDeriv_apply, h1.fderiv]

/-- The operator of the second coordinate. -/
private theorem lineDbar_snd (hs : DifferentiableAt ℝ s x) :
    lineDbar (fun ξ => a (x.1, ξ) (0, 1)) (fun ξ => a (x.1, ξ) (0, I)) (fun ξ => s (x.1, ξ)) x.2 =
      leftCovDeriv a s x (0, 1) + leftCovDeriv a s x (0, I) * (I : ℂ) := by
  have h1 : HasFDerivAt (fun ξ => s (x.1, ξ)) ((fderiv ℝ s x).comp (.inr ℝ ℂ ℂ)) x.2 :=
    hs.hasFDerivAt.comp x.2 (hasFDerivAt_prodMk_right x.1 x.2)
  simp [lineDbar, leftCovDeriv_apply, h1.fderiv]

private theorem lineDbar_eq_of_eq {a a' b b' s s' : ℂ → ℍ[ℝ]} {z : ℂ} (ha : a z = a' z)
    (hb : b z = b' z) (hs : s =ᶠ[𝓝 z] s') : lineDbar a b s z = lineDbar a' b' s' z := by
  rw [lineDbar, lineDbar, ha, hb, hs.fderiv_eq, hs.eq_of_nhds]

/-- The operators of the two coordinates commute if the curvature is anti-self-dual. -/
private theorem lineDbar_lineDbar_eq (ha : DifferentiableAt ℝ a x) (hs : ContDiffAt ℝ 2 s x)
    (h : ∀ v, formCurvature a x (0, v) (I, 0) = -formCurvature a x (0, I * v) (1, 0)) :
    lineDbar (fun ξ => a (x.1, ξ) (0, 1)) (fun ξ => a (x.1, ξ) (0, I)) (fun ξ =>
      lineDbar (fun z => a (z, ξ) (1, 0)) (fun z => a (z, ξ) (I, 0)) (fun z => s (z, ξ)) x.1) x.2 =
    lineDbar (fun z => a (z, x.2) (1, 0)) (fun z => a (z, x.2) (I, 0)) (fun z =>
      lineDbar (fun ξ => a (z, ξ) (0, 1)) (fun ξ => a (z, ξ) (0, I)) (fun ξ => s (z, ξ)) x.2)
        x.1 := by
  have hsd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ s y := by
    filter_upwards [hs.eventually (by simp)] with y hy using hy.differentiableAt two_ne_zero
  have hd : ∀ w, DifferentiableAt ℝ (fun y => leftCovDeriv a s y w) x := fun w => by
    obtain ⟨L, hL, -⟩ := exists_hasFDerivAt_leftCovDeriv ha hs w
    exact hL.differentiableAt
  have hd' : ∀ v w, DifferentiableAt ℝ
      (fun y => leftCovDeriv a s y v + leftCovDeriv a s y w * (I : ℂ)) x :=
    fun v w => (hd v).add ((hd w).mul_const _)
  have h1 := hsd.mono fun y hy => lineDbar_fst (a := a) hy
  have h2 := hsd.mono fun y hy => lineDbar_snd (a := a) hy
  refine (lineDbar_snd ((hd' (1, 0) (I, 0)).congr_of_eventuallyEq h1)).trans
    (Eq.trans ?_ (lineDbar_fst ((hd' (0, 1) (0, I)).congr_of_eventuallyEq h2)).symm)
  simp only [leftCovDeriv_congr h1, leftCovDeriv_congr h2, leftCovDeriv_add_mul (hd _) (hd _)]
  have hI : ((I : ℂ) : ℍ[ℝ]) * (I : ℂ) = -1 := by ext <;> simp
  have c1 := leftCovDeriv_leftCovDeriv_sub ha hs (0, 1) (1, 0)
  have c2 := leftCovDeriv_leftCovDeriv_sub ha hs (0, 1) (I, 0)
  have c3 := leftCovDeriv_leftCovDeriv_sub ha hs (0, I) (1, 0)
  have c4 := leftCovDeriv_leftCovDeriv_sub ha hs (0, I) (I, 0)
  have e1 : formCurvature a x (0, I) (I, 0) = formCurvature a x (0, 1) (1, 0) := by
    rw [h I, Complex.I_mul_I, show ((0, -1) : ℂ × ℂ) = -(0, 1) by simp, formCurvature,
      formCurvature, Ring.lie_def, Ring.lie_def]
    simp only [map_neg, neg_apply]
    noncomm_ring
  rw [h 1, mul_one] at c2
  rw [e1] at c4
  linear_combination (norm := noncomm_ring) c1 + c2 * (I : ℂ) + c3 * (I : ℂ) +
    c4 * (I : ℂ) * (I : ℂ) + formCurvature a x (0, 1) (1, 0) * s x * hI

end Plane

/-! ### The covering of the curve -/

variable {n : Fin 3 → Curve 2 → ℝ} {u : Fin 3 → (r : Curve 2) → TangentSpace 𝓘(ℝ, ℂ) r}
  (hn : IsStableFrame 𝓘(ℝ, ℂ) n u) (hu : ∀ r, IsQuarterTurn (fun i => n i r) fun i => u i r)
  {A : Fin 4 → ℂ × curveRoots.Cover → ℍ[ℝ]}
  (hA : ∀ k, ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℍ[ℝ]) ∞ (A k)) (hA0 : ∀ k z, (A k z).re = 0)
  {D : Set ℂ} (hD : IsOpen D) {ψ : ℂ → curveRoots.Cover} (hψ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ D)
  (hψ' : ∀ ξ ∈ D, curveRoots.proj (ψ ξ) ∈ ordinary 2 ∧ coverCoord (ψ ξ) = ξ)

include hn hu hA hA0 hD hψ hψ' in
/-- **The two operators commute** for an anti-self-dual connection. -/
theorem lineDbar_comm (hF : ∀ j z, selfDualCurvature (isLocalFrameOn_coverFrame hn) A j z = 0)
    {s : ℂ × ℂ → ℍ[ℝ]} (hs : ContDiffOn ℝ ∞ s (univ ×ˢ D)) (z : ℂ) {ξ : ℂ} (hξ : ξ ∈ D) :
    lineDbar (fun ξ => coordRe u (fun k => A k.succ (z, ψ ξ)) (ψ ξ))
      (fun ξ => -coordIm u (fun k => A k.succ (z, ψ ξ)) (ψ ξ))
      (fun ξ => lineDbar (fun z => A 0 (z, ψ ξ))
        (fun z => ∑ k, n k (curveRoots.proj (ψ ξ)) • A k.succ (z, ψ ξ)) (fun z => s (z, ξ)) z) ξ =
    lineDbar (fun z => A 0 (z, ψ ξ)) (fun z => ∑ k, n k (curveRoots.proj (ψ ξ)) • A k.succ (z, ψ ξ))
      (fun z => lineDbar (fun ξ => coordRe u (fun k => A k.succ (z, ψ ξ)) (ψ ξ))
        (fun ξ => -coordIm u (fun k => A k.succ (z, ψ ξ)) (ψ ξ)) (fun ξ => s (z, ξ)) ξ) z := by
  set a := formPullback (isLocalFrameOn_coverFrame hn) (Prod.map id ψ) A
  have h1 : ∀ z, ∀ ξ ∈ D, a (z, ξ) (1, 0) = A 0 (z, ψ ξ) ∧ a (z, ξ) (I, 0) =
      ∑ k, n k (curveRoots.proj (ψ ξ)) • A k.succ (z, ψ ξ) := fun z ξ hξ =>
    formPullback_section_fst hn hu hD hψ hψ' hξ A z
  have h2 : ∀ z, a (z, ξ) (0, 1) = coordRe u (fun k => A k.succ (z, ψ ξ)) (ψ ξ) ∧
      a (z, ξ) (0, I) = -coordIm u (fun k => A k.succ (z, ψ ξ)) (ψ ξ) := fun z =>
    formPullback_section_snd hn hu hD hψ hψ' hξ fun k => hA0 k _
  have hx : univ ×ˢ D ∈ 𝓝 (z, ξ) := (isOpen_univ.prod hD).mem_nhds ⟨mem_univ z, hξ⟩
  have h3 := lineDbar_lineDbar_eq (a := a) (x := (z, ξ)) ?_
    ((hs.contDiffAt hx).of_le ENat.LEInfty.out)
    (formCurvature_section hn hu hD hψ hψ' hξ hA fun j => hF j _)
  · refine (lineDbar_eq_of_eq (h2 z).1.symm (h2 z).2.symm ?_).trans (h3.trans
      (lineDbar_eq_of_eq (h1 z ξ hξ).1 (h1 z ξ hξ).2 (Eventually.of_forall fun z => ?_)))
    · filter_upwards [hD.mem_nhds hξ] with ξ hξ
      exact lineDbar_eq_of_eq (h1 z ξ hξ).1.symm (h1 z ξ hξ).2.symm EventuallyEq.rfl
    · exact lineDbar_eq_of_eq (h2 z).1 (h2 z).2 EventuallyEq.rfl
  · exact ((contDiffOn_formPullback (isOpen_univ.prod hD) (contMDiffOn_prodMap_section hψ)
      hA).contDiffAt hx).differentiableAt (by simp)

/-! ### The kernel of the adjoint -/

/-- The equations of Cauchy and Riemann for the components of a holomorphic form. -/
private theorem fderiv_sum_smul_partUnit {g : Fin 3 → ℂ → ℂ} {ξ : ℂ}
    (hg : ∀ l, DifferentiableAt ℂ (g l) ξ) :
    fderiv ℝ (fun ξ => ∑ l, (g l ξ).re • partUnit l) ξ 1 =
        fderiv ℝ (fun ξ => ∑ l, (g l ξ).im • partUnit l) ξ I ∧
      fderiv ℝ (fun ξ => ∑ l, (g l ξ).im • partUnit l) ξ 1 =
        -fderiv ℝ (fun ξ => ∑ l, (g l ξ).re • partUnit l) ξ I := by
  have h1 : HasFDerivAt (fun ξ => ∑ l, (g l ξ).re • partUnit l) _ ξ := HasFDerivAt.fun_sum
    fun l _ => (Complex.reCLM.hasFDerivAt.comp ξ
      ((hg l).hasFDerivAt.restrictScalars ℝ)).smul_const (partUnit l)
  have h2 : HasFDerivAt (fun ξ => ∑ l, (g l ξ).im • partUnit l) _ ξ := HasFDerivAt.fun_sum
    fun l _ => (Complex.imCLM.hasFDerivAt.comp ξ
      ((hg l).hasFDerivAt.restrictScalars ℝ)).smul_const (partUnit l)
  have h3 : ∀ l, fderiv ℂ (g l) ξ I = I * fderiv ℂ (g l) ξ 1 := fun l => by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  rw [h1.fderiv, h2.fderiv]
  simp [h3]

/-- Gauge transformations of the components. -/
private theorem coord_add_lie {B : Fin 3 → ℍ[ℝ]} (hB : ∀ k, (B k).re = 0) (q : ℍ[ℝ])
    (p : curveRoots.Cover) :
    coordRe u (fun k => B k + ⁅q, B k⁆) p = coordRe u B p + ⁅q, coordRe u B p⁆ ∧
      coordIm u (fun k => B k + ⁅q, B k⁆) p = coordIm u B p + ⁅q, coordIm u B p⁆ := by
  have h1 : ∀ k, (B k + ⁅q, B k⁆).re = 0 := fun k => by
    simp [Ring.lie_def, hB k]
    ring
  have h2 : ∀ c : Fin 3 → ℝ,
      ∑ k, c k • (B k + ⁅q, B k⁆) = ∑ k, c k • B k + ⁅q, ∑ k, c k • B k⁆ := fun c => by
    simp [Ring.lie_def, smul_sub, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  have h3 := neg_coordIm_eq_sum (u := u) h1 p
  rw [h2, ← neg_coordIm_eq_sum hB] at h3
  refine ⟨by rw [coordRe_eq_sum h1, coordRe_eq_sum hB, h2], neg_inj.1 (h3.trans ?_)⟩
  simp only [Ring.lie_def]
  noncomm_ring

/-- A function with the derivatives `A` at a point has the pull-back of `A` as its derivative in
coordinates. -/
private theorem hasFDerivAt_comp_formPullback {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] {ι : Type*} [Fintype ι]
    {e : ι → (x : M) → TangentSpace J x} (he : IsLocalFrameOn J E ∞ e univ) {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] {p : P → M} {A : ι → M → ℍ[ℝ]} {f : M → ℍ[ℝ]} {x : P}
    (hp : MDifferentiableAt 𝓘(ℝ, P) J p x) (hf : MDifferentiableAt J 𝓘(ℝ, ℍ[ℝ]) f (p x))
    (hA : ∀ i, frameDeriv e i f (p x) = A i (p x)) :
    HasFDerivAt (f ∘ p) (formPullback he p A x) x := by
  refine (hasMFDerivAt_iff_hasFDerivAt.1 (hf.hasMFDerivAt.comp x hp.hasMFDerivAt)).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  refine (congrArg (mfderiv J 𝓘(ℝ, ℍ[ℝ]) f (p x)) (eq_sum_coeff he _)).trans ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => (map_smul _ _ _).trans (congrArg _ (hA i))

variable {w : ℂ × curveRoots.Cover → FormSpace}

/-- The derivative in a gauge in which the connection vanishes. -/
private theorem fderiv_add_lie {q x : ℂ → ℍ[ℝ]} {L : ℂ →L[ℝ] ℍ[ℝ]} {ξ : ℂ}
    (hx : DifferentiableAt ℝ x ξ) (hq : HasFDerivAt q L ξ) (hq0 : q ξ = 0) (v : ℂ) :
    fderiv ℝ (fun ξ => x ξ + ⁅q ξ, x ξ⁆) ξ v = fderiv ℝ x ξ v + ⁅L v, x ξ⁆ := by
  have h1 : HasFDerivAt (fun ξ => x ξ + ⁅q ξ, x ξ⁆) _ ξ := hx.hasFDerivAt.add
    ((hq.mul' hx.hasFDerivAt).sub (hx.hasFDerivAt.mul' hq))
  rw [h1.fderiv]
  simp [hq0, Ring.lie_def]

include hn hu hA0 hD hψ hψ' in
omit hA in
/-- **The equation in the direction of the covering** for a form in the kernel of the adjoint. -/
theorem fderiv_coordRe_add (hw : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, FormSpace) ∞ w)
    (hwi : ∀ z, w z ∈ imaginaryForms)
    (h : IsNormalFree (fun k p => n k (curveRoots.proj p)) w)
    (h0 : ∀ z, deformationAdjointAt (isLocalFrameOn_coverFrame hn) A w z = 0) (z : ℂ) {ξ : ℂ}
    (hξ : ξ ∈ D) :
    let x := fun ξ => coordRe u (fun k => w (z, ψ ξ) k.succ) (ψ ξ)
    let y := fun ξ => coordIm u (fun k => w (z, ψ ξ) k.succ) (ψ ξ)
    let c := coordRe u (fun k => A k.succ (z, ψ ξ)) (ψ ξ)
    let e := -coordIm u (fun k => A k.succ (z, ψ ξ)) (ψ ξ)
    fderiv ℝ x ξ 1 + ⁅c, x ξ⁆ = fderiv ℝ y ξ I + ⁅e, y ξ⁆ ∧
      fderiv ℝ y ξ 1 + ⁅c, y ξ⁆ = -(fderiv ℝ x ξ I + ⁅e, x ξ⁆) := by
  intro x y c e
  have : IsManifold 𝓘(ℂ) ω curveRoots.Cover :=
    RootData.isLocalHomeomorph_proj.isManifold_pullbackChartedSpace 𝓘(ℂ) ω
  have : CompactSpace curveRoots.Cover :=
    ⟨by simpa using RootData.isCompact_preimage_proj (a := curveRoots) isCompact_univ⟩
  obtain ⟨k, κ, hκ, -, hκ'⟩ := exists_embedding_euclidean_of_compact (I := 𝓘(ℝ, ℂ))
    (M := curveRoots.Cover)
  have hφ : ∀ z, Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (id : ℂ → ℂ) z) := fun z => by
    rw [mfderiv_id]
    exact Function.injective_id
  have hn' := hn.liftFrame curveRoots
  -- a gauge in which the connection vanishes
  obtain ⟨f, hf, hf0, hfA⟩ := exists_frameDeriv_eq (isLocalFrameOn_coverFrame hn) (z, ψ ξ) A
  have h1 := h.isHarmonicAt_add_lie contMDiff_id hφ hκ hκ' isLocalFrameOn_planeFrame hn'
    (structureFunction_planeFrame 0 1) (fun k => hA0 k (z, ψ ξ))
    ((hw _).mdifferentiableAt (by simp)) (h0 _) hf hf0 hfA
  set g : Fin 3 → curveRoots.Cover → ℂ := fun l r =>
    coordCoeff u (fun k => w (z, r) k.succ + ⁅f (z, r), w (z, r) k.succ⁆) r l
  have h2 : ∀ l, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (g l) (ψ ξ) := fun l => by
    have h2 : ∀ i : Fin 3, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℍ[ℝ])
        (fun r => w (z, r) i.succ + ⁅f (z, r), w (z, r) i.succ⁆) (ψ ξ) := fun i =>
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) i.succ).differentiableAt.comp_mdifferentiableAt
        ((mdifferentiableAt_add_lie ((hw _).mdifferentiableAt (by simp)) hf).comp (ψ ξ)
          ((mdifferentiableAt_const (c := z)).prodMk mdifferentiableAt_id))
    exact mdifferentiableAt_complexCoeff contMDiff_id hφ isLocalFrameOn_planeFrame hn' (s := 1)
      (a := fun i r => quaternionPart l (w (z, r) i.succ + ⁅f (z, r), w (z, r) i.succ⁆))
      (fun r => by simpa using isQuarterTurn_liftFrame hu r)
      (fun i => (quaternionPart l).differentiableAt.comp_mdifferentiableAt (h2 i)) (fun r => by
        have h3 := congrArg (quaternionPart l) ((h.add_lie f).sum_smul (z, r))
        rw [map_sum, map_zero] at h3
        rw [← h3]
        exact Finset.sum_congr rfl fun i _ => (map_smul (quaternionPart l) _ _).symm) z
      (h1.clm_apply h2 (quaternionPart l)) ((RootData.continuous_proj.continuousAt.eventually
        ((isOpen_piece false).mem_nhds (hψ' ξ hξ).1.1)).mono fun r => mdifferentiableAt_coverCoord)
      (mfderiv_coverCoord_ne_zero (hψ' ξ hξ).1)
  have h3 := fderiv_sum_smul_partUnit (g := fun l ξ => g l (ψ ξ)) (ξ := ξ) fun l => by
    exact mdifferentiableAt_iff_differentiableAt.1
      ((h2 l).comp ξ (mdifferentiableAt_section hD hψ hψ' hξ))
  have hx : (fun ξ => ∑ l, (g l (ψ ξ)).re • partUnit l) = fun ξ => x ξ + ⁅f (z, ψ ξ), x ξ⁆ :=
    funext fun ξ => (coord_add_lie (fun k => hwi (z, ψ ξ) k.succ) (f (z, ψ ξ)) (ψ ξ)).1
  have hy : (fun ξ => ∑ l, (g l (ψ ξ)).im • partUnit l) = fun ξ => y ξ + ⁅f (z, ψ ξ), y ξ⁆ :=
    funext fun ξ => (coord_add_lie (fun k => hwi (z, ψ ξ) k.succ) (f (z, ψ ξ)) (ψ ξ)).2
  have hwc := contDiffOn_coordRe hn hu hD hψ hψ' (A := fun k q => w q k) (fun k =>
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) k).contMDiff.comp hw) fun k q => hwi q k
  have hξ' : univ ×ˢ D ∈ 𝓝 (z, ξ) := (isOpen_univ.prod hD).mem_nhds ⟨mem_univ z, hξ⟩
  have hxd : DifferentiableAt ℝ x ξ := ((hwc.1.contDiffAt hξ').differentiableAt (by simp)).comp ξ
    (hasFDerivAt_prodMk_right z ξ).differentiableAt
  have hyd : DifferentiableAt ℝ y ξ := ((hwc.2.contDiffAt hξ').differentiableAt (by simp)).comp ξ
    (hasFDerivAt_prodMk_right z ξ).differentiableAt
  have hce := formPullback_section_snd hn hu hD hψ hψ' hξ (A := A) (z := z) fun k => hA0 k _
  obtain ⟨L, hL, hc, he⟩ : ∃ L, HasFDerivAt (fun ξ => f (z, ψ ξ)) L ξ ∧ L 1 = c ∧ L I = e :=
    ⟨_, (hasFDerivAt_comp_formPullback (isLocalFrameOn_coverFrame hn) (x := (z, ξ))
      (((contMDiffOn_prodMap_section hψ).contMDiffAt hξ').mdifferentiableAt (by simp)) hf hfA).comp
        ξ (hasFDerivAt_prodMk_right z ξ), hce.1, hce.2⟩
  rw [hx, hy, fderiv_add_lie hxd hL hf0, fderiv_add_lie hxd hL hf0, fderiv_add_lie hyd hL hf0,
    fderiv_add_lie hyd hL hf0, hc, he] at h3
  exact h3

end FurtherProofs.PropertyP
