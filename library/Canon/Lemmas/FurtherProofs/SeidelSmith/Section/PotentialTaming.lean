/-
Almost complex structures tamed by the Kähler form of a potential.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Index.KahlerPhases
import Canon.Lemmas.FurtherProofs.SeidelSmith.Potential.TotallyReal
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.Linked

/-!
# Structures tamed by the form of a potential

The Kähler form of a strictly plurisubharmonic function is exact, is invariant under multiplication
by `i` and tames it.  It vanishes on submanifolds that are exact for the function.

## Main definitions and results

* `SeidelSmith.potentialOneForm`: the primitive of the form, as a one-form.
* `SeidelSmith.potentialKahlerForm`: the form on a submanifold.
* `SeidelSmith.isTamingForm_potentialKahlerForm`: it tames multiplication by `i`.
* `SeidelSmith.IsTamedFor.isTamedPath`: tamed paths of structures.
-/

open EmbeddedKahler FloerAnalysis HeegaardFloer Set
open scoped ContDiff Manifold

noncomputable section

namespace SeidelSmith

section Form

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {Φ : E → ℝ} {y v w : E}

/-- The primitive of the Kähler form of a potential, as a one-form. -/
def potentialOneForm (Φ : E → ℝ) (y : E) : E →L[ℝ] ℝ :=
  -(fderiv ℝ Φ y).comp ((Complex.I • ContinuousLinearMap.id ℂ E).restrictScalars ℝ)

/-- The one-form is smooth. -/
theorem contDiff_potentialOneForm (hΦ : ContDiff ℝ ∞ Φ) : ContDiff ℝ ∞ (potentialOneForm Φ) :=
  ((hΦ.fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const).neg

/-- Its exterior derivative is the Kähler form. -/
theorem curl_potentialOneForm (hΦ : ContDiff ℝ ∞ Φ) :
    curl (potentialOneForm Φ) y v w = kahlerFormOf Φ y v w := by
  let A : (E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] ℝ := -(ContinuousLinearMap.compL ℝ E E ℝ).flip
    ((Complex.I • ContinuousLinearMap.id ℂ E).restrictScalars ℝ)
  have hd : HasFDerivAt (potentialOneForm Φ) (A.comp (fderiv ℝ (fderiv ℝ Φ) y)) y :=
    A.hasFDerivAt.comp y
      (((hΦ.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) y).hasFDerivAt
  rw [curl, hd.fderiv]
  show -fderiv ℝ (fderiv ℝ Φ) y v (Complex.I • w) - -fderiv ℝ (fderiv ℝ Φ) y w (Complex.I • v) = _
  rw [kahlerFormOf]
  ring

/-- The Kähler form on a complex line is the Levi form. -/
theorem kahlerFormOf_I_smul : kahlerFormOf Φ y v (Complex.I • v) = levi Φ y v := by
  rw [kahlerFormOf, levi, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg, sub_neg_eq_add,
    add_comm]

/-- The Kähler form is invariant under multiplication by `i`. -/
theorem kahlerFormOf_I_smul_I_smul (hΦ : ContDiff ℝ ∞ Φ) :
    kahlerFormOf Φ y (Complex.I • v) (Complex.I • w) = kahlerFormOf Φ y v w := by
  have h := (contDiff_infty.1 hΦ 2).contDiffAt.isSymmSndFDerivAt (x := y) (by simp)
  simp only [kahlerFormOf, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg]
  rw [h.eq v, h.eq w]
  ring

end Form

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ} {Φ : E → ℝ}

/-- Submanifolds that are exact for a potential are isotropic. -/
theorem IsExactFor.kahlerFormOf_eq_zero [FiniteDimensional ℂ E] {K : Set E} (h : IsExactFor Φ K)
    (hK : HigherBord.IsSubmanifold d K) (hΦ : ContDiff ℝ ∞ Φ) {y v w : E} (hy : y ∈ K)
    (hv : v ∈ tangent K y) (hw : w ∈ tangent K y) : kahlerFormOf Φ y v w = 0 := by
  obtain ⟨k, hk, he⟩ := h
  have h1 := fderiv_fderiv_symm_of_exact hK contDiff_id hΦ hk (f := id) (fun y hy v hv => by
    rw [fderiv_id]
    exact he y hy v hv) hy hv hw
  rw [fderiv_id] at h1
  exact sub_eq_zero.2 h1.symm

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] {ι : X → E}

/-- The Kähler form of a potential at a point as a continuous bilinear form. -/
def potentialKahlerForm (ι : X → E) (Φ : E → ℝ) (x : X) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ :=
  (fderiv ℝ (potentialOneForm Φ) (ι x)).bilinearComp (differentialAt ι x) (differentialAt ι x) -
    ((fderiv ℝ (potentialOneForm Φ) (ι x)).bilinearComp (differentialAt ι x)
      (differentialAt ι x)).flip

/-- The values of this form. -/
theorem potentialKahlerForm_apply (hΦ : ContDiff ℝ ∞ Φ) (x : X) (v w : Fin d → ℂ) :
    potentialKahlerForm ι Φ x v w =
      kahlerFormOf Φ (ι x) (differentialAt ι x v) (differentialAt ι x w) :=
  curl_potentialOneForm hΦ

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  (hι : IsKahlerEmbedding (d := d) ι) (hΦ : ContDiff ℝ ∞ Φ)
  (hpos : ∀ y ∈ range ι, ∀ v ∈ tangent (range ι) y, v ≠ 0 → 0 < levi Φ y v)
include hι hΦ hpos

/-- The Kähler form of a potential tames multiplication by `i`. -/
theorem isTamingForm_potentialKahlerForm (x : X) :
    Orientation.IsTamingForm (potentialKahlerForm (d := d) ι Φ x) := by
  refine ⟨fun v w => ?_, fun v w => ?_, fun v hv => ?_⟩
  · simp [potentialKahlerForm]
  · rw [potentialKahlerForm_apply hΦ, potentialKahlerForm_apply hΦ, hι.2.2, hι.2.2,
      kahlerFormOf_I_smul_I_smul hΦ]
  · rw [potentialKahlerForm_apply hΦ, hι.2.2, kahlerFormOf_I_smul]
    exact hpos _ (mem_range_self x) _ ((mem_tangent_range_iff hι).2 ⟨v, rfl⟩) fun h => hv
      (injective_mfderiv_of_isKahlerEmbedding hι x (h.trans (map_zero (differentialAt ι x)).symm))

/-- **Structures tamed by the form of a potential** are tamed for submanifolds that are exact for
it. -/
theorem IsTamedFor.isTamedPath {C : Set X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    (hJ : IsTamedFor ι Φ C J) {K₀ K₁ : Set E}
    (hK₀ : HigherBord.IsSubmanifold d K₀) (hK₁ : HigherBord.IsSubmanifold d K₁)
    (h₀ : IsExactFor Φ K₀) (h₁ : IsExactFor Φ K₁) :
    Orientation.IsTamedPath (ι ⁻¹' K₀) (ι ⁻¹' K₁) J :=
  ⟨hJ.isAlmostComplexPath, fun x => ⟨potentialKahlerForm ι Φ x,
    isTamingForm_potentialKahlerForm hι hΦ hpos x,
    fun s hs v hv => (potentialKahlerForm_apply hΦ x v _).symm ▸ hJ.pos s hs x v hv,
    fun hx v hv w hw => (potentialKahlerForm_apply hΦ x v w).trans
      (h₀.kahlerFormOf_eq_zero hK₀ hΦ hx (differentialAt_mem_tangent hι hv)
        (differentialAt_mem_tangent hι hw)),
    fun hx v hv w hw => (potentialKahlerForm_apply hΦ x v w).trans
      (h₁.kahlerFormOf_eq_zero hK₁ hΦ hx (differentialAt_mem_tangent hι hv)
        (differentialAt_mem_tangent hι hw))⟩⟩

end SeidelSmith
