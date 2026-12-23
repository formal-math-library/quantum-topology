/-
The genus of the fibre of a surgery on the binding.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.BindingSurgery.DualTube
import Canon.Lemmas.FurtherProofs.ContactClass.BindingSurgery.Fibration
import Canon.Lemmas.FurtherProofs.ContactClass.BindingSurgery.Proofs.FibreType
import Canon.Lemmas.FurtherProofs.ContactClass.BindingSurgery.TubeLogarithm
import Canon.Lemmas.Surface.TorusType
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# The genus of the fibre of a surgery on the binding

The fibre of the extended angle is the page with a point added.  Any other fibration that continues
the angle differs from it by a map that is one off a solid torus, so it has a logarithm, and the
fibres have the same genus.

## Main results

* `FurtherProofs.ContactClass.isOfType_dualAngle`: the fibre of the extended angle.
* `FurtherProofs.ContactClass.isOfType_fibration`: the fibre of any surgery on the binding.
-/

open Set Filter FloerAnalysis HeegaardFloer Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {X X' : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {T : Knot.Tube K}
  {π : X.carrier → ℂ}

/-- The identification off the cores restricts to a homeomorphism of the page with the punctured
fibre of the extended angle. -/
def pageHomeomorph (D : DualTube X X' T) (π : X.carrier → ℂ) :
    ↥({x | π x = 1} \ range (K 0)) ≃ₜ ↥({y | dualAngle D π y = 1} \ range (D.knot 0)) where
  toFun x := ⟨D.toBase.symm x, by
    have h : D.toBase.symm x ∉ range (D.knot 0) := by
      rw [← D.toBase_mem_core_iff, D.toBase.apply_symm_apply]
      exact x.2.2
    refine ⟨?_, h⟩
    rw [mem_ofPred_eq, dualAngle_of_notMem D h, D.toBase.apply_symm_apply]
    exact x.2.1⟩
  invFun y := ⟨D.toBase y, by
    refine ⟨?_, fun h => y.2.2 ((D.toBase_mem_core_iff _).1 h)⟩
    rw [mem_ofPred_eq, ← dualAngle_of_notMem (π := π) D y.2.2]
    exact y.2.1⟩
  left_inv x := Subtype.ext (D.toBase.apply_symm_apply _)
  right_inv y := Subtype.ext (D.toBase.symm_apply_apply _)
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_iff_continuousAt.2 fun x => ?_) _
    have h : D.toBase.symm x ∉ range (D.knot 0) := by
      rw [← D.toBase_mem_core_iff, D.toBase.apply_symm_apply]
      exact x.2.2
    exact (DualTube.contMDiffAt_symm_of_isLocalDiffeomorphAt
      (D.isLocalDiffeomorphAt_toBase h)).continuousAt.comp continuous_subtype_val.continuousAt
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_iff_continuousAt.2 fun y => ?_) _
    exact (D.contMDiffAt_toBase y y.2.2).continuousAt.comp continuous_subtype_val.continuousAt

/-- **The fibre of the extended angle** is the page with a point added. -/
theorem isOfType_dualAngle (D : DualTube X X' T) (hT : Manifold3.IsPageFramed K π T)
    (hπ : ∀ x ∉ range (K 0), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x) {g : ℕ}
    (hg : Surface.IsOfType ↥({x | π x = 1} \ range (K 0)) g 0 1) :
    Surface.IsOfType ↥{y | dualAngle D π y = 1} g 0 0 := by
  have hsm := contMDiff_dualAngle D hT hπ
  have hpt : ∀ t, dualAngle D π (D.knot 0 t) = Complex.exp (-(t : ℂ) * Complex.I) := fun t => by
    rw [← D.tube.core, dualAngle_apply D hT]
  have : CompactSpace ↥{y | dualAngle D π y = 1} :=
    isCompact_iff_compactSpace.1 (isClosed_eq hsm.continuous continuous_const).isCompact
  have : CompactSpace (Surface.standard g) :=
    isCompact_iff_compactSpace.1 (Surface.isCompact_standard g)
  let y₀ : ↥{y | dualAngle D π y = 1} := ⟨D.knot 0 0, by simp [hpt]⟩
  let k : ↥({x | π x = 1} \ range (K 0)) → ↥{y | dualAngle D π y = 1} :=
    inclusion sdiff_subset ∘ pageHomeomorph D π
  have hk : IsEmbedding k := (IsEmbedding.inclusion _).comp (pageHomeomorph D π).isEmbedding
  have hkr : range k = {y₀}ᶜ := by
    ext q
    constructor
    · rintro ⟨x, rfl⟩ h
      exact (pageHomeomorph D π x).2.2 ⟨0, (congrArg Subtype.val h).symm⟩
    · intro hq
      have hq' : q.1 ∉ range (D.knot 0) := by
        rintro ⟨t, ht⟩
        have h1 : Complex.exp (-(t : ℂ) * Complex.I) = 1 := by
          rw [← hpt, ht]
          exact q.2
        obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h1
        have h2 : t = (-n : ℤ) * (2 * Real.pi) := by
          refine Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero ?_)
          push_cast
          linear_combination -hn
        refine hq (Subtype.ext (ht.symm.trans ?_))
        rw [h2, ← zero_add (((-n : ℤ) : ℝ) * (2 * Real.pi))]
        exact (D.knot.periodic 0).int_mul (-n) 0
      exact ⟨(pageHomeomorph D π).symm ⟨q, q.2, hq'⟩, by simp [k]⟩
  obtain ⟨E, P, -, -, -, hP, ⟨e⟩⟩ := hg
  obtain ⟨p, rfl⟩ := Finset.card_eq_one.1 hP
  let f : ↥({x | π x = 1} \ range (K 0)) → Surface.standard g := fun x => e x
  have hf : IsEmbedding f := IsEmbedding.subtypeVal.comp e.isEmbedding
  have hfr : range f = {p}ᶜ := by
    rw [show f = Subtype.val ∘ e from rfl, range_comp, e.surjective.range_eq, image_univ,
      Subtype.range_coe]
    simp
  exact Surface.isOfType_of_homeomorph_standard
    ((OnePoint.equivOfIsEmbeddingOfRangeEq y₀ k hk hkr).symm.trans
      (OnePoint.equivOfIsEmbeddingOfRangeEq p f hf hfr))

/-- **The fibre of a surgery on the binding** is closed of the genus of the page. -/
theorem isOfType_fibration
    (hB : Manifold3.IsSupportingOpenBook.IsOpenBook X.orientation K π) {g : ℕ}
    (hg : Surface.IsOfType ↥({x | π x = 1} \ range (K 0)) g 0 1) (S : BindingSurgery X K π) :
    Surface.IsOfType ↥{y | S.fibration y = 1} g 0 0 := by
  have hK : ∀ x ∉ range (K 0), x ∉ ⋃ i, range (K i) := fun x hx h => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact hx (by rwa [Subsingleton.elim i 0] at hi)
  obtain ⟨D, hD⟩ := exists_dualTube_of_isTwoHandle S.isTwoHandle
  obtain ⟨hf, hf1, hfe⟩ := S.isExtended
  have hsm := contMDiff_dualAngle D S.tube.2 fun x hx => (hB.1 x (hK x hx)).1
  have h1 := norm_dualAngle D S.tube.2 fun x hx => (hB.1 x (hK x hx)).2.1
  have h2 := mfderiv_dualAngle_ne_zero D S.tube.2
    fun x hx => ⟨(hB.1 x (hK x hx)).1, (hB.1 x (hK x hx)).2.2⟩
  let F : C(S.result.carrier, Circle) := ⟨fun y => ⟨S.fibration y,
    mem_sphere_zero_iff_norm.2 (hf1 y).1⟩, hf.continuous.subtype_mk _⟩
  let F' : C(S.result.carrier, Circle) := ⟨fun y => ⟨dualAngle D π y,
    mem_sphere_zero_iff_norm.2 (h1 y)⟩, hsm.continuous.subtype_mk _⟩
  obtain ⟨v, hv⟩ := isNull_of_eq_one_off_closedTube D.tube (q := F / F') fun y hy => by
    have hy' : D.toBase y ∉ S.tube.1.closedTube := fun h => hy ((D.toBase_mem_closedTube_iff y).1 h)
    have hyc : y ∉ range (D.knot 0) := fun ⟨t, ht⟩ =>
      hy (D.tube.mem_closedTube_iff_one.2 ⟨(t, 0), by simp, (D.tube.core 0 t).trans ht⟩)
    rw [ContinuousMap.div_apply, div_eq_one]
    exact Subtype.ext ((hfe _ hy' y (hD y hy')).trans (dualAngle_of_notMem D hyc).symm)
  refine isOfType_fibre_of_mul_exp S.result.orientation hf (fun y => (hf1 y).1)
    (fun y => (hf1 y).2) hsm h1 h2 v.continuous (fun y => ?_)
    (isOfType_dualAngle D S.tube.2 (fun x hx => (hB.1 x (hK x hx)).1) hg)
  have h := hv y
  rw [ContinuousMap.div_apply, div_eq_iff_eq_mul'] at h
  exact (congrArg Subtype.val h).trans (by rw [← Circle.coe_exp]; rfl)

end FurtherProofs.ContactClass
