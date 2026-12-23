import Canon.CategoryTheory.Bicategory.Monoidal.Fusion.TwoCategory
import Canon.HigherFusion.FusionTwo.DrinfeldCentre
import Canon.Lemmas.CategoryTheory.Bicategory.PointFamily.ModificationExtension
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.GeneratorRetraction
import Canon.Lemmas.FurtherNotions.FusionTwo.UnitUnique

/-!
# Components of a fusion 2-category that meet its centre

Let a finite group grade the components of a fusion 2-category, by one simple object in each degree.
A central homomorphism meets a degree if its simple object has a nonzero 1-morphism to the image of
an object.  These degrees form a normal subgroup: they are those of the retracts of images.

## Main results

* `FurtherProofs.EmergentFermions.nonempty_pointRetraction_of_simple`: a simple object with a
  nonzero 1-morphism to an object is a retract of it.
* `FurtherProofs.EmergentFermions.exists_subgroup_of_degrees`: the normal subgroup.
-/

universe w₀ w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion Limits
open HigherFusion.Reduction (nonempty_pointRetraction_of_retract nonempty_pointRetraction_trans
  mapRetract)
open FurtherNotions.UnitUnique (isEquivalence_lApp isEquivalence_rApp isEquivalence_assocApp)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions

variable {D : Type u₂} [Bicategory.{w₂, v₂} D] {a b c d : D}

/-- Equivalent objects are retracts of each other. -/
theorem nonempty_pointRetraction_of_isEquivalence {f : a ⟶ b} (hf : Bicategory.IsEquivalence f) :
    Nonempty (PointRetraction a b) ∧ Nonempty (PointRetraction b a) := by
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := hf
  exact ⟨nonempty_pointRetraction_of_retract (.ofIso ε.symm),
    nonempty_pointRetraction_of_retract (.ofIso η)⟩

/-- Tensor products of retracts. -/
theorem nonempty_pointRetraction_tensor (MD : MonoidalBicategory D) (r : PointRetraction a b)
    (r' : PointRetraction c d) :
    Nonempty (PointRetraction (MD.tensorObj a c) (MD.tensorObj b d)) :=
  nonempty_pointRetraction_of_retract (mapRetract MD.tensor (r.prod r'))

variable {k : Type w₀} [Field k] [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)]

section Simple

variable [LocallyLinear k D]

include k in
/-- **A simple object with a nonzero 1-morphism to an object** is a retract of it. -/
theorem nonempty_pointRetraction_of_simple (hD : IsFiniteSemisimpleTwoCategory D k) [Simple (𝟙 a)]
    {x : a ⟶ b} (hx : ¬ IsZero x) : Nonempty (PointRetraction b a) := by
  obtain ⟨⟨y, ⟨adj⟩⟩, -⟩ := hD.hasAdjoints x
  have := (hD.isFiniteSemisimple a a).1
  obtain ⟨s, hs⟩ := exists_retraction_of_simple (unit_ne_zero (k := k) adj hx)
  exact nonempty_pointRetraction_of_retract ⟨adj.unit, s, hs⟩

include k in
variable (k) in
/-- The two 1-morphisms of a retraction onto an object that is not zero are not zero. -/
theorem not_isZero_of_pointRetraction (r : PointRetraction b a) (ha : ¬ IsZero (𝟙 a)) :
    ¬ IsZero r.back ∧ ¬ IsZero r.point :=
  ⟨fun h => ha (isZero_of_retract ⟨r.sec, r.ret, r.sec_ret⟩ (isZero_comp_left k h _)),
    fun h => ha (isZero_of_retract ⟨r.sec, r.ret, r.sec_ret⟩ (isZero_comp_right k _ h))⟩

end Simple

variable {MD : MonoidalBicategory D} {Z : Type u₁} [Bicategory.{w₁, v₁} Z]
  {MZ : MonoidalBicategory Z} {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator
    MZ.associahedron MZ.tensorUnit MZ.twoUnitors}

/-- **The degrees that meet the centre** form a normal subgroup. -/
theorem exists_subgroup_of_degrees (hD : IsFusionTwoCategory k MD)
    (K : CentralHomomorphism Br MD) {Γ : Type*} [Group Γ] [Finite Γ] {R : Γ → D}
    (hR : ∀ g, Simple (𝟙 (R g))) (h₁ : ∃ e : MD.tensorUnit.unit ⟶ R 1, Bicategory.IsEquivalence e)
    (p : ∀ a b, MD.tensorObj (R a) (R b) ⟶ R (a * b))
    (hp : ∀ a b, Bicategory.IsEquivalence (p a b)) :
    ∃ N : Subgroup Γ, N.Normal ∧ (∀ g, g ∈ N ↔ ∃ (b : Z) (x : R g ⟶ K.obj b), ¬ IsZero x) ∧
      ∀ {g h : Γ} (x : R g ⟶ R h), ¬ IsZero x → g⁻¹ * h ∈ N := by
  have := hD.isLinear.toLocallyLinear
  have hM := hD.isFiniteSemisimpleTwoCategory
  let P (a b : D) : Prop := Nonempty (PointRetraction b a)
  have hP {a b c : D} (h : P a b) (h' : P b c) : P a c :=
    nonempty_pointRetraction_trans h'.some h.some
  have hE {a b : D} {f : a ⟶ b} (hf : Bicategory.IsEquivalence f) : P b a ∧ P a b :=
    nonempty_pointRetraction_of_isEquivalence hf
  have hE' {a b : D} (e : Bicategory.Equivalence a b) : P b a ∧ P a b :=
    hE (f := e.hom) ⟨e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩
  have hT {a b c d : D} (h : P a b) (h' : P c d) : P (MD.tensorObj a c) (MD.tensorObj b d) :=
    nonempty_pointRetraction_tensor MD h.some h'.some
  have hI (a : D) : P a a := nonempty_pointRetraction_of_retract (.ofIso (λ_ (𝟙 a)).symm)
  have hχ (b b' : Z) : P (MD.tensorObj (K.obj b) (K.obj b')) (K.obj (MZ.tensorObj b b')) :=
    (hE (FurtherTheory.isEquivalence_app (θ := K.χ.hom) ⟨_, ⟨K.χ.unit⟩, ⟨K.χ.counit⟩⟩ (b, b'))).2
  obtain ⟨e, he⟩ := h₁
  have hone : P (R 1) (K.obj MZ.tensorUnit.unit) := hP (hE he).1 (hE' K.ι).2
  let N : Submonoid Γ :=
    { carrier := {g | ∃ b, P (R g) (K.obj b)}
      one_mem' := ⟨_, hone⟩
      mul_mem' := fun {g h} ⟨b, hb⟩ ⟨b', hb'⟩ =>
        ⟨MZ.tensorObj b b', hP (hE (hp g h)).1 (hP (hT hb hb') (hχ b b'))⟩ }
  have hN {g : Γ} (hg : g ∈ N) : g⁻¹ ∈ N := Submonoid.powers_le.2 hg
    (mem_powers_iff_mem_zpowers.2 (inv_mem (Subgroup.mem_zpowers g)))
  refine ⟨{ N with inv_mem' := hN }, ⟨fun g ⟨b, hb⟩ h => ⟨b, ?_⟩⟩,
    fun g => ⟨fun ⟨b, ⟨r⟩⟩ => ⟨b, r.back, (not_isZero_of_pointRetraction k r ?_).1⟩,
      fun ⟨b, x, hx⟩ => ⟨b, nonempty_pointRetraction_of_simple hM hx⟩⟩,
    fun {g h} x hx => ⟨_, hP ?_ hone⟩⟩
  · obtain ⟨β, -⟩ := (K.halfBraiding b).isEquivalence (R h)
    refine hP (hE (hp (h * g) h⁻¹)).1 (hP (hT (hP (hE (hp h g)).1 (hP (hT (hI _) hb) (hE' β).1))
      (hI _)) (hP (hE (isEquivalence_assocApp _ _ _)).2 (hP (hT (hI _) (hE (hp h h⁻¹)).2) ?_)))
    rw [mul_inv_cancel]
    exact hP (hT (hI _) (hE he).1) (hE (isEquivalence_rApp MD.tensorUnit _)).2
  · exact Simple.not_isZero _
  · have h₂ : P (R (g⁻¹ * g)) (R (g⁻¹ * h)) := hP (hE (hp g⁻¹ g)).1
      (hP (hT (hI _) (nonempty_pointRetraction_of_simple hM hx)) (hE (hp g⁻¹ h)).2)
    rw [inv_mul_cancel] at h₂
    exact nonempty_pointRetraction_of_simple hM
      (not_isZero_of_pointRetraction k h₂.some (Simple.not_isZero _)).2

end FurtherProofs.EmergentFermions
