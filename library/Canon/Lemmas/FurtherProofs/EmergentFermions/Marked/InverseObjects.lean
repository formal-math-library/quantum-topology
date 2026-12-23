/-
Inverses of marked objects.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.Basic
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.InvolutiveCommute
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.PassingSums
import Canon.Lemmas.FurtherProofs.EmergentFermions.PointParticles.CellsOver
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.Linear
import Canon.Lemmas.FurtherProofs.EmergentFermions.Simples.InvertibleObject

/-!
# Inverses of marked objects

An inverse of a marked object has a mark with which it is an inverse among the marked objects. So if
the simple objects of a fusion 2-category are invertible, then the simple marked objects are.

## Main results

* `FurtherProofs.EmergentFermions.nonempty_equivalence_of_inverses`: a right inverse that has a
  right inverse is a left inverse.
* `FurtherProofs.EmergentFermions.exists_rightInverse_marked`: right inverses of marked objects.
* `FurtherProofs.EmergentFermions.simple_marked_iff`: the simple 1-morphisms of marked objects.
* `FurtherProofs.EmergentFermions.simple_id_marked_iff`: the simple marked objects.
* `FurtherProofs.EmergentFermions.exists_inverse_marked`: simple marked objects are invertible.
-/

universe w₀ w v u

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions

/-- A right inverse that has a right inverse is a left inverse. -/
theorem nonempty_equivalence_of_inverses {N : Type u} [Bicategory.{w, v} N]
    {MN : MonoidalBicategory N} {x y z : N}
    (e : Bicategory.Equivalence (MN.tensorObj x y) MN.tensorUnit.unit)
    (e' : Bicategory.Equivalence (MN.tensorObj y z) MN.tensorUnit.unit) :
    Nonempty (Bicategory.Equivalence (MN.tensorObj y x) MN.tensorUnit.unit) := by
  have he : Bicategory.IsEquivalence e.hom := ⟨e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩
  have he' : Bicategory.IsEquivalence e'.hom := ⟨e'.inv, ⟨e'.unit⟩, ⟨e'.counit⟩⟩
  have hi : Bicategory.IsEquivalence e'.inv := ⟨e'.hom, ⟨e'.counit.symm⟩, ⟨e'.unit.symm⟩⟩
  have ht {a b a' b' : N} {f : a ⟶ b} {g : a' ⟶ b'} (hf : Bicategory.IsEquivalence f)
      (hg : Bicategory.IsEquivalence g) : Bicategory.IsEquivalence (MN.tensorHom f g) :=
    SymBicatGeneral.isEquivalence_tensorHom MN.toTensorAssociator hf hg
  obtain ⟨f, ⟨η⟩, ⟨θ⟩⟩ := (ht (.id y) ((Bicategory.isEquivalence_app
    MN.tensorUnit.rightUnitor.symm x).comp ((ht (.id x) hi).comp ((Bicategory.isEquivalence_app
      MN.associator.symm ((x, y), z)).comp ((ht he (.id z)).comp
        (Bicategory.isEquivalence_app MN.tensorUnit.leftUnitor z)))))).comp he'
  exact ⟨.mkOfAdjointifyCounit η θ⟩

variable {D : Type u} [Bicategory.{w, v} D] {MD : MonoidalBicategory D} {X : HalfBraided MD}
  {s : X.obj ⟶ X.obj} {μ : s ≫ s ≅ 𝟙 X.obj}

/-- An inverse of a marked object has a mark with which it is a right inverse among the marked
objects. -/
theorem exists_rightInverse_marked (Y : (marked μ).Obj) {y : D}
    (e : Bicategory.Equivalence (MD.tensorObj Y.obj y) MD.tensorUnit.unit)
    (e' : Bicategory.Equivalence (MD.tensorObj y Y.obj) MD.tensorUnit.unit) :
    ∃ m : (marked μ).Mark y, Nonempty (Bicategory.Equivalence
      ((marked μ).monoidal.tensorObj Y ⟨y, m⟩) (marked μ).monoidal.tensorUnit.unit) := by
  have hY := isEquivalence_tensorLeftBy MD ⟨e.inv, e.hom, ⟨e.counit.symm⟩, ⟨e.unit.symm⟩⟩
    ⟨e'.inv, e'.hom, ⟨e'.counit.symm⟩, ⟨e'.unit.symm⟩⟩ (MD.tensorObj X.obj y) (MD.tensorObj y X.obj)
  obtain ⟨ε, hε, he⟩ := exists_isInvolutive_of_isEquivalence
    (⟨e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩ : Bicategory.IsEquivalence e.hom) (isInvolutive_unitMark μ)
  obtain ⟨δ, hδ⟩ := exists_cellsPaste_of_isEquivalence hY Y.mark.1 ε
  obtain rfl := hδ.unique (exists_cellsPaste _ _ _ _).choose_spec
  exact ⟨⟨δ, Y.mark.2.of_cellsPaste hY hε hδ⟩, ⟨(marked μ).equivalence e he he.inv⟩⟩

variable [∀ a b : D, Preadditive (a ⟶ b)] {k : Type w₀} [Field k] [∀ a b : D, Linear k (a ⟶ b)]

/-- A 1-morphism of marked objects is simple exactly if the 1-morphism below is. -/
theorem simple_marked_iff (hD : IsFusionTwoCategory k MD) {Y Z : (marked μ).Obj} (f : Y ⟶ Z) :
    Simple f ↔ Simple (Restriction.Hom.hom f) := by
  have := hD.isLinear.toLocallyLinear
  have := (hD.isFiniteSemisimpleTwoCategory.isFiniteSemisimple Y.obj Z.obj).1
  exact (Reduction.simple_iff_of_closed (Restriction.homForget Y Z)
    (fun f g r => ⟨⟨g, CellsCommute.of_sum hD.isLinear (J := Unit) (fun _ => r.i) (fun _ => r.r)
      (by simp) fun _ => f.mem⟩, ⟨Iso.refl _⟩⟩) f).symm

/-- A marked object is simple exactly if the object below is. -/
theorem simple_id_marked_iff (hD : IsFusionTwoCategory k MD) {Y : (marked μ).Obj} :
    Simple (𝟙 Y) ↔ Simple (𝟙 Y.obj) :=
  simple_marked_iff hD (𝟙 Y)

variable (μ) in
/-- **Simple marked objects are invertible** if the simple objects are. -/
theorem exists_inverse_marked (hD : IsFusionTwoCategory k MD)
    (hinv : ∀ X : D, Simple (𝟙 X) → ∃ Y : D,
      Nonempty (Bicategory.Equivalence (MD.tensorObj X Y) MD.tensorUnit.unit) ∧
        Nonempty (Bicategory.Equivalence (MD.tensorObj Y X) MD.tensorUnit.unit))
    (Y : (marked μ).Obj) (hY : Simple (𝟙 Y)) : ∃ Z : (marked μ).Obj,
      Nonempty (Bicategory.Equivalence ((marked μ).monoidal.tensorObj Y Z)
        (marked μ).monoidal.tensorUnit.unit) ∧
        Nonempty (Bicategory.Equivalence ((marked μ).monoidal.tensorObj Z Y)
          (marked μ).monoidal.tensorUnit.unit) := by
  obtain ⟨z, ⟨e⟩, ⟨e'⟩⟩ := hinv Y.obj ((simple_id_marked_iff hD).1 hY)
  obtain ⟨m, ⟨i⟩⟩ := exists_rightInverse_marked Y e e'
  obtain ⟨_, ⟨j⟩⟩ := exists_rightInverse_marked ⟨z, m⟩ e' e
  exact ⟨⟨z, m⟩, ⟨i⟩, nonempty_equivalence_of_inverses i j⟩

end FurtherProofs.EmergentFermions
