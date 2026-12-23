/-
The addition, the scalars, the grading and the zero object of all sl2 webs and foams.
-/
import Canon.Lemmas.FurtherTheory.FoamCategories.AbsorbingObject
import Canon.Lemmas.FurtherTheory.FoamCategories.InducedBicategoryLinear
import Canon.Lemmas.FoamCategories.Sl2.AllWebs.Paths

/-!
# The structure of the 2-category of all webs and foams

The 2-category `FoamCat.Sl2.AllWebs m Z k` of all webs and foams has the structure that the
2-category of ladders and foams has: its foams are added, multiplied by elements of `k` and graded,
and the zero object is one. Addition and scalars are those of an induced bicategory,
`FoamCat.InducedLinear.homPreadditive` and `FoamCat.InducedLinear.homLinear`.

* `FoamCat.Sl2.AllWebs.grading`: the grading, with `FoamCat.Sl2.AllWebs.mem_deg_iff`.
* `FoamCat.Sl2.AllWebs.smul_mem_deg`, `FoamCat.Sl2.AllWebs.bicategoryLinear`: scalars.
* `FoamCat.Sl2.AllWebs.isZero`, `FoamCat.Sl2.AllWebs.exists_zero`: the zero object.
-/

open CategoryTheory PresentedBicategory

noncomputable section

namespace FoamCat.Sl2.AllWebs

attribute [local instance] InducedLinear.homPreadditive InducedLinear.homLinear

variable {m : ℕ} {Z : Prop} {k : Type} [CommRing k]

variable (m Z k) in
/-- The grading of the foams between all webs by their degree. -/
@[instance_reducible]
def grading : Bicategory.Grading (AllWebs m Z k) :=
  letI : Bicategory.Grading (Levels Z k) :=
    PresentedBicategory.grading Gen.degree fun _ _ _ _ h _ => relations_homogeneous h
  InducedLinear.grading

/-- The 2-morphisms of degree `n` are the classes of the combinations of foams of degree `n`. -/
theorem mem_deg_iff {a b : AllWebs m Z k} {f g : a ⟶ b} {η : f ⟶ g} {n : ℤ} :
    η ∈ (grading m Z k).deg f g n ↔ ∃ (σ : Cell k)
      (hσ : σ ∈ cells k Row.act Gen.reg Gen.dom Gen.cod (Option.map labelLevel a) f.hom.1 g.hom.1),
        σ ∈ PreCell.homogeneousPart k Gen.degree n ∧ Hom₂.mk (relations Z) σ hσ = η.hom :=
  PresentedBicategory.mem_grading_deg_iff Gen.degree fun _ _ _ _ h _ => relations_homogeneous h

/-- Multiples of a combination of foams have its degree. -/
theorem smul_mem_deg (r : k) {a b : AllWebs m Z k} {f g : a ⟶ b} {η : f ⟶ g} {n : ℤ}
    (h : η ∈ (grading m Z k).deg f g n) : r • η ∈ (grading m Z k).deg f g n :=
  Submodule.smul_mem (Hom₂.degree Gen.degree (relations Z) _ f.hom.1 g.hom.1 n) r h

variable (m Z k) in
/-- Both compositions of foams are `k`-linear. -/
theorem bicategoryLinear : BicategoryLinear k (AllWebs m Z k) :=
  FurtherTheory.bicategoryLinear_inducedBicategory _ k
    (FurtherTheory.bicategoryLinear_presentedBicategory k Row.act Gen.reg Gen.dom Gen.cod
      (relations Z))

/-- The webs to and from the zero object are zero. -/
theorem isZero {a b : AllWebs m Z k} (h : a = none ∨ b = none) (f : a ⟶ b) : Limits.IsZero f := by
  have h' := FurtherTheory.isZero_of_absorbing (z := none) (fun _ => rfl) (one_mem_relations rfl)
    (h.imp (congrArg fun a => mk (Option.map labelLevel a))
      (congrArg fun a => mk (Option.map labelLevel a))) f.hom
  exact (Limits.IsZero.iff_id_eq_zero _).2
    (Bicategory.InducedBicategory.hom₂_ext ((Limits.IsZero.iff_id_eq_zero _).1 h'))

variable (m Z k) in
/-- **The zero object** of the 2-category of all webs and foams. -/
theorem exists_zero : ∃ z : AllWebs m Z k, Bicategory.IsZeroObject z ∧ ∀ a : AllWebs m Z k,
    Nonempty (Mat_ (a ⟶ z) ≌ Discrete PUnit.{1}) ∧
      Nonempty (Mat_ (z ⟶ a) ≌ Discrete PUnit.{1}) := by
  obtain ⟨z, hz⟩ : ∃ z : AllWebs m Z k, z = none := ⟨none, rfl⟩
  exact ⟨z, (equiv_punit_iff_unique _).2 ⟨⟨𝟙 z⟩, fun f g => (isZero (.inl hz) f).unique_to g⟩,
    fun _ => ⟨FurtherTheory.nonempty_mat_equiv (isZero (.inr hz)),
      FurtherTheory.nonempty_mat_equiv (isZero (.inl hz))⟩⟩

end FoamCat.Sl2.AllWebs
