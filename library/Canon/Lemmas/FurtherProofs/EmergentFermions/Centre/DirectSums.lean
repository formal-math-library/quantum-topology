/-
Half-braided objects have direct sums, and their separable monads split.
-/
import Canon.Lemmas.Bicategory.DirectSum.Inclusion
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.CoveredBraiding
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.LocallyLinear
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.SemisimpleHom

/-!
# Direct sums and splittings of half-braided objects

A direct sum of half-braided objects of a connected fusion 2-category is covered by its summands,
and an object through which a separable monad splits is covered by the object of the monad. So they
have half-braidings for which the 1-morphisms of the cover are 1-morphisms of the centre.

* `FurtherProofs.EmergentFermions.hasFiniteDirectSums_halfBraided`
* `FurtherProofs.EmergentFermions.separableMonadsSplit_halfBraided`
-/

universe w₀ w v u

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion Limits

namespace FurtherProofs.EmergentFermions

variable {D : Type u} [Bicategory.{w, v} D] {MD : MonoidalBicategory D} {k : Type w₀} [Field k]
  [IsAlgClosed k] [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)]
  (hD : IsFusionTwoCategory k MD)
  (hconn : ∀ c : D, ¬ IsZero (𝟙 c) → ∃ f : MD.tensorUnit.unit ⟶ c, ¬ IsZero f)
include hD hconn

/-- The 1-morphisms of a cover by half-braided objects lie below 1-morphisms of the centre. -/
private theorem exists_hom_of_cover {ι : Type*} {Z : ι → HalfBraided MD} {x : D}
    (c : ObjectCover (fun i => (Z i).obj) x) (hc : ∑ i, c.part i = 𝟙 (𝟙 x))
    (h : ∀ i j, CommutesWith ⊤ (Z (c.obj i)).braiding.squares (Z (c.obj j)).braiding.squares
      (c.point i ≫ c.back j)) :
    ∃ u : TwoHalfBraiding MD x, ∀ i, ∃ (p : Z (c.obj i) ⟶ (⟨x, u⟩ : HalfBraided MD))
      (b : (⟨x, u⟩ : HalfBraided MD) ⟶ Z (c.obj i)), TwoHalfBraiding.Hom.hom p = c.point i ∧
        TwoHalfBraiding.Hom.hom b = c.back i := by
  have := hD.isLinear.toLocallyLinear
  have hM := hD.isFiniteSemisimpleTwoCategory
  choose r _ _ using Reduction.exists_pointRetraction_of_connected hM MD.tensorUnit.unit hconn
  obtain ⟨u, hu⟩ := exists_braiding_of_cover hD.isLinear r (fun a b =>
    have := (hM.isFiniteSemisimple a b).1
    inferInstance) c hc h
  refine ⟨u, fun i => ?_⟩
  obtain ⟨p, hp⟩ := (exists_hom_iff_commutesWith r (Y := ⟨x, u⟩)).2 (hu i).1
  obtain ⟨b, hb⟩ := (exists_hom_iff_commutesWith r (X := ⟨x, u⟩)).2 (hu i).2
  exact ⟨p, b, hp, hb⟩

/-- A direct sum of half-braided objects is one as soon as their objects have one. -/
private theorem nonempty_familyDirectSum [IsLocallyAdditive D] {J : Type} [Fintype J]
    (y : J → HalfBraided MD) (T : FamilyDirectSum fun j => (y j).obj) :
    letI := preadditiveHalfBraided hD.isLinear
    Nonempty (FamilyDirectSum y) := by
  classical
  let _ := preadditiveHalfBraided hD.isLinear
  have := hD.isLinear.toLocallyLinear
  obtain ⟨x, π, incl, unit, orth, split, merge, hms, htot⟩ := T
  choose r _ _ using Reduction.exists_pointRetraction_of_connected
    hD.isFiniteSemisimpleTwoCategory MD.tensorUnit.unit hconn
  obtain ⟨u, hu⟩ : ∃ u : TwoHalfBraiding MD x, ∀ j, ∃ (p : y j ⟶ (⟨x, u⟩ : HalfBraided MD))
      (b : (⟨x, u⟩ : HalfBraided MD) ⟶ y j), TwoHalfBraiding.Hom.hom p = incl j ∧
        TwoHalfBraiding.Hom.hom b = π j := exists_hom_of_cover hD hconn
    { index := J, obj := id, point := incl, back := π, sec := split, ret := merge } htot
    fun i j => by
      by_cases h : i = j
      · subst h
        exact .of_retract (nonempty_app_lApp_iso _) (nonempty_app_lApp_iso _) (.ofIso (unit i))
          ((exists_hom_iff_commutesWith r).1 ⟨𝟙 (y i), rfl⟩)
      · exact .of_sum (nonempty_app_lApp_iso _) (nonempty_app_lApp_iso _) hD.isLinear
          (∅ : Finset Empty) (g := nofun) nofun nofun ((orth h).eq_of_src _ _) nofun
  choose P B hP hB using hu
  obtain rfl : (fun j => TwoHalfBraiding.Hom.hom (P j)) = incl := funext hP
  obtain rfl : (fun j => TwoHalfBraiding.Hom.hom (B j)) = π := funext hB
  let φ : (𝟙 (⟨x, u⟩ : HalfBraided MD) ⟶ 𝟙 _) →+ (𝟙 x ⟶ 𝟙 x) :=
    { toFun := Subtype.val, map_zero' := rfl, map_add' := fun _ _ => rfl }
  exact ⟨{
    pt := ⟨x, u⟩
    π := B
    incl := P
    unit := fun j => ⟨⟨(unit j).hom, cellCompatible_of_retraction r _⟩,
      ⟨(unit j).inv, cellCompatible_of_retraction r _⟩, Subtype.ext (unit j).hom_inv_id,
      Subtype.ext (unit j).inv_hom_id⟩
    orth := fun h => (IsZero.iff_id_eq_zero _).2 (Subtype.ext ((orth h).eq_of_src _ _))
    split := fun j => ⟨split j, cellCompatible_of_retraction r _⟩
    merge := fun j => ⟨merge j, cellCompatible_of_retraction r _⟩
    merge_split := fun j => Subtype.ext (hms j)
    total := Subtype.ext ((map_sum φ _ _).trans htot) }⟩

/-- **Half-braided objects have direct sums.** -/
theorem hasFiniteDirectSums_halfBraided :
    letI := preadditiveHalfBraided hD.isLinear
    HasFiniteDirectSums (HalfBraided MD) := by
  let _ := preadditiveHalfBraided hD.isLinear
  let _ := linearHalfBraided hD.isLinear
  have := hD.isLinear.toLocallyLinear
  have := locallyLinear_halfBraided hD.isLinear
  have := hD.isFiniteSemisimpleTwoCategory.hasFiniteDirectSums
  have hA : IsLocallyAdditive (HalfBraided MD) :=
    { homBiproducts := fun X Y =>
        (isFiniteSemisimple_halfBraided hD hconn (X := X) (Y := Y)).1.toHasFiniteBiproducts
      whiskerLeft_add := fun f _ _ η θ => LocallyLinear.whiskerLeft_add (k := k) f η θ
      add_whiskerRight := fun η θ h => LocallyLinear.add_whiskerRight (k := k) η θ h }
  refine { hA with
    exists_isZero := ?_
    nonempty_binaryDirectSum := fun X Y => ?_ }
  · let X : Empty → HalfBraided MD := nofun
    obtain ⟨T⟩ := FamilyDirectSum.exists_of_hasFiniteDirectSums D Empty fun j => (X j).obj
    obtain ⟨S⟩ := nonempty_familyDirectSum hD hconn X T
    exact ⟨S.pt, (IsZero.iff_id_eq_zero _).2 S.total.symm⟩
  · let X' : Bool → HalfBraided MD := fun j => cond j X Y
    obtain ⟨T⟩ := FamilyDirectSum.exists_of_hasFiniteDirectSums D Bool fun j => (X' j).obj
    obtain ⟨S⟩ := nonempty_familyDirectSum hD hconn X' T
    exact ⟨S.binary⟩

/-- **Separable monads on half-braided objects split.** -/
theorem separableMonadsSplit_halfBraided : SeparableMonadsSplit (HalfBraided MD) := by
  intro Y p hp ⟨c, h₁, h₂, h₃⟩
  have := hD.isLinear.toLocallyLinear
  let : MonObj (C := EndMonoidal Y.obj) (TwoHalfBraiding.Hom.hom p) :=
    { one := hp.one.1
      mul := hp.mul.1
      one_mul := congrArg Subtype.val hp.one_mul
      mul_one := congrArg Subtype.val hp.mul_one
      mul_assoc := congrArg Subtype.val hp.mul_assoc }
  obtain ⟨b, l, r, S, ⟨⟨s, hs⟩⟩⟩ := hD.isFiniteSemisimpleTwoCategory.separableMonadsSplit Y.obj
    (TwoHalfBraiding.Hom.hom p) ⟨c.1, congrArg Subtype.val h₁, congrArg Subtype.val h₂,
      congrArg Subtype.val h₃⟩
  choose t _ _ using Reduction.exists_pointRetraction_of_connected
    hD.isFiniteSemisimpleTwoCategory MD.tensorUnit.unit hconn
  obtain ⟨u, hu⟩ := exists_hom_of_cover hD hconn (Z := fun _ : Unit => Y)
    { index := Unit
      obj := id
      point := fun _ => l
      back := fun _ => r
      sec := fun _ => s
      ret := fun _ => S.adj.counit } (by simpa [ObjectCover.part] using hs) fun _ _ =>
    .of_retract (nonempty_app_lApp_iso _) (nonempty_app_lApp_iso _) (.ofIso S.ψ)
      ((exists_hom_iff_commutesWith t).1 ⟨p, rfl⟩)
  obtain ⟨L, R, rfl, rfl⟩ := hu ()
  refine ⟨⟨b, u⟩, L, R, ⟨⟨⟨S.adj.unit, cellCompatible_of_retraction t _⟩,
    ⟨S.adj.counit, cellCompatible_of_retraction t _⟩, Subtype.ext S.adj.left_triangle,
    Subtype.ext S.adj.right_triangle⟩, ⟨⟨S.ψ.hom, cellCompatible_of_retraction t _⟩,
      ⟨S.ψ.inv, cellCompatible_of_retraction t _⟩, Subtype.ext S.ψ.hom_inv_id,
      Subtype.ext S.ψ.inv_hom_id⟩, Subtype.ext S.unit_ψ, Subtype.ext S.mul_ψ⟩, ?_⟩
  exact .mk' ⟨⟨s, cellCompatible_of_retraction t _⟩, Subtype.ext hs⟩

end FurtherProofs.EmergentFermions
