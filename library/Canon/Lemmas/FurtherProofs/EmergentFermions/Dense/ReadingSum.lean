/-
Readings of direct sums of the given objects.
-/
import Canon.Lemmas.Bicategory.DirectSum.Family
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.Cover
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.ReadingLift
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.ReadingProjections

/-!
# Readings of direct sums

A pseudofunctor `K` on given objects `R i` that is additive on 2-morphisms reads a direct sum of
given objects in the direct sum of their values. The inclusions of the summands cover the reading.

## Main definitions and results

* `FurtherProofs.EmergentFermions.Reading.sumProjections`: the projections of a direct sum.
* `FurtherProofs.EmergentFermions.Reading.exists_covered`: direct sums have readings that the
  given objects cover.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂ u₃

open CategoryTheory Bicategory Limits

noncomputable section

/-- Endomorphisms of a 1-morphism to a direct sum, each concentrated at one summand and the identity
there, add to the identity. -/
theorem CategoryTheory.Bicategory.FamilyDirectSum.sum_eq_id {B : Type u₁} [Bicategory.{w₁, v₁} B]
    [∀ a b : B, Preadditive (a ⟶ b)] [IsLocallyAdditive B] {J : Type} [Fintype J] {x : J → B}
    (S : FamilyDirectSum x) {W : B} {f : W ⟶ S.pt} {p : J → (f ⟶ f)}
    (h : ∀ n, p n ▷ S.π n = 𝟙 _) (h' : ∀ n m, m ≠ n → p n ▷ S.π m = 0) : ∑ n, p n = 𝟙 f :=
  S.eq_of_whiskerRight fun m => by
    rw [Bicategory.sum_whiskerRight, id_whiskerRight,
      Finset.sum_eq_single m (fun n _ hn => h' n m hn.symm) (by simp), h m]

namespace FurtherProofs.EmergentFermions.Reading

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  {ι : Type u₃} {R : ι → M} {K : ObjectFunctor R D}

/-- Isomorphic 1-morphisms from the given objects have isomorphic readings. -/
def liftIso {P : Reading K} {i : ι} {p q : ofObject K i ⟶ P} (e : Hom.map p ≅ Hom.map q) : p ≅ q :=
  iso e (imageIso p ≪≫ (P.point i).mapIso e ≪≫ (imageIso q).symm) fun {j} (x : R j ⟶ R i) => by
    change (K.map j i).obj x ◁ ((imageIso p).hom ≫ (P.point i).map e.hom ≫ (imageIso q).inv) ≫
      (squareAt q x).hom = (squareAt p x).hom ≫ (P.point j).map (x ◁ e.hom)
    rw [square_ofObject, square_ofObject]
    simp [P.act_naturality_right]

variable [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : D, Preadditive (a ⟶ b)]

/-- The pair of zero 2-morphisms is a 2-morphism of readings, if the target is additive at the
points. -/
theorem exists_zero [IsLocallyAdditive M] [IsLocallyAdditive D] {P Q : Reading K}
    (hQ : ∀ i, (Q.point i).Additive) (f g : P ⟶ Q) :
    ∃ z : f ⟶ g, Cell.map z = 0 ∧ Cell.image z = 0 := by
  refine ⟨⟨0, 0, fun {i} x => ?_⟩, rfl, rfl⟩
  have := hQ i
  rw [whiskerLeft_zero', whiskerLeft_zero', Functor.map_zero, zero_comp, comp_zero]

section Sum

variable [IsLocallyAdditive D] {J : Type} [Fintype J] {P : J → Reading K}
  (S : FamilyDirectSum fun n => (P n).obj) (S' : FamilyDirectSum fun n => (P n).image)

theorem exists_sumValue {i : ι} (x : R i ⟶ S.pt) :
    ∃ z : K.obj i ⟶ S'.pt, ∀ n, Nonempty (z ≫ S'.π n ≅ ((P n).point i).obj (x ≫ S.π n)) :=
  exists_comp_iso_of_orthogonal S'.π S'.incl (fun n => ⟨S'.unit n⟩) S'.orth _

/-- The projections of a direct sum of readings. -/
@[simps, reducible]
def sumProjections : Projections P where
  obj := S.pt
  image := S'.pt
  map := S.π
  mapImage := S'.π
  ext := S'.eq_of_whiskerRight
  value x := (exists_sumValue S S' x).choose
  valueIso x n := ((exists_sumValue S S' x).choose_spec n).some
  exists_map {i x y} θ := by
    let e (x : R i ⟶ S.pt) (n : J) := ((exists_sumValue S S' x).choose_spec n).some
    obtain ⟨η, hη⟩ := S'.exists_whiskerRight fun n =>
      (e x n).hom ≫ ((P n).point i).map (θ ▷ S.π n) ≫ (e y n).inv
    exact ⟨η, fun n => by simp [hη, e]⟩
  exists_act {i j} a x := by
    let e {j : ι} (x : R j ⟶ S.pt) (n : J) := ((exists_sumValue S S' x).choose_spec n).some
    obtain ⟨η, hη⟩ := S'.exists_whiskerRightIso fun n => α_ _ _ _ ≪≫
      whiskerLeftIso ((K.map i j).obj a) (e x n) ≪≫ (P n).act a (x ≫ S.π n) ≪≫
        ((P n).point i).mapIso (α_ a x (S.π n)).symm ≪≫ (e (a ≫ x) n).symm
    exact ⟨η, fun n => by
      have h := congrArg Iso.hom (hη n)
      simp only [whiskerRightIso_hom] at h
      simp [h, e]⟩

variable {S S'} [IsLocallyAdditive M] (hP : ∀ n i, ((P n).point i).Additive)

include hP

/-- A 2-morphism at one summand. -/
theorem exists_concentrated {Q : Reading K} {f g : Q ⟶ (sumProjections S S').reading} (n : J)
    (γ : f ≫ (sumProjections S S').proj n ⟶ g ≫ (sumProjections S S').proj n) :
    ∃ s : f ⟶ g, s ▷ (sumProjections S S').proj n = γ ∧ ∀ m, m ≠ n →
      Cell.map s ▷ S.π m = 0 ∧ Cell.image s ▷ S'.π m = 0 := by
  classical
  choose z hz hz' using fun m => exists_zero (hP m) (f ≫ (sumProjections S S').proj m)
    (g ≫ (sumProjections S S').proj m)
  obtain ⟨s, hs⟩ := S.exists_whiskerRight fun m => Cell.map (Function.update z n γ m)
  obtain ⟨t, ht⟩ := S'.exists_whiskerRight fun m => Cell.image (Function.update z n γ m)
  obtain ⟨u, hu, rfl, rfl⟩ := Projections.exists_cell (Function.update z n γ) hs ht
  refine ⟨u, (hu n).trans (Function.update_self ..), fun m hm => ⟨(hs m).trans ?_, (ht m).trans ?_⟩⟩
  · rw [Function.update_of_ne hm, hz]
  · rw [Function.update_of_ne hm, hz']

end Sum

/-- **Direct sums of given objects have readings that the given objects cover.** -/
theorem exists_covered [IsLocallyAdditive M] [HasFiniteDirectSums D]
    (hK : ∀ i j, (K.map i j).Additive) {J : Type} [Fintype J] {r : J → ι}
    (S : FamilyDirectSum fun n => R (r n)) :
    ∃ (P : Reading K) (c : ObjectCover (ofObject K) P),
      Nonempty (Bicategory.Equivalence S.pt P.obj) ∧
      c.Splits (source K) ∧ c.Splits (target K) ∧ ∀ i, (P.point i).Additive := by
  obtain ⟨S'⟩ := FamilyDirectSum.exists_of_hasFiniteDirectSums D J fun n => K.obj (r n)
  let L : Projections fun n => ofObject K (r n) := sumProjections S S'
  have hL : ∀ n i, ((ofObject K (r n)).point i).Additive := fun n i => hK i (r n)
  let u (n : J) : ofObject K (r n) ⟶ L.reading := ofPoint L.reading (S.incl n)
  let e (n : J) : 𝟙 L.reading ≫ L.proj n ≅ (L.proj n ≫ u n) ≫ L.proj n :=
    λ_ _ ≪≫ (ρ_ _).symm ≪≫ whiskerLeftIso _
      (liftIso (p := u n ≫ L.proj n) (q := 𝟙 (ofObject K (r n))) (S.unit n)).symm ≪≫ (α_ _ _ _).symm
  choose s hs hs' using fun n => exists_concentrated (S := S) (S' := S') hL n (e n).hom
  choose t ht _ using fun n => exists_concentrated (S := S) (S' := S') hL n (e n).inv
  have h (n : J) : (s n ≫ t n) ▷ L.proj n = 𝟙 _ := by
    rw [comp_whiskerRight, hs, ht, (e n).hom_inv_id]
  let c : ObjectCover (ofObject K) L.reading :=
    { index := J
      obj := r
      point := u
      back := L.proj
      sec := s
      ret := t }
  exact ⟨L.reading, c, ⟨Bicategory.Equivalence.id _⟩,
    S.sum_eq_id (fun n => congrArg Cell.map (h n)) fun n m hm => (comp_whiskerRight _ _ _).trans
      ((congrArg (· ≫ _) (hs' n m hm).1).trans zero_comp),
    S'.sum_eq_id (fun n => congrArg Cell.image (h n)) fun n m hm => (comp_whiskerRight _ _ _).trans
      ((congrArg (· ≫ _) (hs' n m hm).2).trans zero_comp),
    L.additive_reading hL⟩

end FurtherProofs.EmergentFermions.Reading

end
