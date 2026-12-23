import Canon.Lemmas.Links3.Proofs.Braid.JucysMurphy
import Canon.Other.Proofs.Lemmas.QuantumGroup.PowerTwist
import Canon.Published3.Braid.PrefixTwist
import Mathlib.CategoryTheory.Conj

/-!
# The full twist of the first factors

On a tensor power of a weight representation of a quantum group the proofs build the full twist of
the first factors from an endomorphism of two neighbouring factors.  For the braiding of a braided
category of weight representations it is the official action of the full twist of the first
strands; the powers are bracketed from the left in one version and from the right in the other.

## Main results

* `Published3.Links.PrefixTwist.snoc`: the last factor of a tensor power.
* `Published3.Links.PrefixTwist.gen_castSucc`, `gen_last`: the braidings of neighbouring factors.
* `Published3.Links.PrefixTwist.exists_iso`: the full twists agree.
-/

open CategoryTheory MonoidalCategory BraidRep

namespace Published3.Links.PrefixTwist

universe v u

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (X : C)

/-- The last factor of a tensor power, split off. -/
def snoc : ∀ n, tensorPow X (n + 1) ≅ tensorPow X n ⊗ X
  | 0 => ρ_ X ≪≫ (λ_ X).symm
  | n + 1 => whiskerLeftIso X (snoc n) ≪≫ (α_ X (tensorPow X n) X).symm

/-- The last two factors of a tensor power, split off. -/
def snocTwo (n : ℕ) : tensorPow X (n + 2) ≅ tensorPow X n ⊗ (X ⊗ X) :=
  snoc X (n + 1) ≪≫ whiskerRightIso (snoc X n) X ≪≫ α_ (tensorPow X n) X X

variable [BraidedCategory C]

/-- The braiding of the first two factors is natural in the others. -/
theorem braidFirst_natural {Y Z : C} (g : Y ⟶ Z) :
    (braidFirst X Y).hom ≫ X ◁ X ◁ g = X ◁ X ◁ g ≫ (braidFirst X Z).hom := by
  simp only [braidFirst_hom, Category.assoc]
  rw [← associator_naturality_right, ← whisker_exchange_assoc,
    associator_inv_naturality_right_assoc]

/-- **Braidings of neighbours before the last factor.** -/
theorem gen_castSucc : ∀ {n : ℕ} (i : Fin n),
    (gen X (n + 1) i.castSucc).hom ≫ (snoc X (n + 1)).hom =
      (snoc X (n + 1)).hom ≫ (gen X n i).hom ▷ X
  | n + 1, i => by
    induction i using Fin.cases with
    | zero =>
      change (braidFirst X (tensorPow X (n + 1))).hom ≫ X ◁ (X ◁ (snoc X n).hom ≫
          (α_ X (tensorPow X n) X).inv) ≫ (α_ X (X ⊗ tensorPow X n) X).inv =
        (X ◁ (X ◁ (snoc X n).hom ≫ (α_ X (tensorPow X n) X).inv) ≫
          (α_ X (X ⊗ tensorPow X n) X).inv) ≫ (braidFirst X (tensorPow X n)).hom ▷ X
      have h := braidFirst_natural X (snoc X n).hom
      rw [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      rw [reassoc_of% h]
      simp only [Category.assoc, braidFirst_hom]
      monoidal
    | succ j =>
      change X ◁ (gen X (n + 1) j.castSucc).hom ≫ X ◁ (snoc X (n + 1)).hom ≫
          (α_ X (tensorPow X (n + 1)) X).inv =
        (X ◁ (snoc X (n + 1)).hom ≫ (α_ X (tensorPow X (n + 1)) X).inv) ≫
          (X ◁ (gen X n j).hom) ▷ X
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, gen_castSucc j]
      simp

/-- **The braiding of the last two factors.** -/
theorem gen_last : ∀ n : ℕ, (gen X (n + 1) (Fin.last n)).hom ≫ (snocTwo X n).hom =
    (snocTwo X n).hom ≫ tensorPow X n ◁ (β_ X X).hom
  | 0 => by
    change (braidFirst X (𝟙_ C)).hom ≫ (X ◁ (ρ_ X ≪≫ (λ_ X).symm).hom ≫ (α_ X (𝟙_ C) X).inv) ≫
        (ρ_ X ≪≫ (λ_ X).symm).hom ▷ X ≫ (α_ (𝟙_ C) X X).hom =
      ((X ◁ (ρ_ X ≪≫ (λ_ X).symm).hom ≫ (α_ X (𝟙_ C) X).inv) ≫
        (ρ_ X ≪≫ (λ_ X).symm).hom ▷ X ≫ (α_ (𝟙_ C) X X).hom) ≫ 𝟙_ C ◁ (β_ X X).hom
    simp only [braidFirst_hom, Iso.trans_hom, Iso.symm_hom]
    monoidal
  | n + 1 => by
    have h : (snocTwo X (n + 1)).hom =
        X ◁ (snocTwo X n).hom ≫ (α_ X (tensorPow X n) (X ⊗ X)).inv := by
      change (X ◁ (snoc X (n + 1)).hom ≫ (α_ X (tensorPow X (n + 1)) X).inv) ≫
          (X ◁ (snoc X n).hom ≫ (α_ X (tensorPow X n) X).inv) ▷ X ≫
            (α_ (X ⊗ tensorPow X n) X X).hom =
        X ◁ ((snoc X (n + 1)).hom ≫ (snoc X n).hom ▷ X ≫ (α_ (tensorPow X n) X X).hom) ≫
          (α_ X (tensorPow X n) (X ⊗ X)).inv
      monoidal
    rw [h]
    change X ◁ (gen X (n + 1) (Fin.last n)).hom ≫ X ◁ (snocTwo X n).hom ≫
        (α_ X (tensorPow X n) (X ⊗ X)).inv =
      (X ◁ (snocTwo X n).hom ≫ (α_ X (tensorPow X n) (X ⊗ X)).inv) ≫
        (X ⊗ tensorPow X n) ◁ (β_ X X).hom
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, gen_last n]
    simp

variable {X}

/-- Splitting off the last factor carries a braiding before it along. -/
theorem conj_castSucc {n : ℕ} {A : C} {e : A ⟶ tensorPow X (n + 1)} {f : A ⟶ A} {i : Fin n}
    (h : f ≫ e = e ≫ (gen X n i).hom) :
    f ▷ X ≫ e ▷ X ≫ (snoc X (n + 1)).inv =
      (e ▷ X ≫ (snoc X (n + 1)).inv) ≫ (gen X (n + 1) i.castSucc).hom := by
  have h₁ : (snoc X (n + 1)).inv ≫ (gen X (n + 1) i.castSucc).hom =
      (gen X n i).hom ▷ X ≫ (snoc X (n + 1)).inv := by
    rw [Iso.inv_comp_eq, ← reassoc_of% gen_castSucc X i]
    simp
  rw [← comp_whiskerRight_assoc, h, Category.assoc, h₁]
  simp

/-- The braiding of the last two factors, in the other bracketing. -/
theorem conj_last {n : ℕ} {A : C} (e : A ⟶ tensorPow X n) :
    ((α_ A X X).hom ≫ A ◁ (β_ X X).hom ≫ (α_ A X X).inv) ≫
        (e ▷ X ≫ (snoc X n).inv) ▷ X ≫ (snoc X (n + 1)).inv =
      ((e ▷ X ≫ (snoc X n).inv) ▷ X ≫ (snoc X (n + 1)).inv) ≫
        (gen X (n + 1) (Fin.last n)).hom := by
  have h₁ : (snocTwo X n).inv ≫ (gen X (n + 1) (Fin.last n)).hom =
      tensorPow X n ◁ (β_ X X).hom ≫ (snocTwo X n).inv := by
    rw [Iso.inv_comp_eq, ← reassoc_of% gen_last X n]
    simp
  have h₂ : (e ▷ X ≫ (snoc X n).inv) ▷ X ≫ (snoc X (n + 1)).inv =
      (α_ A X X).hom ≫ e ▷ (X ⊗ X) ≫ (snocTwo X n).inv := by
    simp [snocTwo]
  rw [h₂]
  simp only [Category.assoc, h₁, Iso.inv_hom_id_assoc]
  rw [whisker_exchange_assoc]

end General

section WeightRepresentation

open Canon Canon.WeightRepresentation

universe u' w

variable {I : Type w} {D : CartanDatum I} {L : Type v} [AddCommGroup L] {RD : RootDatum D L}
  {k : Type u'} [CommRing k] {q : kˣ} (Y : WeightRepresentation RD q)

/-- The comparison of the two bracketings of a tensor power. -/
noncomputable def powerIso : ∀ n, Y.tensorPower n ≅ tensorPow Y n
  | 0 => Iso.refl _
  | n + 1 => whiskerRightIso (powerIso n) Y ≪≫ (snoc Y n).symm

variable [BraidedCategory (WeightRepresentation RD q)]

/-- The braiding of two neighbouring factors. -/
theorem powerPair_comp : ∀ (n i : ℕ) (h : i + 1 < n + 1),
    powerPair (β_ Y Y).hom (n + 1) i h ≫ (powerIso Y (n + 1)).hom =
      (powerIso Y (n + 1)).hom ≫ (gen Y n ⟨i, Nat.lt_of_succ_lt_succ h⟩).hom
  | 0, _, h => absurd h (by omega)
  | n + 1, i, h => by
    rcases eq_or_ne i n with rfl | hi
    · have hp : powerPair (β_ Y Y).hom (i + 2) i h = (α_ (Y.tensorPower i) Y Y).hom ≫
          Y.tensorPower i ◁ (β_ Y Y).hom ≫ (α_ (Y.tensorPower i) Y Y).inv := dif_pos rfl
      rw [hp]
      exact conj_last (powerIso Y i).hom
    · have hp : powerPair (β_ Y Y).hom (n + 2) i h =
          powerPair (β_ Y Y).hom (n + 1) i (by omega) ▷ Y := dif_neg hi
      rw [hp]
      exact conj_castSucc (powerPair_comp n i (by omega))

/-- **Full twists of the first factors.**  For the braiding of `Y` with itself, the full twist of
the first `m` factors is the official one, in the other bracketing of the tensor power. -/
theorem exists_iso (N : ℕ) : ∃ e : Y.tensorPower N ≅ tensorPow Y N, ∀ m ≤ N,
    Canon.WeightRepresentation.prefixTwist (β_ Y Y).hom N m ≫ e.hom =
      e.hom ≫ (Published3.Braid.prefixTwistAut Y N m).hom := by
  refine ⟨powerIso Y N, fun m hm => ?_⟩
  let f : _root_.Braid.BraidGroup N →* End (Y.tensorPower N) :=
    (powerIso Y N).symm.conj.toMonoidHom.comp ((Aut.toEnd _).comp (rep Y N))
  have hσ : ∀ i, f (_root_.Braid.BraidGroup.σNat N i) = pairSeq (β_ Y Y).hom N i := fun i => by
    by_cases h : i + 1 < N
    · obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
      rw [_root_.Braid.BraidGroup.σNat_of_lt (by omega), pairSeq, dif_pos h]
      change (powerIso Y (n + 1)).hom ≫ (rep Y (n + 1) _).hom ≫ (powerIso Y (n + 1)).inv = _
      rw [rep, _root_.Braid.BraidGroup.lift_σ, ← reassoc_of% powerPair_comp Y n i h,
        Iso.hom_inv_id, Category.comp_id]
    · rw [_root_.Braid.BraidGroup.σNat_of_le (by omega), map_one, pairSeq, dif_neg h]
  have hf : f (Published3.Braid.prefixTwist N m) =
      Canon.WeightRepresentation.prefixTwist (β_ Y Y).hom N m := by
    have hr : List.range m = ((List.finRange N).take m).map Fin.val := by
      simp [List.map_take, hm]
    rw [Published3.Braid.prefixTwist, map_list_prod, List.map_map,
      Canon.WeightRepresentation.prefixTwist, hr, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
    exact (JucysMurphy.map_jucysMurphy f i).trans (congrArg (doubleCrossing · i) (funext hσ))
  rw [← hf]
  change ((powerIso Y N).hom ≫ (Published3.Braid.prefixTwistAut Y N m).hom ≫
    (powerIso Y N).inv) ≫ _ = _
  simp

end WeightRepresentation

end Published3.Links.PrefixTwist
