import Canon.AlgebraicTopology.StableHomotopy.Spectrum

/-!
# Weak equivalences between spectra with bijective suspensions

When every suspension homomorphism `π_m X_k → π_{m+1} X_{k+1}` of a spectrum `X` is bijective, as
for an `Ω`-spectrum, each stage of `π_n X` is already the whole colimit.  So a weak equivalence
between two such spectra is bijective on `π_m` at the base points, level by level.

## Main results

* `FoundationalLemmas.FixedPoints.bijective_homotopyGroupMap_of_levels`: maps bijective on all the
  stages of the colimit are weak equivalences.
* `FoundationalLemmas.FixedPoints.bijective_mapHomotopyGroup_of_weakEquivalences`: weak equivalences
  of spectra with bijective suspensions are bijective level by level.
-/

universe u

open CategoryTheory

namespace FoundationalLemmas.FixedPoints

open SequentialSpectrum

variable {X Y : SequentialSpectrum.{u}}

/-- The suspension homomorphisms of `X` are bijective at every level and in every positive
degree. -/
def HasBijectiveSuspensions (X : SequentialSpectrum.{u}) : Prop :=
  ∀ (k m : ℕ) [Nonempty (Fin m)], Function.Bijective (X.suspensionHom k m)

/-- With bijective suspensions the bonding maps of the colimit are bijective. -/
theorem bijective_bonding (hX : HasBijectiveSuspensions X) (a b i j : ℕ) (h : i ≤ j) :
    Function.Bijective (X.bonding a b i j h) := by
  induction j, h using Nat.le_induction with
  | base =>
    rw [show ⇑(X.bonding a b i i le_rfl) = id from funext fun x => X.bonding_self a b i x]
    exact Function.bijective_id
  | succ j h ih =>
    rw [show ⇑(X.bonding a b i (j + 1) (h.trans (Nat.le_succ j))) =
        X.suspensionHom (b + j) (a + 2 + j) ∘ X.bonding a b i j h from
      funext fun x => X.bonding_succ a b h x]
    exact (hX _ _).comp ih

/-- With bijective suspensions every stage is the whole of `π_n`. -/
theorem bijective_homotopyGroupOf (hX : HasBijectiveSuspensions X) (n : ℤ) (i : ℕ) :
    Function.Bijective (X.homotopyGroupOf n i) := by
  refine ⟨(injective_iff_map_eq_one _).2 fun x hx => ?_, fun y => ?_⟩
  · obtain ⟨k, hk, hk1⟩ := (X.homotopyGroupOf_eq_one_iff n i x).1 hx
    exact (bijective_bonding hX _ _ i k hk).1 (hk1.trans (map_one _).symm)
  · obtain ⟨j, x, rfl⟩ := X.homotopyGroupOf_surjective n y
    obtain ⟨z, hz⟩ := (bijective_bonding hX _ _ i (max i j) (le_max_left i j)).2
      (X.bonding _ _ j (max i j) (le_max_right i j) x)
    refine ⟨z, ?_⟩
    rw [← X.homotopyGroupOf_bonding n (le_max_left i j) z, hz,
      X.homotopyGroupOf_bonding n (le_max_right i j) x]

/-- A map that is bijective on all stages of the colimit is bijective on `π_n`. -/
theorem bijective_homotopyGroupMap_of_levels (f : X ⟶ Y) (n : ℤ)
    (h : ∀ j, Function.Bijective
      (f.mapHomotopyGroup ((-n).toNat + 2 + j) (n.toNat + 2 + j))) :
    Function.Bijective (f.homotopyGroupMap n) := by
  refine ⟨(injective_iff_map_eq_one _).2 fun x hx => ?_, fun y => ?_⟩
  · obtain ⟨j, x, rfl⟩ := X.homotopyGroupOf_surjective n x
    rw [Hom.homotopyGroupMap_of] at hx
    obtain ⟨k, hk, hk1⟩ := (Y.homotopyGroupOf_eq_one_iff n j _).1 hx
    rw [← f.mapHomotopyGroup_bonding _ _ j k hk x] at hk1
    exact (X.homotopyGroupOf_eq_one_iff n j x).2
      ⟨k, hk, (h k).1 (hk1.trans (map_one _).symm)⟩
  · obtain ⟨j, y, rfl⟩ := Y.homotopyGroupOf_surjective n y
    obtain ⟨x, rfl⟩ := (h j).2 y
    exact ⟨X.homotopyGroupOf n j x, f.homotopyGroupMap_of n j x⟩

/-- The map on `π_m` of the level `k` is bijective when that one level and one degree higher
is. -/
theorem bijective_mapHomotopyGroup_of_succ (hX : HasBijectiveSuspensions X)
    (hY : HasBijectiveSuspensions Y) (f : X ⟶ Y) (k m : ℕ) [Nonempty (Fin m)]
    (h : Function.Bijective (f.mapHomotopyGroup (k + 1) (m + 1))) :
    Function.Bijective (f.mapHomotopyGroup k m) := by
  refine ((hY k m).of_comp_iff' _).1 ?_
  rw [show ⇑(Y.suspensionHom k m) ∘ f.mapHomotopyGroup k m =
      f.mapHomotopyGroup (k + 1) (m + 1) ∘ X.suspensionHom k m from
    funext fun x => (f.mapHomotopyGroup_suspensionHom k m x).symm]
  exact h.comp (hX k m)

/-- A weak equivalence between spectra with bijective suspensions is bijective on every stage. -/
theorem bijective_stage_of_weakEquivalences (hX : HasBijectiveSuspensions X)
    (hY : HasBijectiveSuspensions Y) {f : X ⟶ Y} (hf : weakEquivalences f) (n : ℤ) (j : ℕ) :
    Function.Bijective (f.mapHomotopyGroup ((-n).toNat + 2 + j) (n.toNat + 2 + j)) := by
  refine ((bijective_homotopyGroupOf hY n j).of_comp_iff' _).1 ?_
  rw [show ⇑(Y.homotopyGroupOf n j) ∘ f.mapHomotopyGroup _ _ =
      f.homotopyGroupMap n ∘ X.homotopyGroupOf n j from
    funext fun x => (f.homotopyGroupMap_of n j x).symm]
  exact (hf n).comp (bijective_homotopyGroupOf hX n j)

/-- A weak equivalence between spectra with bijective suspensions induces bijections
`π_m X_k → π_m Y_k` at the base points, for all levels `k` and all `m ≥ 1`. -/
theorem bijective_mapHomotopyGroup_of_weakEquivalences (hX : HasBijectiveSuspensions X)
    (hY : HasBijectiveSuspensions Y) {f : X ⟶ Y} (hf : weakEquivalences f) (k m : ℕ)
    [Nonempty (Fin m)] : Function.Bijective (f.mapHomotopyGroup k m) := by
  refine bijective_mapHomotopyGroup_of_succ hX hY f k m
    (bijective_mapHomotopyGroup_of_succ hX hY f (k + 1) (m + 1) ?_)
  have key : ∀ (k' m' : ℕ) [Nonempty (Fin m')] (n : ℤ) (j : ℕ),
      k' = (-n).toNat + 2 + j → m' = n.toNat + 2 + j →
      Function.Bijective (f.mapHomotopyGroup k' m') := by
    intro k' m' _ n j hk hm
    subst hk hm
    exact bijective_stage_of_weakEquivalences hX hY hf n j
  exact key _ _ ((m : ℤ) - k) (min k m) (by omega) (by omega)

end FoundationalLemmas.FixedPoints
