/-
Nested cups and nested caps make nested circles.
-/
import Canon.Lemmas.FoamCategories.Kirby.CabledMoves
import Canon.Lemmas.FoamCategories.Kirby.Planar.StageCircle
import Canon.Lemmas.FoamCategories.Kirby.Planar.WordSlide
import Canon.Lemmas.FoamCategories.Kirby.RegionHoms
import Canon.Lemmas.FoamCategories.Kirby.UnknotSatellite.SeamLoops
import Canon.Lemmas.FoamCategories.Kirby.Windows.PutCircles

/-!
# Nested circles

The smoothing of `n` nested caps, stacked on that of `n` nested cups, has `n` circles, and each of
them runs through two points of the seam at the same distance from its two ends.

## Main results

* `FoamCat.loopCount_stackObj_nested`: the number of circles.
* `FoamCat.seamLoop_nested_eq`: the two points of a circle.
* `FoamCat.nonempty_planarTowerIso`: towers without crossings.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

variable {k : Type} [CommRing k]

/-- `n` nested cups below `n` nested caps are `n` circles. -/
theorem circlesIn_nested : ∀ n : ℕ, CirclesIn 0 [] (nestedCups n ++ nestedCaps n) n
  | 0 => .refl
  | n + 1 => by
    have e : nestedCups (n + 1) ++ nestedCaps (n + 1) =
        nestedCups n ++ [.cup n, .cap n] ++ nestedCaps n := by
      simp [nestedCups_succ, nestedCaps_succ]
    rw [e]
    refine .insert (circlesIn_nested n) ?_
    rw [(fits_nestedCups n).2]
    omega

/-- Nested cups are a word without crossings. -/
theorem isPlanarWord_nestedCups (n : ℕ) : IsPlanarWord 0 (2 * n) (nestedCups n) :=
  ⟨(fits_nestedCups n).1, wordCrossings_of_cups fun p hp => by
    rw [nestedCups_eq] at hp
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hp
    exact ⟨_, rfl⟩, (fits_nestedCups n).2⟩

/-- Nested caps are a word without crossings. -/
theorem isPlanarWord_nestedCaps (n : ℕ) : IsPlanarWord (2 * n) 0 (nestedCaps n) :=
  ⟨(fits_nestedCaps n).1, wordCrossings_of_caps fun p hp => by
    rw [nestedCaps_eq] at hp
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hp
    exact ⟨_, rfl⟩, (fits_nestedCaps n).2⟩

/-- **The circles of nested caps on nested cups.** -/
theorem loopCount_stackObj_nested [Nontrivial k] (n : ℕ) (q q' : ℤ) :
    (stackObj (planarObj k (isPlanarWord_nestedCaps n) q)
      (planarObj k (isPlanarWord_nestedCups n) q')).smoothing.loopCount = n := by
  have h := (circlesIn_nested n).hasSmoothing (k := k) trivial (HasSmoothing.nil 0)
  have e := ((hasSmoothing_planarSmoothing (k := k) (isPlanarWord_nestedCups n)).append
    (hasSmoothing_planarSmoothing (isPlanarWord_nestedCaps n))).unique h
  rw [loopCount_stackObj]
  refine Eq.trans ?_ (e.2.trans (Nat.zero_add n))
  exact congrArg (· + _) (Nat.add_comm _ _)

/-- The legs of nested cups are joined from the two sides. -/
theorem slidesPlaces_legs {n i j : ℕ} (h : i + j + 1 = 2 * n) :
    SlidesPlaces (wordComplex k 0 (nestedCups n)) (.inr i) (.inr j) 0 := by
  have key : ∀ {i j : ℕ}, i + j + 1 = 2 * n → i < n →
      SlidesPlaces (wordComplex k 0 (nestedCups n)) (.inr i) (.inr j) 0 := fun {i j} h hi => by
    have := slidesPlaces_nestedCups (k := k) (μ := n) (d := 0) (n := 0) (t := i) le_rfl hi
    rwa [PlanarPiece.map_move_zero, Nat.zero_add, Nat.zero_add,
      show 2 * n - 1 - i = j by omega] at this
  rcases Nat.lt_or_ge i n with hi | hi
  · exact key h hi
  · exact (key (by omega) (show j < n by omega)).symm

/-- The feet of nested caps are joined from the two sides. -/
theorem slidesPlaces_feet {n i j : ℕ} (h : i + j + 1 = 2 * n) :
    SlidesPlaces (wordComplex k (2 * n) (nestedCaps n)) (.inl i) (.inl j) 0 := by
  have key : ∀ {i j : ℕ}, i + j + 1 = 2 * n → i < n →
      SlidesPlaces (wordComplex k (2 * n) (nestedCaps n)) (.inl i) (.inl j) 0 := by
    intro i j h hi
    have := slidesPlaces_nestedCaps (k := k) (μ := n) (d := 0) (n := 2 * n) (t := i)
      (Nat.zero_add _).le hi
    rwa [PlanarPiece.map_move_zero, Nat.zero_add, Nat.zero_add,
      show 2 * n - 1 - i = j by omega] at this
  rcases Nat.lt_or_ge i n with hi | hi
  · exact key h hi
  · exact (key (by omega) (show j < n by omega)).symm

/-- **The two points of a circle** at the seam have the same distance from the two ends. -/
theorem seamLoop_nested_eq [Nontrivial k] {n : ℕ} {q q' : ℤ} {i j : Fin (2 * n)}
    (h : seamLoop (planarObj k (isPlanarWord_nestedCaps n) q)
        (planarObj k (isPlanarWord_nestedCups n) q') i =
      seamLoop (planarObj k (isPlanarWord_nestedCaps n) q)
        (planarObj k (isPlanarWord_nestedCups n) q') j) : j = i ∨ (i : ℕ) + j + 1 = 2 * n := by
  have hi := i.isLt
  let r : Fin (2 * n) → Fin (2 * n) := fun i => ⟨2 * n - 1 - i, by omega⟩
  have hr : ∀ i : Fin (2 * n), (i : ℕ) + r i + 1 = 2 * n := fun i => by
    simp only [r]
    omega
  have hrr : ∀ i, r (r i) = i := fun i => Fin.ext (by simp only [r]; omega)
  have hne : ∀ i, i ≠ r i := fun i e => by
    have := hr i
    rw [← e] at this
    omega
  have hS := mem_of_seamLoop_eq {i, r i} (fun m hm => ⟨r m, ?_, ?_⟩) (fun m hm => ⟨r m, ?_, ?_⟩)
    (Or.inl rfl) h
  · rcases hS with rfl | e
    · exact Or.inl rfl
    · rw [show j = r i from e]
      exact Or.inr (hr i)
  · rcases hm with rfl | e
    · exact Or.inr rfl
    · rw [show m = r i from e, hrr]
      exact Or.inl rfl
  · refine (pair_boundaryEquiv rfl _).trans (congrArg _ ?_)
    refine pair_of_slidesPlaces (k := k) (y := .inr (r m))
      (hasSmoothing_planarSmoothing (isPlanarWord_nestedCups n)) (slidesPlaces_legs (hr m)) fun e => hne m (Sum.inr_injective e)
  · rcases hm with rfl | e
    · exact Or.inr rfl
    · rw [show m = r i from e, hrr]
      exact Or.inl rfl
  · refine (pair_boundaryEquiv rfl _).trans (congrArg _ ?_)
    refine pair_of_slidesPlaces (k := k) (y := .inl (r m))
      (hasSmoothing_planarSmoothing (isPlanarWord_nestedCaps n)) (slidesPlaces_feet (hr m)) fun e => hne m (Sum.inl_injective e)

/-- **A tower without crossings and shifts** is the smoothing of its word. -/
theorem nonempty_planarTowerIso {n b : ℕ} {w : List PlanarPiece} (hp : IsPlanarWord n b w)
    {S : List TowerStage} (hS : towerAfter n S = b) (hw : stagesWord S = w)
    (hh : stagesHShift S = 0) (hq : stagesQShift S = 0) :
    Nonempty (towerArrow k n S hS ≅
      komArrow (TangleKom.single (k := k) (planarSmoothing k hp) 0 0)) := by
  subst hw
  obtain ⟨F⟩ := nonempty_stagesIso (k := k) n S hS hp.after
  rw [hh, hq] at F
  obtain ⟨z⟩ := nonempty_shift_zero (castTop hp.after (wordComplex k n (stagesWord S)))
  exact ⟨tangleKomIso (HomotopyCategory.isoOfHomotopyEquiv
    (F.trans ((HomotopyEquiv.ofIso z).trans (planarEquiv k hp))))⟩

end FoamCat

end
