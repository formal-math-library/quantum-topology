/-
How often a class of discs turns about the zero of a function.
-/
import Canon.FloerAnalysis.Juxtaposition
import Canon.Lemmas.StatementNotions.HolomorphicVolumeForm.Phase

/-!
# Turns of classes of discs

A function without zeros has a logarithm along each disc.  From the one corner of a Whitney disc to
the other it grows by the difference of the logarithms of the two values and a number of turns.
This number depends on the class of the disc alone, in fact on the boundary of the disc, and it adds
up under juxtaposition.

## Main definitions

* `FurtherNotions.KahlerFloer.HasTurns f φ n`: the class `φ` turns `n` times about the zero of `f`.

## Main results

* `FurtherNotions.KahlerFloer.exists_hasTurns`: the number exists.
* `FurtherNotions.KahlerFloer.HasTurns.juxtapose`: it adds up.
* `FurtherNotions.KahlerFloer.HasTurns.of_eq_on_circle`: it depends on the boundary alone.
-/

open Complex Metric Set HeegaardFloer FloerAnalysis
open StatementNotions.HolomorphicVolumeForm (exists_log sub_eq_sub_of_exp_eq)

noncomputable section

namespace FurtherNotions.KahlerFloer

/-- The first corner `-i` of the disc. -/
def south : closedBall (0 : ℂ) 1 := ⟨-I, by simp⟩

/-- The second corner `i` of the disc. -/
def north : closedBall (0 : ℂ) 1 := ⟨I, by simp⟩

variable {X : Type*} [TopologicalSpace X] {Tα Tβ : Set X} {x y z : X}

/-- The logarithm of the function `f` along a disc of the class `φ` grows by `n` turns more than the
principal logarithms of the values at the corners. -/
def HasTurns (f : C(X, ℂ)) (φ : WhitneyClass Tα Tβ x y) (n : ℤ) : Prop :=
  ∃ (u : C(closedBall (0 : ℂ) 1, X)) (h : IsWhitneyDisk Tα Tβ x y u)
    (L : C(closedBall (0 : ℂ) 1, ℂ)), Quot.mk _ ⟨u, h⟩ = φ ∧ (∀ p, exp (L p) = f (u p)) ∧
      L north - L south = log (f y) - log (f x) + n * (2 * Real.pi * I)

/-- A family of discs that omit zero has a logarithm. -/
theorem exists_log_family {g : unitInterval × closedBall (0 : ℂ) 1 → ℂ} (hg : Continuous g)
    (h0 : ∀ p, g p ≠ 0) :
    ∃ L : C(unitInterval × closedBall (0 : ℂ) 1, ℂ), ∀ p, exp (L p) = g p := by
  have := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  have := (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  have := (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
  obtain ⟨L, hL, h⟩ := exists_log hg h0
  exact ⟨⟨L, hL⟩, h⟩

/-- Logarithms of discs with the same boundary grow by the same. -/
theorem sub_eq_sub_of_eq_on_circle {L M : C(closedBall (0 : ℂ) 1, ℂ)}
    (h : ∀ p : closedBall (0 : ℂ) 1, ‖(p : ℂ)‖ = 1 → exp (L p) = exp (M p)) :
    L north - L south = M north - M south := by
  have : PreconnectedSpace (sphere (0 : ℂ) 1) := isPreconnected_iff_preconnectedSpace.1
    (isPreconnected_sphere (by simp) 0 1)
  let j : sphere (0 : ℂ) 1 → closedBall (0 : ℂ) 1 := inclusion sphere_subset_closedBall
  have hj : Continuous j := continuous_inclusion _
  have key := sub_eq_sub_of_exp_eq (L.continuous.comp hj) (M.continuous.comp hj)
    (fun p => h _ (mem_sphere_zero_iff_norm.1 p.2)) ⟨I, by simp⟩ ⟨-I, by simp⟩
  have key' : L north - M north = L south - M south := key
  linear_combination key'

variable {f : C(X, ℂ)} (hf : ∀ x, f x ≠ 0)
include hf

/-- Logarithms of homotopic discs grow by the same. -/
theorem sub_eq_sub_of_homotopicWith {u v : C(closedBall (0 : ℂ) 1, X)}
    (h : ContinuousMap.HomotopicWith u v (IsWhitneyDisk Tα Tβ x y))
    {L M : C(closedBall (0 : ℂ) 1, ℂ)} (hL : ∀ p, exp (L p) = f (u p))
    (hM : ∀ p, exp (M p) = f (v p)) : L north - L south = M north - M south := by
  obtain ⟨F⟩ := h
  obtain ⟨N, hN⟩ := exists_log_family (g := fun p => f (F p)) (by fun_prop) fun p => hf _
  have h0 : L north - L south = N (0, north) - N (0, south) := sub_eq_sub_of_eq_on_circle
    (M := N.comp (.prodMk (.const _ 0) (.id _))) fun p _ => by simp [hL, hN]
  have h1 : M north - M south = N (1, north) - N (1, south) := sub_eq_sub_of_eq_on_circle
    (M := N.comp (.prodMk (.const _ 1) (.id _))) fun p _ => by simp [hM, hN]
  have h2 := sub_eq_sub_of_exp_eq (L := fun t : unitInterval => N (t, north))
    (M := fun _ => log (f y)) (by fun_prop) continuous_const (fun t => by
      rw [hN, exp_log (hf _)]
      exact congrArg f ((F.prop t).2.1 north rfl)) 0 1
  have h3 := sub_eq_sub_of_exp_eq (L := fun t : unitInterval => N (t, south))
    (M := fun _ => log (f x)) (by fun_prop) continuous_const (fun t => by
      rw [hN, exp_log (hf _)]
      exact congrArg f ((F.prop t).1 south rfl)) 0 1
  linear_combination h0 - h1 + h2 - h3

/-- A disc has a logarithm. -/
theorem exists_log_disc (u : C(closedBall (0 : ℂ) 1, X)) :
    ∃ L : C(closedBall (0 : ℂ) 1, ℂ), ∀ p, exp (L p) = f (u p) := by
  obtain ⟨N, hN⟩ := exists_log_family (g := fun p => f (u p.2)) (by fun_prop) fun p => hf _
  exact ⟨N.comp (.prodMk (.const _ 0) (.id _)), fun p => hN (0, p)⟩

/-- Logarithms of discs of one class grow by the same. -/
theorem sub_eq_sub_of_mk_eq {u v : C(closedBall (0 : ℂ) 1, X)}
    {hu : IsWhitneyDisk Tα Tβ x y u} {hv : IsWhitneyDisk Tα Tβ x y v}
    (h : (Quot.mk _ ⟨u, hu⟩ : WhitneyClass Tα Tβ x y) = Quot.mk _ ⟨v, hv⟩)
    {L M : C(closedBall (0 : ℂ) 1, ℂ)} (hL : ∀ p, exp (L p) = f (u p))
    (hM : ∀ p, exp (M p) = f (v p)) : L north - L south = M north - M south := by
  choose N hN using exists_log_disc (f := f) hf
  have h' := congrArg (Quot.lift (fun w => N w.1 north - N w.1 south) fun w w' hw =>
    sub_eq_sub_of_homotopicWith hf hw (hN _) (hN _)) h
  have h1 : L north - L south = N u north - N u south :=
    sub_eq_sub_of_eq_on_circle fun p _ => (hL p).trans (hN u p).symm
  have h2 : M north - M south = N v north - N v south :=
    sub_eq_sub_of_eq_on_circle fun p _ => (hM p).trans (hN v p).symm
  exact h1.trans (Eq.trans h' h2.symm)

/-- **A class turns some number of times.** -/
theorem exists_hasTurns (φ : WhitneyClass Tα Tβ x y) : ∃ n, HasTurns f φ n := by
  obtain ⟨u, hu⟩ := φ
  obtain ⟨L, hL⟩ := exists_log_disc hf u
  obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.1
    ((hL north).trans ((congrArg f (hu.2.1 _ rfl)).trans (exp_log (hf y)).symm))
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1
    ((hL south).trans ((congrArg f (hu.1 _ rfl)).trans (exp_log (hf x)).symm))
  refine ⟨m - n, u, hu, L, rfl, hL, ?_⟩
  rw [hm, hn]
  push_cast
  ring

/-- **It turns one number of times.** -/
theorem HasTurns.unique {φ : WhitneyClass Tα Tβ x y} {m n : ℤ} (h : HasTurns f φ m)
    (h' : HasTurns f φ n) : m = n := by
  obtain ⟨u, hu, L, rfl, hL, hm⟩ := h
  obtain ⟨v, hv, M, he, hM, hn⟩ := h'
  have h1 := hm.symm.trans ((sub_eq_sub_of_mk_eq hf he.symm hL hM).trans hn)
  exact_mod_cast mul_right_cancel₀ two_pi_I_ne_zero (add_left_cancel h1)

/-- **The number depends on the boundary alone.** -/
theorem HasTurns.of_eq_on_circle {u v : C(closedBall (0 : ℂ) 1, X)} {hu : IsWhitneyDisk Tα Tβ x y u}
    (hv : IsWhitneyDisk Tα Tβ x y v) {n : ℤ}
    (h : HasTurns f (Quot.mk _ ⟨u, hu⟩ : WhitneyClass Tα Tβ x y) n)
    (he : ∀ p : closedBall (0 : ℂ) 1, ‖(p : ℂ)‖ = 1 → v p = u p) :
    HasTurns f (Quot.mk _ ⟨v, hv⟩ : WhitneyClass Tα Tβ x y) n := by
  obtain ⟨w, hw, L, hwu, hL, hn⟩ := h
  obtain ⟨M, hM⟩ := exists_log_disc hf u
  obtain ⟨N, hN⟩ := exists_log_disc hf v
  refine ⟨v, hv, N, rfl, hN, ?_⟩
  rw [← hn, sub_eq_sub_of_mk_eq hf hwu hL hM]
  exact sub_eq_sub_of_eq_on_circle fun p hp => by rw [hN, hM, he p hp]

omit hf

/-- **The numbers add up** under juxtaposition. -/
theorem HasTurns.juxtapose {φ : WhitneyClass Tα Tβ x y} {ψ : WhitneyClass Tα Tβ y z} {m n : ℤ}
    (h : HasTurns f φ m) (h' : HasTurns f ψ n) : HasTurns f (juxtapose φ ψ) (m + n) := by
  obtain ⟨u, hu, L, rfl, hL, hm⟩ := h
  obtain ⟨v, hv, M, rfl, hM, hn⟩ := h'
  have hc : exp (L north - M south) = 1 := by
    rw [exp_sub, hL, hM, hu.2.1 _ rfl, hv.1 _ rfl, ← hv.1 south rfl, ← hM,
      div_self (exp_ne_zero _)]
  have hw : ∀ {a b : ℂ} (N : C(closedBall (0 : ℂ) 1, ℂ)), N south = a → N north = b →
      IsWhitneyDisk univ univ a b N := fun N ha hb =>
    ⟨fun p hp => ha ▸ congrArg N (Subtype.ext hp), fun p hp => hb ▸ congrArg N (Subtype.ext hp),
      fun _ _ _ => mem_univ _, fun _ _ _ => mem_univ _⟩
  let M' : C(closedBall (0 : ℂ) 1, ℂ) := M + .const _ (L north - M south)
  have h1 := hw L rfl rfl
  have h2 : IsWhitneyDisk univ univ (L north) (M' north) M' := hw M' (add_sub_cancel _ _) rfl
  have h3 := isWhitneyDisk_juxtaposeDisk ⟨L, h1⟩ ⟨M', h2⟩
  refine ⟨juxtaposeDisk ⟨u, hu⟩ ⟨v, hv⟩, isWhitneyDisk_juxtaposeDisk _ _,
    juxtaposeDisk ⟨L, h1⟩ ⟨M', h2⟩, rfl, fun p => ?_, ?_⟩
  · show exp (if (p : ℂ).im ≤ 0 then L (lowerHalf p) else M (upperHalf p) + (L north - M south)) =
      f (if (p : ℂ).im ≤ 0 then u (lowerHalf p) else v (upperHalf p))
    split_ifs
    · exact hL _
    · rw [exp_add, hc, mul_one, hM]
  · rw [h3.1 south rfl, h3.2.1 north rfl]
    show M north + (L north - M south) - L south = _
    push_cast
    linear_combination hm + hn

end FurtherNotions.KahlerFloer
