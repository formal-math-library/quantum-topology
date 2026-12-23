/-
Lifts of short paths through a local isometry.
-/
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Lifts of short paths

Let `F : E → X` be a map that has, at the points over a set `K` with values in a set `T`, inverses
on balls of one radius, isometric for the distance of the images under `e : E → Y`.  Then a
Lipschitz path in `T` lifts through `F` from a point as long as it is too short to leave `K`.

## Main results

* `Hyperbolic.exists_short_lift`, `Hyperbolic.exists_short_lift_family`.
-/

open Set Metric Topology unitInterval

namespace Hyperbolic

variable {E X Y : Type*} [TopologicalSpace E] [MetricSpace X] [PseudoMetricSpace Y]

/-- `F` has at `p` an inverse on the ball of radius `η`, isometric for the distance of the images
under `e`. -/
def HasInverse (e : E → Y) (F : E → X) (η : ℝ) (p : E) : Prop :=
  ∃ φ : X → E, ContinuousOn φ (ball (F p) η) ∧ φ (F p) = p ∧ (∀ v ∈ ball (F p) η, F (φ v) = v) ∧
    ∀ v ∈ ball (F p) η, ∀ w ∈ ball (F p) η, dist (e (φ v)) (e (φ w)) = dist v w

variable {e : E → Y} {F : E → X} {K : Set Y} {T : Set X} {η L : ℝ}

/-- **A path that is too short to leave `K` lifts.** -/
theorem exists_short_lift (hη : 0 < η) (hinv : ∀ p, e p ∈ K → F p ∈ T → HasInverse e F η p)
    {γ : ℝ → X} (hγ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (γ s) (γ t) ≤ L * |s - t|)
    (hT : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ T) {p : E} (hp : F p = γ 0) (hK : closedBall (e p) L ⊆ K) :
    ∃ c : ℝ → E, ContinuousOn c (Icc 0 1) ∧ c 0 = p ∧ ∀ t ∈ Icc (0 : ℝ) 1, F (c t) = γ t ∧
      dist (e (c t)) (e p) ≤ L * t := by
  have hL : 0 ≤ L := by
    have := dist_nonneg.trans (hγ 0 (by simp) 1 (by simp))
    simpa using this
  obtain ⟨n, hn⟩ := exists_nat_gt (L / η)
  have hn0 : (0 : ℝ) < n := (div_nonneg hL hη.le).trans_lt hn
  have hstep : L * (1 / n) < η := by
    rw [mul_one_div, div_lt_iff₀ hn0, mul_comm]
    exact (div_lt_iff₀ hη).1 hn |>.trans_eq (mul_comm _ _) |>.trans_eq (mul_comm _ _)
  suffices main : ∀ i : ℕ, i ≤ n → ∃ c : ℝ → E, ContinuousOn c (Icc 0 (i / n : ℝ)) ∧ c 0 = p ∧
      ∀ t ∈ Icc (0 : ℝ) (i / n), F (c t) = γ t ∧ dist (e (c t)) (e p) ≤ L * t by
    obtain ⟨c, h1, h2, h3⟩ := main n le_rfl
    rw [div_self hn0.ne'] at h1 h3
    exact ⟨c, h1, h2, h3⟩
  intro i
  induction i with
  | zero =>
    refine fun _ => ⟨fun _ => p, continuousOn_const, rfl, fun t ht => ?_⟩
    have : t = 0 := le_antisymm (by simpa using ht.2) ht.1
    subst this
    exact ⟨hp, by simp⟩
  | succ i ih =>
    intro hi
    obtain ⟨c, h1, h2, h3⟩ := ih (by lia)
    set a : ℝ := i / n with ha
    have hb : ((i + 1 : ℕ) : ℝ) / n = a + 1 / n := by rw [ha]; push_cast; ring
    have ha0 : 0 ≤ a := by positivity
    have h1n : 0 < 1 / (n : ℝ) := by positivity
    have hb1 : a + 1 / n ≤ 1 := by
      rw [← hb, div_le_one hn0]
      exact_mod_cast hi
    obtain ⟨h4, h5⟩ := h3 a ⟨ha0, le_rfl⟩
    have haT : F (c a) ∈ T := h4 ▸ hT a ⟨ha0, by linarith⟩
    have haK : e (c a) ∈ K := hK (h5.trans (by nlinarith))
    obtain ⟨φ, s1, s2, s3, s4⟩ := hinv (c a) haK haT
    rw [hb]
    have hball : ∀ t ∈ Icc a (a + 1 / n), γ t ∈ ball (F (c a)) η := fun t ht => by
      rw [mem_ball, h4]
      refine (hγ t ⟨ha0.trans ht.1, ht.2.trans hb1⟩ a ⟨ha0, by linarith⟩).trans_lt ?_
      rw [abs_of_nonneg (by linarith [ht.1])]
      exact (mul_le_mul_of_nonneg_left (by linarith [ht.2]) hL).trans_lt hstep
    refine ⟨fun t => if t ≤ a then c t else φ (γ t), ?_, ?_, fun t ht => ?_⟩
    · rw [← Icc_union_Icc_eq_Icc ha0 (by linarith : a ≤ a + 1 / n)]
      refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
      · exact h1.congr fun t ht => if_pos ht.2
      · have hγc : ContinuousOn γ (Icc a (a + 1 / n)) := by
          refine (LipschitzOnWith.of_dist_le_mul (K := ⟨L, hL⟩) fun s hs t ht => ?_).continuousOn
          exact hγ s ⟨ha0.trans hs.1, hs.2.trans hb1⟩ t ⟨ha0.trans ht.1, ht.2.trans hb1⟩
        refine (s1.comp hγc hball).congr fun t ht => ?_
        by_cases hta : t ≤ a
        · have : t = a := le_antisymm hta ht.1
          subst this
          rw [if_pos le_rfl, Function.comp_apply, ← h4, s2]
        · exact if_neg hta
    · simpa [ha0] using h2
    · by_cases hta : t ≤ a
      · simp only [if_pos hta]
        exact h3 t ⟨ht.1, hta⟩
      · simp only [if_neg hta]
        have ht' : t ∈ Icc a (a + 1 / n) := ⟨(not_le.1 hta).le, ht.2⟩
        refine ⟨s3 _ (hball t ht'), ?_⟩
        have h6 : dist (e (φ (γ t))) (e (c a)) ≤ L * (t - a) := by
          have := s4 _ (hball t ht') _ (mem_ball_self hη)
          rw [s2] at this
          rw [this, h4]
          refine (hγ t ⟨ht.1, ht.2.trans hb1⟩ a ⟨ha0, by linarith⟩).trans ?_
          rw [abs_of_nonneg (by linarith [ht'.1])]
        linarith [dist_triangle (e (φ (γ t))) (e (c a)) (e p)]

/-- **A family of short paths lifts continuously.** -/
theorem exists_short_lift_family [T2Space E] {A : Type*} [TopologicalSpace A]
    (hloc : IsLocalHomeomorph F) (f : C(I × A, X))
    (hinv : ∀ a, ∃ η > 0, ∀ p, e p ∈ K → F p ∈ range (fun t => f (t, a)) → HasInverse e F η p)
    (hf : ∀ a (s t : I), dist (f (s, a)) (f (t, a)) ≤ L * |(s : ℝ) - t|) (g₀ : C(A, E))
    (hg₀ : ∀ a, F (g₀ a) = f (0, a)) (hK : ∀ a, closedBall (e (g₀ a)) L ⊆ K) :
    ∃ g : C(I × A, E), (∀ x, F (g x) = f x) ∧ (∀ a, g (0, a) = g₀ a) ∧
      ∀ t a, dist (e (g (t, a))) (e (g₀ a)) ≤ L * t := by
  have key : ∀ a, ∃ c : ℝ → E, ContinuousOn c (Icc 0 1) ∧ c 0 = g₀ a ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      F (c t) = f (projIcc 0 1 zero_le_one t, a) ∧ dist (e (c t)) (e (g₀ a)) ≤ L * t := fun a => by
    obtain ⟨η, hη, h⟩ := hinv a
    refine exists_short_lift (γ := fun t => f (projIcc 0 1 zero_le_one t, a)) hη h
      (fun s hs t ht => ?_) (fun t _ => mem_range_self _) ?_ (hK a)
    · have := hf a (projIcc 0 1 zero_le_one s) (projIcc 0 1 zero_le_one t)
      rwa [projIcc_of_mem _ hs, projIcc_of_mem _ ht] at this ⊢
    · rw [projIcc_left]
      exact hg₀ a
  choose c h1 h2 h3 using key
  have hlift : F ∘ (fun x : I × A => c x.2 x.1) = f := funext fun x => by
    have := (h3 x.2 x.1 x.1.2).1
    rwa [projIcc_val] at this
  refine ⟨⟨fun x => c x.2 x.1, ?_⟩, fun x => congrFun hlift x, fun a => h2 a,
    fun t a => (h3 a t t.2).2⟩
  refine hloc.continuous_lift (T2Space.isSeparatedMap F) f hlift ?_ fun a => ?_
  · exact g₀.continuous.congr fun a => (h2 a).symm
  · exact (h1 a).comp_continuous continuous_subtype_val fun t => t.2

end Hyperbolic
