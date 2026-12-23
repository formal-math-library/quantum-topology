/-
Disjoint loops at two points commute up to link homotopy.
-/
import Canon.Lemmas.LinkHomotopy.Decide.Rigidity

/-!
# Disjoint loops commute

If two strands follow disjoint loops at two points, it does not matter which of them moves first.
If there are only two strands, it does not matter either which of them runs around the other.

## Main results

* `commute_loopConfigClass`: the classes of disjoint loops at two points commute.
* `gen_comm`: the chord generator `LinkHomotopy.gen p j k` is symmetric in `j` and `k`.
-/

open Set Function Metric
open scoped unitInterval
open DiscStringLink (openDisc centres meridianCurve)
open LinkHomotopy.Plane (straightArc straightArc_apply)

noncomputable section

namespace Published.Links.LinkHomotopyRelations

open _root_.LinkHomotopy

variable {n : ℕ} {p : Fin n ↪ openDisc} {j k : Fin n}

/-- The unit interval run through at double speed after a waiting time. -/
def delay (u : ℝ) : C(I, I) :=
  ⟨fun t => projIcc 0 1 zero_le_one (2 * (t : ℝ) - u), continuous_projIcc.comp (by fun_prop)⟩

/-- The values of the delayed parameter. -/
theorem delay_eq {u : ℝ} {t s : I} (h : (s : ℝ) = 2 * t - u) : delay u t = s := by
  show projIcc 0 1 zero_le_one (2 * (t : ℝ) - u) = s
  rw [← h]
  exact projIcc_val _ s

/-- The horizontal motion in which two strands follow their loops after waiting times. -/
def twoLoops (l : Path (centres p j) (centres p j)) (m : Path (centres p k) (centres p k)) (u v : ℝ)
    (i : Fin n) : C(I, ℂ) :=
  if i = j then l.toContinuousMap.comp (delay u)
  else if i = k then m.toContinuousMap.comp (delay v)
  else ContinuousMap.const I (centres p i)

section

variable {l : Path (centres p j) (centres p j)} {m : Path (centres p k) (centres p k)}

/-- The motion of the first strand. -/
theorem twoLoops_left (u v : ℝ) (t : I) : twoLoops l m u v j t = l (delay u t) := by
  simp [twoLoops]

/-- The motion of the second strand. -/
theorem twoLoops_right (hjk : j ≠ k) (u v : ℝ) (t : I) :
    twoLoops l m u v k t = m (delay v t) := by
  simp [twoLoops, hjk.symm]

/-- The other strands rest. -/
theorem twoLoops_other {i : Fin n} (hj : i ≠ j) (hk : i ≠ k) (u v : ℝ) (t : I) :
    twoLoops l m u v i t = centres p i := by
  simp [twoLoops, hj, hk]

/-- The motion does not depend on the order of the two strands. -/
theorem twoLoops_comm (hjk : j ≠ k) (u v : ℝ) : twoLoops l m u v = twoLoops m l v u := by
  funext i
  rcases eq_or_ne i j with rfl | hij
  · simp [twoLoops, hjk]
  · simp [twoLoops, hij]

/-- The stack of two configurations with one moving strand. -/
theorem stack_loopConfig_path (hjk : j ≠ k) (hl : ∀ t, l t ∈ otherFree p j)
    (hm : ∀ t, m t ∈ otherFree p k) (i : Fin n) (t : I) :
    ((loopConfig j l hl).stack (loopConfig k m hm)).path i t =
      (twoLoops l m 0 1 i t, (t : ℝ)) := by
  rcases le_or_gt (t : ℝ) (1 / 2) with h | h
  · let s : I := ⟨2 * t, by linarith [t.2.1], by linarith⟩
    have hs : (s : ℝ) / 2 = t := by show 2 * (t : ℝ) / 2 = t; ring
    have e0 : delay 0 t = s := delay_eq (by show 2 * (t : ℝ) = _; ring)
    have e1 : delay 1 t = 0 := projIcc_of_le_left zero_le_one (by linarith)
    rw [Config.stack_path_of_le _ _ i h (s := s) rfl]
    rcases eq_or_ne i j with rfl | hij
    · rw [loopConfig_path_self, twoLoops_left, e0]
      exact Prod.ext rfl hs
    rw [loopConfig_path_of_ne _ _ hij]
    rcases eq_or_ne i k with rfl | hik
    · rw [twoLoops_right hjk, e1, m.source]
      exact Prod.ext rfl hs
    · rw [twoLoops_other hij hik]
      exact Prod.ext rfl hs
  · let s : I := ⟨2 * t - 1, by linarith, by linarith [t.2.2]⟩
    have hs : (1 : ℝ) / 2 + (s : ℝ) / 2 = t := by show (1 : ℝ) / 2 + (2 * (t : ℝ) - 1) / 2 = t; ring
    have e0 : delay 0 t = 1 := projIcc_of_right_le zero_le_one (by linarith)
    have e1 : delay 1 t = s := delay_eq rfl
    rw [Config.stack_path_of_lt _ _ i h (s := s) rfl]
    rcases eq_or_ne i k with rfl | hik
    · rw [loopConfig_path_self, twoLoops_right hjk, e1]
      exact Prod.ext rfl hs
    rw [loopConfig_path_of_ne _ _ hik]
    rcases eq_or_ne i j with rfl | hij
    · rw [twoLoops_left, e0, l.target]
      exact Prod.ext rfl hs
    · rw [twoLoops_other hij hik]
      exact Prod.ext rfl hs

end

/-- **Disjoint loops at two points commute.** -/
theorem commute_loopConfigClass (hjk : j ≠ k) {l : Path (centres p j) (centres p j)}
    {m : Path (centres p k) (centres p k)} (hl : ∀ t, l t ∈ otherFree p j)
    (hm : ∀ t, m t ∈ otherFree p k) (h : ∀ s t, l s ≠ m t) :
    Commute (loopConfigClass j l hl) (loopConfigClass k m hm) := by
  have hd0 : ∀ u : I, delay u 0 = 0 := fun u =>
    projIcc_of_le_left zero_le_one (by simpa using u.2.1)
  have hd1 : ∀ u : I, delay u 1 = 1 := fun u =>
    projIcc_of_right_le zero_le_one (by rw [Icc.coe_one]; linarith [u.2.2])
  have hends : ∀ u v : I, ∀ i, twoLoops l m u v i 0 = centres p i ∧
      twoLoops l m u v i 1 = centres p i := fun u v i => by
    rcases eq_or_ne i j with rfl | hij
    · simp [twoLoops_left, hd0, hd1]
    rcases eq_or_ne i k with rfl | hik
    · simp [twoLoops_right hjk, hd0, hd1]
    · simp [twoLoops_other hij hik]
  have hmem : ∀ u v : ℝ, ∀ i t, twoLoops l m u v i t ∈ closedBall (0 : ℂ) 1 := fun u v i t => by
    rcases eq_or_ne i j with rfl | hij
    · rw [twoLoops_left]; exact (hl _).1
    rcases eq_or_ne i k with rfl | hik
    · rw [twoLoops_right hjk]; exact (hm _).1
    · rw [twoLoops_other hij hik]; exact ball_subset_closedBall (centres_mem_ball p i)
  have hne : ∀ u v : ℝ, ∀ i i', i ≠ i' → ∀ t, twoLoops l m u v i t ≠ twoLoops l m u v i' t := by
    have hlo : ∀ i, i ≠ j → ∀ t, l t ≠ centres p i := fun i hi t e => (hl t).2 ⟨i, hi, e.symm⟩
    have hmo : ∀ i, i ≠ k → ∀ t, m t ≠ centres p i := fun i hi t e => (hm t).2 ⟨i, hi, e.symm⟩
    intro u v i i' hii t
    rcases eq_or_ne i j with rfl | hij
    · rw [twoLoops_left]
      rcases eq_or_ne i' k with rfl | hik
      · rw [twoLoops_right hjk]; exact h _ _
      · rw [twoLoops_other hii.symm hik]; exact hlo _ hii.symm _
    rcases eq_or_ne i k with rfl | hik
    · rw [twoLoops_right hjk]
      rcases eq_or_ne i' j with rfl | hij'
      · rw [twoLoops_left]; exact (h _ _).symm
      · rw [twoLoops_other hij' hii.symm]; exact hmo _ hii.symm _
    · rw [twoLoops_other hij hik]
      rcases eq_or_ne i' j with rfl | hij'
      · rw [twoLoops_left]; exact (hlo _ hij _).symm
      rcases eq_or_ne i' k with rfl | hik'
      · rw [twoLoops_right hjk]; exact (hmo _ hik _).symm
      · rw [twoLoops_other hij' hik']; exact (centres_injective p).ne hii
  let C : I → Config (centres p) := fun u => Config.ofPlanar (twoLoops l m u (unitInterval.symm u))
    (fun i => (hends _ _ i).1) (fun i => (hends _ _ i).2) (hmem _ _) (hne _ _)
  have h0 : C 0 = (loopConfig j l hl).stack (loopConfig k m hm) := Config.ext fun i t => by
    rw [stack_loopConfig_path hjk]
    simp [C, Config.ofPlanar]
  have h1 : C 1 = (loopConfig k m hm).stack (loopConfig j l hl) := Config.ext fun i t => by
    rw [stack_loopConfig_path hjk.symm, ← twoLoops_comm hjk]
    simp [C, Config.ofPlanar]
  show ConfigClass.mk _ * ConfigClass.mk _ = ConfigClass.mk _ * ConfigClass.mk _
  rw [ConfigClass.mk_mul_mk, ConfigClass.mk_mul_mk, ConfigClass.mk_eq_mk_iff, ← h0, ← h1]
  refine Config.homotopic_of_family C fun i => ?_
  have hdelay : ∀ {f : I → ℝ}, Continuous f → Continuous fun z : I × I => delay (f z.1) z.2 :=
    fun hf => (continuous_projIcc (h := zero_le_one)).comp (by fun_prop)
  refine Continuous.prodMk (?_ : Continuous fun z : I × I =>
    twoLoops l m z.1 (unitInterval.symm z.1) i z.2) (by fun_prop)
  rcases eq_or_ne i j with rfl | hij
  · simp only [twoLoops_left]
    exact l.continuous.comp (hdelay continuous_subtype_val)
  rcases eq_or_ne i k with rfl | hik
  · simp only [twoLoops_right hjk]
    exact m.continuous.comp (hdelay (f := fun u => unitInterval.symm u) (by fun_prop))
  · simp only [twoLoops_other hij hik]
    exact continuous_const

/-- The half turn about the midpoint of a chord exchanges its two lassos. -/
theorem lassoPath_swap (p : Fin n ↪ openDisc) (j k : Fin n) (τ t : I) :
    lassoPath p k j τ t = centres p j + centres p k - lassoPath p j k τ t := by
  show meridianCurve _ _ _ _ = _ - meridianCurve _ _ _ _
  unfold meridianCurve
  split_ifs <;> simp only [straightArc_apply, Complex.real_smul] <;> ring

/-- Two strands turn about each other in two ways, which are link-homotopic. -/
theorem gen_comm_two {p : Fin 2 ↪ openDisc} (hp : OnCircle p) : gen p 0 1 = gen p 1 0 := by
  obtain ⟨τ, hτ⟩ := exists_isLassoAt p (zero_ne_one : (0 : Fin 2) ≠ 1)
  have hτ' : IsLassoAt p 1 0 τ := by
    have e := norm_sub_rev (centres p 0) (centres p 1)
    refine ⟨one_ne_zero, hτ.2.1, ?_, fun i hi => ?_⟩
    · have h := hτ.2.2.1
      rwa [norm_straightArc_sub, ← e, ← norm_straightArc_sub] at h
    · have h := hτ.2.2.2 0 zero_ne_one
      obtain rfl : i = 1 := Fin.eq_one_of_ne_zero i hi
      rwa [norm_straightArc_sub, e, ← e, ← norm_straightArc_sub, e] at h
  rw [gen_eq hp hτ, gen_eq hp hτ']
  have hl := hτ.lassoPath_mem hp
  have hl' := hτ'.lassoPath_mem hp
  let x : I → Fin 2 → C(I, ℂ) := fun u =>
    ![⟨fun t => (1 - (u : ℝ)) • lassoPath p 0 1 τ t + (u : ℝ) • centres p 0, by fun_prop⟩,
      ⟨fun t => (1 - (u : ℝ)) • centres p 1 + (u : ℝ) • lassoPath p 1 0 τ t, by fun_prop⟩]
  have hb : ∀ i, centres p i ∈ closedBall (0 : ℂ) 1 := fun i =>
    ball_subset_closedBall (centres_mem_ball p i)
  have hne : ∀ u t, x u 0 t ≠ x u 1 t := fun u t e => by
    refine (hl t).2.2 ⟨1, by simp, ?_⟩
    replace e : (1 - (u : ℝ)) • lassoPath p 0 1 τ t + (u : ℝ) • centres p 0 =
      (1 - (u : ℝ)) • centres p 1 + (u : ℝ) • lassoPath p 1 0 τ t := e
    rw [lassoPath_swap p 0 1] at e
    simp only [Complex.real_smul] at e
    push_cast at e
    linear_combination -e
  have hco : ∀ (u : I) (z : ℂ), (1 - (u : ℂ)) * z + u * z = z := fun u z => by ring
  let C : I → Config (centres p) := fun u => Config.ofPlanar (x u)
    (Fin.forall_fin_two.2 ⟨by simp [x, hco], by simp [x, hco]⟩)
    (Fin.forall_fin_two.2 ⟨by simp [x, hco], by simp [x, hco]⟩)
    (Fin.forall_fin_two.2
      ⟨fun t => convex_closedBall _ _ (mem_closedBall_zero_iff.2 (hl t).1.le) (hb 0)
        (sub_nonneg.2 u.2.2) u.2.1 (sub_add_cancel _ _),
      fun t => convex_closedBall _ _ (hb 1) (mem_closedBall_zero_iff.2 (hl' t).1.le)
        (sub_nonneg.2 u.2.2) u.2.1 (sub_add_cancel _ _)⟩)
    (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun h => (h rfl).elim, fun _ => hne u⟩,
      Fin.forall_fin_two.2 ⟨fun _ t => (hne u t).symm, fun h => (h rfl).elim⟩⟩)
  have h0 : C 0 = loopConfig 0 (lassoPath p 0 1 τ) fun t => (hl t).2 :=
    Config.ext (Fin.forall_fin_two.2 ⟨fun t => by
      rw [loopConfig_path_self]
      simp [C, x, Config.ofPlanar], fun t => by
      rw [loopConfig_path_of_ne _ _ one_ne_zero]
      simp [C, x, Config.ofPlanar]⟩)
  have h1 : C 1 = loopConfig 1 (lassoPath p 1 0 τ) fun t => (hl' t).2 :=
    Config.ext (Fin.forall_fin_two.2 ⟨fun t => by
      rw [loopConfig_path_of_ne _ _ zero_ne_one]
      simp [C, x, Config.ofPlanar], fun t => by
      rw [loopConfig_path_self]
      simp [C, x, Config.ofPlanar]⟩)
  rw [loopConfigClass, loopConfigClass, ConfigClass.mk_eq_mk_iff, ← h0, ← h1]
  refine Config.homotopic_of_family C (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · show Continuous fun z : I × I => ((1 - (z.1 : ℝ)) • lassoPath p 0 1 τ z.2 +
      (z.1 : ℝ) • centres p 0, (z.2 : ℝ))
    fun_prop
  · show Continuous fun z : I × I => ((1 - (z.1 : ℝ)) • centres p 1 +
      (z.1 : ℝ) • lassoPath p 1 0 τ z.2, (z.2 : ℝ))
    fun_prop

/-- **The chord generator of two strands does not depend on which of them moves.** -/
theorem gen_comm {p : Fin n ↪ openDisc} (hp : OnCircle p) (j k : Fin n) :
    gen p j k = gen p k j := by
  have key : ∀ {j k : Fin n}, j < k → gen p j k = gen p k j := fun {j k} hjk => by
    have hf : StrictMono ![j, k] := Fin.strictMono_iff_lt_succ.2 fun i => by
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact hjk
    obtain ⟨s, hs⟩ := exists_embedHom hp ⟨![j, k], hf.injective⟩ hf
    have h := congrArg s (gen_comm_two (hp.trans ⟨![j, k], hf.injective⟩))
    rwa [hs 0 1 zero_ne_one, hs 1 0 one_ne_zero] at h
  rcases lt_trichotomy j k with h | rfl | h
  exacts [key h, rfl, (key h).symm]

end Published.Links.LinkHomotopyRelations

end
