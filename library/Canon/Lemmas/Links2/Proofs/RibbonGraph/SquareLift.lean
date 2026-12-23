/-
Lifting maps of a square with prescribed sides.
-/
import Canon.Lemmas.Topology.HomotopyLiftLocal
import Mathlib.Topology.Path

/-!
# Lifting maps of a square with prescribed sides

A map that has transports over small open sets has the covering homotopy property: maps of the
square lift, with a prescribed lift along the bottom side. Here lifts are prescribed on more sides.

## Main results

* `Published2.Links.RibbonGraph.exists_lift_homotopy_sides`: the bottom and both vertical sides.
* `Published2.Links.RibbonGraph.exists_lift_square`: both vertical sides, for path connected fibres.
-/

open Set unitInterval

namespace Published2.Links.RibbonGraph

/-- The square is a retract of the square, with its bottom and its two vertical sides in the
bottom: project from a point above it. -/
theorem exists_retract_sides : ∃ Φ Ψ : C(I × I, I × I), (∀ z, Ψ (Φ z) = z) ∧
    (∀ z, z.2 = 0 ∨ z.1 = 0 ∨ z.1 = 1 → (Φ z).2 = 0) ∧
    ∀ u, (Ψ (u, 0)).2 = 0 ∨ (Ψ (u, 0)).1 = 0 ∨ (Ψ (u, 0)).1 = 1 := by
  let R : ℝ → ℝ := fun m => (max (1 / 2) (2 * |m|))⁻¹
  have hpos : ∀ m : ℝ, 0 < max (1 / 2) (2 * |m|) := fun m => lt_max_of_lt_left (by norm_num)
  have hR : Continuous R := (continuous_const.max (continuous_const.mul continuous_abs)).inv₀
    fun m => (hpos m).ne'
  let p : ℝ → I := projIcc 0 1 zero_le_one
  have hp : ∀ {x : ℝ}, x ∈ Icc (0 : ℝ) 1 → (p x : ℝ) = x := fun hx =>
    congrArg Subtype.val (projIcc_of_mem _ hx)
  let m : I × I → ℝ := fun z => ((z.1 : ℝ) - 1 / 2) / (2 - z.2)
  have h2 : ∀ z : I × I, 1 ≤ 2 - (z.2 : ℝ) := fun z => by linarith [z.2.2.2]
  have hm : Continuous m := by
    refine Continuous.div (by fun_prop) (by fun_prop) fun z => ?_
    linarith [h2 z]
  have hab : ∀ z : I × I, |(z.1 : ℝ) - 1 / 2| ≤ 1 / 2 := fun z =>
    abs_le.2 ⟨by linarith [z.1.2.1], by linarith [z.1.2.2]⟩
  have hmabs : ∀ z, |m z| * (2 - z.2) = |(z.1 : ℝ) - 1 / 2| := fun z => by
    have h := h2 z
    rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < 2 - z.2), div_mul_cancel₀ _ (by linarith)]
  have hmle : ∀ z, |m z| ≤ 1 / 2 := fun z => by
    nlinarith [hmabs z, hab z, h2 z, abs_nonneg (m z)]
  -- the radius is at most the largest one
  have hρ : ∀ z, 2 - (z.2 : ℝ) ≤ R (m z) := fun z => by
    rw [le_inv_comm₀ (by linarith [h2 z]) (hpos _), ← one_div, le_div_iff₀ (by linarith [h2 z])]
    rcases max_cases (1 / 2 : ℝ) (2 * |m z|) with h | h
    · rw [h.1]
      linarith [z.2.2.1]
    · rw [h.1]
      nlinarith [hmabs z, hab z]
  have hR2 : ∀ m, R m ≤ 2 := fun m => by
    rw [inv_le_comm₀ (hpos m) two_pos]
    exact (by norm_num : (2 : ℝ)⁻¹ = 1 / 2) ▸ le_max_left _ _
  have hR1 : ∀ m, |m| ≤ 1 / 2 → 1 ≤ R m := fun m h => by
    rw [one_le_inv₀ (hpos m)]
    exact max_le (by norm_num) (by linarith)
  let Φ : C(I × I, I × I) := ⟨fun z => (p (m z + 1 / 2), p (R (m z) - (2 - z.2))),
    (continuous_projIcc.comp (hm.add continuous_const)).prodMk
      (continuous_projIcc.comp ((hR.comp hm).sub (by fun_prop)))⟩
  have hk : Continuous fun u : I × I => (u.1 : ℝ) - 1 / 2 := by fun_prop
  have hr : Continuous fun u : I × I => max (R ((u.1 : ℝ) - 1 / 2) - u.2) 1 :=
    ((hR.comp hk).sub (by fun_prop)).max continuous_const
  let Ψ : C(I × I, I × I) := ⟨fun u =>
    (p (1 / 2 + max (R ((u.1 : ℝ) - 1 / 2) - u.2) 1 * ((u.1 : ℝ) - 1 / 2)),
      p (2 - max (R ((u.1 : ℝ) - 1 / 2) - u.2) 1)),
    (continuous_projIcc.comp (continuous_const.add (hr.mul hk))).prodMk
      (continuous_projIcc.comp (continuous_const.sub hr))⟩
  have hΦ1 : ∀ z, ((Φ z).1 : ℝ) = m z + 1 / 2 := fun z =>
    hp ⟨by linarith [(abs_le.1 (hmle z)).1], by linarith [(abs_le.1 (hmle z)).2]⟩
  have hΦ2 : ∀ z, ((Φ z).2 : ℝ) = R (m z) - (2 - z.2) := fun z =>
    hp ⟨by linarith [hρ z], by linarith [hR2 (m z), h2 z]⟩
  refine ⟨Φ, Ψ, fun z => ?_, fun z hz => Subtype.ext ?_, fun u => ?_⟩
  · have e : max (R (((Φ z).1 : ℝ) - 1 / 2) - (Φ z).2) 1 = 2 - z.2 := by
      rw [hΦ1, hΦ2, add_sub_cancel_right, sub_sub_cancel]
      exact max_eq_left (h2 z)
    have e' : (2 - (z.2 : ℝ)) * m z = z.1 - 1 / 2 := mul_div_cancel₀ _ (by linarith [h2 z])
    refine Prod.ext ?_ ?_
    · change p (1 / 2 + max (R (((Φ z).1 : ℝ) - 1 / 2) - (Φ z).2) 1 * (((Φ z).1 : ℝ) - 1 / 2)) = _
      rw [e, hΦ1, add_sub_cancel_right, e', add_sub_cancel]
      exact projIcc_val _ _
    · change p (2 - max (R (((Φ z).1 : ℝ) - 1 / 2) - (Φ z).2) 1) = _
      rw [e, sub_sub_cancel]
      exact projIcc_val _ _
  · have hle : R (m z) ≤ 2 - z.2 := by
      rcases hz with hz | hz
      · rw [hz]
        simpa using hR2 (m z)
      · have h1 : |m z| * (2 - z.2) = 1 / 2 := by
          rw [hmabs]
          rcases hz with hz | hz <;> rw [hz] <;> norm_num [abs_of_pos]
        refine (inv_le_comm₀ (hpos _) (by linarith [h2 z])).2 (le_trans (le_of_eq ?_)
          (le_max_right _ _))
        exact inv_eq_of_mul_eq_one_left (by linarith)
    rw [hΦ2, le_antisymm hle (hρ z), sub_self]
    rfl
  · have hu : |(u : ℝ) - 1 / 2| ≤ 1 / 2 := hab (u, 0)
    have e : max (R ((u : ℝ) - 1 / 2) - (0 : I)) 1 = R ((u : ℝ) - 1 / 2) := by
      rw [Icc.coe_zero, sub_zero]
      exact max_eq_left (hR1 _ hu)
    have hΨ1 : (Ψ (u, 0)).1 = p (1 / 2 + R ((u : ℝ) - 1 / 2) * ((u : ℝ) - 1 / 2)) := by
      rw [← e]
      rfl
    have hΨ2 : (Ψ (u, 0)).2 = p (2 - R ((u : ℝ) - 1 / 2)) := by
      rw [← e]
      rfl
    rcases max_cases (1 / 2 : ℝ) (2 * |(u : ℝ) - 1 / 2|) with h | h
    · left
      have : R ((u : ℝ) - 1 / 2) = 2 := by
        change (max (1 / 2) (2 * |(u : ℝ) - 1 / 2|))⁻¹ = 2
        rw [h.1]
        norm_num
      rw [hΨ2, this, sub_self]
      exact projIcc_left _
    · right
      have hR' : R ((u : ℝ) - 1 / 2) = (2 * |(u : ℝ) - 1 / 2|)⁻¹ := by
        change (max (1 / 2) (2 * |(u : ℝ) - 1 / 2|))⁻¹ = _
        rw [h.1]
      rw [hΨ1, hR']
      have h0 : (u : ℝ) - 1 / 2 ≠ 0 := fun h' => by
        rw [h', abs_zero] at h
        norm_num at h
      have hinv : ∀ k : ℝ, k ≠ 0 → (2 * k)⁻¹ * k = 1 / 2 := fun k hk => by field_simp
      rcases le_total ((u : ℝ) - 1 / 2) 0 with hu0 | hu0
      · left
        have := hinv _ (neg_ne_zero.2 h0)
        rw [mul_neg] at this
        rw [abs_of_nonpos hu0, neg_eq_iff_eq_neg.1 this, add_neg_cancel]
        exact projIcc_left _
      · right
        rw [abs_of_nonneg hu0, hinv _ h0, add_halves]
        exact projIcc_right _

variable {P B : Type*} [TopologicalSpace P] [TopologicalSpace B] {pr : P → B}

/-- **Lifting homotopies with prescribed sides.** Let every point of `B` have an open neighbourhood
over which `pr : P → B` has a transport. Then a map of the square to `B` lifts to `P` with
prescribed lifts along the bottom and the two vertical sides. -/
theorem exists_lift_homotopy_sides
    (hpr : ∀ b : B, ∃ U : Set B, IsOpen U ∧ b ∈ U ∧ ∃ T : P → B → P,
      ContinuousOn (fun z : P × B => T z.1 z.2) {z | pr z.1 ∈ U ∧ z.2 ∈ U} ∧
      (∀ q b', pr q ∈ U → b' ∈ U → pr (T q b') = b') ∧ ∀ q, pr q ∈ U → T q (pr q) = q)
    (h : C(I × I, B)) (f g g' : C(I, P)) (hf : ∀ s, pr (f s) = h (s, 0))
    (hg : ∀ τ, pr (g τ) = h (0, τ)) (hg' : ∀ τ, pr (g' τ) = h (1, τ)) (h0 : f 0 = g 0)
    (h1 : f 1 = g' 0) :
    ∃ H : C(I × I, P), (∀ z, pr (H z) = h z) ∧ (∀ s, H (s, 0) = f s) ∧ (∀ τ, H (0, τ) = g τ) ∧
      ∀ τ, H (1, τ) = g' τ := by
  obtain ⟨Φ, Ψ, hΨΦ, hΦ, hΨ⟩ := exists_retract_sides
  let F : I × I → P := fun z => if z.2 = 0 then f z.1 else if z.1 = 0 then g z.2 else g' z.2
  have F0 : ∀ s, F (s, 0) = f s := fun s => if_pos rfl
  have Fl : ∀ τ, F (0, τ) = g τ := fun τ => by
    by_cases hτ : τ = 0
    · rw [hτ, F0, h0]
    · exact (if_neg hτ).trans (if_pos rfl)
  have Fr : ∀ τ, F (1, τ) = g' τ := fun τ => by
    by_cases hτ : τ = 0
    · rw [hτ, F0, h1]
    · exact (if_neg hτ).trans (if_neg one_ne_zero)
  have c0 : ContinuousOn F {z | z.2 = 0} :=
    (f.continuous.comp continuous_fst).continuousOn.congr fun z hz => by
      obtain ⟨s, τ⟩ := z
      obtain rfl : τ = 0 := hz
      exact F0 s
  have cl : ContinuousOn F {z | z.1 = 0} :=
    (g.continuous.comp continuous_snd).continuousOn.congr fun z hz => by
      obtain ⟨s, τ⟩ := z
      obtain rfl : s = 0 := hz
      exact Fl τ
  have cr : ContinuousOn F {z | z.1 = 1} :=
    (g'.continuous.comp continuous_snd).continuousOn.congr fun z hz => by
      obtain ⟨s, τ⟩ := z
      obtain rfl : s = 1 := hz
      exact Fr τ
  have hF : ContinuousOn F ({z | z.2 = 0} ∪ ({z | z.1 = 0} ∪ {z | z.1 = 1})) :=
    c0.union_of_isClosed (cl.union_of_isClosed cr (isClosed_singleton.preimage continuous_fst)
      (isClosed_singleton.preimage continuous_fst)) (isClosed_singleton.preimage continuous_snd)
      ((isClosed_singleton.preimage continuous_fst).union
        (isClosed_singleton.preimage continuous_fst))
  have hFpr : ∀ z : I × I, z.2 = 0 ∨ z.1 = 0 ∨ z.1 = 1 → pr (F z) = h z := by
    rintro ⟨s, τ⟩ (rfl | rfl | rfl)
    · rw [F0, hf]
    · rw [Fl, hg]
    · rw [Fr, hg']
  obtain ⟨K, hK0, hK⟩ := ContinuousMap.exists_lift_homotopy_of_forall_local hpr (h.comp Ψ)
    ⟨fun u => F (Ψ (u, 0)), hF.comp_continuous (Ψ.continuous.comp (by fun_prop)) hΨ⟩
    fun u => hFpr _ (hΨ u)
  have key : ∀ z : I × I, z.2 = 0 ∨ z.1 = 0 ∨ z.1 = 1 → K (Φ z) = F z := fun z hz => by
    have e : Φ z = ((Φ z).1, 0) := Prod.ext rfl (hΦ z hz)
    rw [e, hK0]
    change F (Ψ ((Φ z).1, 0)) = F z
    rw [← e, hΨΦ]
  exact ⟨K.comp Φ, fun z => (hK (Φ z)).trans (congrArg h (hΨΦ z)),
    fun s => (key _ (Or.inl rfl)).trans (F0 s), fun τ => (key _ (Or.inr (Or.inl rfl))).trans (Fl τ),
    fun τ => (key _ (Or.inr (Or.inr rfl))).trans (Fr τ)⟩

/-- **Lifting a square with two prescribed sides.** If moreover the fibres of `pr` are path
connected, a map of the square to `B` lifts to `P` with prescribed lifts along the two vertical
sides. -/
theorem exists_lift_square
    (hpr : ∀ b : B, ∃ U : Set B, IsOpen U ∧ b ∈ U ∧ ∃ T : P → B → P,
      ContinuousOn (fun z : P × B => T z.1 z.2) {z | pr z.1 ∈ U ∧ z.2 ∈ U} ∧
      (∀ q b', pr q ∈ U → b' ∈ U → pr (T q b') = b') ∧ ∀ q, pr q ∈ U → T q (pr q) = q)
    (hfibre : ∀ p q, pr p = pr q → ∃ δ : Path p q, ∀ s, pr (δ s) = pr p)
    (h : C(I × I, B)) (g g' : C(I, P)) (hg : ∀ τ, pr (g τ) = h (0, τ))
    (hg' : ∀ τ, pr (g' τ) = h (1, τ)) :
    ∃ H : C(I × I, P), (∀ z, pr (H z) = h z) ∧ (∀ τ, H (0, τ) = g τ) ∧ ∀ τ, H (1, τ) = g' τ := by
  -- lift the bottom side and join its end to the prescribed one
  obtain ⟨K, hK0, hK⟩ := ContinuousMap.exists_lift_homotopy_of_forall_local hpr
    (h.comp ⟨fun z => (z.2, 0), by fun_prop⟩) (ContinuousMap.const I (g 0)) fun _ => hg 0
  let ℓ : Path (g 0) (K (0, 1)) := ⟨⟨fun τ => K (0, τ), by fun_prop⟩, hK0 0, rfl⟩
  obtain ⟨δ, hδ⟩ := hfibre (K (0, 1)) (g' 0) ((hK (0, 1)).trans (hg' 0).symm)
  let p : ℝ → I := projIcc 0 1 zero_le_one
  have hc : ∀ s : I, pr (ℓ.trans δ s) = h (p (2 * s), 0) := fun s => by
    rw [Path.trans_apply]
    split_ifs with hs
    · exact (hK _).trans (congrArg (fun x => h (x, 0)) (projIcc_of_mem _ _).symm)
    · rw [hδ]
      refine (hK _).trans (congrArg (fun x => h (x, 0)) (projIcc_of_right_le _ ?_).symm)
      linarith
  -- run through the bottom side without the pause
  have h1 : ∀ τ : I, pr (g' 0) = h (p ((2 - τ) * (1 : I)), 0) := fun τ => by
    refine (hg' 0).trans (congrArg (fun x => h (x, 0)) (projIcc_of_right_le _ ?_).symm)
    rw [Icc.coe_one]
    linarith [τ.2.2]
  obtain ⟨L, hL, -, hL0, hL1⟩ := exists_lift_homotopy_sides hpr
    (h.comp ⟨fun z => (p ((2 - z.2) * z.1), 0),
      (continuous_projIcc.comp (by fun_prop)).prodMk continuous_const⟩)
    (ℓ.trans δ).toContinuousMap (ContinuousMap.const I (g 0)) (ContinuousMap.const I (g' 0))
    (fun s => by simpa using hc s) (fun τ => by simpa [p] using hg 0) h1
    (ℓ.trans δ).source (ℓ.trans δ).target
  have h2 : ∀ s, pr (L (s, 1)) = h (s, 0) := fun s => by
    refine (hL (s, 1)).trans ?_
    change h (p ((2 - (1 : I)) * s), 0) = h (s, 0)
    norm_num [p]
  obtain ⟨H, hH, -, hH0, hH1⟩ := exists_lift_homotopy_sides hpr h
    ⟨fun s => L (s, 1), by fun_prop⟩ g g' h2 hg hg' (hL0 1) (hL1 1)
  exact ⟨H, hH, hH0, hH1⟩

end Published2.Links.RibbonGraph
