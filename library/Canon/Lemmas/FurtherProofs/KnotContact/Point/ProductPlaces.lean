/-
Places and angles of the letters of discs with two positive chords.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Point.ProductTrails

/-!
# The places of the letters of discs with two positive chords

A disc with two positive chords between a thin knot and the origin, for a structure near the model,
has the letters of a building of discs of the model.  If there is a long chord among them, then the
two positive chords are next to opposite slices.  If these are next to each other, then all letters
are near them.

## Main results

* `KnotContact.Thin.IsTame.eventually_product_places`: the places of the letters.
* `KnotContact.Thin.IsTame.eventually_product_angles`: their angles.
-/

open Filter Set Braid Braid.ClosedBraid
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace KnotContact.Thin

open LinkCoordinates

variable {n m : ℕ}

/-- The changes of the angle round the axis along the first arcs. -/
private theorem fst_sum_arcChange {K : SpaceKnot} {S : LinkCoordinates K 0} (n : ℕ)
    (Θ : (Fin 3 → ℝ) → ℝ) (F : LinkChord K 0 → S.FramedChord) (c : LinkChord K 0) {l : ℕ}
    (e : Fin (l + 1) → LinkChord K 0 × Bool) (A : Fin (l + 2) → Fin 3 → ℤ) (i : Fin (l + 1)) :
    (∑ j ∈ Finset.Iic i.castSucc, arcChange (fun v => ((n * v 0, Θ v) : ℝ × ℝ))
      (fun x => (endFraming F x).left) (fun x => (endFraming F x).right) (c, false) e A j).1 =
    ∑ j ∈ Finset.Iic i, (n * ((endFraming F (e j)).left + turns (A j.castSucc)) 0 -
      n * (Fin.cons (F c).left fun i : Fin l => (endFraming F (e i.castSucc)).right :
        Fin (l + 1) → Fin 3 → ℝ) j 0) := by
  rw [← Fin.map_castSuccEmb_Iic, Finset.sum_map, Prod.fst_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fin.coe_castSuccEmb, arcChange, Fin.snoc_castSucc]
  induction j using Fin.cases with
  | zero => rfl
  | succ j => rfl

/-- **Discs of the model with two positive chords.** -/
theorem IsTame.eventually_product_disc (hm : 0 < m) (C : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}, IsTame m C ρ r z →
      (∀ i t, ⟪point r z ε i t, deriv (point r z ε i) t⟫ = 0 → Real.sin (2 * m * t) = 0) →
      ∀ (K : SpaceKnot) (i₀ : Fin n), (∀ a, K 0 a = point r z ε i₀ (n * a)) →
      ∀ (S : LinkCoordinates K 0) (Θ : (Fin 3 → ℝ) → ℝ),
      Continuous Θ → (∀ v, HasAngle (n * v 0) (Θ v) (torusPoint K S.normal (v 0) (v 1)).2) →
      ∀ F : LinkChord K 0 → S.FramedChord, (∀ c, (F c).IsOver (c.cylinder false)) →
      ∀ (c : LinkChord K 0) (l : ℕ) (e : Fin (l + 1) → LinkChord K 0 × Bool)
        (A : Fin (l + 2) → Fin 3 → ℤ), S.IsLinkClass modelStructure F (c, false) (l + 1) e A →
      c.IsToKnot → (∀ i : Fin l, (e i.castSucc).1.IsPure ∧ (e i.castSucc).2 = false) →
      (e (Fin.last l)).1.IsFromKnot → (e (Fin.last l)).2 = true → ∀ P : Fin (l + 1) → ℝ,
      (P = fun i => (∑ j ∈ Finset.Iic i.castSucc, arcChange (fun v => ((n * v 0, Θ v) : ℝ × ℝ))
        (fun x => (endFraming F x).left) (fun x => (endFraming F x).right) (c, false) e A j).1) →
      ((∃ i : Fin l, 1 ≤ (e i.castSucc).1.length) → ∀ i, |P i| ≤ Real.pi / (2 * m)) ∧
      ((∀ i : Fin l, (e i.castSucc).1.length < 1) → ∃ σ : ℤˣ,
        σ * P (Fin.last l) ≤ Real.pi + Real.pi / (2 * m) ∧
        ∀ i, σ * P i ∈ Icc (-(Real.pi / (2 * m))) (σ * P (Fin.last l) + Real.pi / (2 * m))) := by
  have hk : ContDiff ℝ ∞ fun a : ℝ => Real.smoothTransition (5 - a) := by fun_prop
  have hk₀ (a : ℝ) : Real.smoothTransition (5 - a) ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have h1 (a : ℝ) (ha : a ≤ 4) : Real.smoothTransition (5 - a) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  obtain ⟨B, hB⟩ := IsSteep.eventually_mixed_turns (n := n) hm C hk hk₀ h1
  filter_upwards [hB] with ε hturn ρ r z h hcrit K i₀ hK S Θ hΘ hΘ' F hF c l e A hA hc hpure hlast
    hlast' P hP
  obtain ⟨x, v, hv, hA⟩ := hA
  obtain ⟨_, _, _, _, -, -, -, -, -, h2, h3, -⟩ := hturn h.toIsSteep hcrit K i₀ hK S Θ hΘ hΘ' l x v
    c (fun i => (e i).1) (fun i => (e i).2) hv hc hpure (by simpa [hlast'] using hlast) (F c)
    (fun i => endFraming F (e i)) A (hF c) (fun i => isOver_endFraming hF (e i)) hA _ _ rfl rfl
  have hP₁ (i : Fin (l + 1)) : P i = ∑ j ∈ Finset.Iic i,
      n * (((endFraming F (e j)).left + turns (A j.castSucc)) 0 -
        (Fin.cons (F c).left fun i : Fin l => (endFraming F (e i.castSucc)).right :
          Fin (l + 1) → Fin 3 → ℝ) j 0) := by
    simp only [hP, mul_sub]
    exact fst_sum_arcChange n Θ F c e A i
  refine ⟨fun hl i => ?_, fun hl => ?_⟩
  · rw [hP₁]
    exact (h2 (.inr hl)).2.2.1 i
  · obtain ⟨σ, -, -, h4, h5⟩ := h3 hlast' hl
    refine ⟨σ, ?_, fun i => ⟨?_, ?_⟩⟩
    · rw [hP₁]
      exact h5 _
    · rw [hP₁, ← Finset.Icc_bot]
      exact h4 _ _
    · have h6 : P (Fin.last l) = P i + ∑ j ∈ Finset.Ioc i (Fin.last l),
          n * (((endFraming F (e j)).left + turns (A j.castSucc)) 0 -
            (Fin.cons (F c).left fun i : Fin l => (endFraming F (e i.castSucc)).right :
              Fin (l + 1) → Fin 3 → ℝ) j 0) := by
        rw [hP₁, hP₁, ← Finset.sum_union (Finset.disjoint_left.2 fun j hj hj' =>
          (Finset.mem_Ioc.1 hj').1.not_ge (Finset.mem_Iic.1 hj))]
        congr 1
        ext j
        simp [Fin.le_last, le_or_gt]
      obtain ⟨i, rfl⟩ | rfl := i.eq_castSucc_or_eq_last
      · rw [show Finset.Ioc i.castSucc (Fin.last l) = Finset.Icc i.succ (Fin.last l) by
          ext j
          simp [Fin.castSucc_lt_iff_succ_le]] at h6
        have h7 := h4 i.succ (Fin.last l)
        rw [h6, mul_add]
        linarith
      · have : 0 ≤ Real.pi / (2 * m) := by positivity
        linarith

/-- A chord between the origin and a knot near it is short. -/
private theorem length_lt_two {K : SpaceKnot} (hK : ∀ s, ‖K 0 s‖ < 2) {x : LinkChord K 0}
    (hx : x.IsToKnot ∨ x.IsFromKnot) : x.length < 2 := by
  obtain ⟨s, hs⟩ : ∃ s, ‖K 0 s‖ = ‖x.length • x.start.2‖ := by
    obtain hx | hx := hx
    · obtain ⟨s, hs, -⟩ := hx.2
      exact ⟨s, congrArg _ (hs.trans (by rw [LinkChord.finish, reebFlow, hx.1.1, zero_add]))⟩
    · obtain ⟨s, hs, -⟩ := hx.1
      refine ⟨s, ?_⟩
      rw [hs, ← norm_neg, neg_eq_of_add_eq_zero_right (a := x.start.1) (b := x.length • x.start.2)
        hx.2.1]
  have h1 : ‖x.start.2‖ = 1 := (Compactness.Chord.ofLinkChord x).norm_start
  rw [norm_smul, h1, mul_one, Real.norm_of_nonneg x.length_pos.le] at hs
  exact hs ▸ hK s

/-- A disc with two positive chords has one long chord at most. -/
private theorem eq_of_long {K : SpaceKnot} (hK : ∀ s, ‖K 0 s‖ < 2)
    (htwo : ∀ x : LinkChord K 0, x.IsPure → 1 ≤ x.length → 2 ≤ x.length) {c : LinkChord K 0}
    (hc : c.IsToKnot) {l : ℕ} {e : Fin (l + 1) → LinkChord K 0 × Bool}
    (he : ∀ i : Fin l, (e i.castSucc).1.IsPure ∧ (e i.castSucc).2 = false)
    (he₁ : (e (Fin.last l)).1.IsFromKnot) (he₂ : (e (Fin.last l)).2 = true)
    (h : ∑ i, LinkChord.action (e i) ≤ c.length) {i j : Fin l} (hi : 1 ≤ (e i.castSucc).1.length)
    (hj : 1 ≤ (e j.castSucc).1.length) : i = j := by
  by_contra hij
  have h1 := Finset.sum_le_univ_sum_of_nonneg (f := fun i : Fin l => (e i.castSucc).1.length)
    (s := {i, j}) fun i => (e i.castSucc).1.length_pos.le
  rw [Finset.sum_pair hij] at h1
  simp only [Fin.sum_univ_castSucc, LinkChord.action, (he _).2, he₂, cond_false, cond_true] at h
  linarith [htwo _ (he i).1 hi, htwo _ (he j).1 hj, length_lt_two hK (.inl hc),
    length_lt_two hK (.inr he₁)]

/-- **The places of the letters of a building with two positive chords.**  The one that ends on the
knot is at a narrow slice. -/
theorem IsTame.eventually_product_places (hm : 0 < m) (C : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}, IsTame m C ρ r z →
      (∀ i, IsWave m (r i)) → (∀ i θ, |Real.sin (2 * m * θ)| ≤ C * |deriv (r i) θ|) →
      (∀ i t, ⟪point r z ε i t, deriv (point r z ε i) t⟫ = 0 → Real.sin (2 * m * t) = 0) →
      ∀ (K : SpaceKnot) (i₀ : Fin n), (∀ a, K 0 a = point r z ε i₀ (n * a)) →
      HasMorseLinkChords K 0 → (∀ s, ‖K 0 s‖ < 2) →
      ∀ (S : LinkCoordinates K 0) (Θ : (Fin 3 → ℝ) → ℝ), Continuous Θ →
      (∀ v, HasAngle (n * v 0) (Θ v) (torusPoint K S.normal (v 0) (v 1)).2) →
      ∀ F : LinkChord K 0 → S.FramedChord, (∀ c, (F c).IsOver (c.cylinder false)) →
      ∀ (c : LinkChord K 0) L g, c.IsToKnot → IsModelTrail n Θ F (c, false) L g →
      (∀ q ∈ L, q.2.1.IsPure ∧ q.2.2 = false ∨ q.2.1.IsFromKnot ∧ q.2.2 = true ∧
        ∀ s, K 0 s = q.2.1.start.1 → Real.cos (2 * m * (n * s)) < 0) →
      L.Pairwise (fun q q' => q.2.1.IsPure ∨ q'.2.1.IsPure) → ∀ w : ℝ, w = Real.pi / (2 * m) →
      ∃ x : ℝ, (∀ q ∈ L, ¬ q.2.1.IsPure → q.1.1 = x) ∧
        ((∃ q ∈ L, q.2.1.IsPure ∧ 1 ≤ q.2.1.length) ∧ |x| ≤ 2 * w ∨
          (∀ q ∈ L, q.2.1.IsPure → q.2.1.length < 1) ∧ ∃ σ : ℤˣ, |x - σ * Real.pi| ≤ 2 * w ∨
            σ * x ≤ Real.pi + 2 * w ∧
              ∀ q ∈ L, q.2.1.IsPure → σ * q.1.1 ∈ Icc (-(3 * w)) (σ * x + 3 * w)) := by
  filter_upwards [IsTame.eventually_isTurned_trail (n := n) hm C,
    IsTame.eventually_product_disc (n := n) hm C, IsTame.eventually_product_trail (n := n) hm C,
    IsSteep.eventually_ends (n := n) hm C one_pos] with ε hpure hdisc htrail hends ρ r z h hwave
      hsteep hcrit K i₀ hK hnd hK2 S Θ hΘ hΘ' F hF c L g hc hL hL₁ hL₂ w hw
  have hK3 (s) : ‖K 0 s‖ ≤ 3 := (hK2 s).le.trans (by norm_num)
  have hw0 : 0 ≤ w := by rw [hw]; positivity
  have hR : ∀ x ∈ conormalCone K ∪ fibreCone 0, ‖x.1‖ ≤ 3 := by
    rintro x (⟨-, s, hs, -⟩ | hx)
    · exact hs ▸ hK3 s
    · rw [hx.1, norm_zero]
      norm_num
  obtain ⟨ψ, -, hpure⟩ := hpure h K i₀ hK hnd hK3 S Θ hΘ hΘ' F hF
  obtain ⟨v, L₀, L₁, d, hv, ⟨l, e, A, M, g, hA, hM, he₁, he₂, hM', rfl⟩, rfl, hL₀, hd, -, -⟩ :=
    htrail h hwave hsteep hcrit K i₀ hK hnd hK3 S Θ hΘ hΘ' F hF c L g hc hL hL₁ hL₂
  have he : ¬ (e (Fin.last l)).1.IsPure := by
    refine LinkChord.LeavesKnot.not_isPure (x := e (Fin.last l)) ?_ S.ne
    rw [LinkChord.LeavesKnot, he₂]
    exact he₁
  set Q : Fin (l + 1) → ℝ × ℝ := fun i => ∑ j ∈ Finset.Iic i.castSucc,
    arcChange (fun v => ((n * v 0, Θ v) : ℝ × ℝ)) (fun x => (endFraming F x).left)
      (fun x => (endFraming F x).right) (v, false) e A j with hQ
  have hmem {i : Fin (l + 1)} {q} (hq : q ∈ M i) :
      (d + (Q i + ∑ j ∈ Finset.Iio i, g j + q.1), q.2) ∈ ((List.ofFn fun i => (M i).map
          (Prod.map (Q i + ∑ j ∈ Finset.Iio i, g j + ·) id)).flatten).map (Prod.map (d + ·) id) :=
    List.mem_map.2 ⟨(Q i + ∑ j ∈ Finset.Iio i, g j + q.1, q.2), List.mem_flatten.2
      ⟨_, List.mem_ofFn.2 ⟨i, rfl⟩, List.mem_map.2 ⟨q, hq, rfl⟩⟩, rfl⟩
  have hall {P : (ℝ × ℝ) × (LinkChord K 0 × Bool) → Prop} (h0 : ∀ q ∈ L₀, P q)
      (h1 : ∀ i, ∀ q ∈ M i, P (d + (Q i + ∑ j ∈ Finset.Iio i, g j + q.1), q.2)) :
      ∀ q ∈ L₀ ++ ((List.ofFn fun i => (M i).map
          (Prod.map (Q i + ∑ j ∈ Finset.Iio i, g j + ·) id)).flatten).map (Prod.map (d + ·) id),
        P q := fun q hq => by
    obtain hq | hq := List.mem_append.1 hq
    · exact h0 q hq
    · obtain ⟨_, h2, rfl⟩ := List.mem_map.1 hq
      obtain ⟨_, h2, h3⟩ := List.mem_flatten.1 h2
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 h2
      obtain ⟨q, hq', rfl⟩ := List.mem_map.1 h3
      exact h1 i q hq'
  have hpair := (List.pairwise_append.1 hL₂).2.1
  rw [List.pairwise_map, List.pairwise_flatten] at hpair
  have hlast : (0, e (Fin.last l)) ∈ M (Fin.last l) := hM' ▸ List.mem_singleton_self _
  have hcross {i j : Fin (l + 1)} (hij : i < j) {q q'} (hq : q ∈ M i) (hq' : q' ∈ M j) :
      q.2.1.IsPure ∨ q'.2.1.IsPure := by
    have h2 := List.pairwise_ofFn.1 hpair.2 hij _ (List.mem_map_of_mem hq) _
      (List.mem_map_of_mem hq')
    exact h2
  have hMp (i : Fin l) (q) (hq : q ∈ M i.castSucc) : q.2.1.IsPure ∧ q.2.2 = false := by
    refine (hL₁ _ (List.mem_append_right _ (hmem hq))).resolve_right fun h2 => ?_
    exact (LinkChord.LeavesKnot.not_isPure (x := q.2) (by
      rw [LinkChord.LeavesKnot, show q.2.2 = true from h2.2.1]
      exact h2.1) S.ne) ((hcross (Fin.castSucc_lt_last i) hq hlast).resolve_right he)
  have hM₁ (i : Fin l) := hpure _ _ _ (hM i).2.2 (hMp i)
  obtain ⟨h1, h2⟩ := hdisc h hcrit K i₀ hK S Θ hΘ hΘ' F hF v l e A hA hv
    (fun i => ⟨(hM i).1, (hM i).2.1⟩) he₁ he₂ _ rfl
  rw [← hw] at h1 h2
  refine ⟨(d + (Q (Fin.last l) + ∑ j ∈ Finset.Iio (Fin.last l), g j)).1, hall (fun q hq hq' => ?_)
    fun i q hq hq' => ?_, ?_⟩
  · exact absurd ((List.pairwise_append.1 hL₂).2.2 q hq _ (hmem hlast)) (by simp [hq', he])
  · obtain ⟨i, rfl⟩ | rfl := i.eq_castSucc_or_eq_last
    · exact absurd (hMp i q hq).1 hq'
    · rw [hM', List.mem_singleton] at hq
      rw [hq, add_zero]
  replace hall {P : (ℝ × ℝ) × (LinkChord K 0 × Bool) → Prop} (h0 : ∀ q ∈ L₀, P q)
      (h1 : ∀ i : Fin l, ∀ q ∈ M i.castSucc,
        P (d + (Q i.castSucc + ∑ j ∈ Finset.Iio i.castSucc, g j + q.1), q.2)) :=
    hall (P := fun q => q.2.1.IsPure → P q) (fun q hq _ => h0 q hq) fun i q hq hq' => by
      obtain ⟨i, rfl⟩ | rfl := i.eq_castSucc_or_eq_last
      · exact h1 i q hq
      · rw [hM', List.mem_singleton] at hq
        subst hq
        exact absurd hq' he
  have hσ (σ : ℤˣ) {a b : ℝ} (h : |a| ≤ b) : σ * a ∈ Icc (-b) b := by
    refine abs_le.1 ?_
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simpa using h
  rw [← hw] at hd hL₀
  by_cases hlong : ∃ i : Fin l, 1 ≤ (e i.castSucc).1.length
  · obtain ⟨i₁, hi₁⟩ := hlong
    have htwo (x : LinkChord K 0) (hx : x.IsPure) (hx' : 1 ≤ x.length) : 2 ≤ x.length := by
      obtain ⟨_, -, h3 | h3⟩ := hends h.toIsSteep K 0 i₀ hK S Θ hΘ'
        (.ofReebChord (x.toReebChord hx)) (F x) (hF _)
      exacts [absurd h3.1 (not_lt.2 hx'), h3.1.1]
    have h3 (j : Fin l) (hj : j ≠ i₁) := (hM₁ j).2.1.of_not_long fun hj' => by
      obtain ⟨y, u, hu, -⟩ := hA
      exact hj (eq_of_long hK2 htwo hv (fun i => ⟨(hM i).1, (hM i).2.1⟩) he₁ he₂
        (hu.sum_action_le isCylindrical_modelStructure (fun y hy hy' =>
          modelStructure_apply hy hy'.le) hR hnd) hj' hi₁)
    have h4 : ∑ j ∈ Finset.Iio (Fin.last l), g j = g i₁.castSucc := by
      refine Finset.sum_eq_single _ (fun j hj hj' => ?_) (by simp)
      obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 (Finset.mem_Iio.1 hj).ne
      exact (h3 j fun h => hj' (h ▸ rfl)).2.1
    have h5 := (abs_add_le d.1 (Q (Fin.last l)).1).trans (add_le_add hd (h1 ⟨i₁, hi₁⟩ (Fin.last l)))
    rw [← two_mul] at h5
    simp only [h4, Prod.fst_add]
    obtain ⟨h6, h7, -⟩ | ⟨-, h6, σ, δ, h7, -⟩ := (hM₁ i₁).2.1
    · obtain ⟨-, q, hq, hq', -⟩ := h6.resolve_right fun h => h.1 hi₁
      refine .inl ⟨⟨_, List.mem_append_right _ (hmem hq), (hMp i₁ q hq).1, hq'⟩, ?_⟩
      rwa [h7, add_zero]
    · refine .inr ⟨hall (fun q hq => (hL₀ q hq).1) fun i q hq => not_le.1 ?_, σ, .inl ?_⟩
      · obtain rfl | hi := eq_or_ne i i₁
        exacts [h6 q hq, (h3 i hi).1 q hq]
      · rwa [h7, ← add_assoc, add_sub_cancel_right]
  · push Not at hlong
    have h3 (i : Fin l) := (hM₁ i).2.1.of_not_long (not_le.2 (hlong i))
    have h4 (i : Fin (l + 1)) : ∑ j ∈ Finset.Iio i, g j = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2
        ((Finset.mem_Iio.1 hj).trans_le (Fin.le_last i)).ne
      exact (h3 j).2.1
    obtain ⟨σ, h5, h6⟩ := h2 hlong
    simp only [h4, add_zero, Prod.fst_add] at hall ⊢
    refine .inr ⟨hall (fun q hq => (hL₀ q hq).1) fun i q hq => not_le.1 ((h3 i).1 q hq), σ,
      .inr ⟨?_, hall (fun q hq => ?_) fun i q hq => ?_⟩⟩
    · linarith [(hσ σ hd).2]
    · have h7 := hσ σ (hL₀ q hq).2
      constructor <;> linarith [(hσ σ hd).1, (h6 (Fin.last l)).1, h7.1, h7.2]
    · have h7 := hσ σ ((h3 i).2.2.1 q hq)
      have h8 := h6 i.castSucc
      constructor <;> simp only [Prod.fst_add] <;> linarith [(hσ σ hd).1, h7.1, h7.2, h8.1, h8.2]

/-- **The angles of the letters of a building with two positive chords.**  If there is a long chord
among them, then the two positive ones are next to opposite slices.  If these are next to each
other, then all letters are near them. -/
theorem IsTame.eventually_product_angles (hm : 1 < m) (C : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}, IsTame m C ρ r z →
      (∀ i, IsWave m (r i)) → (∀ i θ, |Real.sin (2 * m * θ)| ≤ C * |deriv (r i) θ|) →
      (∀ i t, ⟪point r z ε i t, deriv (point r z ε i) t⟫ = 0 → Real.sin (2 * m * t) = 0) →
      ∀ (K : SpaceKnot) (i₀ : Fin n), (∀ a, K 0 a = point r z ε i₀ (n * a)) →
      HasMorseLinkChords K 0 → (∀ s, ‖K 0 s‖ < 2) →
      ∀ (S : LinkCoordinates K 0) (Θ : (Fin 3 → ℝ) → ℝ), Continuous Θ →
      (∀ v, HasAngle (n * v 0) (Θ v) (torusPoint K S.normal (v 0) (v 1)).2) →
      ∀ F : LinkChord K 0 → S.FramedChord, (∀ c, (F c).IsOver (c.cylinder false)) →
      ∀ (c : LinkChord K 0) (l : ℕ) (e : Fin (l + 1) → LinkChord K 0 × Bool)
        (A : Fin (l + 2) → Fin 3 → ℤ) g, c.IsToKnot →
      (∀ i : Fin l, (e i.castSucc).1.IsPure ∧ (e i.castSucc).2 = false) →
      (e (Fin.last l)).1.IsFromKnot → (e (Fin.last l)).2 = true →
      (∀ s, K 0 s = (e (Fin.last l)).1.start.1 → Real.cos (2 * m * (n * s)) < 0) →
      ∑ i, LinkChord.action (e i) ≤ c.length →
      IsModelTrail n Θ F (c, false) (List.ofFn fun i => (∑ j ∈ Finset.Iic i.castSucc,
        arcChange (fun v => ((n * v 0, Θ v) : ℝ × ℝ)) (fun x => (endFraming F x).left)
          (fun x => (endFraming F x).right) (c, false) e A j, e i)) g →
      ∀ w : ℝ, w = Real.pi / (2 * m) → ∀ (φ : Fin (l + 1) → Real.Angle) (φ₀ : Real.Angle),
      (φ = fun i => ((n * (endFraming F (e i)).left 0 : ℝ) : Real.Angle)) →
      φ₀ = (n * (F c).left 0 : ℝ) →
      ((∃ i : Fin l, 1 ≤ (e i.castSucc).1.length) →
        ∃ x : ℝ, |x| ≤ 2 * w ∧ φ (Fin.last l) = φ₀ + (x + Real.pi : ℝ)) ∧
      ∀ y : ℝ, |y| ≤ w → φ (Fin.last l) = φ₀ + y → ∀ i : Fin l, (e i.castSucc).1.length < 1 ∧
        ∃ x : ℝ, |x| ≤ 4 * w ∧ φ i.castSucc = φ₀ + x := by
  have hm0 : 0 < m := by omega
  filter_upwards [IsTame.eventually_product_places (n := n) hm0 C,
    IsSteep.eventually_ends (n := n) hm0 C one_pos] with ε hplace hends ρ r z h hwave hsteep hcrit K
      i₀ hK hnd hK2 S Θ hΘ hΘ' F hF c l e A g hc he he₁ he₂ hcos hact hL w hw φ φ₀ hφ hφ₀
  have he₃ : ¬ (e (Fin.last l)).1.IsPure := by
    refine LinkChord.LeavesKnot.not_isPure (x := e (Fin.last l)) ?_ S.ne
    rw [LinkChord.LeavesKnot, he₂]
    exact he₁
  set P : Fin (l + 1) → ℝ × ℝ := fun i => ∑ j ∈ Finset.Iic i.castSucc,
    arcChange (fun v => ((n * v 0, Θ v) : ℝ × ℝ)) (fun x => (endFraming F x).left)
      (fun x => (endFraming F x).right) (c, false) e A j with hP
  obtain ⟨x, hx, hcases⟩ := hplace h hwave hsteep hcrit K i₀ hK hnd hK2 S Θ hΘ hΘ' F hF c _ g hc hL
    (fun q hq => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hq
      obtain ⟨i, rfl⟩ | rfl := i.eq_castSucc_or_eq_last
      exacts [.inl (he i), .inr ⟨he₁, he₂, hcos⟩])
    (List.pairwise_ofFn.2 fun i j hij => .inl (by
      obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (hij.trans_le (Fin.le_last j)).ne
      exact (he i).1)) w hw
  replace hx : (P (Fin.last l)).1 = x := hx _ (List.mem_ofFn.2 ⟨Fin.last l, rfl⟩) he₃
  have hends' (i : Fin l) := hends h.toIsSteep K 0 i₀ hK S Θ hΘ'
    (.ofReebChord ((e i.castSucc).1.toReebChord (he i).1)) (F (e i.castSucc).1) (hF _)
  have hone {i j : Fin l} := eq_of_long hK2 (fun x hx hx' => by
    obtain ⟨_, -, h3 | h3⟩ := hends h.toIsSteep K 0 i₀ hK S Θ hΘ'
      (.ofReebChord (x.toReebChord hx)) (F x) (hF _)
    exacts [absurd h3.1 (not_lt.2 hx'), h3.1.1]) hc he he₁ he₂ hact (i := i) (j := j)
  have hmod (v : Fin 3 → ℝ) (a : Fin 3 → ℤ) :
      ((n * (v + turns a) 0 : ℝ) : Real.Angle) = (n * v 0 : ℝ) :=
    Real.Angle.angle_eq_iff_two_pi_dvd_sub.2 ⟨n * a 0, by simp [turns]; ring⟩
  classical
  set p : Fin (l + 1) → Prop := fun j => ∃ i : Fin l, i.castSucc < j ∧ 1 ≤ (e i.castSucc).1.length
    with hp
  have hangle (j : Fin (l + 1)) : φ j = φ₀ + (if p j then (Real.pi : Real.Angle) else 0) +
      ((P j).1 : ℝ) := by
    rw [hP, fst_sum_arcChange]
    have h1 := Blocks.coe_eq_add_sum
      (S := fun j => n * (Fin.cons (F c).left fun i : Fin l => (endFraming F (e i.castSucc)).right :
        Fin (l + 1) → Fin 3 → ℝ) j 0)
      (E := fun j => n * ((endFraming F (e j)).left + turns (A j.castSucc)) 0)
      (w := fun j => φ₀ + (if p j then (Real.pi : Real.Angle) else 0)) ?_ (fun i => ?_) j
    · rw [← h1, hmod, hφ]
    · simp [hφ₀, hp]
    · have h2 : endFraming F (e i.castSucc) = F (e i.castSucc).1 := by
        rw [endFraming, (he i).2, cond_false]
      rw [hmod, Fin.cons_succ, h2, add_sub_add_left_eq_sub]
      obtain ⟨k, ⟨q, hq⟩, ⟨h3, ⟨q', hq'⟩, -⟩ | ⟨h3, ⟨q', hq'⟩, -⟩⟩ := hends' i
      · have h4 : p i.succ ↔ p i.castSucc := by
          refine exists_congr fun j => and_congr_left fun hj => ?_
          rw [Fin.castSucc_lt_succ_iff, Fin.castSucc_lt_castSucc_iff, le_iff_lt_or_eq,
            or_iff_left]
          rintro rfl
          exact absurd h3 (not_lt.2 hj)
        simp only [h4, sub_self]
        refine sub_eq_zero.2 (Real.Angle.angle_eq_iff_two_pi_dvd_sub.2 ⟨q - q', ?_⟩)
        push_cast
        linarith
      · have h4 : p i.succ := ⟨i, Fin.castSucc_lt_succ, one_le_two.trans h3.1⟩
        have h5 : ¬ p i.castSucc := fun ⟨j, hj, hj'⟩ =>
          (Fin.castSucc_lt_castSucc_iff.1 hj).ne (hone hj' (one_le_two.trans h3.1))
        rw [if_pos h4, if_neg h5, sub_zero, ← Real.Angle.coe_sub]
        refine Real.Angle.angle_eq_iff_two_pi_dvd_sub.2 ⟨q - q' - 1, ?_⟩
        push_cast
        linarith
  have hw1 : 4 * w ≤ Real.pi := by
    have h1 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    rw [hw, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  have hzero {a : ℝ} {b : ℤ} (h1 : a = 2 * Real.pi * b) (h2 : |a| < 2 * Real.pi) : b = 0 := by
    rw [h1, abs_mul, abs_of_pos Real.two_pi_pos] at h2
    have h3 := (mul_lt_iff_lt_one_right Real.two_pi_pos).1 h2
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast h3)
  obtain ⟨⟨q, hq, hq₁, hq₂⟩, h2⟩ | ⟨h1, σ, h2⟩ := hcases
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hq
    obtain ⟨i, rfl⟩ | rfl := i.eq_castSucc_or_eq_last
    swap
    · exact absurd hq₁ he₃
    have h3 := hangle (Fin.last l)
    rw [if_pos ⟨i, Fin.castSucc_lt_last i, hq₂⟩, hx, add_assoc, ← Real.Angle.coe_add] at h3
    refine ⟨fun _ => ⟨x, h2, by rw [h3, add_comm x]⟩, fun y hy h4 => ?_⟩
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (add_left_cancel (h3.symm.trans h4))
    exfalso
    have h5 := abs_le.1 h2
    have h6 := abs_le.1 hy
    rw [hzero hk (abs_lt.2 (by constructor <;> linarith [Real.pi_pos])), Int.cast_zero,
      mul_zero] at hk
    linarith [Real.pi_pos]
  · have h3 (i : Fin l) : (e i.castSucc).1.length < 1 :=
      h1 _ (List.mem_ofFn.2 ⟨i.castSucc, rfl⟩) (he i).1
    have h4 (j : Fin (l + 1)) : φ j = φ₀ + ((P j).1 : ℝ) := by
      rw [hangle, if_neg fun ⟨i, _, hi⟩ => hi.not_gt (h3 i), add_zero]
    refine ⟨fun ⟨i, hi⟩ => absurd (h3 i) hi.not_gt, fun y hy h5 i => ⟨h3 i, _, ?_, h4 _⟩⟩
    have h6 := h4 (Fin.last l)
    rw [hx] at h6
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (add_left_cancel (h6.symm.trans h5))
    have h7 := abs_le.1 hy
    obtain h2 | ⟨h2, h8⟩ := h2
    · exfalso
      have h8 := abs_le.1 h2
      have h9 : x - y = 0 := by
        rw [hk, hzero hk (abs_lt.2 ?_), Int.cast_zero, mul_zero]
        rcases Int.units_eq_one_or σ with rfl | rfl <;> constructor <;> simp at h8 <;>
          linarith [Real.pi_pos]
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp at h8 <;> linarith [Real.pi_pos]
    · have h9 : σ * (P i.castSucc).1 ∈ _ := h8 _ (List.mem_ofFn.2 ⟨i.castSucc, rfl⟩) (he i).1
      have h10 : x - y = 0 := by
        rw [hk, hzero hk (abs_lt.2 ?_), Int.cast_zero, mul_zero]
        rcases Int.units_eq_one_or σ with rfl | rfl <;> constructor <;> simp at h2 h9 <;>
          linarith [Real.pi_pos]
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp at h9 <;> rw [abs_le] <;>
        constructor <;> linarith

end KnotContact.Thin

end
