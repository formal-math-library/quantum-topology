/-
The orthogonal label sets label no tensor category.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.BoxSquare
import Canon.Lemmas.KazhdanWenzl.BCD.Restriction.Hooks

/-!
# No category has the orthogonal label set

Let the simple objects of a semisimple tensor category be labelled by `orthogonalLabels N M`,
`3 ≤ N`, `3 ≤ M`, under the one-box rule, and let `δ` be the object of the column `[1 ^ N]`. The
multiplicities `n μ τ` of `τ` in `δ ⊗ μ` commute with the adjacency matrix of the label set.
Followed from the empty diagram along the row or the column they send the diagrams there to the
hooks with `N - 1` rows, and this fails where these hooks have fewer neighbours: in the orthogonal
label set the hook `[M, 1 ^ (N - 2)]`, the companion of the row `[M]`, is missing.

* `TubaWenzl.neighbours`: the diagrams of a set one box away from a diagram.
* `TubaWenzl.not_exists_commuting`: no such multiplicities exist.
* `TubaWenzl.not_isBoxRuleLabelling_orthogonalLabels`,
  `TubaWenzl.not_isBoxRuleLabelling_orthogonalLabels_of_threeBoxes`: no category is so labelled.
-/

namespace TubaWenzl

open YoungDiagram

open Classical in
/-- The diagrams of `S` one box away from `μ`. -/
noncomputable def neighbours (S : Set YoungDiagram) (μ : YoungDiagram) : Finset YoungDiagram :=
  (finite_setOf_oneBox μ).toFinset.filter (· ∈ S)

/-- The neighbours in a set are its diagrams one box away. -/
theorem mem_neighbours {S : Set YoungDiagram} {μ ν : YoungDiagram} :
    ν ∈ neighbours S μ ↔ ν ∈ S ∧ Adjacent μ ν := by
  classical
  simp [neighbours, Adjacent, and_comm]

section Commuting

/-- The multiplicities `n` send `μ` to `κ` alone. -/
def SendsTo (S : Set YoungDiagram) (n : YoungDiagram → YoungDiagram → ℕ) (μ κ : YoungDiagram) :
    Prop :=
  κ ∈ S ∧ n μ κ = 1 ∧ ∀ τ ∈ S, τ ≠ κ → n μ τ = 0

variable {S : Set YoungDiagram} {n : YoungDiagram → YoungDiagram → ℕ}

namespace SendsTo

variable {μ κ : YoungDiagram}

/-- The diagrams around `μ` are sent, all together, once to each diagram around `κ`. -/
theorem sum_eq (h : SendsTo S n μ κ) (hμ : μ ∈ S)
    (hc : ∀ μ ∈ S, ∀ τ ∈ S, ∑ ν ∈ neighbours S μ, n ν τ = ∑ ρ ∈ neighbours S τ, n μ ρ)
    {τ : YoungDiagram} (hτ : τ ∈ S) :
    (Adjacent κ τ → ∑ ν ∈ neighbours S μ, n ν τ = 1) ∧
      (¬ Adjacent κ τ → ∀ ν ∈ neighbours S μ, n ν τ = 0) := by
  constructor
  · intro ha
    rw [hc μ hμ τ hτ, Finset.sum_eq_single κ]
    · exact h.2.1
    · exact fun ρ hρ hne => h.2.2 ρ (mem_neighbours.1 hρ).1 hne
    · exact fun hn => absurd (mem_neighbours.2 ⟨h.1, ha.symm⟩) hn
  · intro ha
    refine Finset.sum_eq_zero_iff.1 ?_
    rw [hc μ hμ τ hτ]
    exact Finset.sum_eq_zero fun ρ hρ => h.2.2 ρ (mem_neighbours.1 hρ).1 fun e =>
      ha (by rw [← e]; exact (mem_neighbours.1 hρ).2.symm)

/-- A diagram next to one that is sent somewhere is sent somewhere. -/
theorem exists_ne_zero (h : SendsTo S n μ κ) (hμ : μ ∈ S)
    (hc : ∀ μ ∈ S, ∀ τ ∈ S, ∑ ν ∈ neighbours S μ, n ν τ = ∑ ρ ∈ neighbours S τ, n μ ρ)
    {ν : YoungDiagram} (hν : ν ∈ neighbours S μ) : ∃ τ ∈ S, n ν τ ≠ 0 := by
  obtain ⟨hνS, hadj⟩ := mem_neighbours.1 hν
  have h1 : 1 ≤ ∑ ρ ∈ neighbours S ν, n ρ κ := by
    rw [← h.2.1]
    exact Finset.single_le_sum (fun ρ _ => Nat.zero_le (n ρ κ))
      (mem_neighbours.2 ⟨hμ, hadj.symm⟩)
  rw [hc ν hνS κ h.1] at h1
  obtain ⟨τ, hτ, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show ∑ ρ ∈ neighbours S κ, n ν ρ ≠ 0
    by omega)
  exact ⟨τ, (mem_neighbours.1 hτ).1, hne⟩

/-- Of two diagrams next to `μ`, besides one sent to `s`, none is sent outside of the diagrams
next to `κ` other than `s`, and not both to the same one. -/
theorem two_of_three (h : SendsTo S n μ κ) (hμ : μ ∈ S)
    (hc : ∀ μ ∈ S, ∀ τ ∈ S, ∑ ν ∈ neighbours S μ, n ν τ = ∑ ρ ∈ neighbours S τ, n μ ρ)
    {x y z s : YoungDiagram} (hx : x ∈ neighbours S μ) (hy : y ∈ neighbours S μ)
    (hz : z ∈ neighbours S μ) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hzs : SendsTo S n z s) :
    ∀ τ ∈ S, (¬ Adjacent κ τ ∨ τ = s → n x τ = 0 ∧ n y τ = 0) ∧ n x τ + n y τ ≤ 1 := by
  classical
  intro τ hτ
  have hle : n x τ + n y τ + n z τ ≤ ∑ ν ∈ neighbours S μ, n ν τ := by
    rw [add_assoc, show n x τ + (n y τ + n z τ) = ∑ ν ∈ {x, y, z}, n ν τ by
      rw [Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_pair hyz]]
    refine Finset.sum_le_sum_of_subset ?_
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  by_cases ha : Adjacent κ τ
  · rw [(h.sum_eq hμ hc hτ).1 ha] at hle
    refine ⟨fun hd => ?_, by omega⟩
    obtain rfl := hd.resolve_left (not_not_intro ha)
    have := hzs.2.1
    omega
  · have h0 := (h.sum_eq hμ hc hτ).2 ha
    exact ⟨fun _ => ⟨h0 x hx, h0 y hy⟩, by rw [h0 x hx, h0 y hy]; omega⟩

/-- The step along two neighbouring lines of diagrams. -/
theorem split (h : SendsTo S n μ κ) (hμ : μ ∈ S)
    (hc : ∀ μ ∈ S, ∀ τ ∈ S, ∑ ν ∈ neighbours S μ, n ν τ = ∑ ρ ∈ neighbours S τ, n μ ρ)
    {x y z p q s : YoungDiagram} (hx : x ∈ neighbours S μ) (hy : y ∈ neighbours S μ)
    (hz : z ∈ neighbours S μ) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hzs : SendsTo S n z s) (hκ : ∀ τ ∈ S, Adjacent κ τ → τ = p ∨ τ = q ∨ τ = s)
    (hyp : n y p = 0) :
    SendsTo S n x p ∧ SendsTo S n y q := by
  have two := two_of_three h hμ hc hx hy hz hxy hxz hyz hzs
  have supp : ∀ τ ∈ S, τ ≠ p → τ ≠ q → n x τ = 0 ∧ n y τ = 0 := fun τ hτ hp hq =>
    (two τ hτ).1 ((em (Adjacent κ τ)).elim
      (fun ha => Or.inr (((hκ τ hτ ha).resolve_left hp).resolve_left hq)) Or.inl)
  have hyq : q ∈ S ∧ n y q = 1 := by
    obtain ⟨τ, hτ, hne⟩ := h.exists_ne_zero hμ hc hy
    obtain rfl : τ = q := by
      by_contra hq
      by_cases hp : τ = p
      · exact hne (hp ▸ hyp)
      · exact hne (supp τ hτ hp hq).2
    exact ⟨hτ, by have := (two τ hτ).2; omega⟩
  have hxp : p ∈ S ∧ n x p = 1 := by
    obtain ⟨τ, hτ, hne⟩ := h.exists_ne_zero hμ hc hx
    obtain rfl : τ = p := by
      by_contra hp
      by_cases hq : τ = q
      · subst hq
        have := (two τ hτ).2
        omega
      · exact hne (supp τ hτ hp hq).1
    exact ⟨hτ, by have := (two τ hτ).2; omega⟩
  refine ⟨⟨hxp.1, hxp.2, fun τ hτ hne => ?_⟩, hyq.1, hyq.2, fun τ hτ hne => ?_⟩
  · by_cases hq : τ = q
    · subst hq
      have := (two τ hτ).2
      omega
    · exact (supp τ hτ hne hq).1
  · by_cases hp : τ = p
    · exact hp ▸ hyp
    · exact (supp τ hτ hp hne).2

/-- Where `κ` has two neighbours and `μ` three, the multiplicities cannot commute. -/
theorem false_of_two (h : SendsTo S n μ κ) (hμ : μ ∈ S)
    (hc : ∀ μ ∈ S, ∀ τ ∈ S, ∑ ν ∈ neighbours S μ, n ν τ = ∑ ρ ∈ neighbours S τ, n μ ρ)
    {x y z q s : YoungDiagram} (hx : x ∈ neighbours S μ) (hy : y ∈ neighbours S μ)
    (hz : z ∈ neighbours S μ) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hzs : SendsTo S n z s) (hκ : ∀ τ ∈ S, Adjacent κ τ → τ = q ∨ τ = s) : False := by
  have two := two_of_three h hμ hc hx hy hz hxy hxz hyz hzs
  have supp : ∀ τ ∈ S, τ ≠ q → n x τ = 0 ∧ n y τ = 0 := fun τ hτ hq =>
    (two τ hτ).1 ((em (Adjacent κ τ)).elim (fun ha => Or.inr ((hκ τ hτ ha).resolve_left hq))
      Or.inl)
  obtain ⟨τ, hτ, hne⟩ := h.exists_ne_zero hμ hc hx
  obtain ⟨τ', hτ', hne'⟩ := h.exists_ne_zero hμ hc hy
  obtain rfl : τ = q := by
    by_contra e
    exact hne (supp τ hτ e).1
  obtain rfl : τ' = τ := by
    by_contra e
    exact hne' (supp τ' hτ' e).2
  have := (two τ' hτ).2
  omega

end SendsTo

end Commuting

variable {N M : ℕ}

/-- The diagrams of an orthogonal label set next to a hook with `N - 1` rows. -/
theorem neighbours_hookShape_long (hN : 3 ≤ N) {i : ℕ} (hi : 1 ≤ i) {τ : YoungDiagram}
    (hτ : τ ∈ orthogonalLabels N M) (h : Adjacent (hookShape i (N - 2)) τ) :
    τ = hookShape (i + 1) (N - 2) ∧ i + 3 ≤ M ∨ τ = hookShape i (N - 3) ∨
      τ = hookShape (i - 1) (N - 2) := by
  rcases adjacent_hookShape_cases h with rfl | rfl | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, h0, -⟩ |
    ⟨-, -, hle, h11⟩
  · obtain ⟨-, h2⟩ := hookShape_mem_orthogonalLabels.1 hτ
    exact Or.inl ⟨rfl, by omega⟩
  · obtain ⟨h1, -⟩ := hookShape_mem_orthogonalLabels.1 hτ
    omega
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inl (by rw [show N - 2 - 1 = N - 3 by omega]))
  · omega
  · have := colLen_add_colLen_of_hookShape_le hle h11
    have := hτ.1
    omega

/-- Diagrams whose numbers of boxes differ by more than one are not adjacent. -/
theorem not_adjacent_of_card_add_two_le {μ ν : YoungDiagram} (h : μ.card + 2 ≤ ν.card) :
    ¬ Adjacent μ ν := by
  rintro (⟨-, e⟩ | ⟨-, e⟩) <;> omega

/-- **No multiplicities of a product with `[1 ^ N]`.** On an orthogonal label set there are no
numbers `n μ τ` that commute with adjacency and send the empty diagram to `[1 ^ N]`. -/
theorem not_exists_commuting (hN : 3 ≤ N) (hM : 3 ≤ M) (n : YoungDiagram → YoungDiagram → ℕ)
    (h0 : SendsTo (orthogonalLabels N M) n ⊥ (hookShape 0 (N - 1)))
    (hc : ∀ μ ∈ orthogonalLabels N M, ∀ τ ∈ orthogonalLabels N M,
      ∑ ν ∈ neighbours (orthogonalLabels N M) μ, n ν τ =
        ∑ ρ ∈ neighbours (orthogonalLabels N M) τ, n μ ρ) : False := by
  set S := orthogonalLabels N M with hS
  have mem : ∀ {a b}, b + 1 + min a 1 ≤ N → a + 1 + min b 1 ≤ M → hookShape a b ∈ S :=
    fun h h' => hookShape_mem_orthogonalLabels.2 ⟨h, h'⟩
  have hbot : (⊥ : YoungDiagram) ∈ S :=
    show _ ∧ _ by simp [YoungDiagram.colLen_bot, YoungDiagram.rowLen_bot]
  have nb : ∀ {μ ν}, ν ∈ S → Adjacent μ ν → ν ∈ neighbours S μ := fun h h' =>
    mem_neighbours.2 ⟨h, h'⟩
  have hne : ∀ {a b a' b'}, ¬(a = a' ∧ b = b') → hookShape a b ≠ hookShape a' b' :=
    fun h e => h (hookShape_inj.1 e)
  -- the one-box diagram goes to `[1 ^ (N - 1)]`
  have hc' : hookShape 0 (N - 1) ∈ S := h0.1
  have adjTop : Adjacent (hookShape 0 (N - 1)) (hookShape 0 (N - 2)) := by
    have := (adjacent_hookShape_below 0 (N - 2)).symm
    rwa [show N - 2 + 1 = N - 1 by omega] at this
  have top : ∀ τ ∈ S, Adjacent (hookShape 0 (N - 1)) τ → τ = hookShape 0 (N - 2) := by
    intro τ hτ h
    rcases adjacent_hookShape_cases h with rfl | rfl | ⟨h', -⟩ | ⟨-, rfl⟩ | ⟨-, -, h'⟩ | ⟨h', -⟩
    · obtain ⟨h1, -⟩ := hookShape_mem_orthogonalLabels.1 hτ
      omega
    · obtain ⟨h1, -⟩ := hookShape_mem_orthogonalLabels.1 hτ
      omega
    · omega
    · rw [show N - 1 - 1 = N - 2 by omega]
    · omega
    · omega
  have onebox : hookShape 0 0 ∈ neighbours S ⊥ := by
    refine nb (mem (by omega) (by omega)) (Or.inl ⟨bot_le, ?_⟩)
    rw [card_hookShape, card_bot]
  have sum1 : ∀ τ ∈ S, ∑ ν ∈ neighbours S ⊥, n ν τ = n (hookShape 0 0) τ := fun τ hτ =>
    Finset.sum_eq_single_of_mem _ onebox fun ν hν hν' => absurd
      (((oneBox_bot_iff ν).1 (mem_neighbours.1 hν).2).trans hookShape_zero_zero.symm) hν'
  have h1 : SendsTo S n (hookShape 0 0) (hookShape 0 (N - 2)) := by
    refine ⟨mem (by omega) (by omega), ?_, fun τ hτ hτ' => ?_⟩
    · rw [← sum1 _ (mem (by omega) (by omega))]
      exact (h0.sum_eq hbot hc (mem (by omega) (by omega))).1 adjTop
    · exact (h0.sum_eq hbot hc hτ).2 (fun ha => hτ' (top τ hτ ha)) _ onebox
  have hone : hookShape 0 0 ∈ S := mem (by omega) (by omega)
  have hx₀ : hookShape 1 0 ∈ neighbours S (hookShape 0 0) :=
    nb (mem (by omega) (by omega)) (adjacent_hookShape_right 0 0)
  have hy₀ : hookShape 0 1 ∈ neighbours S (hookShape 0 0) :=
    nb (mem (by omega) (by omega)) (adjacent_hookShape_below 0 0)
  have hz₀ : ⊥ ∈ neighbours S (hookShape 0 0) := nb hbot (mem_neighbours.1 onebox).2.symm
  have hκ₀ : ∀ τ ∈ S, Adjacent (hookShape 0 (N - 2)) τ → τ = hookShape 1 (N - 2) ∨
      τ = hookShape 0 (N - 3) ∨ τ = hookShape 0 (N - 1) := by
    intro τ hτ h
    rcases adjacent_hookShape_cases h with rfl | rfl | ⟨h', -⟩ | ⟨-, rfl⟩ | ⟨-, -, h'⟩ | ⟨h', -⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (by rw [show N - 2 + 1 = N - 1 by omega]))
    · omega
    · exact Or.inr (Or.inl (by rw [show N - 2 - 1 = N - 3 by omega]))
    · omega
    · omega
  -- a row or a column of two boxes goes to the hook, the other to `[1 ^ (N - 2)]`
  have first : (SendsTo S n (hookShape 1 0) (hookShape 1 (N - 2)) ∧
        SendsTo S n (hookShape 0 1) (hookShape 0 (N - 3))) ∨
      (SendsTo S n (hookShape 0 1) (hookShape 1 (N - 2)) ∧
        SendsTo S n (hookShape 1 0) (hookShape 0 (N - 3))) := by
    have hp : hookShape 1 (N - 2) ∈ S := mem (by omega) (by omega)
    have two := h1.two_of_three hone hc hx₀ hy₀ hz₀ (hne (by omega)) (hookShape_ne_bot _ _)
      (hookShape_ne_bot _ _) h0 _ hp
    by_cases hyp : n (hookShape 0 1) (hookShape 1 (N - 2)) = 0
    · exact Or.inl (h1.split hone hc hx₀ hy₀ hz₀ (hne (by omega)) (hookShape_ne_bot _ _)
        (hookShape_ne_bot _ _) h0 hκ₀ hyp)
    · refine Or.inr (h1.split hone hc hy₀ hx₀ hz₀ (hne (by omega)) (hookShape_ne_bot _ _)
        (hookShape_ne_bot _ _) h0 hκ₀ ?_)
      have := two.2
      omega
  -- the step along a line `A` with the line `B` next to it
  have step : ∀ {i} {x y μ z w : YoungDiagram}, μ ∈ S → w ∈ S →
      x ∈ neighbours S μ → y ∈ neighbours S μ → z ∈ neighbours S μ → y ∈ neighbours S w →
      x ≠ y → x ≠ z → y ≠ z → 1 ≤ i →
      SendsTo S n μ (hookShape i (N - 2)) → SendsTo S n z (hookShape (i - 1) (N - 2)) →
      SendsTo S n w (hookShape (i - 1) (N - 3)) →
      i + 3 ≤ M ∧ SendsTo S n x (hookShape (i + 1) (N - 2)) ∧
        SendsTo S n y (hookShape i (N - 3)) := by
    intro i x y μ z w hμ hw hx hy hz hyw hxy hxz hyz hi hμi hzi hwi
    by_cases hiM : i + 3 ≤ M
    · have hp : hookShape (i + 1) (N - 2) ∈ S := mem (by omega) (by omega)
      refine ⟨hiM, hμi.split hμ hc hx hy hz hxy hxz hyz hzi (fun τ hτ h => ?_) ?_⟩
      · rcases neighbours_hookShape_long hN hi hτ h with h' | h' | h'
        exacts [Or.inl h'.1, Or.inr (Or.inl h'), Or.inr (Or.inr h')]
      · refine (hwi.sum_eq hw hc hp).2 (not_adjacent_of_card_add_two_le ?_) y hyw
        simp only [card_hookShape]
        omega
    · refine (hμi.false_of_two hμ hc hx hy hz hxy hxz hyz hzi (q := hookShape i (N - 3))
        fun τ hτ h => ?_).elim
      rcases neighbours_hookShape_long hN hi hτ h with h' | h' | h'
      exacts [absurd h'.2 hiM, Or.inl h', Or.inr h']
  rcases first with ⟨hA, hB⟩ | ⟨hA, hB⟩
  · have key : ∀ i, i + 3 ≤ M + 1 →
        SendsTo S n (hookShape (i + 1) 0) (hookShape (i + 1) (N - 2)) ∧
        SendsTo S n (hookShape i 0) (hookShape i (N - 2)) ∧
        SendsTo S n (hookShape i 1) (hookShape i (N - 3)) := by
      intro i
      induction i with
      | zero => exact fun _ => ⟨hA, h1, hB⟩
      | succ i ih =>
        intro hiM
        obtain ⟨hAi, hzi, hwi⟩ := ih (by omega)
        obtain ⟨-, hx, hy⟩ := step (x := hookShape (i + 2) 0) (y := hookShape (i + 1) 1)
          (mem (by omega) (by omega)) (mem (by omega) (by omega))
          (nb (mem (by omega) (by omega)) (adjacent_hookShape_right (i + 1) 0))
          (nb (mem (by omega) (by omega)) (adjacent_hookShape_below (i + 1) 0))
          (nb (mem (by omega) (by omega)) (adjacent_hookShape_right i 0).symm)
          (nb (mem (by omega) (by omega)) (adjacent_hookShape_right i 1))
          (hne (by omega)) (hne (by omega)) (hne (by omega)) (Nat.le_add_left 1 i)
          hAi (by rwa [Nat.add_sub_cancel]) (by rwa [Nat.add_sub_cancel])
        exact ⟨hx, hAi, hy⟩
    obtain ⟨j, rfl⟩ : ∃ j, M = j + 3 := ⟨M - 3, by omega⟩
    obtain ⟨hAi, hzi, hwi⟩ := key j (by omega)
    obtain ⟨h', -⟩ := step (x := hookShape (j + 2) 0) (y := hookShape (j + 1) 1)
      (mem (by omega) (by omega)) (mem (by omega) (by omega))
      (nb (mem (by omega) (by omega)) (adjacent_hookShape_right (j + 1) 0))
      (nb (mem (by omega) (by omega)) (adjacent_hookShape_below (j + 1) 0))
      (nb (mem (by omega) (by omega)) (adjacent_hookShape_right j 0).symm)
      (nb (mem (by omega) (by omega)) (adjacent_hookShape_right j 1))
      (hne (by omega)) (hne (by omega)) (hne (by omega)) (Nat.le_add_left 1 j)
      hAi (by rwa [Nat.add_sub_cancel]) (by rwa [Nat.add_sub_cancel])
    omega
  · have key : ∀ i, i + 3 ≤ M + 1 → i + 2 ≤ N →
        SendsTo S n (hookShape 0 (i + 1)) (hookShape (i + 1) (N - 2)) ∧
        SendsTo S n (hookShape 0 i) (hookShape i (N - 2)) ∧
        SendsTo S n (hookShape 1 i) (hookShape i (N - 3)) := by
      intro i
      induction i with
      | zero => exact fun _ _ => ⟨hA, h1, hB⟩
      | succ i ih =>
        intro hiM hiN
        obtain ⟨hAi, hzi, hwi⟩ := ih (by omega) (by omega)
        obtain ⟨-, hx, hy⟩ := step (x := hookShape 0 (i + 2)) (y := hookShape 1 (i + 1))
          (mem (by omega) (by omega)) (mem (by omega) (by omega))
          (nb (mem (by omega) (by omega)) (adjacent_hookShape_below 0 (i + 1)))
          (nb (mem (by omega) (by omega)) (adjacent_hookShape_right 0 (i + 1)))
          (nb (mem (by omega) (by omega)) (adjacent_hookShape_below 0 i).symm)
          (nb (mem (by omega) (by omega)) (adjacent_hookShape_below 1 i))
          (hne (by omega)) (hne (by omega)) (hne (by omega)) (Nat.le_add_left 1 i)
          hAi (by rwa [Nat.add_sub_cancel]) (by rwa [Nat.add_sub_cancel])
        exact ⟨hx, hAi, hy⟩
    by_cases hMN : M ≤ N
    · obtain ⟨j, rfl⟩ : ∃ j, M = j + 3 := ⟨M - 3, by omega⟩
      obtain ⟨hAi, hzi, hwi⟩ := key j (by omega) (by omega)
      obtain ⟨h', -⟩ := step (x := hookShape 0 (j + 2)) (y := hookShape 1 (j + 1))
        (mem (by omega) (by omega)) (mem (by omega) (by omega))
        (nb (mem (by omega) (by omega)) (adjacent_hookShape_below 0 (j + 1)))
        (nb (mem (by omega) (by omega)) (adjacent_hookShape_right 0 (j + 1)))
        (nb (mem (by omega) (by omega)) (adjacent_hookShape_below 0 j).symm)
        (nb (mem (by omega) (by omega)) (adjacent_hookShape_below 1 j))
        (hne (by omega)) (hne (by omega)) (hne (by omega)) (Nat.le_add_left 1 j)
        hAi (by rwa [Nat.add_sub_cancel]) (by rwa [Nat.add_sub_cancel])
      omega
    · obtain ⟨hAi, hzi, -⟩ := key (N - 2) (by omega) (by omega)
      rw [show N - 2 + 1 = N - 1 by omega] at hAi
      have hU : hookShape (N - 1) (N - 3) ∈ S := mem (by omega) (by omega)
      have hUadj : Adjacent (hookShape (N - 1) (N - 2)) (hookShape (N - 1) (N - 3)) := by
        have := (adjacent_hookShape_below (N - 1) (N - 3)).symm
        rwa [show N - 3 + 1 = N - 2 by omega] at this
      have hcz : hookShape 0 (N - 2) ∈ neighbours S (hookShape 0 (N - 1)) :=
        nb (mem (by omega) (by omega)) adjTop
      have hsum := (hAi.sum_eq hc' hc hU).1 hUadj
      rw [Finset.sum_eq_single_of_mem _ hcz fun ν hν hν' =>
        absurd (top ν (mem_neighbours.1 hν).1 (mem_neighbours.1 hν).2) hν'] at hsum
      rw [hzi.2.2 _ hU (hne (by omega))] at hsum
      exact zero_ne_one hsum

section Category

open CategoryTheory MonoidalCategory Limits TensorCat Module

universe w v u

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsTensor k C] [IsSemisimple C]

include k in
/-- **The orthogonal label sets with all diagrams of three boxes label no tensor category.** -/
theorem not_isBoxRuleLabelling_orthogonalLabels (hN : 3 ≤ N) (hM : 3 ≤ M)
    (Y : YoungDiagram → C) : ¬ IsBoxRuleLabelling (orthogonalLabels N M) Y := by
  intro h
  classical
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have hfin := fun Z W : C => IsLocallyFinite.finite_hom (k := k) Z W
  have := IsLocallyFinite.hasFiniteBiproducts k C
  set S := orthogonalLabels N M with hS
  have h₂ : twoRow ∈ S := by
    rw [show twoRow = hookShape 1 0 from YoungDiagram.ext (by decide)]
    exact hookShape_mem_orthogonalLabels.2 (by omega)
  have h₁₁ : twoCol ∈ S := by
    rw [show twoCol = hookShape 0 1 from YoungDiagram.ext (by decide)]
    exact hookShape_mem_orthogonalLabels.2 (by omega)
  obtain ⟨p⟩ :=
    (IsBoxRuleLabelling.hasThreeSummandSquare (k := k) h h₂ h₁₁).nonempty_exactPairing k
  let := p
  have hδ : hookShape 0 (N - 1) ∈ S := hookShape_mem_orthogonalLabels.2 (by omega)
  refine not_exists_commuting hN hM (fun μ τ => finrank k (Y τ ⟶ Y (hookShape 0 (N - 1)) ⊗ Y μ))
    ⟨hδ, ?_, fun τ hτ hne => ?_⟩ fun μ hμ τ hτ => ?_
  · show finrank k _ = _
    rw [(Linear.homCongr k (Iso.refl _)
      (whiskerLeftIso _ h.2.2.1.some.symm ≪≫ ρ_ _)).finrank_eq,
      IsBoxRuleLabelling.finrank_hom_label k h hδ hδ, if_pos rfl]
  · show finrank k _ = _
    rw [(Linear.homCongr k (Iso.refl _)
      (whiskerLeftIso _ h.2.2.1.some.symm ≪≫ ρ_ _)).finrank_eq,
      IsBoxRuleLabelling.finrank_hom_label k h hτ hδ, if_neg hne]
  · have sumEq : ∀ (μ : YoungDiagram) (g : YoungDiagram → ℕ)
        [Fintype {ν // ν ∈ S ∧ Adjacent μ ν}],
        ∑ ν ∈ neighbours S μ, g ν = ∑ ν : {ν // ν ∈ S ∧ Adjacent μ ν}, g ν.1 :=
      fun μ g _ => Finset.sum_subtype _ (fun ν => mem_neighbours) g
    have fin : ∀ μ : YoungDiagram, Finite {ν // ν ∈ S ∧ Adjacent μ ν} := fun μ =>
      ((finite_setOf_oneBox μ).subset fun ρ hρ => hρ.2).to_subtype
    have : Fintype {ν // ν ∈ S ∧ Adjacent μ ν} := Fintype.ofFinite _
    have : Fintype {ν // ν ∈ S ∧ Adjacent τ ν} := Fintype.ofFinite _
    obtain ⟨hb, ⟨e⟩⟩ := h.2.2.2.2.2 μ hμ
    obtain ⟨hb', ⟨e'⟩⟩ := h.2.2.2.2.2 τ hτ
    rw [sumEq μ, sumEq τ, ← Semisimple.finrank_hom_biproduct_eq_sum,
      ← Semisimple.finrank_biproduct_hom_eq_sum,
      (Linear.homCongr k (Iso.refl (Y τ))
        (whiskerLeftIso (Y (hookShape 0 (N - 1))) e ≪≫ leftDistributor _ _)).finrank_eq.symm,
      (Linear.homCongr k e' (Iso.refl (Y (hookShape 0 (N - 1)) ⊗ Y μ))).finrank_eq.symm,
      finrank_hom_tensor_right k (Y τ) (Y oneBox) (Y oneBox)]
    exact (Linear.homCongr k (Iso.refl _) (α_ _ _ _).symm).finrank_eq

include k in
/-- The same, with the hypothesis that every diagram of three boxes is a label. -/
theorem not_isBoxRuleLabelling_orthogonalLabels_of_threeBoxes
    (h3 : ∀ μ : YoungDiagram, μ.card = 3 → μ ∈ orthogonalLabels N M) (Y : YoungDiagram → C) :
    ¬ IsBoxRuleLabelling (orthogonalLabels N M) Y := by
  have hr := (hookShape_mem_orthogonalLabels (a := 2) (b := 0)).1 (h3 _ (card_hookShape _ _))
  have hc := (hookShape_mem_orthogonalLabels (a := 0) (b := 2)).1 (h3 _ (card_hookShape _ _))
  exact not_isBoxRuleLabelling_orthogonalLabels k (by omega) (by omega) Y

end Category

end TubaWenzl
