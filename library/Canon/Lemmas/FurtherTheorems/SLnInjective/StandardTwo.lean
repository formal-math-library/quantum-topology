/-
The values of all tangles over a face, for vertices with two edges.
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.SortedFaces

/-!
# Standard tangles over a face, for vertices with two edges

If every side of a face has one direction and the three directions are not all equal, then a
function of the tangle over the face that satisfies the relations for vertices with two edges is
determined by its values for one tangle for every way to connect the ends at different sides.

## Main definitions

* `FurtherTheorems.SLnInjective.standardTangleTwo`: the standard tangles.

## Main results

* `FurtherTheorems.SLnInjective.IsFaceFunctional.mem_span_standardTangleTwo`: the values of all
  tangles are combinations of those of the standard tangles.
-/

open CategoryTheory MonoidalCategory TangleB

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {R Q : Type*} [CommRing R] [AddCommGroup Q] [Module R Q] {p : Rˣ} {c : Fin 3 → List Bool}
  {L : FaceTangle 2 (portWord c) → Q} {z : Bool} {m₁ c₁ m₂ c₂ : ℕ} {a : Fin 3 → ℕ}
  {d : Fin 3 → Bool}

/-- A word of signs is constant or has two different neighbours. -/
theorem exists_eq_replicate_or_neighbours (v : List Bool) :
    (∃ k s, v = List.replicate k s) ∨ ∃ v₁ s v₂, v = v₁ ++ s :: (!s) :: v₂ := by
  induction v with
  | nil => exact .inl ⟨0, true, rfl⟩
  | cons x v ih =>
    obtain ⟨_ | k, s, rfl⟩ | ⟨v₁, s, v₂, rfl⟩ := ih
    · exact .inl ⟨1, x, rfl⟩
    · obtain rfl | rfl : s = x ∨ s = !x := by cases s <;> cases x <;> simp
      · exact .inl ⟨k + 2, s, rfl⟩
      · exact .inr ⟨[], x, List.replicate k (!x), rfl⟩
    · exact .inr ⟨x :: v₁, s, v₂, rfl⟩

/-- A function of the tangle over a face is determined by its values for rows of vertices of one
kind. -/
theorem IsFaceFunctional.mem_of_replicate {n : ℕ} {L : FaceTangle n (portWord c) → Q}
    (hL : IsFaceFunctional p c L) {V : Submodule R Q}
    (h : ∀ k s f, L ⟨List.replicate k s, f⟩ ∈ V) (T : FaceTangle n (portWord c)) : L T ∈ V := by
  obtain ⟨v, f⟩ := T
  induction hv : v.length using Nat.strong_induction_on generalizing v with
  | _ m ih =>
    subst hv
    obtain ⟨k, s, rfl⟩ | ⟨v₁, s, v₂, rfl⟩ := exists_eq_replicate_or_neighbours v
    · exact h k s f
    · rw [hL.sinkSource]
      exact V.sum_mem fun σ _ => V.smul_mem _ (ih _ (by simp) _ _ rfl)

/-- The word at the sides of a face, for sides with one direction each. -/
theorem portWord_eq_replicate (hc : ∀ i, c i = List.replicate (a i) (d i)) :
    portWord c = List.replicate (a 0) (!(d 0)) ++ List.replicate (a 1) (!(d 1)) ++
      List.replicate (a 2) (!(d 2)) := by
  simp [portWord, hc]

/-- The places in one side, for three sides. -/
theorem inSide_iff {i : ℕ} : InSide c i ↔ i + 2 ≤ (c 0).length ∨
    (c 0).length ≤ i ∧ i + 2 ≤ (c 0).length + (c 1).length ∨
      (c 0).length + (c 1).length ≤ i ∧ i + 2 ≤ (c 0).length + (c 1).length + (c 2).length := by
  have h₀ : Finset.Iio (0 : Fin 3) = ∅ := by decide
  have h₁ : Finset.Iio (1 : Fin 3) = {0} := by decide
  have h₂ : Finset.Iio (2 : Fin 3) = {0, 1} := by decide
  have h₃ : Finset.Iic (0 : Fin 3) = {0} := by decide
  have h₄ : Finset.Iic (1 : Fin 3) = {0, 1} := by decide
  have h₅ : Finset.Iic (2 : Fin 3) = Finset.univ := by decide
  simp [InSide, Fin.exists_fin_succ, h₀, h₁, h₂, h₃, h₄, h₅, Fin.sum_univ_three]

/-- A function of the tangle over a face has its values in a submodule that contains its values for
the tangles of one kind, if the ends of each sign are suitably placed. -/
theorem IsFaceFunctional.mem_of_isParted (hL : IsFaceFunctional p c L) {m₁' c₁' m₂' c₂' b : ℕ}
    (h : IsParted c z m₁ c₁ m₂ c₂) (h' : IsParted c (!z) m₁' c₁' m₂' c₂')
    (hz : HasZSides c m₁ c₁ m₂ b) (hz' : HasZSides c m₁' c₁' m₂' (m₁' + m₂'))
    (hy : HasOneSide c m₁ c₁ m₂ c₂) (hb : b ≤ m₁ + m₂) {V : Submodule R Q}
    (hV : ∀ k (hk : m₁ + m₂ = c₁ + c₂ + 2 * k), k ≤ b → b + k ≤ m₁ + m₂ →
      L (partedTangle h b k hk) ∈ V) (T : FaceTangle 2 (portWord c)) : L T ∈ V := by
  refine hL.mem_of_replicate (fun k s f => ?_) T
  have h₀ (k f) : L ⟨List.replicate k (!z), f⟩ ∈ V := by
    by_cases hk : m₁ + m₂ = c₁ + c₂ + 2 * k ∧ k ≤ b ∧ b + k ≤ m₁ + m₂
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (hV k hk.1 hk.2.1 hk.2.2))
        (hL.mem_span_partedTangle h hz hy hb hk.1 f)
    · rw [hL.eq_zero_of_isParted h hz hb hk f]
      exact V.zero_mem
  obtain rfl | rfl : s = (!z) ∨ s = !!z := by cases s <;> cases z <;> simp
  · exact h₀ k f
  · obtain _ | k := k
    · exact h₀ 0 f
    · rw [hL.eq_zero_of_isParted h' hz' le_rfl (by omega) f]
      exact V.zero_mem

/-- The signs at the sides of a face whose first side has the other direction. -/
theorem isParted_first (hc : ∀ i, c i = List.replicate (a i) (d i)) (hd : ∃ i j, d i ≠ d j)
    (h : d 1 = d 2) : IsParted c (!(d 1)) 0 (a 0) (a 1 + a 2) 0 ∧
      IsParted c (!!(d 1)) (a 0) (a 1 + a 2) 0 0 := by
  have h₀ : d 0 = !(d 1) := by
    clear hc
    revert d
    decide
  simp [IsParted, portWord_eq_replicate hc, h₀, ← h]

/-- The signs at the sides of a face whose middle side has the other direction. -/
theorem isParted_middle (hc : ∀ i, c i = List.replicate (a i) (d i)) (h : d 1 ≠ d 2)
    (h' : d 0 = d 2) : IsParted c (!(d 0)) (a 0) (a 1) (a 2) 0 ∧
      IsParted c (!!(d 0)) 0 (a 0) (a 1) (a 2) := by
  have h₁ : d 1 = !(d 0) := by rw [h']; exact Bool.eq_not_of_ne h
  simp [IsParted, portWord_eq_replicate hc, h₁, ← h']

/-- The signs at the sides of a face whose last side has the other direction. -/
theorem isParted_last (hc : ∀ i, c i = List.replicate (a i) (d i)) (h : d 1 ≠ d 2)
    (h' : d 0 ≠ d 2) : IsParted c (!(d 0)) (a 0 + a 1) (a 2) 0 0 ∧
      IsParted c (!!(d 0)) 0 (a 0 + a 1) (a 2) 0 := by
  have h₁ : d 2 = !(d 0) := (Bool.eq_not_of_ne h'.symm)
  have h₂ : d 1 = d 0 := by
    rw [Bool.eq_not_of_ne h, Bool.eq_not_of_ne h']
  simp [IsParted, portWord_eq_replicate hc, h₁, h₂]

/-- The tangles over a face for directions of its sides that are not all equal, given by the numbers
of connections between the sides. -/
def standardTangleTwo (hc : ∀ i, c i = List.replicate (a i) (d i)) (hd : ∃ i j, d i ≠ d j)
    (m : {m : Fin 3 → ℕ // ∀ k, a k = m k + m (k + 1)}) : FaceTangle 2 (portWord c) :=
  have h₀ : a 0 = m.1 0 + m.1 1 := m.2 0
  have h₁ : a 1 = m.1 1 + m.1 2 := m.2 1
  have h₂ : a 2 = m.1 2 + m.1 0 := m.2 2
  if h : d 1 = d 2 then partedTangle (isParted_first hc hd h).1 (a 1) (m.1 2) (by omega)
  else if h' : d 0 = d 2 then partedTangle (isParted_middle hc h h').1 (a 0) (m.1 0) (by omega)
  else partedTangle (isParted_last hc h h').1 (a 0) (m.1 1) (by omega)

/-- **Tangles over a face, for vertices with two edges.** The values of a function of the tangle
over a face whose sides have one direction each, not all equal, are combinations of its values for
the standard tangles. -/
theorem IsFaceFunctional.mem_span_standardTangleTwo (hL : IsFaceFunctional p c L)
    (hc : ∀ i, c i = List.replicate (a i) (d i)) (hd : ∃ i j, d i ≠ d j)
    (T : FaceTangle 2 (portWord c)) : L T ∈ Submodule.span R
      (Set.range fun m : {m : Fin 3 → ℕ // ∀ k, a k = m k + m (k + 1)} =>
        L (standardTangleTwo hc hd m)) := by
  have ha (i : Fin 3) : (c i).length = a i := by simp [hc]
  have hm (m : Fin 3 → ℕ) (h₀ : a 0 = m 0 + m 1) (h₁ : a 1 = m 1 + m 2) (h₂ : a 2 = m 2 + m 0) :
      ∀ k, a k = m k + m (k + 1) :=
    Fin.forall_fin_succ.mpr ⟨h₀, Fin.forall_fin_succ.mpr ⟨h₁, Fin.forall_fin_one.mpr h₂⟩⟩
  have hs {i j : ℕ} {P P' : Prop} (h : (P ∧ (i + 2 ≤ a 0 ∨ a 0 ≤ i ∧ i + 2 ≤ a 0 + a 1 ∨
      a 0 + a 1 ≤ i ∧ i + 2 ≤ a 0 + a 1 + a 2) ∨ P' ∧ (j + 2 ≤ a 0 ∨ a 0 ≤ j ∧ j + 2 ≤ a 0 + a 1 ∨
      a 0 + a 1 ≤ j ∧ j + 2 ≤ a 0 + a 1 + a 2))) : P ∧ InSide c i ∨ P' ∧ InSide c j := by
    simpa only [inSide_iff, ha] using h
  by_cases h : d 1 = d 2
  · refine hL.mem_of_isParted (isParted_first hc hd h).1 (isParted_first hc hd h).2 (b := a 1)
      (fun i _ _ => hs (by omega)) (fun i _ _ => hs (by omega)) (fun i _ => hs (by omega))
        (by omega) (fun k hk hk₁ hk₂ => ?_) T
    refine Submodule.subset_span ⟨⟨_, hm ![a 2 - k, a 1 - k, k]
      (show a 0 = a 2 - k + (a 1 - k) by omega) (show a 1 = a 1 - k + k by omega)
        (show a 2 = k + (a 2 - k) by omega)⟩, ?_⟩
    simp only [standardTangleTwo, dif_pos h]
    rfl
  · by_cases h' : d 0 = d 2
    · refine hL.mem_of_isParted (isParted_middle hc h h').1 (isParted_middle hc h h').2 (b := a 0)
        (fun i _ _ => hs (by omega)) (fun i _ _ => hs (by omega)) (fun i _ => hs (by omega))
          (by omega) (fun k hk hk₁ hk₂ => ?_) T
      refine Submodule.subset_span ⟨⟨_, hm ![k, a 0 - k, a 2 - k]
        (show a 0 = k + (a 0 - k) by omega) (show a 1 = a 0 - k + (a 2 - k) by omega)
          (show a 2 = a 2 - k + k by omega)⟩, ?_⟩
      simp only [standardTangleTwo, dif_neg h, dif_pos h']
      rfl
    · refine hL.mem_of_isParted (isParted_last hc h h').1 (isParted_last hc h h').2 (b := a 0)
        (fun i _ _ => hs (by omega)) (fun i _ _ => hs (by omega)) (fun i _ => hs (by omega))
          (by omega) (fun k hk hk₁ hk₂ => ?_) T
      refine Submodule.subset_span ⟨⟨_, hm ![a 0 - k, k, a 1 - k]
        (show a 0 = a 0 - k + k by omega) (show a 1 = k + (a 1 - k) by omega)
          (show a 2 = a 1 - k + (a 0 - k) by omega)⟩, ?_⟩
      simp only [standardTangleTwo, dif_neg h, dif_neg h']
      rfl

end FurtherTheorems.SLnInjective
