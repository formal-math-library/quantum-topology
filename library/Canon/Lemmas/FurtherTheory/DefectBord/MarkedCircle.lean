/-
Circles of the plain line.
-/
import Canon.Lemmas.FurtherTheory.DefectBord.ClosedManifold
import Canon.Lemmas.FurtherTheory.DefectBord.PlainLine
import Canon.Lemmas.DefectTQFT.Bord.Examples.Circle
import Canon.Lemmas.DefectTQFT.Bord.IsoCofaces

/-!
# Circles with at most one point on them

* `DefectTQFT.FurtherTheory.circleWith m`: the circle of three edges, with a point stratum of the
  sign `ε` at `0` for `m = some ε`, and with none for `m = none`.
* `DefectTQFT.FurtherTheory.equivalent_circleWith_iff`: these are pairwise not homeomorphic.
-/

noncomputable section

open Finset

namespace DefectTQFT.FurtherTheory

open StratifiedComplex Witness

/-- The labels of the circle. -/
def circleWithLabel (m : Option ℤˣ) (u : Finset ℕ) : Option (Σ i, plainLine.Label i) :=
  if u ∈ circleFaces then some (if m.isSome ∧ u = {0} then marked else interval) else none

/-- The circle `0 → 1 → 2 → 0`, with the point stratum `m` at `0` if there is one. -/
def circleWith (m : Option ℤˣ) : StratifiedComplex plainLine.Label 0 where
  label := circleWithLabel m
  label_empty := if_neg (by decide)
  finite_faces := circleFaces.finite_toSet.subset fun u hu => by
    by_contra h
    simp only [Set.mem_ofPred_eq, circleWithLabel] at hu
    rw [if_neg (mt mem_coe.2 h)] at hu
    simp at hu
  isSome_of_subset s t hs hts ht := by
    have key : ∀ s ∈ circleFaces, ∀ t ∈ s.powerset, t.Nonempty → t ∈ circleFaces := by decide
    by_cases h : s ∈ circleFaces
    · simp [circleWithLabel, key s h t (mem_powerset.2 hts) ht]
    · simp [circleWithLabel, h] at hs
  card_le s x hx := by
    have key : ∀ s ∈ circleFaces, s.card ≤ 2 := by decide
    simp only [circleWithLabel] at hx
    split_ifs at hx with h h0 <;> obtain rfl := Option.some_inj.1 hx
    · simp [h0.2]
    · simpa using key s h
  orient := topOrient (circleWithLabel m) 0 fun u =>
    if u = {0} then m.getD 1 else circleSign u
  orient_eq_one := topOrient_eq_one _ _ _

/-- Two edges meet head to tail at every vertex of the circle. -/
theorem hasTwoPoints_link_circleWith (m : Option ℤˣ) {v : ℕ}
    (hv : v ∈ (circleWith m).vertices) :
    ((circleWith m).link v).HasTwoPoints interval := by
  have hv3 : v < 3 := by
    have key : ∀ u ∈ circleFaces, ∀ w ∈ u, w < 3 := by decide
    have hf : ({v} : Finset ℕ) ∈ circleFaces := by
      by_contra h
      exact absurd (show ((circleWith m).label {v}).isSome from hv)
        (by simp [circleWith, circleWithLabel, h])
    exact key _ hf v (mem_singleton_self v)
  have hedge : ∀ a < 3, ∀ b < 3, a ≠ b → (insert a ({b} : Finset ℕ) ∈ circleFaces ∧
      circleSign (insert a {b}) * shuffleSign {b} {a} =
        if b = (a + 1) % 3 then -1 else 1) := by decide
  have hne : ∀ a < 3, ∀ b < 3, a ≠ b → insert a ({b} : Finset ℕ) ≠ {0} := by decide
  have hlab : ∀ b < 3, b ≠ v → (circleWith m).label (insert v {b}) = some interval := fun b hb h =>
    (if_pos (hedge v hv3 b hb (Ne.symm h)).1).trans
      (congrArg some (if_neg fun h' => hne v hv3 b hb (Ne.symm h) h'.2))
  have hlink : ∀ b < 3, b ≠ v → ((circleWith m).link v).label {b} = some interval ∧
      ((circleWith m).link v).orient {b} = if b = (v + 1) % 3 then -1 else 1 := fun b hb h => by
    have hl : ((circleWith m).link v).label {b} = some interval := by
      change (if v ∈ ({b} : Finset ℕ) ∨ ({b} : Finset ℕ) = ∅ then none
        else (circleWith m).label (insert v {b})) = _
      rw [if_neg (by simp [Ne.symm h]), hlab b hb h]
    have htop : (circleWith m).IsTop (insert v {b}) := ⟨interval, hlab b hb h, by
      rw [card_insert_of_notMem (by simpa using Ne.symm h), card_singleton]; rfl⟩
    refine ⟨hl, ?_⟩
    rw [orient_link (index_eq_last hl).2,
      show (circleWith m).orient (insert v {b}) = circleSign (insert v {b}) from
        (if_pos htop).trans (if_neg (hne v hv3 b hb (Ne.symm h))),
      (hedge v hv3 b hb (Ne.symm h)).2]
  refine ⟨(v + 1) % 3, (v + 2) % 3, by omega, fun d => ⟨fun hd => ?_, ?_⟩, ?_⟩
  · have key : ∀ u ∈ circleFaces, ∀ w ∈ u, w < 3 := by decide
    obtain ⟨h1, -, h⟩ := mem_faces_link.1 (show ({d} : Finset ℕ) ∈ ((circleWith m).link v).faces by
      rw [mem_faces, hd]; rfl)
    have hf : insert v ({d} : Finset ℕ) ∈ circleFaces := by
      by_contra h'
      exact absurd (mem_faces.1 h) (by simp [circleWith, circleWithLabel, h'])
    have h2 := key _ hf d (mem_insert_of_mem (mem_singleton_self d))
    have h3 : v ≠ d := fun e => h1 (mem_singleton.2 e)
    omega
  · rintro (rfl | rfl) <;> exact (hlink _ (by omega) (by omega)).1
  · rw [(hlink _ (by omega) (by omega)).2, (hlink _ (by omega) (by omega)).2, if_neg (by omega),
      if_pos rfl, neg_neg]

/-- The circle as a closed decorated manifold. -/
def circleClosed (m : Option ℤˣ) : ClosedDecorated plainLine :=
  ⟨circleWith m, fun _ hv => isModelledAt_plainLine_iff.2 ⟨hv, hasTwoPoints_link_circleWith m hv⟩⟩

/-- The three circles are told apart by their point strata and signs. -/
theorem equivalent_circleWith_iff {m m' : Option ℤˣ} :
    StratifiedComplex.Equivalent (circleWith m) (circleWith m') ↔ m = m' := by
  refine ⟨fun ⟨e⟩ => ?_, fun h => h ▸ equivalence_equivalent.refl _⟩
  have hlab : ∀ (k : Option ℤˣ) a,
      (circleWith k).label {a} = some marked ↔ k.isSome ∧ a = 0 := fun k a => by
    change circleWithLabel k {a} = _ ↔ _
    unfold circleWithLabel
    split_ifs with h h0
    · simpa [singleton_inj] using h0
    · simp only [Option.some_inj]
      exact iff_of_false (fun e => absurd (congrArg (fun z => (z.1 : ℕ)) e) (by simp))
        fun h' => h0 ⟨h'.1, singleton_inj.2 h'.2⟩
    · refine iff_of_false (by simp) fun h' => h ?_
      rw [h'.2]
      decide
  have hor : ∀ ε, (circleWith (some ε)).orient {0} = ε := fun ε => by
    simp only [circleWith, topOrient]
    rw [if_pos]
    · simp
    · exact ⟨marked, (hlab (some ε) 0).2 ⟨rfl, rfl⟩, rfl⟩
  obtain ⟨φ, hl, -, hsurj, ho⟩ := e.exists_point_map (x := marked) rfl
  cases m with
  | none =>
    cases m' with
    | none => rfl
    | some ε =>
      obtain ⟨a, ha, -⟩ := hsurj 0 ((hlab _ 0).2 ⟨rfl, rfl⟩)
      exact absurd ((hlab _ a).1 ha).1 (by simp)
  | some ε =>
    have h0 := (hlab (some ε) 0).2 ⟨rfl, rfl⟩
    have h := (hlab _ _).1 (hl 0 h0)
    cases m' with
    | none => simp at h
    | some ε' =>
      have := ho 0 h0
      rw [h.2, hor, hor] at this
      rw [this]

end DefectTQFT.FurtherTheory

end
