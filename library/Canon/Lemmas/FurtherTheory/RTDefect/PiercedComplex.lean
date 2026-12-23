/-
Decorated complexes pierced by lines without walls.
-/
import Canon.Lemmas.DefectTQFT.Gray.Realise.VertexModels

/-!
# Complexes pierced by lines

A line without walls in a region pierces every surface in each vertex of this region: the vertex
is put on the line, with either sign, and everything else stays.

## Main definitions and results

* `FurtherTheory.RTDefect.pierce P hv x ε`: the complex with a vertex put on a line.
* `FurtherTheory.RTDefect.exists_lineSphere`: the circle in the region is the one around the line.
* `FurtherTheory.RTDefect.isModelledAt_pierce`: the pierced complex is decorated if the first one
  is.
-/

open Finset
open DefectTQFT DefectTQFT.StratifiedComplex

noncomputable section

universe u

namespace FurtherTheory.RTDefect

variable {D : DefectTQFT.DefectData.{u} 3}

/-- The transverse circle of a line without walls is the plain circle in its region, for either
direction of the line and of the circle. -/
theorem exists_lineSphere (A : AdjacencyReading D) {x : D.Label 1} {r : D.Label 3}
    (hx : A.fold x = .inl r) (o ε : ℤˣ) :
    ∃ S, Class.mk S = D.adjacency 1 x 1 ∧
      Equivalent (joinSphere 2 (⟨3, r⟩ : Σ i, D.Label i) o (empty D.Label 4))
        (joinSphere 2 ⟨1, x⟩ ε S) := by
  obtain ⟨S, hS, a, l, hl, ⟨ψ⟩⟩ := A.line_sphere x
  refine ⟨S, hS, ?_⟩
  obtain ⟨rfl, rfl⟩ : l = [] ∧ r = a := by
    rw [hl] at hx
    split_ifs at hx with h
    exact ⟨h, (Sum.inl.inj hx).symm⟩
  obtain ⟨em, -⟩ := exists_iso_map S (f := (2 * · + 1)) fun a _ b _ h => by simpa using h
  have hmap : Equivalent S (joinSphere 2 ⟨1, x⟩ (-1) S) :=
    (joinSphere_line_eq_map x S).symm ▸ ⟨em⟩
  have hedge : ∀ {R : StratifiedComplex D.Label 2} (C : CyclicOrder R),
      C.IsColoured A.source A.target → (∀ s y, R.label s = some y → y = ⟨3, r⟩) →
        R.label {C.vertex (C.size - 1), C.vertex C.size} = some ⟨3, r⟩ := fun {R} C hC hR => by
    obtain ⟨y, hy⟩ : ∃ y, R.label {C.vertex (C.size - 1), C.vertex (C.size - 1 + 1)} = some y := by
      rcases hC (C.size - 1) with ⟨u, -, h, -⟩ | ⟨y, -, h, -⟩ <;> exact ⟨_, h⟩
    rw [Nat.sub_add_cancel C.size_pos] at hy
    rw [hy, hR _ _ hy]
  have hall : ∀ s y, (joinSphere 2 (⟨3, r⟩ : Σ i, D.Label i) 1 (empty D.Label 4)).label s = some y →
      y = ⟨3, r⟩ := fun s y hy => by
    simp only [joinSphere, joinLabel, StratifiedComplex.empty] at hy
    split_ifs at hy
    exact (Option.some_inj.1 hy).symm
  obtain ⟨C, hc, hw, -⟩ := exists_cyclicOrder_region A.source A.target r
  have h1 : Equivalent (joinSphere 2 (⟨3, r⟩ : Σ i, D.Label i) 1 (empty D.Label 4))
      (joinSphere 2 ⟨1, x⟩ (-1) S) :=
    equivalence_equivalent.trans
      (C.equivalent_of_chart hc ψ (by rw [hw]) fun _ => hedge C hc hall) hmap
  have h2 : Equivalent (joinSphere 2 (⟨3, r⟩ : Σ i, D.Label i) 1 (empty D.Label 4)).reverse
      (joinSphere 2 ⟨1, x⟩ (-1) S) :=
    equivalence_equivalent.trans (C.reverse.equivalent_of_chart (C.isColoured_reverse hc) ψ
      (by rw [C.word_reverse, hw]; rfl) fun _ => hedge C.reverse (C.isColoured_reverse hc) hall)
      hmap
  have hr : ∀ {P Q : StratifiedComplex D.Label 2}, Equivalent P Q →
      Equivalent P.reverse Q.reverse := fun h => h.map Iso.reverse
  rcases Int.units_eq_one_or o with rfl | rfl <;> rcases Int.units_eq_one_or ε with rfl | rfl
  · have := hr h2
    rwa [involutive_reverse, reverse_joinSphere, neg_neg] at this
  · exact h1
  · have := hr h1
    rwa [reverse_joinSphere, reverse_joinSphere, neg_neg] at this
  · rwa [reverse_joinSphere] at h2

/-- The complex with the vertex `v` put on the line `x`, with the sign `ε`. -/
def pierce (P : StratifiedComplex D.Label 1) {v : ℕ} (hv : v ∈ P.vertices) (x : D.Label 1)
    (ε : ℤˣ) : StratifiedComplex D.Label 1 where
  label u := if u = {v} then some ⟨1, x⟩ else P.label u
  label_empty := by rw [if_neg (singleton_ne_empty v).symm, P.label_empty]
  finite_faces := P.finite_faces.subset fun u hu => by
    simp only [Set.mem_ofPred_eq] at hu ⊢
    split_ifs at hu with h
    · exact h ▸ hv
    · exact hu
  isSome_of_subset s t hs hts ht := by
    split_ifs with h
    · rfl
    · refine P.isSome_of_subset ?_ hts ht
      split_ifs at hs with h'
      · exact h' ▸ hv
      · exact hs
  card_le s y hy := by
    split_ifs at hy with h
    · obtain rfl := Option.some_inj.1 hy
      simp [h]
    · exact P.card_le hy
  orient := topOrient (fun u => if u = {v} then some ⟨1, x⟩ else P.label u) 1 fun u =>
    if u = {v} then ε else P.orient u
  orient_eq_one := topOrient_eq_one _ _ _

variable {P : StratifiedComplex D.Label 1} {v : ℕ} (hv : v ∈ P.vertices) (x : D.Label 1) (ε : ℤˣ)

/-- The vertex lies on the line and has its sign. -/
theorem pierce_self :
    (pierce P hv x ε).label {v} = some ⟨1, x⟩ ∧ (pierce P hv x ε).orient {v} = ε :=
  ⟨if_pos rfl, (if_pos ⟨⟨1, x⟩, if_pos rfl, by simp⟩).trans (if_pos rfl)⟩

/-- The other simplices keep their labels and signs. -/
theorem pierce_of_ne {u : Finset ℕ} (hu : u ≠ {v}) :
    (pierce P hv x ε).label u = P.label u ∧ (pierce P hv x ε).orient u = P.orient u := by
  have hl : (pierce P hv x ε).label u = P.label u := if_neg hu
  refine ⟨hl, ?_⟩
  by_cases ht : (pierce P hv x ε).IsTop u
  · exact (if_pos ht).trans (if_neg hu)
  · rw [(pierce P hv x ε).orient_eq_one _ fun y hy hc => ht ⟨y, hy, hc⟩,
      P.orient_eq_one _ fun y hy hc => ht ⟨y, hl.trans hy, hc⟩]

/-- The simplices are the same. -/
theorem faces_pierce : (pierce P hv x ε).faces = P.faces := by
  ext u
  by_cases hu : u = {v}
  · exact iff_of_true (mem_faces.2 (by rw [hu, (pierce_self hv x ε).1]; rfl)) (hu ▸ hv)
  · rw [mem_faces, mem_faces, (pierce_of_ne hv x ε hu).1]

/-- The links are the same. -/
theorem link_pierce (w : ℕ) : (pierce P hv x ε).link w = P.link w := by
  have hne : ∀ u : Finset ℕ, ¬(w ∈ u ∨ u = ∅) → insert w u ≠ {v} := fun u hu h => by
    have h1 := congrArg card h
    rw [card_insert_of_notMem fun h' => hu (.inl h'), card_singleton] at h1
    exact hu (.inr (card_eq_zero.1 (by omega)))
  have hl : ∀ u, ((pierce P hv x ε).link w).label u = (P.link w).label u := fun u => by
    by_cases hu : w ∈ u ∨ u = ∅
    · exact (if_pos hu).trans (if_pos hu).symm
    · exact (if_neg hu).trans ((pierce_of_ne hv x ε (hne u hu)).1.trans (if_neg hu).symm)
  refine StratifiedComplex.ext (funext hl) (funext fun u => ?_)
  by_cases ht : ((pierce P hv x ε).link w).IsTop u
  · obtain ⟨y, hy, hc⟩ := ht
    have hu : ¬(w ∈ u ∨ u = ∅) := fun hu => by
      have := hy.symm.trans (if_pos hu)
      simp at this
    refine (if_pos ⟨y, hy, hc⟩).trans (Eq.trans ?_ (if_pos ⟨y, (hl u).symm.trans hy, hc⟩).symm)
    exact congrArg (· * shuffleSign u {w}) (pierce_of_ne hv x ε (hne u hu)).2
  · rw [StratifiedComplex.orient_eq_one _ u fun y hy hc => ht ⟨y, hy, hc⟩,
      StratifiedComplex.orient_eq_one _ u fun y hy hc => ht ⟨y, (hl u).trans hy, hc⟩]

/-- If the vertex lies in the region of the line, the neighbourhoods of all vertices are again the
prescribed ones. -/
theorem isModelledAt_pierce (A : AdjacencyReading D) {r : D.Label 3} (hx : A.fold x = .inl r)
    (hr : P.label {v} = some ⟨3, r⟩) {w : ℕ} (hw : IsModelledAt D.adjacency P w) :
    IsModelledAt D.adjacency (pierce P hv x ε) w := by
  obtain ⟨y, o, hy, hc, hm⟩ := hw
  by_cases hwv : w = v
  · subst hwv
    obtain rfl : y = ⟨3, r⟩ := Option.some_inj.1 (hy.symm.trans hr)
    rcases hm with ⟨-, -, h⟩ | ⟨i, z, -, -, h, -⟩
    · obtain ⟨T, hT, hT'⟩ := exists_lineSphere A hx o ε
      refine ⟨⟨1, x⟩, ε, (pierce_self hv x ε).1, le_rfl, .inr ⟨1, x, 1, T, rfl, hT, fun _ => ?_,
        fun _ => rfl, fun h0 => absurd h0 (by norm_num), ?_⟩⟩
      · rw [mul_one, (pierce_self hv x ε).2]
      · rw [link_pierce]
        exact equivalence_equivalent.trans h hT'
    · exact absurd (congrArg Sigma.fst h) (Fin.castSucc_lt_last i).ne'
  · have hne : ({w} : Finset ℕ) ≠ {v} := fun h => hwv (singleton_injective h)
    refine ⟨y, o, (pierce_of_ne hv x ε hne).1.trans hy, hc, ?_⟩
    rwa [(pierce_of_ne hv x ε hne).2, link_pierce]

/-- The surface is the same. -/
theorem underlying_pierce : (pierce P hv x ε).underlying = P.underlying := by
  have hl (s : Finset ℕ) : (pierce P hv x ε).underlying.label s = P.underlying.label s := by
    by_cases hs : s = {v}
    · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (mem_faces.1 hv)
      simp only [underlying, hs, (pierce_self hv x ε).1, hy, Option.map_some]
    · simp only [underlying, (pierce_of_ne hv x ε hs).1]
  refine ext_of_isTop hl fun s hs => ?_
  obtain ⟨y, hy, hc⟩ := hs
  have h' := (hl s).symm.trans hy
  obtain ⟨z, -, rfl⟩ := Option.map_eq_some_iff.1 hy
  have hne : s ≠ {v} := fun h => by simp [h] at hc
  exact (if_pos ⟨_, hy, hc⟩).trans ((pierce_of_ne hv x ε hne).2.trans (if_pos ⟨_, h', hc⟩).symm)

end FurtherTheory.RTDefect

end
