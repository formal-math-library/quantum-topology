/-
Functions of two vertices that have the values of a simplicial 1-cocycle on the edges.
-/
import Canon.Published2.SimplicialCocycle

/-!
# Simplicial cocycles as functions of two vertices

A 1-cocycle on a simplicial complex is determined by its values on the edges.  These may be given by
any function of two vertices that multiplies on the vertices of each simplex.

## Main results

* `Published2.SimplicialCocycle.mul_apply`: the values multiply on the vertices of a simplex.
* `Published2.SimplicialCocycle.existsUnique_iff`: the functions that give a cocycle.
* `Published2.SimplicialCocycle.existsUnique_iff_of_lt`: for ordered vertices, the functions on the
  increasing edges that give a cocycle.
-/

namespace Published2.SimplicialCocycle

variable {ι : Type*} [DecidableEq ι] {K : AbstractSimplicialComplex ι} {G : Type*} [Group G]

/-- The values of a cocycle multiply on the vertices of a simplex. -/
theorem mul_apply (c : SimplicialCocycle K G) {s : Finset ι} (hs : s ∈ K) {i j k : ι} (hi : i ∈ s)
    (hj : j ∈ s) (hk : k ∈ s) : c i j * c j k = c i k := by
  have h : ({i, j, k} : Finset ι) ∈ K := (K.isRelLowerSet_faces hs).2
    (by simp [Finset.insert_subset_iff, hi, hj, hk]) (Finset.insert_nonempty _ _)
  exact (mul_eq_one_iff_eq_inv.1 (c.isFlat i j k h)).trans (c.map_swap k i).symm

/-- A function `z` of two vertices has on the edges the values of a 1-cocycle, and then of exactly
one, if and only if it multiplies on the vertices of every simplex. -/
theorem existsUnique_iff {z : ι → ι → G} :
    (∃! c : SimplicialCocycle K G, ∀ i j, {i, j} ∈ K → c i j = z i j) ↔
      ∀ s ∈ K, ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, z i j * z j k = z i k := by
  classical
  have pair {s : Finset ι} (hs : s ∈ K) {i j : ι} (hi : i ∈ s) (hj : j ∈ s) : {i, j} ∈ K :=
    (K.isRelLowerSet_faces hs).2 (by simp [Finset.insert_subset_iff, hi, hj])
      (Finset.insert_nonempty _ _)
  constructor
  · rintro ⟨c, hc, -⟩ s hs i hi j hj k hk
    rw [← hc i j (pair hs hi hj), ← hc j k (pair hs hj hk), ← hc i k (pair hs hi hk)]
    exact c.mul_apply hs hi hj hk
  · intro h
    have hself (i : ι) : z i i = 1 :=
      mul_eq_left.1 (h {i} (K.singleton_mem i) i (by simp) i (by simp) i (by simp))
    let g : K.LatticeGaugeField G :=
      { toFun := fun i j => if {i, j} ∈ K then z i j else 1
        map_self := fun i => by rw [hself, ite_self]
        map_swap := fun i j => by
          rw [Finset.pair_comm j i]
          split_ifs with hK
          · exact eq_inv_of_mul_eq_one_right
              ((h _ hK i (by simp) j (by simp) i (by simp)).trans (hself i))
          · exact inv_one.symm
        map_of_notMem := fun i j hK => if_neg hK }
    have hg {i j : ι} (hK : {i, j} ∈ K) : g i j = z i j := if_pos hK
    refine ⟨⟨g, fun i j k hK => ?_⟩, fun i j => hg, fun c hc => ?_⟩
    · change g i j * g j k * g k i = 1
      rw [hg (pair hK (by simp) (by simp)), hg (pair hK (by simp) (by simp)),
        hg (pair hK (by simp) (by simp)), h _ hK i (by simp) j (by simp) k (by simp),
        h _ hK i (by simp) k (by simp) i (by simp), hself]
    · ext i j
      by_cases hK : {i, j} ∈ K
      · exact (hc i j hK).trans (hg hK).symm
      · exact (c.map_of_notMem i j hK).trans (g.map_of_notMem i j hK).symm

/-- For ordered vertices, a function `σ` of two vertices has on the increasing edges the values of a
1-cocycle, and then of exactly one, if and only if it multiplies on the increasing triangles. -/
theorem existsUnique_iff_of_lt {ι : Type*} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
    {σ : ι → ι → G} :
    (∃! c : SimplicialCocycle K G, ∀ i j, i < j → {i, j} ∈ K → c i j = σ i j) ↔
      ∀ i j k, i < j → j < k → {i, j, k} ∈ K → σ i j * σ j k = σ i k := by
  constructor
  · rintro ⟨c, hc, -⟩ i j k hij hjk hK
    have pair {a b : ι} (ha : a ∈ ({i, j, k} : Finset ι)) (hb : b ∈ ({i, j, k} : Finset ι)) :
        {a, b} ∈ K := (K.isRelLowerSet_faces hK).2
      (Finset.insert_subset ha (Finset.singleton_subset_iff.2 hb)) (Finset.insert_nonempty _ _)
    rw [← hc i j hij (pair (by simp) (by simp)), ← hc j k hjk (pair (by simp) (by simp)),
      ← hc i k (hij.trans hjk) (pair (by simp) (by simp))]
    exact c.mul_apply hK (by simp) (by simp) (by simp)
  · intro h
    have key {s : Finset ι} (hs : s ∈ K) {a b c : ι} (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s)
        (hab : a < b) (hbc : b < c) : σ a b * σ b c = σ a c :=
      h a b c hab hbc ((K.isRelLowerSet_faces hs).2
        (by simp [Finset.insert_subset_iff, ha, hb, hc]) (by simp))
    refine (existsUnique_congr fun c => ⟨fun hc i j hK => ?_, fun hc i j hij hK => ?_⟩).2
      (existsUnique_iff (z := fun i j => if i < j then σ i j else if j < i then (σ j i)⁻¹ else 1).2
        fun s hs a ha b hb c hc => ?_)
    · rcases lt_trichotomy i j with hij | rfl | hij
      · rw [if_pos hij, hc i j hij hK]
      · simpa using c.map_self i
      · rw [if_neg hij.not_gt, if_pos hij, ← hc j i hij (Finset.pair_comm i j ▸ hK)]
        exact c.map_swap j i
    · exact (hc i j hK).trans (if_pos hij)
    · rcases lt_trichotomy a b with hab | rfl | hab
      · rcases lt_trichotomy b c with hbc | rfl | hbc
        · simp [hab, hbc, hab.trans hbc, key hs ha hb hc]
        · simp [hab]
        · rcases lt_trichotomy a c with hac | rfl | hac
          · simp [hab, hbc, hac, hbc.not_gt, ← key hs ha hc hb hac hbc]
          · simp [hab, hab.not_gt]
          · simp [hab, hbc, hac, hbc.not_gt, hac.not_gt, ← key hs hc ha hb hac hab]
      · simp
      · rcases lt_trichotomy b c with hbc | rfl | hbc
        · rcases lt_trichotomy a c with hac | rfl | hac
          · simp [hab, hbc, hac, hab.not_gt, ← key hs hb ha hc hab hac]
          · simp [hab, hab.not_gt]
          · simp [hab, hbc, hac, hab.not_gt, hac.not_gt, ← key hs hb hc ha hbc hac]
        · simp [hab, hab.not_gt]
        · simp [hab, hbc, hbc.trans hab, hab.not_gt, hbc.not_gt, (hbc.trans hab).not_gt,
            ← key hs hc hb ha hbc hab]

end Published2.SimplicialCocycle
