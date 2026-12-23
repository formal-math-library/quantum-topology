/-
The collapse of a handle onto its attaching region and core.
-/
import Canon.Lemmas.HandleCalculus.Collapse.Trail
import Canon.Lemmas.Topology.PiecewiseLinear.PolytopeCut
import Canon.Topology.PiecewiseLinear.HandleDecomposition

/-!
# The cube of a handle

The cube `[-1, 1]ⁿ` collapses onto the union of its attaching region of index `i` and the core
`[-1, 1]ⁱ × 0`, one coordinate at a time, each half of a slab by a staircase.

* `HandleCalculus.slab`: the points of the cube whose coordinates from `j` on vanish.
* `HandleCalculus.polyhedronCollapses_cube`: the collapse.
* `HandleCalculus.exists_slab_triangulation`, `HandleCalculus.exists_sphere_triangulation`: the
  core has dimension at most `i` and its part in the attaching region at most `i - 1`.
-/

open Set Geometry Geometry.SimplicialComplex

namespace HandleCalculus

section Unions

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Finitely many finite complexes with a bound on the numbers of vertices of their faces have a
triangulation of their union with the same bound. -/
theorem exists_biUnion_triangulation_card_le {ι : Type*} (s : Finset ι) (P : ι → Set E) {n : ℕ}
    (h : ∀ i ∈ s, ∃ T : SimplicialComplex ℝ E, T.faces.Finite ∧ T.space = P i ∧
      ∀ c ∈ T.faces, c.card ≤ n) :
    ∃ T : SimplicialComplex ℝ E, T.faces.Finite ∧ T.space = ⋃ i ∈ s, P i ∧
      ∀ c ∈ T.faces, c.card ≤ n := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨⊥, by simp [faces_bot], by simp [space_bot], fun c hc => absurd hc (Set.notMem_empty c)⟩
  | @insert a s ha ih =>
    obtain ⟨T₁, hT₁, hsp₁, hc₁⟩ := h a (Finset.mem_insert_self a s)
    obtain ⟨T₂, hT₂, hsp₂, hc₂⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    obtain ⟨T, hT, hsp, hc⟩ := exists_union_triangulation_card_le hT₁ hT₂ hc₁ hc₂
    exact ⟨T, hT, by rw [hsp, hsp₁, hsp₂, Finset.set_biUnion_insert], hc⟩

end Unions

variable {n : ℕ}

/-- The points of the cube `[-1, 1]ⁿ` whose coordinates from `j` on vanish. -/
def slab (n j : ℕ) : Set (Fin n → ℝ) :=
  {p ∈ Icc (-1 : Fin n → ℝ) 1 | ∀ k : Fin n, j ≤ k → p k = 0}

/-- The last slab is the cube. -/
theorem slab_self : slab n n = Icc (-1 : Fin n → ℝ) 1 := by
  ext p
  exact ⟨fun h => h.1, fun h => ⟨h, fun k hk => absurd k.2 (not_lt.2 hk)⟩⟩

/-- A box whose points agree with `c` outside `F` has a triangulation with at most one more
vertex in each face than `F` has elements. -/
theorem exists_box_triangulation (a b : Fin n → ℝ) (F : Finset (Fin n)) (c : Fin n → ℝ)
    (hc : ∀ p ∈ Icc a b, ∀ l ∉ F, p l = c l) :
    ∃ T : SimplicialComplex ℝ (Fin n → ℝ), T.faces.Finite ∧ T.space = Icc a b ∧
      ∀ s ∈ T.faces, s.card ≤ F.card + 1 := by
  classical
  obtain ⟨T, hT, hsp, -⟩ := exists_space_eq_Icc a b (L := ∅) finite_empty
  refine ⟨T, hT, hsp, fun s hs => ?_⟩
  refine ((T.indep hs).card_le_card_of_subset_affineSpan
    (t := insert c (F.image fun l => c + Pi.single l 1)) ?_).trans
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_image_le))
  intro p hp
  have hp' : p ∈ Icc a b := hsp ▸ T.subset_space hs hp
  set A := affineSpan ℝ
    ((insert c (F.image fun l => c + Pi.single l 1) : Finset (Fin n → ℝ)) : Set (Fin n → ℝ))
  have hcA : c ∈ A := subset_affineSpan ℝ _ (Finset.mem_coe.2 (Finset.mem_insert_self _ _))
  have hdir : ∀ l ∈ F, (Pi.single l 1 : Fin n → ℝ) ∈ A.direction := fun l hl => by
    have := AffineSubspace.vsub_mem_direction (s := A)
      (subset_affineSpan ℝ _ (Finset.mem_coe.2 (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem (fun l => c + Pi.single l 1) hl)))) hcA
    simpa using this
  have hpe : p = (∑ l ∈ F, (p l - c l) • (Pi.single l 1 : Fin n → ℝ)) + c := by
    funext k
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
    split_ifs with hk
    · ring
    · rw [zero_add, hc p hp' k hk]
  rw [hpe]
  exact AffineSubspace.vadd_mem_of_mem_direction
    (Submodule.sum_mem _ fun l hl => Submodule.smul_mem _ _ (hdir l hl)) hcA

/-- A slab has a triangulation with at most `j + 1` vertices in each face. -/
theorem exists_slab_triangulation (n j : ℕ) :
    ∃ T : SimplicialComplex ℝ (Fin n → ℝ), T.faces.Finite ∧ T.space = slab n j ∧
      ∀ s ∈ T.faces, s.card ≤ j + 1 := by
  classical
  let b : Fin n → ℝ := fun k => if (k : ℕ) < j then 1 else 0
  have heq : Icc (-b) b = slab n j := by
    ext p
    simp only [slab, mem_Icc, Pi.le_def, Pi.neg_apply, mem_ofPred_eq, b]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨⟨fun k => ?_, fun k => ?_⟩, fun k hk => ?_⟩
      · have := h1 k
        split_ifs at this <;> simp only [Pi.one_apply] <;> linarith
      · have := h2 k
        split_ifs at this <;> simp only [Pi.one_apply] <;> linarith
      · have h1k := h1 k
        have h2k := h2 k
        rw [if_neg (not_lt.2 hk)] at h1k h2k
        linarith
    · rintro ⟨⟨h1, h2⟩, h0⟩
      refine ⟨fun k => ?_, fun k => ?_⟩ <;> split_ifs with hk
      · simpa using h1 k
      · simp [h0 k (not_lt.1 hk)]
      · simpa using h2 k
      · simp [h0 k (not_lt.1 hk)]
  obtain ⟨T, hT, hsp, hcard⟩ := exists_box_triangulation (-b) b
    (Finset.univ.filter fun k : Fin n => (k : ℕ) < j) 0 fun p hp l hl => by
      rw [heq] at hp
      exact hp.2 l (by simpa using hl)
  refine ⟨T, hT, hsp.trans heq, fun s hs => (hcard s hs).trans (Nat.succ_le_succ ?_)⟩
  exact (Finset.card_le_card_of_injOn (fun k : Fin n => (k : ℕ))
    (fun k hk => Finset.mem_range.2 (Finset.mem_filter.1 hk).2)
    (Fin.val_injective.injOn)).trans (Finset.card_range j).le

/-- The part of the attaching region in the slab `j ≥ i` has a triangulation with at most `j`
vertices in each face. -/
theorem exists_sphere_triangulation {n i j : ℕ} (hij : i ≤ j) :
    ∃ T : SimplicialComplex ℝ (Fin n → ℝ), T.faces.Finite ∧
      T.space = slab n j ∩ attachingRegion n i ∧ ∀ s ∈ T.faces, s.card ≤ j := by
  classical
  let b : Fin n → ℝ := fun k => if (k : ℕ) < j then 1 else 0
  let I : Finset (Fin n × Bool) := (Finset.univ.filter fun k : Fin n => (k : ℕ) < i) ×ˢ Finset.univ
  let σ : Bool → ℝ := fun s => if s then 1 else -1
  let P : Fin n × Bool → Set (Fin n → ℝ) := fun q =>
    Icc (Function.update (-b) q.1 (σ q.2)) (Function.update b q.1 (σ q.2))
  have hmem : ∀ q ∈ I, ∀ p, p ∈ P q ↔ p ∈ slab n j ∧ p q.1 = σ q.2 := by
    intro q hq p
    have hq' : (q.1 : ℕ) < j :=
      lt_of_lt_of_le (Finset.mem_filter.1 (Finset.mem_product.1 hq).1).2 hij
    have hσ : -1 ≤ σ q.2 ∧ σ q.2 ≤ 1 := by
      simp only [σ]
      split_ifs <;> norm_num
    simp only [P, slab, mem_Icc, Pi.le_def, Function.update_apply, Pi.neg_apply, mem_ofPred_eq, b]
    constructor
    · rintro ⟨h1, h2⟩
      have e : p q.1 = σ q.2 := le_antisymm (by simpa using h2 q.1) (by simpa using h1 q.1)
      refine ⟨⟨⟨fun k => ?_, fun k => ?_⟩, fun k hk => ?_⟩, e⟩
      · have := h1 k
        simp only [Pi.one_apply]
        split_ifs at this <;> linarith
      · have := h2 k
        simp only [Pi.one_apply]
        split_ifs at this <;> linarith
      · have hkq : k ≠ q.1 := fun h => absurd hk (h ▸ not_le.2 hq')
        have h1k := h1 k
        have h2k := h2 k
        rw [if_neg hkq, if_neg (not_lt.2 hk)] at h1k h2k
        linarith
    · rintro ⟨⟨⟨h1, h2⟩, h0⟩, e⟩
      refine ⟨fun k => ?_, fun k => ?_⟩ <;> split_ifs with hkq hk
      · rw [hkq, e]
      · simpa using h1 k
      · simp [h0 k (not_lt.1 hk)]
      · rw [hkq, e]
      · simpa using h2 k
      · simp [h0 k (not_lt.1 hk)]
  obtain ⟨T, hT, hsp, hcard⟩ := exists_biUnion_triangulation_card_le I P (n := j) fun q hq => by
    have hq' : (q.1 : ℕ) < j :=
      lt_of_lt_of_le (Finset.mem_filter.1 (Finset.mem_product.1 hq).1).2 hij
    obtain ⟨T, hT, hsp, hcard⟩ := exists_box_triangulation _ _
      ((Finset.univ.filter fun k : Fin n => (k : ℕ) < j).erase q.1)
      (Function.update 0 q.1 (σ q.2))
      fun p (hp : p ∈ P q) l hl => by
        obtain ⟨hp1, hp2⟩ := (hmem q hq p).1 hp
        by_cases e : l = q.1
        · simp [e, hp2]
        · rw [Function.update_of_ne e, Pi.zero_apply]
          exact hp1.2 l (by simpa [e] using hl)
    refine ⟨T, hT, hsp, fun s hs => (hcard s hs).trans ?_⟩
    rw [Finset.card_erase_add_one (by simpa using hq')]
    exact (Finset.card_le_card_of_injOn (fun k : Fin n => (k : ℕ))
      (fun k hk => Finset.mem_range.2 (Finset.mem_filter.1 hk).2)
      (Fin.val_injective.injOn)).trans (Finset.card_range j).le
  refine ⟨T, hT, hsp.trans (Set.ext fun p => ?_), hcard⟩
  simp only [mem_iUnion, exists_prop]
  constructor
  · rintro ⟨q, hq, hp⟩
    obtain ⟨hp1, hp2⟩ := (hmem q hq p).1 hp
    refine ⟨hp1, hp1.1, q.1, (Finset.mem_filter.1 (Finset.mem_product.1 hq).1).2, ?_⟩
    rw [hp2]
    simp only [σ]
    split_ifs <;> norm_num
  · rintro ⟨hp, -, k, hk, hpk⟩
    rcases abs_choice (p k) with h | h <;> rw [h] at hpk
    · have hI : (k, true) ∈ I := by simp [I, hk]
      exact ⟨_, hI, (hmem _ hI p).2 ⟨hp, by simpa [σ] using hpk⟩⟩
    · have hI : (k, false) ∈ I := by simp [I, hk]
      exact ⟨_, hI, (hmem _ hI p).2 ⟨hp, by simp only [σ, Bool.false_eq_true, if_false]; linarith⟩⟩

/-- The cube collapses onto the union of the attaching region and the core. -/
theorem polyhedronCollapses_cube {n i : ℕ} (hi : i ≤ n) :
    PolyhedronCollapses (Icc (-1 : Fin n → ℝ) 1) (slab n i ∪ attachingRegion n i) := by
  classical
  obtain ⟨TA, hTA, hTAsp, -⟩ := exists_sphere_triangulation (n := n) hi
  have hatt : attachingRegion n i ⊆ Icc (-1 : Fin n → ℝ) 1 := fun p hp => hp.1
  have hTA' : TA.space = attachingRegion n i := by
    rw [hTAsp, slab_self, inter_eq_right.2 hatt]
  -- one coordinate at a time
  have step : ∀ j : ℕ, j < n → i ≤ j → PolyhedronCollapses
      (slab n (j + 1) ∪ attachingRegion n i) (slab n j ∪ attachingRegion n i) := by
    intro j hjn hij
    set J : Fin n := ⟨j, hjn⟩ with hJ
    obtain ⟨T, hT, hTsp, -⟩ := exists_slab_triangulation n j
    obtain ⟨H, A, -, hH, hHsp, -, hA⟩ := exists_adapted_subdivision (fun _ => True)
      (fun _ _ _ _ _ _ _ _ => trivial) T hT trivial (fun _ : Unit => TA) fun _ => hTA
    have hHsp' : H.space = slab n j := hHsp.trans hTsp
    have hKsp : (A ()).space = slab n j ∩ attachingRegion n i := by
      rw [(hA ()).2.1, hTsp, hTA']
    have hcoord : ∀ x ∈ slab n j, ∀ c t : ℝ, ∀ k : Fin n,
        (x + t • (c • (Pi.single J 1 : Fin n → ℝ))) k = if k = J then t * c else x k := by
      intro x hx c t k
      simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
        mul_zero]
      split_ifs with h
      · rw [h, hx.2 J le_rfl]
        simp
      · simp
    have hmove : ∀ c : ℝ, (c = 1 ∨ c = -1) → ∀ x ∈ slab n j, ∀ t ∈ Icc (0 : ℝ) 1,
        x + t • (c • (Pi.single J 1 : Fin n → ℝ)) ∈ slab n (j + 1) ∧
          (x + t • (c • (Pi.single J 1 : Fin n → ℝ)) ∈ attachingRegion n i ↔
            x ∈ attachingRegion n i) := by
      intro c hc x hx t ht
      have htc : -1 ≤ t * c ∧ t * c ≤ 1 := by
        rcases hc with rfl | rfl <;> constructor <;> linarith [ht.1, ht.2]
      have hmem : x + t • (c • (Pi.single J 1 : Fin n → ℝ)) ∈ slab n (j + 1) := by
        refine ⟨⟨fun k => ?_, fun k => ?_⟩, fun k hk => ?_⟩ <;> rw [hcoord x hx c t k] <;>
          split_ifs with h
        · simpa using htc.1
        · exact hx.1.1 k
        · simpa using htc.2
        · exact hx.1.2 k
        · exact absurd hk (by simp [h, hJ])
        · exact hx.2 k (Nat.le_of_succ_le hk)
      have hne : ∀ k : Fin n, (k : ℕ) < i → k ≠ J := fun k hk h => by
        simp [h, hJ] at hk
        omega
      refine ⟨hmem, ⟨fun ⟨_, k, hk, hkx⟩ => ⟨hx.1, k, hk, ?_⟩,
        fun ⟨_, k, hk, hkx⟩ => ⟨hmem.1, k, hk, ?_⟩⟩⟩
      · rwa [hcoord x hx c t k, if_neg (hne k hk)] at hkx
      · rwa [hcoord x hx c t k, if_neg (hne k hk)]
    have hdecomp : ∀ p ∈ slab n (j + 1), ∀ c : ℝ, (c = 1 ∨ c = -1) → 0 ≤ c * p J →
        ∃ x ∈ slab n j, ∃ t ∈ Icc (0 : ℝ) 1, p = x + t • (c • (Pi.single J 1 : Fin n → ℝ)) := by
      intro p hp c hc hcp
      have hx : Function.update p J 0 ∈ slab n j := by
        refine ⟨⟨fun k => ?_, fun k => ?_⟩, fun k hk => ?_⟩ <;> rw [Function.update_apply] <;>
          split_ifs with h
        · simp
        · exact hp.1.1 k
        · simp
        · exact hp.1.2 k
        · rfl
        · refine hp.2 k ?_
          rcases hk.lt_or_eq with h' | h'
          · exact h'
          · exact absurd (Fin.ext h'.symm : k = J) h
      refine ⟨_, hx, c * p J, ⟨hcp, ?_⟩, ?_⟩
      · have h1 := hp.1.1 J
        have h2 := hp.1.2 J
        simp only [Pi.neg_apply, Pi.one_apply] at h1 h2
        rcases hc with rfl | rfl <;> linarith
      · funext k
        rw [hcoord _ hx]
        split_ifs with h
        · rcases hc with rfl | rfl <;> simp [h]
        · rw [Function.update_of_ne h]
    have half : ∀ c : ℝ, (c = 1 ∨ c = -1) → ∃ U B : SimplicialComplex ℝ (Fin n → ℝ),
        U.faces.Finite ∧ B.faces.Finite ∧
        U.space = {p | p ∈ slab n (j + 1) ∧ 0 ≤ c * p J} ∧
        B.space = {p | p ∈ slab n (j + 1) ∧ 0 ≤ c * p J ∧
          (p J = 0 ∨ p ∈ attachingRegion n i)} ∧
        PolyhedronCollapses U.space B.space := by
      intro c hc
      have hcc : c * c = 1 := by rcases hc with rfl | rfl <;> norm_num
      obtain ⟨U, B, hU, hUsp, hBsp, -, -, -, -, hcol⟩ := exists_staircase H (A ()) hH (hA ()).1
        (c • (Pi.single J 1 : Fin n → ℝ)) (fun _ => 0) (fun _ => 1)
        (fun _ _ => ⟨AffineMap.const ℝ _ 0, fun _ _ => rfl⟩)
        (fun _ _ => ⟨AffineMap.const ℝ _ 1, fun _ _ => rfl⟩) (fun _ _ => zero_le_one)
        fun x hx x' hx' t e => by
          rw [hHsp'] at hx hx'
          have := congrFun e J
          rw [hcoord x hx c t J, if_pos rfl, hx'.2 J le_rfl] at this
          exact (mul_eq_zero.1 this).resolve_right fun h => by simp [h] at hcc
      have hJc : ∀ x ∈ slab n j, ∀ t : ℝ,
          c * (x + t • (c • (Pi.single J 1 : Fin n → ℝ))) J = t := fun x hx t => by
        rw [hcoord x hx c t J, if_pos rfl, mul_left_comm, hcc, mul_one]
      refine ⟨U, B, hU, finite_of_reflTransGen hcol hU, ?_, ?_,
        U, B, hU, rfl, rfl, hcol⟩
      · rw [hUsp]
        ext p
        constructor
        · rintro ⟨x, hx, t, ht, rfl⟩
          rw [hHsp'] at hx
          exact ⟨(hmove c hc x hx t ht).1, by rw [hJc x hx]; exact ht.1⟩
        · rintro ⟨hp, hcp⟩
          obtain ⟨x, hx, t, ht, rfl⟩ := hdecomp p hp c hc hcp
          exact ⟨x, hHsp'.symm ▸ hx, t, ht, rfl⟩
      · rw [hBsp]
        ext p
        constructor
        · rintro ⟨x, hx, t, ht, hcase, rfl⟩
          rw [hHsp'] at hx
          refine ⟨(hmove c hc x hx t ht).1, by rw [hJc x hx]; exact ht.1, ?_⟩
          rcases hcase with rfl | hK
          · left
            rw [hcoord x hx, if_pos rfl, zero_mul]
          · exact Or.inr ((hmove c hc x hx t ht).2.2 (hKsp ▸ hK).2)
        · rintro ⟨hp, hcp, hcase⟩
          obtain ⟨x, hx, t, ht, rfl⟩ := hdecomp p hp c hc hcp
          refine ⟨x, hHsp'.symm ▸ hx, t, ht, ?_, rfl⟩
          rcases hcase with h | h
          · rw [hcoord x hx, if_pos rfl, mul_eq_zero] at h
            exact Or.inl (h.resolve_right fun h => by simp [h] at hcc)
          · exact Or.inr (hKsp ▸ ⟨hx, (hmove c hc x hx t ht).2.1 h⟩)
    obtain ⟨U₁, B₁, hU₁, hB₁, hU₁sp, hB₁sp, h₁⟩ := half 1 (Or.inl rfl)
    obtain ⟨U₂, B₂, hU₂, hB₂, hU₂sp, hB₂sp, h₂⟩ := half (-1) (Or.inr rfl)
    have hzero : U₁.space ∩ U₂.space ⊆ {p | p ∈ slab n (j + 1) ∧ p J = 0} := by
      rw [hU₁sp, hU₂sp]
      rintro p ⟨⟨hp, h⟩, -, h'⟩
      exact ⟨hp, by linarith⟩
    have hU : U₁.space ∪ U₂.space = slab n (j + 1) := by
      rw [hU₁sp, hU₂sp]
      ext p
      exact ⟨fun h => h.elim (fun h => h.1) fun h => h.1, fun h => (le_total 0 (p J)).imp
        (fun h' => ⟨h, by linarith⟩) fun h' => ⟨h, by linarith⟩⟩
    have hB : B₁.space ∪ B₂.space = slab n j ∪ (slab n (j + 1) ∩ attachingRegion n i) := by
      rw [hB₁sp, hB₂sp]
      ext p
      constructor
      · rintro (⟨hp, -, h | h⟩ | ⟨hp, -, h | h⟩)
        all_goals first
          | exact Or.inr ⟨hp, h⟩
          | refine Or.inl ⟨hp.1, fun k hk => ?_⟩
            rcases hk.lt_or_eq with h' | h'
            · exact hp.2 k h'
            · rw [show k = J from Fin.ext h'.symm]
              exact h
      · rintro (⟨hp, h0⟩ | ⟨hp, h⟩)
        · refine Or.inl ⟨⟨hp, fun k hk => h0 k (Nat.le_of_succ_le hk)⟩, ?_, Or.inl (h0 J le_rfl)⟩
          rw [h0 J le_rfl, mul_zero]
        · exact (le_total 0 (p J)).imp (fun h' => ⟨hp, by linarith, Or.inr h⟩)
            fun h' => ⟨hp, by linarith, Or.inr h⟩
    have c1 : PolyhedronCollapses (U₁.space ∪ U₂.space) (B₁.space ∪ U₂.space) :=
      polyhedronCollapses_union h₁ U₂ hU₂ fun p hp => by
        obtain ⟨hp', h0⟩ := hzero hp
        rw [hB₁sp]
        exact ⟨hp', by rw [h0, mul_zero], Or.inl h0⟩
    have c2 : PolyhedronCollapses (U₂.space ∪ B₁.space) (B₂.space ∪ B₁.space) :=
      polyhedronCollapses_union h₂ B₁ hB₁ fun p ⟨hp2, hp1⟩ => by
        obtain ⟨hp', h0⟩ := hzero ⟨subset_of_polyhedronCollapses h₁ hp1, hp2⟩
        rw [hB₂sp]
        exact ⟨hp', by rw [h0, mul_zero], Or.inl h0⟩
    rw [union_comm U₂.space, union_comm B₂.space, hB] at c2
    rw [hU] at c1
    have c3 := polyhedronCollapses_union (polyhedronCollapses_trans c1 c2) TA hTA fun p hp =>
      Or.inr ⟨hp.1, hTA' ▸ hp.2⟩
    rwa [hTA', union_assoc, union_eq_self_of_subset_left inter_subset_right] at c3
  obtain ⟨T, hT, hTsp, -⟩ := exists_slab_triangulation n n
  have hbase : PolyhedronCollapses (slab n n ∪ attachingRegion n i)
      (slab n n ∪ attachingRegion n i) := by
    rw [union_eq_self_of_subset_right (slab_self.symm ▸ hatt), ← hTsp]
    exact polyhedronCollapses_refl T hT
  have key : ∀ j (hj : j ≤ n), i ≤ j → PolyhedronCollapses (slab n n ∪ attachingRegion n i)
      (slab n j ∪ attachingRegion n i) := fun j hj => by
    induction hj using Nat.decreasingInduction with
    | self => exact fun _ => hbase
    | of_succ k hk ih =>
      exact fun hik => polyhedronCollapses_trans (ih (Nat.le_succ_of_le hik)) (step k hk hik)
  have := key i hi le_rfl
  rwa [union_eq_self_of_subset_right (slab_self.symm ▸ hatt : attachingRegion n i ⊆ slab n n),
    slab_self] at this

end HandleCalculus
