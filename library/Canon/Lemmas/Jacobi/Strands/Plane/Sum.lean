/-
The end values of all named diagrams of one degree cancel.
-/
import Canon.Lemmas.Jacobi.Strands.Plane.MergeValue
import Canon.Lemmas.Jacobi.Strands.Plane.IHX
import Canon.Lemmas.Jacobi.Strands.Plane.Reflection
import Canon.Lemmas.Jacobi.Invariance.InsertBlock

/-!
# The ends cancel in the sum over all diagrams

Over the named diagrams with a given number of vertices, weighted by the inverse number of namings,
the blocks at two vertices cancel by IHX, those with a reflection vanish, and those at a vertex and
its leg cancel those at two legs of one line of the diagrams with one leg more by STU.

## Main definitions

* `Jacobi.Strands.legVertexTotal`, `Jacobi.Strands.legPairTotal`: the two sums cancelled by STU.
* `Jacobi.Strands.levelTotal`: the sum of the end values for given numbers of vertices and legs.

## Main results

* `Jacobi.Strands.sum_levelTotal_eq_zero`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set
open scoped Classical

noncomputable section

namespace Jacobi.Strands

open Diagram

/-- The named diagrams. -/
def allDiagrams (t s : ℕ) : Finset (Diagram (Fin t) (Fin s)) :=
  (Set.toFinite (Set.univ : Set (Diagram (Fin t) (Fin s)))).toFinset

@[simp] theorem mem_allDiagrams {t s : ℕ} (D : Diagram (Fin t) (Fin s)) : D ∈ allDiagrams t s := by
  simp [allDiagrams]

/-- A symmetric function, zero on the diagonal, sums to twice its sum over increasing pairs. -/
theorem sum_pairs_eq_two_mul {k : ℕ} (g : Fin k → Fin k → ℝ) (hs : ∀ a b, g a b = g b a)
    (h0 : ∀ a, g a a = 0) :
    ∑ a, ∑ b, g a b = 2 * ∑ q ∈ Finset.univ.filter (fun q : Fin k × Fin k => q.1 < q.2), g q.1 q.2 := by
  rw [two_mul]
  nth_rewrite 2 [Finset.sum_nbij' (t := Finset.univ.filter fun q : Fin k × Fin k => q.2 < q.1)
    Prod.swap Prod.swap (fun q hq => by simpa using hq) (fun q hq => by simpa using hq)
    (g := fun q => g q.1 q.2) (fun q _ => Prod.swap_swap q) (fun q _ => Prod.swap_swap q)
    (fun q _ => hs q.1 q.2)]
  rw [← Finset.sum_union (Finset.disjoint_filter.2 fun q _ h1 h2 => lt_asymm h1 h2),
    ← Finset.univ_product_univ, ← Finset.sum_product']
  refine (Finset.sum_subset (Finset.subset_univ _) fun q _ hq => ?_).symm
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
    and_self, not_or, not_lt] at hq
  rw [show q.1 = q.2 from le_antisymm hq.2 hq.1]
  exact h0 _

variable {t s n : ℕ} (p v w : Feet n) (ψ' : (Fin 2 → ℝ) → ℝ)
  (f : TangleSpace ℝ (fun _ : Fin n => SiteKind.interval) →ₗ[ℝ] ℝ)

/-- The value of a block of a named diagram. -/
def diagramBlock (col : Fin s → Fin n) (D : Diagram (Fin t) (Fin s))
    (S : Finset (Fin t ⊕ Fin s)) : ℝ :=
  blockValue p v w col D (orderWeight D col f) (fun x => ψ' (planeParameter x)) D.edgeTails S

variable {ψ'}

/-- A set that is not the shape of a block has no value. -/
theorem diagramBlock_eq_zero (hfeet : ∀ y, ψ' y ≠ 0 → FeetDistinct p v w y) {col : Fin s → Fin n}
    {D : Diagram (Fin t) (Fin s)} {S : Finset (Fin t ⊕ Fin s)} (h2 : 2 ≤ S.card)
    (hS : ¬IsBlockShape col D S) : diagramBlock p v w ψ' f col D S = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_exists_block p v w col D (orderWeight D col f)
    (fun x => ψ' (planeParameter x)) (Invariance.isEdgeDirection_edgeTails D)
    (fun x hx => hfeet _ hx)] with u hu
  rw [Pi.zero_apply, blockSum, Finset.sum_eq_zero fun c _ => ?_, mul_zero]
  split_ifs with hb
  · by_contra hne
    obtain ⟨S', hS', hb'⟩ := hu c hne
    refine hS ?_
    have key : ∀ {A B : Finset (Fin t ⊕ Fin s)} (x : PlaneCoord t s), 2 ≤ A.card →
        IsBlock p v w col A x → IsBlock p v w col B x → A ⊆ B := fun {A B} x hA2 hA hB a ha => by
      obtain ⟨b, hb, hba⟩ := Finset.exists_mem_ne (show 1 < A.card by omega) a
      rcases (hB a b).1 ((hA a b).2 (Or.inr ⟨ha, hb⟩)) with e | e
      · exact absurd e.symm hba
      · exact e.1
    rwa [Finset.Subset.antisymm (key _ h2 hb hb') (key _ hS'.two_le hb' hb)]
  · rfl

/-- The sum of the values of the blocks at a vertex and its leg. -/
def legVertexValue (col : Fin s → Fin n) (D : Diagram (Fin t) (Fin s)) : ℝ :=
  ∑ a, ∑ l, ∑ i, if D.pair (Sum.inr l) = Sum.inl (a, i) then
    diagramBlock p v w ψ' f col D {Sum.inl a, Sum.inr l} else 0

/-- Half the sum over the ordered pairs of legs on one line. -/
def legPairValue (col : Fin s → Fin n) (D : Diagram (Fin t) (Fin s)) : ℝ :=
  2⁻¹ * ∑ l, ∑ l', if l ≠ l' ∧ col l = col l' then
    diagramBlock p v w ψ' f col D {Sum.inr l, Sum.inr l'} else 0

/-- Half the sum over the ordered pairs of vertices with one edge. -/
def vertexPairValue (col : Fin s → Fin n) (D : Diagram (Fin t) (Fin s)) : ℝ :=
  2⁻¹ * ∑ a, ∑ b, ∑ i, ∑ j, if IsSingleEdge D a b i j then
    diagramBlock p v w ψ' f col D {Sum.inl a, Sum.inl b} else 0

variable {col : Fin s → Fin n} {D : Diagram (Fin t) (Fin s)}

theorem IsSingleEdge.unique {a b : Fin t} {i j i' j' : Fin 3} (h : IsSingleEdge D a b i j)
    (h' : IsSingleEdge D a b i' j') : i' = i ∧ j' = j := by
  have e : i' = i := by_contra fun hne => h.left i' hne (by rw [h'.edge]; simp [vertexOf])
  subst e
  exact ⟨rfl, (Prod.ext_iff.1 (Sum.inl_injective (h'.edge.symm.trans h.edge))).2⟩

theorem IsSingleEdge.symm {a b : Fin t} {i j : Fin 3} (h : IsSingleEdge D a b i j) :
    IsSingleEdge D b a j i where
  ne := h.ne.symm
  edge := by rw [← h.edge, D.pair_pair]
  left y hy := by rw [Finset.pair_comm]; exact h.right y hy
  right x hx := by rw [Finset.pair_comm]; exact h.left x hx

/-- The end value by the three kinds of blocks. -/
theorem endValue_eq_kinds (hψ : Measurable ψ') {M : ℝ} (hM : ∀ y, |ψ' y| ≤ M)
    (hfeet : ∀ y, ψ' y ≠ 0 → FeetDistinct p v w y) (col : Fin s → Fin n)
    (D : Diagram (Fin t) (Fin s)) :
    endValue p v w col D D.edgeTails (orderWeight D col f) (fun x => ψ' (planeParameter x)) =
      vertexPairValue p v w (ψ' := ψ') f col D + legVertexValue p v w (ψ' := ψ') f col D +
        legPairValue p v w (ψ' := ψ') f col D := by
  set B := diagramBlock p v w ψ' f col D with hB
  have hmeas : Measurable fun x : PlaneCoord t s => ψ' (planeParameter x) :=
    hψ.comp (measurable_pi_lambda _ fun k => measurable_pi_apply _)
  have hT := Invariance.isEdgeDirection_edgeTails D
  have hzero : ∀ S : Finset (Fin t ⊕ Fin s), 2 ≤ S.card → ¬IsBlockShape col D S → B S = 0 :=
    fun S => diagramBlock_eq_zero p v w f hfeet
  set P₁ := Finset.univ.filter fun q : Fin t × Fin t => q.1 < q.2 ∧ ∃ i j, IsSingleEdge D q.1 q.2 i j
  set P₂ := Finset.univ.filter fun q : Fin t × Fin s × Fin 3 =>
    D.pair (Sum.inr q.2.1) = Sum.inl (q.1, q.2.2)
  set P₃ := Finset.univ.filter fun q : Fin s × Fin s => q.1 < q.2 ∧ col q.1 = col q.2
  set G₁ := P₁.image fun q => ({Sum.inl q.1, Sum.inl q.2} : Finset (Fin t ⊕ Fin s))
  set G₂ := P₂.image fun q => ({Sum.inl q.1, Sum.inr q.2.1} : Finset (Fin t ⊕ Fin s))
  set G₃ := P₃.image fun q => ({Sum.inr q.1, Sum.inr q.2} : Finset (Fin t ⊕ Fin s))
  have hinj : ∀ {α : Type} [DecidableEq α] {x y x' y' : α},
      ({x, y} : Finset α) = {x', y'} → x = x' ∧ y = y' ∨ x = y' ∧ y = x' := fun {α} _ x y x' y' h => by
    simp only [Finset.ext_iff, Finset.mem_insert, Finset.mem_singleton] at h
    rcases (h x).1 (Or.inl rfl) with rfl | rfl <;> rcases (h y).1 (Or.inr rfl) with rfl | rfl
    · exact Or.inl ⟨rfl, ((h y').2 (Or.inr rfl)).elim Eq.symm Eq.symm⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨((h x').2 (Or.inl rfl)).elim Eq.symm Eq.symm, rfl⟩
  have hcard : ∀ S ∈ G₁ ∪ G₂ ∪ G₃, 2 ≤ S.card := fun S hS => by
    simp only [Finset.mem_union, G₁, G₂, G₃, Finset.mem_image] at hS
    rcases hS with (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩
    · rw [Finset.card_pair (by simpa using ((Finset.mem_filter.1 hq).2.1).ne)]
    · rw [Finset.card_pair (by simp)]
    · rw [Finset.card_pair (by simpa using ((Finset.mem_filter.1 hq).2.1).ne)]
  have hcover : ∑ S ∈ Finset.univ.filter (IsBlockShape col D), B S = ∑ S ∈ G₁ ∪ G₂ ∪ G₃, B S := by
    set U := Finset.univ.filter (IsBlockShape col D) ∪ (G₁ ∪ G₂ ∪ G₃)
    refine (Finset.sum_subset (s₂ := U) Finset.subset_union_left fun S hS hS' => ?_).trans
      (Finset.sum_subset (s₂ := U) Finset.subset_union_right fun S hU hS => ?_).symm
    · rcases Finset.mem_union.1 hS with h | h
      · exact absurd h hS'
      · exact hzero S (hcard S h) fun hs => hS' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hs⟩)
    · by_contra hne
      have hs : IsBlockShape col D S :=
        (Finset.mem_filter.1 ((Finset.mem_union.1 hU).resolve_right hS)).2
      have hloop := pair_vertex_ne hs.not_rigid
      rcases isBlockShape_cases col D hs with ⟨l, l', hne', rfl, -⟩ | ⟨a, l, i, rfl, hp⟩ |
        ⟨a, b, hab, rfl, i, hi, hu⟩ | hR
      · refine hS (Finset.mem_union_right _ (Finset.mem_image.2 ?_))
        have hc : col l = col l' := hs.col_eq l l' (by simp) (by simp)
        rcases lt_or_gt_of_ne hne' with h | h
        · exact ⟨(l, l'), by simp [P₃, h, hc], rfl⟩
        · exact ⟨(l', l), by simp [P₃, h, hc], Finset.pair_comm _ _⟩
      · exact hS (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.2 ⟨(a, l, i), by simp [P₂, hp], rfl⟩)))
      · refine hS (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.2 ?_)))
        obtain ⟨c, j, hj⟩ : ∃ c j, D.pair (Sum.inl (a, i)) = Sum.inl (c, j) := by
          rcases hp : D.pair (Sum.inl (a, i)) with ⟨c, j⟩ | l
          · exact ⟨c, j, rfl⟩
          · rw [hp] at hi; exact absurd hi Sum.inr_ne_inl
        obtain rfl : c = b := by rw [hj] at hi; exact Sum.inl_injective hi
        have hE : IsSingleEdge D a c i j := by
          refine ⟨hab, hj, fun x hx hm => ?_, fun y hy hm => ?_⟩
          · rcases Finset.mem_insert.1 hm with e | e
            · exact hloop _ e
            · exact hx (hu x (Finset.mem_singleton.1 e))
          · rcases Finset.mem_insert.1 hm with e | e
            · rcases hp : D.pair (Sum.inl (c, y)) with ⟨a', x⟩ | l
              · rw [hp] at e
                obtain rfl : a' = a := Sum.inl_injective e
                have hback : D.pair (Sum.inl (a', x)) = Sum.inl (c, y) := by rw [← hp, D.pair_pair]
                obtain rfl : x = i := hu x (show vertexOf (D.pair (Sum.inl (a', x))) = _ by rw [hback]; rfl)
                exact hy (Prod.ext_iff.1 (Sum.inl_injective (hback.symm.trans hj))).2
              · rw [hp] at e; exact Sum.inr_ne_inl e
            · exact hloop _ (Finset.mem_singleton.1 e)
        rcases lt_or_gt_of_ne hab with h | h
        · exact ⟨(a, c), Finset.mem_filter.2 ⟨Finset.mem_univ _, h, i, j, hE⟩, rfl⟩
        · exact ⟨(c, a), Finset.mem_filter.2 ⟨Finset.mem_univ _, h, j, i, hE.symm⟩,
            Finset.pair_comm _ _⟩
      · exact hne (blockValue_eq_zero_of_hasReflection p v w col _ _ hT hs hR)
  have hd₁ : Disjoint G₁ G₂ := Finset.disjoint_left.2 fun S h1 h2 => by
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨r, -, e⟩ := Finset.mem_image.1 h2
    have h := Finset.ext_iff.1 e (Sum.inr r.2.1)
    simp at h
  have hd₂ : Disjoint (G₁ ∪ G₂) G₃ := Finset.disjoint_left.2 fun S h1 h2 => by
    obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 h2
    rcases Finset.mem_union.1 h1 with h1 | h1 <;> obtain ⟨q, -, e⟩ := Finset.mem_image.1 h1 <;>
      have h := Finset.ext_iff.1 e (Sum.inl q.1) <;> simp at h
  rw [endValue_eq_sum_blockValue p v w col D _ _ hT hmeas (fun x => hM _) fun x hx => hfeet _ hx]
  refine hcover.trans ?_
  rw [Finset.sum_union hd₂, Finset.sum_union hd₁, Finset.sum_image, Finset.sum_image, Finset.sum_image]
  · refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · simp only [P₁]
      rw [vertexPairValue, sum_pairs_eq_two_mul, ← mul_assoc, inv_mul_cancel₀ two_ne_zero, one_mul,
        ← Finset.filter_filter, Finset.sum_filter]
      · refine Finset.sum_congr rfl fun q _ => ?_
        split_ifs with h
        · obtain ⟨i, j, h⟩ := h
          rw [Finset.sum_eq_single i (fun x _ hx => Finset.sum_eq_zero fun y _ =>
              if_neg fun h' => hx (h.unique h').1) (by simp),
            Finset.sum_eq_single j (fun y _ hy => if_neg fun h' => hy (h.unique h').2) (by simp),
            if_pos h]
        · exact (Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
            if_neg fun h' => h ⟨i, j, h'⟩).symm
      · intro a b
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.pair_comm]
        exact if_congr ⟨IsSingleEdge.symm, IsSingleEdge.symm⟩ rfl rfl
      · exact fun a => Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
          if_neg fun h => h.ne rfl
    · rw [legVertexValue, Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Fintype.sum_prod_type]
    · simp only [P₃]
      rw [legPairValue, sum_pairs_eq_two_mul, ← mul_assoc, inv_mul_cancel₀ two_ne_zero, one_mul,
        ← Finset.filter_filter, Finset.sum_filter]
      · refine Finset.sum_congr rfl fun q hq => ?_
        have hne : q.1 ≠ q.2 := ((Finset.mem_filter.1 hq).2).ne
        simp [hne, hB]
      · intro a b
        rw [Finset.pair_comm]
        exact if_congr ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩ rfl rfl
      · exact fun a => if_neg fun h => h.1 rfl
  · intro q hq r hr e
    have h1 := ((Finset.mem_filter.1 hq).2).1
    have h2 := ((Finset.mem_filter.1 hr).2).1
    rcases hinj e with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact Prod.ext (Sum.inr_injective e1) (Sum.inr_injective e2)
    · rw [Sum.inr_injective e1, Sum.inr_injective e2] at h1
      exact absurd h1 h2.asymm
  · intro q hq r hr e
    rcases hinj e with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · obtain ⟨a, l, i⟩ := q
      obtain ⟨a', l', i'⟩ := r
      obtain rfl : a = a' := Sum.inl_injective e1
      obtain rfl : l = l' := Sum.inr_injective e2
      have h1 := ((Finset.mem_filter.1 hq).2).symm.trans (Finset.mem_filter.1 hr).2
      simp at h1
      simp [h1]
    · exact absurd e1 Sum.inl_ne_inr
  · intro q hq r hr e
    have h1 := ((Finset.mem_filter.1 hq).2).1
    have h2 := ((Finset.mem_filter.1 hr).2).1
    rcases hinj e with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact Prod.ext (Sum.inl_injective e1) (Sum.inl_injective e2)
    · rw [Sum.inl_injective e1, Sum.inl_injective e2] at h1
      exact absurd h1 h2.asymm

/-- The sum over lines and diagrams of the blocks at one vertex and its leg in given slots. -/
def legVertexTotal (a : Fin t) (l : Fin s) (i : Fin 3) : ℝ :=
  ∑ col : Fin s → Fin n, ∑ D ∈ allDiagrams t s, if D.pair (Sum.inr l) = Sum.inl (a, i) then
    diagramBlock p v w ψ' f col D {Sum.inl a, Sum.inr l} else 0

/-- The sum over lines and diagrams of the blocks at two legs on one line. -/
def legPairTotal (t : ℕ) {s : ℕ} (l l' : Fin s) : ℝ :=
  ∑ col : Fin s → Fin n, if col l = col l' then
    ∑ D ∈ allDiagrams t s, diagramBlock p v w ψ' f col D {Sum.inr l, Sum.inr l'} else 0

/-- **STU**: the blocks at a vertex and its leg are minus those at any two legs. -/
theorem legVertexTotal_eq {t m : ℕ} (a : Fin (t + 1)) (i : Fin 3) (l : Fin (m + 1))
    {l₁ l₂ : Fin (m + 2)} (h : l₁ ≠ l₂) :
    legVertexTotal p v w (ψ' := ψ') f a l i = -legPairTotal p v w (ψ' := ψ') f t l₁ l₂ := by
  rw [legPairTotal, ← Finset.sum_filter, ← Finset.sum_neg_distrib, legVertexTotal]
  refine (Finset.sum_nbij' (fun col => mergeCol l₁ l₂ h l col)
    (fun col x => col (mergedLeg l₁ l₂ h l x)) ?_ ?_ ?_ ?_ fun col hcol => ?_).symm
  · exact fun col _ => Finset.mem_univ _
  · exact fun col _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      simp [mergedLeg_left, mergedLeg_right]⟩
  · intro col hcol
    funext x
    exact mergeCol_mergedLeg l₁ l₂ h l col (Finset.mem_filter.1 hcol).2 x
  · intro col _
    funext x
    simp [mergeCol, mergedLeg_symm]
  · obtain ⟨-, hc⟩ := Finset.mem_filter.1 hcol
    rw [← Finset.sum_neg_distrib, ← Finset.sum_filter]
    refine Finset.sum_bij (fun R _ => mergeDiagram a i l₁ l₂ h l R) (fun R _ => ?_)
      (fun R _ R' _ e => mergeDiagram_injective a i l₁ l₂ h l e) (fun D hD => ?_) fun R _ => ?_
    · exact Finset.mem_filter.2 ⟨mem_allDiagrams _, mergeDiagram_pair_leg a i l₁ l₂ h l R⟩
    · obtain ⟨R, hR⟩ := exists_mergeDiagram_eq a i l₁ l₂ h l (Finset.mem_filter.1 hD).2
      exact ⟨R, mem_allDiagrams R, hR⟩
    · have hT := Invariance.isEdgeDirection_edgeTails R
      rw [diagramBlock, diagramBlock, ← blockValue_tails p v w _ _ _ _
          (Invariance.isEdgeDirection_edgeTails _)
          (isEdgeDirection_mergeTails a i l₁ l₂ h l R hT),
        blockValue_mergeDiagram p v w a i l₁ l₂ h l col hc R R.edgeTails ψ' f hT]

/-- The sum of the end values for given numbers of vertices and legs. -/
def levelTotal (t s : ℕ) : ℝ :=
  ((t.factorial * 6 ^ t * s.factorial : ℕ) : ℝ)⁻¹ * ∑ col : Fin s → Fin n, ∑ D ∈ allDiagrams t s,
    endValue p v w col D D.edgeTails (orderWeight D col f) fun x => ψ' (planeParameter x)

/-- The part of the leg and its vertex. -/
def legVertexLevel (t s : ℕ) : ℝ :=
  ((t.factorial * 6 ^ t * s.factorial : ℕ) : ℝ)⁻¹ *
    ∑ a : Fin t, ∑ l : Fin s, ∑ i : Fin 3, legVertexTotal p v w (ψ' := ψ') f a l i

/-- The part of the pairs of legs. -/
def legPairLevel (t s : ℕ) : ℝ :=
  ((t.factorial * 6 ^ t * s.factorial : ℕ) : ℝ)⁻¹ * (2⁻¹ *
    ∑ l : Fin s, ∑ l' : Fin s, if l ≠ l' then legPairTotal p v w (ψ' := ψ') f t l l' else 0)

/-- After IHX and reflection two parts are left. -/
theorem levelTotal_eq (hψ : Measurable ψ') {M : ℝ} (hM : ∀ y, |ψ' y| ≤ M)
    (hfeet : ∀ y, ψ' y ≠ 0 → FeetDistinct p v w y) (t s : ℕ) :
    levelTotal p v w (ψ' := ψ') f t s =
      legVertexLevel p v w (ψ' := ψ') f t s + legPairLevel p v w (ψ' := ψ') f t s := by
  have hmeas : Measurable fun x : PlaneCoord t s => ψ' (planeParameter x) :=
    hψ.comp (measurable_pi_lambda _ fun k => measurable_pi_apply _)
  rw [levelTotal, legVertexLevel, legPairLevel, ← mul_add]
  congr 1
  simp only [endValue_eq_kinds p v w f hψ hM hfeet, Finset.sum_add_distrib]
  have h0 : ∑ col : Fin s → Fin n, ∑ D ∈ allDiagrams t s,
      vertexPairValue p v w (ψ' := ψ') f col D = 0 := by
    refine Finset.sum_eq_zero fun col _ => ?_
    simp only [vertexPairValue]
    rw [← Finset.mul_sum, Finset.sum_comm]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun a _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    have : Fintype (Diagram (Fin t) (Fin s)) := Fintype.ofFinite _
    rw [show allDiagrams t s = Finset.univ from Finset.ext fun D => by simp, ← Finset.sum_filter]
    exact sum_vertices_blockValue_eq_zero hmeas (fun x => hM _) f a b i j
  rw [h0, zero_add]
  congr 1
  · simp only [legVertexValue, legVertexTotal]
    rw [Finset.sum_congr rfl fun col _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_congr rfl fun col _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_congr rfl fun col _ => Finset.sum_comm, Finset.sum_comm]
  · simp only [legPairValue, legPairTotal, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_congr rfl fun col _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_congr rfl fun col _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l' _ => ?_
    by_cases h : l = l'
    · simp [h]
    · simp only [h, ne_eq, not_false_eq_true, true_and, if_true]
      refine Finset.sum_congr rfl fun col _ => ?_
      split_ifs <;> simp

/-- The two parts on neighbouring levels cancel. -/
theorem legVertexLevel_add_legPairLevel (t m : ℕ) :
    legVertexLevel p v w (ψ' := ψ') f (t + 1) (m + 1) +
      legPairLevel p v w (ψ' := ψ') f t (m + 2) = 0 := by
  set S := legPairTotal p v w (ψ' := ψ') f t (0 : Fin (m + 2)) 1 with hS
  have h01 : (0 : Fin (m + 2)) ≠ 1 := by simp
  have h1 : ∀ (a : Fin (t + 1)) (l : Fin (m + 1)) (i : Fin 3),
      legVertexTotal p v w (ψ' := ψ') f a l i = -S := fun a l i =>
    legVertexTotal_eq p v w f a i l h01
  have h2 : ∀ l l' : Fin (m + 2), (if l ≠ l' then legPairTotal p v w (ψ' := ψ') f t l l' else 0) =
      if l ≠ l' then S else 0 := fun l l' => by
    split_ifs with h
    · have e := legVertexTotal_eq p v w (ψ' := ψ') f (0 : Fin (t + 1)) 0 (0 : Fin (m + 1)) h
      rw [h1] at e
      linarith
    · rfl
  have hcount : ∀ l : Fin (m + 2), (∑ l' : Fin (m + 2), if l ≠ l' then S else 0) = (m + 1) * S :=
    fun l => by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_ne,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      simp
  simp only [legVertexLevel, legPairLevel, h1, h2, hcount, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.factorial_succ, pow_succ]
  push_cast
  have : (t.factorial : ℝ) ≠ 0 := by exact_mod_cast t.factorial_ne_zero
  have : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  field_simp
  ring

/-- **The end values of one degree cancel.** -/
theorem sum_levelTotal_eq_zero (hψ : Measurable ψ') {M : ℝ} (hM : ∀ y, |ψ' y| ≤ M)
    (hfeet : ∀ y, ψ' y ≠ 0 → FeetDistinct p v w y) (N : ℕ) :
    ∑ s ∈ Finset.range (N + 1), levelTotal p v w (ψ' := ψ') f (N - s) s = 0 := by
  simp only [levelTotal_eq p v w f hψ hM hfeet, Finset.sum_add_distrib]
  have hfN : legVertexLevel p v w (ψ' := ψ') f (N - N) N = 0 := by
    rw [Nat.sub_self]
    simp [legVertexLevel]
  have hg0 : legPairLevel p v w (ψ' := ψ') f (N - 0) 0 = 0 := by simp [legPairLevel]
  rw [Finset.sum_range_succ, hfN, add_zero, Finset.sum_range_succ', hg0, add_zero,
    ← Finset.sum_add_distrib]
  rcases N with _ | N
  · simp
  rw [Finset.sum_range_succ']
  have hf0 : legVertexLevel p v w (ψ' := ψ') f (N + 1) 0 = 0 := by simp [legVertexLevel]
  have hg1 : legPairLevel p v w (ψ' := ψ') f (N + 1 - (0 + 1)) (0 + 1) = 0 := by
    have : ∀ l l' : Fin 1, ¬l ≠ l' := fun l l' => by simp [Subsingleton.elim l l']
    simp [legPairLevel, this]
  rw [Nat.sub_zero, hf0, hg1, add_zero, add_zero]
  refine Finset.sum_eq_zero fun k hk => ?_
  have hk := Finset.mem_range.1 hk
  obtain ⟨t, rfl⟩ : ∃ t, N = t + 1 + k := ⟨N - k - 1, by omega⟩
  rw [show t + 1 + k + 1 - (k + 1) = t + 1 by omega, show t + 1 + k + 1 - (k + 1 + 1) = t by omega]
  exact legVertexLevel_add_legPairLevel p v w f t k

end Jacobi.Strands

end
