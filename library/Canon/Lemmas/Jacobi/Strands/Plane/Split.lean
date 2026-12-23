/-
The end values of all named diagrams split into pieces and pairs of pieces.
-/
import Canon.Lemmas.Jacobi.Strands.Plane.Numbered
import Canon.Lemmas.Jacobi.Strands.Plane.Sum
import Canon.Lemmas.Jacobi.Strands.Sweep.Instance

/-!
# The cancellation for pieces

A named diagram has no end value if it has a small loop, a component without legs or three
components.  A diagram with one component counts as a piece and one with two components as a pair
of pieces, taken in both orders.

## Main definitions

* `Jacobi.Strands.IsHalf`: one of exactly two components.

## Main results

* `Jacobi.Strands.levelTotal_split`
* `Jacobi.Strands.sum_endValue_add_pairEndValue`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set
open scoped Classical

noncomputable section

namespace Jacobi.Strands

open Diagram Invariance

variable {t s t₁ t₂ k s₂ n : ℕ}

/-- A set of vertices that is one component of two of a diagram without small loop. -/
def IsHalf (D : Diagram (Fin t) (Fin s)) (S : Finset (Fin t ⊕ Fin s)) : Prop :=
  D.IsLoopFree ∧ IsComponent D S ∧ IsComponent D Sᶜ

/-- The vertices linked to a vertex of a part are in the part. -/
theorem mem_of_linked {D : Diagram (Fin t) (Fin s)} {S : Finset (Fin t ⊕ Fin s)} (hS : IsPart D S)
    {a b : Fin t ⊕ Fin s} (h : D.Linked a b) (ha : a ∈ S) : b ∈ S := by
  induction h with
  | refl => exact ha
  | tail _ hadj ih =>
    obtain ⟨x, rfl, rfl⟩ := hadj
    exact hS x ih

/-- The vertices and legs named by the first summands. -/
def leftSet (e : Fin t₁ ⊕ Fin t₂ ≃ Fin t) (b : Fin k ⊕ Fin s₂ ≃ Fin s) :
    Finset (Fin t ⊕ Fin s) :=
  (Finset.univ.map (Function.Embedding.inl.trans e.toEmbedding)).disjSum
    (Finset.univ.map (Function.Embedding.inl.trans b.toEmbedding))

section Union

variable (e : Fin t₁ ⊕ Fin t₂ ≃ Fin t) (b : Fin k ⊕ Fin s₂ ≃ Fin s)

theorem left_mem_leftSet (a : Fin t₁ ⊕ Fin k) :
    Sum.map (e ∘ Sum.inl) (b ∘ Sum.inl) a ∈ leftSet e b := by
  rcases a with a | a <;> simp [leftSet]

theorem right_not_mem_leftSet (a : Fin t₂ ⊕ Fin s₂) :
    Sum.map (e ∘ Sum.inr) (b ∘ Sum.inr) a ∉ leftSet e b := by
  rcases a with a | a <;> simp [leftSet]

theorem exists_left_or_right (q : Fin t ⊕ Fin s) :
    (∃ a, Sum.map (e ∘ Sum.inl) (b ∘ Sum.inl) a = q) ∨
      ∃ a, Sum.map (e ∘ Sum.inr) (b ∘ Sum.inr) a = q := by
  rcases q with x | x
  · obtain ⟨y | y, rfl⟩ := e.surjective x
    · exact Or.inl ⟨Sum.inl y, rfl⟩
    · exact Or.inr ⟨Sum.inl y, rfl⟩
  · obtain ⟨y | y, rfl⟩ := b.surjective x
    · exact Or.inl ⟨Sum.inr y, rfl⟩
    · exact Or.inr ⟨Sum.inr y, rfl⟩

/-- The two parts of a union are its two components exactly if both are connected. -/
theorem isHalf_insertBlock_iff (D₁ : Diagram (Fin t₁) (Fin k)) (D₂ : Diagram (Fin t₂) (Fin s₂)) :
    IsHalf (insertBlock e b D₁ D₂) (leftSet e b) ↔
      D₁ ∈ connectedLoopFree t₁ k ∧ D₂ ∈ connectedLoopFree t₂ s₂ := by
  set D := insertBlock e b D₁ D₂
  have hl : ∀ q ∈ leftSet e b, ∃ a, Sum.map (e ∘ Sum.inl) (b ∘ Sum.inl) a = q := fun q hq => by
    rcases exists_left_or_right e b q with h | ⟨a, rfl⟩
    · exact h
    · exact absurd hq (right_not_mem_leftSet e b a)
  have hr : ∀ q ∈ (leftSet e b)ᶜ, ∃ a, Sum.map (e ∘ Sum.inr) (b ∘ Sum.inr) a = q := fun q hq => by
    rcases exists_left_or_right e b q with ⟨a, rfl⟩ | h
    · exact absurd (left_mem_leftSet e b a) (Finset.mem_compl.1 hq)
    · exact h
  simp only [mem_connectedLoopFree, IsHalf, D, isLoopFree_insertBlock]
  constructor
  · rintro ⟨hLF, ⟨-, ⟨q, hq⟩, h₁⟩, -, ⟨q', hq'⟩, h₂⟩
    refine ⟨⟨hLF.1, (hl q hq).elim fun a _ => ⟨a⟩, fun a c => ?_⟩,
      hLF.2, (hr q' hq').elim fun a _ => ⟨a⟩, fun a c => ?_⟩
    · exact (connected_left_iff e b D₁ D₂ a c).1
        (h₁ _ (left_mem_leftSet e b a) _ (left_mem_leftSet e b c))
    · exact (connected_right_iff e b D₁ D₂ a c).1 (h₂ _
        (Finset.mem_compl.2 (right_not_mem_leftSet e b a)) _
        (Finset.mem_compl.2 (right_not_mem_leftSet e b c)))
  · rintro ⟨⟨hL₁, ⟨a₁⟩, h₁⟩, hL₂, ⟨a₂⟩, h₂⟩
    refine ⟨⟨hL₁, hL₂⟩, ⟨fun x hx => ?_, ⟨_, left_mem_leftSet e b a₁⟩, fun q hq q' hq' => ?_⟩,
      fun x hx => ?_, ⟨_, Finset.mem_compl.2 (right_not_mem_leftSet e b a₂)⟩, fun q hq q' hq' => ?_⟩
    · obtain ⟨a, ha⟩ := hl _ hx
      rcases exists_left_or_right e b (vertexOf (D.pair x)) with ⟨c, hc⟩ | ⟨c, hc⟩
      · exact hc ▸ left_mem_leftSet e b c
      · refine absurd ?_ (not_linked_left_right e b D₁ D₂ a c)
        rw [ha, hc]
        exact D.linked_pair x
    · obtain ⟨a, rfl⟩ := hl q hq
      obtain ⟨c, rfl⟩ := hl q' hq'
      exact (connected_left_iff e b D₁ D₂ a c).2 (h₁ a c)
    · obtain ⟨c, hc⟩ := hr _ hx
      rcases exists_left_or_right e b (vertexOf (D.pair x)) with ⟨a, ha⟩ | ⟨a, ha⟩
      · refine absurd ?_ (not_linked_left_right e b D₁ D₂ a c)
        rw [ha, hc]
        exact (D.linked_pair x).symm
      · exact ha ▸ Finset.mem_compl.2 (right_not_mem_leftSet e b a)
    · obtain ⟨a, rfl⟩ := hr q hq
      obtain ⟨c, rfl⟩ := hr q' hq'
      exact (connected_right_iff e b D₁ D₂ a c).2 (h₂ a c)

/-- The diagrams with given two components. -/
theorem sum_isHalf (G : Diagram (Fin t) (Fin s) → ℝ) :
    (∑ D ∈ allDiagrams t s, if IsHalf D (leftSet e b) then G D else 0) =
      ∑ D₁ ∈ connectedLoopFree t₁ k, ∑ D₂ ∈ connectedLoopFree t₂ s₂, G (insertBlock e b D₁ D₂) := by
  rw [← Finset.sum_filter, ← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun x _ => insertBlock e b x.1 x.2) (fun x hx => ?_)
    (fun x _ y _ h => Prod.ext_iff.2 (insertBlock_injective e b h)) (fun D hD => ?_) fun _ _ => rfl
  · exact Finset.mem_filter.2 ⟨mem_allDiagrams _,
      (isHalf_insertBlock_iff e b x.1 x.2).2 (Finset.mem_product.1 hx)⟩
  · have hH := (Finset.mem_filter.1 hD).2
    obtain ⟨D₁, D₂, rfl⟩ := exists_insertBlock_part e b hH.2.1.1
    exact ⟨(D₁, D₂), Finset.mem_product.2 ((isHalf_insertBlock_iff e b D₁ D₂).1 hH), rfl⟩

end Union

variable (p v w : Feet n) {ψ' : (Fin 2 → ℝ) → ℝ}
  (f : TangleSpace ℝ (fun _ : Fin n => SiteKind.interval) →ₗ[ℝ] ℝ)

/-- **An end value counts for a connected diagram or for the two halves of one with two
components.** -/
theorem endValue_eq_connected_add_halves (hts : 0 < t + s) (col : Fin s → Fin n)
    (D : Diagram (Fin t) (Fin s)) (ψ : PlaneCoord t s → ℝ) :
    endValue p v w col D D.edgeTails (orderWeight D col f) ψ =
      (if D ∈ connectedLoopFree t s then
        endValue p v w col D D.edgeTails (orderWeight D col f) ψ else 0) +
      2⁻¹ * ∑ S : Finset (Fin t ⊕ Fin s), if IsHalf D S then
        endValue p v w col D D.edgeTails (orderWeight D col f) ψ else 0 := by
  set X := endValue p v w col D D.edgeTails (orderWeight D col f) ψ with hX
  by_cases h0 : X = 0
  · simp [h0]
  have hLF : D.IsLoopFree := by_contra fun h =>
    h0 (endValue_eq_zero_of_not_isLoopFree p v w col _ _ _ h)
  by_cases hC : D.Connected
  · have hno : ∀ S, ¬IsHalf D S := fun S ⟨_, ⟨hS, ⟨a, ha⟩, _⟩, _, ⟨b, hb⟩, _⟩ =>
      Finset.mem_compl.1 hb (mem_of_linked hS (hC.2 a b) ha)
    simp [mem_connectedLoopFree, hLF, hC, hno]
  have hLL : D.IsLegLinked := by_contra fun h =>
    h0 (endValue_orderWeight_eq_zero p v w col _ _ f h)
  have hleg : ∀ a : Fin t ⊕ Fin s, ∃ l, D.Linked a (Sum.inr l) := fun a => by
    rcases a with a | a
    · exact hLL a
    · exact ⟨a, Linked.refl D _⟩
  obtain ⟨l₁, l₂, h12⟩ : ∃ l₁ l₂, ¬D.Linked (Sum.inr l₁) (Sum.inr l₂) := by
    by_contra h
    push Not at h
    refine hC ⟨?_, fun a b => ?_⟩
    · rcases Nat.eq_zero_or_pos s with hs | hs
      · exact ⟨Sum.inl ⟨0, by omega⟩⟩
      · exact ⟨Sum.inr ⟨0, hs⟩⟩
    · obtain ⟨l, hl⟩ := hleg a
      obtain ⟨l', hl'⟩ := hleg b
      exact (hl.trans (h l l')).trans hl'.symm
  have hcover : ∀ a, ¬D.Linked (Sum.inr l₁) a → D.Linked (Sum.inr l₂) a := fun a h1 => by
    obtain ⟨l, hl⟩ := hleg a
    by_contra h2
    exact h0 (endValue_eq_zero_of_unlinked p v w col _ _ _ h12
      (fun h => h1 (h.trans hl.symm)) fun h => h2 (h.trans hl.symm))
  set S₁ := Finset.univ.filter fun a => D.Linked (Sum.inr l₁) a with hS₁
  have hmem : ∀ a, a ∈ S₁ ↔ D.Linked (Sum.inr l₁) a := fun a => by simp [hS₁]
  have hhalf : IsHalf D S₁ ∧ IsHalf D S₁ᶜ := by
    have h1 : IsComponent D S₁ := ⟨isPart_linked _, ⟨_, (hmem _).2 (Linked.refl D _)⟩,
      fun a ha b hb => ((hmem a).1 ha).symm.trans ((hmem b).1 hb)⟩
    have h2 : IsComponent D S₁ᶜ := by
      refine ⟨fun x hx => ?_, ⟨Sum.inr l₂, by simpa [hmem] using h12⟩, fun a ha b hb => ?_⟩
      · simp only [Finset.mem_compl, hmem] at hx ⊢
        exact fun h => hx (h.trans (D.linked_pair x).symm)
      · simp only [Finset.mem_compl, hmem] at ha hb
        exact (hcover a ha).symm.trans (hcover b hb)
    exact ⟨⟨hLF, h1, h2⟩, hLF, h2, by rwa [compl_compl]⟩
  have hset : Finset.univ.filter (IsHalf D) = {S₁, S₁ᶜ} := by
    refine Finset.Subset.antisymm (fun S hS => ?_) ?_
    · obtain ⟨-, ⟨hp, -, hl⟩, hp', -, hl'⟩ := (Finset.mem_filter.1 hS).2
      rw [Finset.mem_insert, Finset.mem_singleton]
      by_cases h : Sum.inr l₁ ∈ S
      · refine Or.inl (Finset.ext fun a => ?_)
        rw [hmem]
        exact ⟨fun ha => hl _ h _ ha, fun ha => mem_of_linked hp ha h⟩
      · refine Or.inr (compl_eq_comm.1 (Finset.ext fun a => ?_)).symm
        rw [hmem]
        exact ⟨fun ha => hl' _ (Finset.mem_compl.2 h) _ ha,
          fun ha => mem_of_linked hp' ha (Finset.mem_compl.2 h)⟩
    · intro S hS
      rcases Finset.mem_insert.1 hS with rfl | hS
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hhalf.1⟩
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_singleton.1 hS) ▸ hhalf.2⟩
  have hne : S₁ ≠ S₁ᶜ := fun h => by
    have := (hmem (Sum.inr l₁)).2 (Linked.refl D _)
    exact Finset.mem_compl.1 (h ▸ this) this
  rw [← Finset.sum_filter, hset, Finset.sum_pair hne,
    if_neg fun h => hC (mem_connectedLoopFree.1 h).2]
  ring

/-- A sum over a power set by cardinality. -/
theorem sum_finset_fin (t : ℕ) (G : Finset (Fin t) → ℝ) :
    ∑ A : Finset (Fin t), G A =
      ∑ j ∈ Finset.range (t + 1), ∑ A ∈ Finset.powersetCard j Finset.univ, G A := by
  rw [← Finset.powerset_univ, Finset.sum_powerset, Finset.card_univ, Fintype.card_fin]

variable (hψ : Measurable ψ') {M : ℝ} (hM : ∀ y, |ψ' y| ≤ M)

include hψ hM in
/-- **One level by pieces and pairs of pieces.** -/
theorem levelTotal_split (hts : 0 < t + s) :
    levelTotal p v w (ψ' := ψ') f t s =
      (∑ P ∈ piecesWith n t s, f P.value * endValue p v w P.col P.graph P.graph.edgeTails
        (indexOrder P.col) fun x => ψ' (planeParameter x)) +
      2⁻¹ * ∑ t₁ ∈ Finset.range (t + 1), ∑ s₁ ∈ Finset.range (s + 1),
        ∑ P ∈ piecesWith n t₁ s₁, ∑ Q ∈ piecesWith n (t - t₁) (s - s₁),
          pairEndValue P Q f p v w ψ' := by
  set Ψ : PlaneCoord t s → ℝ := fun x => ψ' (planeParameter x) with hΨ
  set X : (Fin s → Fin n) → Diagram (Fin t) (Fin s) → ℝ := fun col D =>
    endValue p v w col D D.edgeTails (orderWeight D col f) Ψ with hX
  set N : ℝ := ((t.factorial * 6 ^ t * s.factorial : ℕ) : ℝ) with hN
  have hN0 : N ≠ 0 := Nat.cast_ne_zero.2 (by positivity)
  have hconn : ∑ col : Fin s → Fin n, ∑ D ∈ allDiagrams t s,
      (if D ∈ connectedLoopFree t s then X col D else 0) =
      N * ∑ P ∈ piecesWith n t s, f P.value * endValue p v w P.col P.graph P.graph.edgeTails
        (indexOrder P.col) fun x => ψ' (planeParameter x) := by
    rw [hN, ← sum_endValue_connected p v w f hψ hM t s]
    refine Finset.sum_congr rfl fun col _ => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr (Finset.ext fun D => ?_) fun D _ => rfl
    simp
  have hhalves : ∑ col : Fin s → Fin n, ∑ D ∈ allDiagrams t s,
      ∑ S : Finset (Fin t ⊕ Fin s), (if IsHalf D S then X col D else 0) =
      N * ∑ t₁ ∈ Finset.range (t + 1), ∑ s₁ ∈ Finset.range (s + 1),
        ∑ P ∈ piecesWith n t₁ s₁, ∑ Q ∈ piecesWith n (t - t₁) (s - s₁),
          pairEndValue P Q f p v w ψ' := by
    rw [Finset.sum_congr rfl fun col _ => Finset.sum_comm, Finset.sum_comm,
      ← Equiv.sum_comp (Finset.sumEquiv (α := Fin t) (β := Fin s)).symm.toEquiv,
      Fintype.sum_prod_type, sum_finset_fin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t₁ ht₁ => ?_
    rw [Finset.sum_congr rfl fun A _ => sum_finset_fin s _, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s₁ hs₁ => ?_
    have ht₁' : t₁ ≤ t := Nat.lt_succ_iff.1 (Finset.mem_range.1 ht₁)
    have hs₁' : s₁ ≤ s := Nat.lt_succ_iff.1 (Finset.mem_range.1 hs₁)
    have hfix : ∀ A ∈ Finset.powersetCard t₁ (Finset.univ : Finset (Fin t)),
        ∀ B ∈ Finset.powersetCard s₁ (Finset.univ : Finset (Fin s)),
        (∑ col : Fin s → Fin n, ∑ D ∈ allDiagrams t s,
          if IsHalf D (A.disjSum B) then X col D else 0) =
        ((t₁.factorial * 6 ^ t₁ * s₁.factorial *
            ((t - t₁).factorial * 6 ^ (t - t₁) * (s - s₁).factorial) : ℕ) : ℝ) *
          ∑ P ∈ piecesWith n t₁ s₁, ∑ Q ∈ piecesWith n (t - t₁) (s - s₁),
            pairEndValue P Q f p v w ψ' := by
      intro A hA B hB
      obtain ⟨e, rfl⟩ := exists_map_inl_eq (Finset.mem_powersetCard_univ.1 hA)
        (Nat.add_sub_cancel' ht₁')
      obtain ⟨b, rfl⟩ := exists_map_inl_eq (Finset.mem_powersetCard_univ.1 hB)
        (Nat.add_sub_cancel' hs₁')
      rw [← sum_endValue_insertBlock p v w f hψ hM e b]
      exact Finset.sum_congr rfl fun col _ => sum_isHalf e b (X col)
    refine (Finset.sum_congr rfl fun A hA => Finset.sum_congr rfl (hfix A hA)).trans ?_
    simp only [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← mul_assoc]
    congr 1
    rw [hN]
    norm_cast
    rw [← Nat.choose_mul_factorial_mul_factorial ht₁', ← Nat.choose_mul_factorial_mul_factorial hs₁',
      ← Nat.add_sub_cancel' ht₁', pow_add]
    simp only [Nat.add_sub_cancel_left]
    ring
  rw [levelTotal, Finset.sum_congr rfl fun col _ => Finset.sum_congr rfl fun D _ =>
    endValue_eq_connected_add_halves p v w f hts col D Ψ]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hconn, hhalves, ← hN]
  field_simp

/-- The pieces of one degree. -/
theorem sum_piecesWith_degree {D d : ℕ} (hd : d ≤ D) (F : Piece n → ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i : BoundedPiece n D => i.1.degree = d), F i.1 =
      ∑ s ∈ Finset.range (2 * d + 1), ∑ P ∈ piecesWith n (2 * d - s) s, F P := by
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (2 * d + 1))
    (g := fun i : BoundedPiece n D => i.1.s + 1) fun i hi => ?_]
  · refine Finset.sum_congr rfl fun s hs => ?_
    refine Finset.sum_bij (fun i _ => i.1) (fun i hi => ?_) (fun i _ j _ h => Subtype.ext h)
      (fun P hP => ?_) fun _ _ => rfl
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have := i.1.two_mul_degree
      exact mem_piecesWith.2 ⟨by omega, hi.2⟩
    · obtain ⟨h1, h2⟩ := mem_piecesWith.1 hP
      have := P.two_mul_degree
      have := Finset.mem_range.1 hs
      refine ⟨⟨P, by omega⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have := i.1.two_mul_degree
    exact Finset.mem_range.2 (by omega)

/-- The pairs of pieces of one total degree. -/
theorem sum_piecesWith_pairs {D d : ℕ} (hd : d ≤ D) (F : Piece n → Piece n → ℝ) :
    ∑ i : BoundedPiece n D, ∑ k ∈ Finset.univ.filter
        (fun k : BoundedPiece n D => i.1.degree + k.1.degree = d), F i.1 k.1 =
      ∑ s ∈ Finset.range (2 * d + 1), ∑ t₁ ∈ Finset.range (2 * d - s + 1),
        ∑ s₁ ∈ Finset.range (s + 1), ∑ P ∈ piecesWith n t₁ s₁,
          ∑ Q ∈ piecesWith n (2 * d - s - t₁) (s - s₁), F P Q := by
  simp only [← Finset.sum_product', Finset.sum_sigma', Finset.sum_filter]
  rw [Finset.univ_product_univ, ← Finset.sum_filter]
  refine Finset.sum_bij (fun x _ => ⟨x.1.1.s + 1 + (x.2.1.s + 1), x.1.1.t, x.1.1.s + 1,
    x.1.1, x.2.1⟩) (fun x hx => ?_) (fun x _ y _ h => ?_) (fun z hz => ?_) fun _ _ => rfl
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have := x.1.1.two_mul_degree
    have := x.2.1.two_mul_degree
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_product, mem_piecesWith]
    simp only [and_self, true_and]; omega
  · simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at h
    obtain ⟨-, -, -, h1, h2⟩ := h
    exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
  · obtain ⟨s, t₁, s₁, P, Q⟩ := z
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_product, mem_piecesWith] at hz
    have := P.two_mul_degree
    have := Q.two_mul_degree
    refine ⟨(⟨P, by omega⟩, ⟨Q, by omega⟩), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · obtain ⟨-, -, -, ⟨ht₁, hs₁⟩, -, hQ⟩ := hz
      obtain rfl : t₁ = P.t := ht₁.symm
      obtain rfl : s₁ = P.s + 1 := hs₁.symm
      obtain rfl : s = P.s + 1 + (Q.s + 1) := by omega
      rfl

include hψ hM in
/-- **The end values of the pieces of one degree cancel those of the pairs.** -/
theorem sum_endValue_add_pairEndValue (hfeet : ∀ y, ψ' y ≠ 0 → FeetDistinct p v w y) {D d : ℕ}
    (hd : d ≤ D) :
    (∑ i ∈ Finset.univ.filter (fun i : BoundedPiece n D => i.1.degree = d),
        f i.1.value * endValue p v w i.1.col i.1.graph i.1.graph.edgeTails (indexOrder i.1.col)
          fun x => ψ' (planeParameter x)) +
      2⁻¹ * ∑ i : BoundedPiece n D,
        ∑ k ∈ Finset.univ.filter (fun k : BoundedPiece n D => i.1.degree + k.1.degree = d),
          pairEndValue i.1 k.1 f p v w ψ' = 0 := by
  rcases Nat.eq_zero_or_pos d with rfl | hpos
  · have h : ∀ i : BoundedPiece n D, i.1.degree ≠ 0 := fun i => i.1.degree_pos.ne'
    simp [h]
  rw [sum_piecesWith_degree hd fun P => f P.value * endValue p v w P.col P.graph P.graph.edgeTails
      (indexOrder P.col) fun x => ψ' (planeParameter x),
    sum_piecesWith_pairs hd fun P Q => pairEndValue P Q f p v w ψ', Finset.mul_sum,
    ← Finset.sum_add_distrib, ← sum_levelTotal_eq_zero p v w f hψ hM hfeet (2 * d)]
  refine Finset.sum_congr rfl fun s hs => (levelTotal_split p v w f hψ hM ?_).symm
  have := Finset.mem_range.1 hs
  omega

end Jacobi.Strands

end
