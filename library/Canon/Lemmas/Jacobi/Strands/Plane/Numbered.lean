/-
Sums over named diagrams as sums over pieces.
-/
import Canon.Lemmas.Jacobi.Strands.Plane.Sorted
import Canon.Lemmas.Jacobi.Strands.Plane.Components
import Canon.Lemmas.Jacobi.Strands.Plane.Pair

/-!
# Numbering the legs of connected diagrams and of unions of two

Each order of the legs has one numbering that makes a connected diagram a piece, and each piece
comes from as many named diagrams as there are permutations of its legs.  The same holds for the
two parts of a union.

## Main definitions

* `Jacobi.Strands.piecesWith`: the pieces with given numbers of vertices and legs.
* `Jacobi.Strands.legPairMap`: the pairs of legs under an injection.

## Main results

* `Jacobi.Strands.sum_endValue_connected`, `Jacobi.Strands.sum_endValue_insertBlock`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set
open scoped Classical

noncomputable section

namespace Jacobi.Strands

open Diagram TangleDiagram Invariance

variable {t s m n : ℕ}

/-- The pieces with given numbers of trivalent vertices and legs. -/
def piecesWith (n t s : ℕ) : Finset (Piece n) :=
  (finite_piece_shape (n := n) t (s - 1)).toFinset.filter fun P => P.s + 1 = s

theorem mem_piecesWith {P : Piece n} : P ∈ piecesWith n t s ↔ P.t = t ∧ P.s + 1 = s := by
  simp only [piecesWith, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  omega

theorem mem_connectedLoopFree {D : Diagram (Fin t) (Fin s)} :
    D ∈ connectedLoopFree t s ↔ D.IsLoopFree ∧ D.Connected := by
  simp [connectedLoopFree]

/-- The piece of a connected diagram with the legs numbered line by line. -/
abbrev pieceOf {col : Fin (m + 1) → Fin n} {D : Diagram (Fin t) (Fin (m + 1))}
    (h : Monotone col ∧ D ∈ connectedLoopFree t (m + 1)) : Piece n :=
  ⟨t, m, col, D, h.1, (mem_connectedLoopFree.1 h.2).1,
    fun a => (mem_connectedLoopFree.1 h.2).2.2 a _⟩

/-- A sum over the pieces with given numbers of vertices and legs. -/
theorem sum_piecesWith (F : Piece n → ℝ) : ∑ P ∈ piecesWith n t (m + 1), F P =
    ∑ col : Fin (m + 1) → Fin n, ∑ D ∈ connectedLoopFree t (m + 1),
      if h : Monotone col ∧ D ∈ connectedLoopFree t (m + 1) then F (pieceOf h) else 0 := by
  rw [← Finset.sum_product', ← Finset.sum_subset
    (Finset.filter_subset (fun x : (Fin (m + 1) → Fin n) × Diagram (Fin t) (Fin (m + 1)) =>
      Monotone x.1 ∧ x.2 ∈ connectedLoopFree t (m + 1)) _) fun x hx hx' =>
        dif_neg fun h => hx' (Finset.mem_filter.2 ⟨hx, h⟩)]
  symm
  refine Finset.sum_bij (fun x hx => pieceOf (Finset.mem_filter.1 hx).2)
    (fun x _ => mem_piecesWith.2 ⟨rfl, rfl⟩) (fun x _ y _ h => ?_) (fun P hP => ?_)
    fun x hx => dif_pos _
  · obtain ⟨-, -, h1, h2⟩ := Piece.mk.injEq .. ▸ h
    exact Prod.ext (eq_of_heq h1) (eq_of_heq h2)
  · obtain ⟨rfl, hs⟩ := mem_piecesWith.1 hP
    obtain rfl : P.s = m := Nat.succ.inj hs
    have hc : P.graph ∈ connectedLoopFree P.t (P.s + 1) :=
      mem_connectedLoopFree.2 ⟨P.loopFree, ⟨⟨Sum.inr 0⟩,
        fun a b => (P.connected a).trans (P.connected b).symm⟩⟩
    exact ⟨(P.col, P.graph), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, hc⟩,
      P.monotone, hc⟩, rfl⟩

/-- A renaming keeps the connected diagrams without small loop. -/
theorem sum_connectedLoopFree_map (g : Fin s ≃ Fin s) (G : Diagram (Fin t) (Fin s) → ℝ) :
    ∑ D ∈ connectedLoopFree t s, G (D.map (halfEdgeEquiv (Equiv.refl _) g)) =
      ∑ D ∈ connectedLoopFree t s, G D := by
  have hmap : ∀ (g : Fin s ≃ Fin s) (D : Diagram (Fin t) (Fin s)),
      D ∈ connectedLoopFree t s → D.map (halfEdgeEquiv (Equiv.refl _) g) ∈ connectedLoopFree t s :=
    fun g D h => by
      rw [mem_connectedLoopFree] at h ⊢
      refine ⟨(isLoopFree_rename_iff _ g D).2 h.1, h.2.1, fun a b => ?_⟩
      have := (h.2.2 (Sum.map id g.symm a) (Sum.map id g.symm b)).map_equiv (Equiv.refl _) g
      convert this using 1 <;> [rcases a with a | a; rcases b with b | b] <;> simp
  have hback : ∀ (g : Fin s ≃ Fin s) (D : Diagram (Fin t) (Fin s)),
      (D.map (halfEdgeEquiv (Equiv.refl _) g.symm)).map (halfEdgeEquiv (Equiv.refl _) g) = D :=
    fun g D => by
      rw [map_map, show (halfEdgeEquiv (Equiv.refl (Fin t)) g.symm).trans
        (halfEdgeEquiv (Equiv.refl _) g) = Equiv.refl _ from
        Equiv.ext fun x => by rcases x with ⟨v, i⟩ | l <;> simp, map_refl]
  exact Finset.sum_nbij' (fun D => D.map (halfEdgeEquiv (Equiv.refl _) g))
    (fun D => D.map (halfEdgeEquiv (Equiv.refl _) g.symm)) (hmap g) (hmap g.symm)
    (fun D _ => by simpa using hback g.symm D) (fun D _ => hback g D) fun D _ => rfl

/-- The pairs of legs under an injection. -/
def legPairMap {col : Fin s → Fin n} (g : Fin m → Fin s) (hg : Function.Injective g)
    (q : LegPair (col ∘ g)) : LegPair col :=
  ⟨(g q.1.1, g q.1.2), fun e => q.2.1 (hg e), q.2.2⟩

/-- The order of the numbers depends on the pairs only. -/
theorem indexOrder_congr {c c' : Fin m → Fin n} (h : c = c') {σ : LegPair c → SignType}
    {σ' : LegPair c' → SignType} (hσ : ∀ q q', q.1 = q'.1 → σ q = σ' q') :
    indexOrder c σ = indexOrder c' σ' := by
  subst h
  rw [show σ = σ' from funext fun q => hσ q q rfl]

/-- The class of a piece in the order of the numbers. -/
theorem orderClass_piece (P : Piece n) {σ : LegPair P.col → SignType}
    (hσ : IsLegOrder P.col σ) (h : indexOrder P.col σ = 1) :
    orderClass P.graph P.col σ = TangleSpace.of ℝ _ P.diagram := by
  have hl : P.graph.IsLegLinked := fun a => ⟨0, P.connected _⟩
  rw [orderClass, dif_pos hl]
  refine TangleSpace.of_iso ⟨Equiv.refl _, Equiv.refl _, ?_, fun i => ?_⟩
  · exact (map_refl P.graph).symm.trans (congrArg (Diagram.map · P.graph)
      (Equiv.ext fun x => by rcases x with ⟨a, i⟩ | l <;> rfl))
  · exact (hσ.orderedLegs_of_indexOrder h i).trans (List.map_id _).symm

variable (p v w : Feet n) (ψ' : (Fin 2 → ℝ) → ℝ)
  (f : TangleSpace ℝ (fun _ : Fin n => SiteKind.interval) →ₗ[ℝ] ℝ)

/-- The same end value on equal lines. -/
theorem endValue_col_congr {col col' : Fin s → Fin n} (h : col = col')
    (D : Diagram (Fin t) (Fin s)) (T : Finset (HalfEdge (Fin t) (Fin s)))
    (Φ : ∀ c : Fin s → Fin n, (LegPair c → SignType) → ℝ) (ψ : PlaneCoord t s → ℝ) :
    endValue p v w col D T (Φ col) ψ = endValue p v w col' D T (Φ col') ψ := by
  subst h
  rfl

variable {ψ'} (hψ : Measurable ψ') {M : ℝ} (hM : ∀ y, |ψ' y| ≤ M)

include hψ in
theorem measurable_test : Measurable fun x : PlaneCoord t s => ψ' (planeParameter x) :=
  hψ.comp (measurable_pi_lambda _ fun _ => measurable_pi_apply _)

include hψ hM in
/-- **The connected diagrams give the pieces.** -/
theorem sum_endValue_connected (t s : ℕ) :
    ∑ col : Fin s → Fin n, ∑ D ∈ connectedLoopFree t s,
      endValue p v w col D D.edgeTails (orderWeight D col f) (fun x => ψ' (planeParameter x)) =
    ((t.factorial * 6 ^ t * s.factorial : ℕ) : ℝ) * ∑ P ∈ piecesWith n t s,
      f P.value * endValue p v w P.col P.graph P.graph.edgeTails (indexOrder P.col)
        fun x => ψ' (planeParameter x) := by
  rcases s with _ | m
  · rw [show piecesWith n t 0 = ∅ from Finset.ext fun P => by simp [mem_piecesWith],
      Finset.sum_empty, mul_zero]
    refine Finset.sum_eq_zero fun col _ => Finset.sum_eq_zero fun D hD =>
      endValue_orderWeight_eq_zero p v w col _ _ f fun h => ?_
    obtain ⟨⟨a | l⟩, -⟩ := (mem_connectedLoopFree.1 hD).2
    · exact (h a).choose.elim0
    · exact l.elim0
  set Ψ : PlaneCoord t (m + 1) → ℝ := fun x => ψ' (planeParameter x) with hΨ
  set X : (Fin (m + 1) → Fin n) → Diagram (Fin t) (Fin (m + 1)) → ℝ := fun c E =>
    if h : Monotone c ∧ E ∈ connectedLoopFree t (m + 1) then
      f (TangleSpace.of ℝ _ (pieceOf h).diagram) *
        endValue p v w c E E.edgeTails (indexOrder c) Ψ
    else 0 with hX
  have hstep : ∀ (π : Equiv.Perm (Fin (m + 1))) (col : Fin (m + 1) → Fin n), ∀ E ∈ connectedLoopFree t (m + 1),
      endValue p v w col (E.map (halfEdgeEquiv (Equiv.refl _) π))
        (E.map (halfEdgeEquiv (Equiv.refl _) π)).edgeTails
        (fun σ => numberingWeight col π σ *
          orderWeight (E.map (halfEdgeEquiv (Equiv.refl _) π)) col f σ) Ψ = X (col ∘ π) E := by
    intro π col E hE
    rw [hΨ, endValue_rename p v w col (Equiv.refl _) π E _ _ ψ' (isEdgeDirection_edgeTails E)
      (isEdgeDirection_edgeTails _), hX]
    by_cases hmono : Monotone (col ∘ π)
    · simp only [dif_pos (⟨hmono, hE⟩ : Monotone (col ∘ π) ∧ E ∈ connectedLoopFree t (m + 1))]
      rw [← endValue_const_mul]
      refine endValue_congr p v w _ _ _ _ fun σ hσ => ?_
      rw [numberingWeight, if_pos hmono, orderWeight_rename col (Equiv.refl _) π E f hσ,
        show (σ ∘ (legPairEquiv col π).symm) ∘ legPairEquiv col π = σ from
          funext fun q => congrArg σ ((legPairEquiv col π).symm_apply_apply q)]
      by_cases h0 : indexOrder (col ∘ π) σ = 0
      · simp [h0]
      · rw [indexOrder_ne_zero_iff.1 h0, one_mul, mul_one, orderWeight,
          orderClass_piece (pieceOf ⟨hmono, hE⟩) hσ (indexOrder_ne_zero_iff.1 h0)]
    · simp only [dif_neg (mt And.left hmono)]
      refine (endValue_congr p v w _ _ _ _ (Φ' := fun _ => 0 * 0) fun σ _ => ?_).trans ?_
      · simp [numberingWeight, hmono]
      · rw [endValue_const_mul, zero_mul]
  have hmain : ∑ col : Fin (m + 1) → Fin n, ∑ D ∈ connectedLoopFree t (m + 1),
      endValue p v w col D D.edgeTails (orderWeight D col f) Ψ =
      ∑ _π : Equiv.Perm (Fin (m + 1)), ∑ c : Fin (m + 1) → Fin n,
        ∑ E ∈ connectedLoopFree t (m + 1), X c E := by
    calc _ = ∑ col : Fin (m + 1) → Fin n, ∑ D ∈ connectedLoopFree t (m + 1),
          ∑ π : Equiv.Perm (Fin (m + 1)), endValue p v w col D D.edgeTails
            (fun σ => numberingWeight col π σ * orderWeight D col f σ) Ψ := by
          refine Finset.sum_congr rfl fun col _ => Finset.sum_congr rfl fun D _ => ?_
          rw [← endValue_sum p v w col D _ Ψ _ _ (isEdgeDirection_edgeTails D)
            (measurable_test hψ) fun x => hM _]
          refine endValue_congr p v w col D _ Ψ fun σ hσ => ?_
          rw [← Finset.sum_mul, hσ.sum_numberingWeight, one_mul]
      _ = _ := by
        rw [Finset.sum_congr rfl fun col _ => Finset.sum_comm, Finset.sum_comm]
        refine Finset.sum_congr rfl fun π _ => ?_
        rw [Finset.sum_congr rfl fun col _ => (sum_connectedLoopFree_map π fun D =>
          endValue p v w col D D.edgeTails
            (fun σ => numberingWeight col π σ * orderWeight D col f σ) Ψ).symm.trans
              (Finset.sum_congr rfl (hstep π col))]
        exact Fintype.sum_equiv (Equiv.arrowCongr π.symm (Equiv.refl _)) _ _ fun col => rfl
  rw [hmain, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    sum_piecesWith, hX, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun E _ => ?_
  beta_reduce
  by_cases h : Monotone c ∧ E ∈ connectedLoopFree t (m + 1)
  · simp only [dif_pos h, Piece.value, Piece.namingCount, map_smul, smul_eq_mul, hΨ]
    push_cast
    field_simp
  · simp only [dif_neg h, mul_zero]

/-- Renamed parts of a union. -/
theorem insertBlock_map {t₁ t₂ k s₂ : ℕ} (e : Fin t₁ ⊕ Fin t₂ ≃ Fin t)
    (b : Fin k ⊕ Fin s₂ ≃ Fin s) (π₁ : Fin k ≃ Fin k) (π₂ : Fin s₂ ≃ Fin s₂)
    (E₁ : Diagram (Fin t₁) (Fin k)) (E₂ : Diagram (Fin t₂) (Fin s₂)) :
    insertBlock e b (E₁.map (halfEdgeEquiv (Equiv.refl _) π₁))
        (E₂.map (halfEdgeEquiv (Equiv.refl _) π₂)) =
      (insertBlock finSumFinEquiv finSumFinEquiv E₁ E₂).map
        (halfEdgeEquiv (finSumFinEquiv.symm.trans e)
          (finSumFinEquiv.symm.trans ((Equiv.sumCongr π₁ π₂).trans b))) := by
  set G := halfEdgeEquiv (finSumFinEquiv.symm.trans e)
    (finSumFinEquiv.symm.trans ((Equiv.sumCongr π₁ π₂).trans b))
  have hl : ∀ y : HalfEdge (Fin t₁) (Fin k),
      G (halfEdgeEquiv finSumFinEquiv finSumFinEquiv (Diagram.sumEquiv _ _ _ _ (Sum.inl y))) =
        halfEdgeEquiv e b (Diagram.sumEquiv _ _ _ _ (Sum.inl (halfEdgeEquiv (Equiv.refl _) π₁ y))) := by
    rintro (⟨a, i⟩ | l) <;> simp [G, Diagram.sumEquiv, halfEdgeEquiv]
  have hr : ∀ y : HalfEdge (Fin t₂) (Fin s₂),
      G (halfEdgeEquiv finSumFinEquiv finSumFinEquiv (Diagram.sumEquiv _ _ _ _ (Sum.inr y))) =
        halfEdgeEquiv e b (Diagram.sumEquiv _ _ _ _ (Sum.inr (halfEdgeEquiv (Equiv.refl _) π₂ y))) := by
    rintro (⟨a, i⟩ | l) <;> simp [G, Diagram.sumEquiv, halfEdgeEquiv]
  refine Diagram.ext fun x => ?_
  obtain ⟨x, rfl⟩ := (halfEdgeEquiv e b).surjective x
  obtain ⟨x, rfl⟩ := (Diagram.sumEquiv _ _ _ _).surjective x
  rcases x with y | y
  · obtain ⟨y, rfl⟩ := (halfEdgeEquiv (Equiv.refl (Fin t₁)) π₁).surjective y
    conv_rhs => rw [← hl]
    simp only [insertBlock, map_pair_apply, sum_pair_inl]
    exact (hl _).symm
  · obtain ⟨y, rfl⟩ := (halfEdgeEquiv (Equiv.refl (Fin t₂)) π₂).surjective y
    conv_rhs => rw [← hr]
    simp only [insertBlock, map_pair_apply, sum_pair_inr]
    exact (hr _).symm

theorem isLegLinked_left_of_insertBlock {t₁ t₂ k s₂ : ℕ} {e : Fin t₁ ⊕ Fin t₂ ≃ Fin t}
    {b : Fin k ⊕ Fin s₂ ≃ Fin s} {D₁ : Diagram (Fin t₁) (Fin k)} {D₂ : Diagram (Fin t₂) (Fin s₂)}
    (h : (insertBlock e b D₁ D₂).IsLegLinked) : D₁.IsLegLinked ∧ D₂.IsLegLinked :=
  isLegLinked_sum_iff.1 (by
    have h' := isLegLinked_rename e.symm b.symm h
    rwa [insertBlock, map_map, show (halfEdgeEquiv e b).trans (halfEdgeEquiv e.symm b.symm) =
      Equiv.refl _ from by ext x; rcases x with ⟨v, i⟩ | l <;> simp, map_refl] at h')

include hψ hM in
/-- **Two connected parts give the pairs of pieces.** -/
theorem sum_endValue_insertBlock {t₁ t₂ k s₂ : ℕ} (e : Fin t₁ ⊕ Fin t₂ ≃ Fin t)
    (b : Fin k ⊕ Fin s₂ ≃ Fin s) :
    ∑ col : Fin s → Fin n, ∑ D₁ ∈ connectedLoopFree t₁ k, ∑ D₂ ∈ connectedLoopFree t₂ s₂,
      endValue p v w col (insertBlock e b D₁ D₂) (insertBlock e b D₁ D₂).edgeTails
        (orderWeight (insertBlock e b D₁ D₂) col f) (fun x => ψ' (planeParameter x)) =
    ((t₁.factorial * 6 ^ t₁ * k.factorial * (t₂.factorial * 6 ^ t₂ * s₂.factorial) : ℕ) : ℝ) *
      ∑ P ∈ piecesWith n t₁ k, ∑ Q ∈ piecesWith n t₂ s₂, pairEndValue P Q f p v w ψ' := by
  have hempty : ∀ {t : ℕ} (D : Diagram (Fin t) (Fin 0)), D.Connected → ¬D.IsLegLinked :=
    fun D hD h => by
      obtain ⟨⟨a | l⟩, -⟩ := hD
      · exact (h a).choose.elim0
      · exact l.elim0
  rcases k with _ | m₁
  · rw [show piecesWith n t₁ 0 = ∅ from Finset.ext fun P => by simp [mem_piecesWith],
      Finset.sum_empty, mul_zero]
    exact Finset.sum_eq_zero fun col _ => Finset.sum_eq_zero fun D₁ h₁ => Finset.sum_eq_zero
      fun D₂ _ => endValue_orderWeight_eq_zero p v w col _ _ f fun h =>
        hempty D₁ (mem_connectedLoopFree.1 h₁).2 (isLegLinked_left_of_insertBlock h).1
  rcases s₂ with _ | m₂
  · simp only [show piecesWith n t₂ 0 = ∅ from Finset.ext fun P => by simp [mem_piecesWith],
      Finset.sum_empty, Finset.sum_const_zero, mul_zero]
    exact Finset.sum_eq_zero fun col _ => Finset.sum_eq_zero fun D₁ _ => Finset.sum_eq_zero
      fun D₂ h₂ => endValue_orderWeight_eq_zero p v w col _ _ f fun h =>
        hempty D₂ (mem_connectedLoopFree.1 h₂).2 (isLegLinked_left_of_insertBlock h).2
  have hi₁ : Function.Injective (b ∘ Sum.inl) := b.injective.comp Sum.inl_injective
  have hi₂ : Function.Injective (b ∘ Sum.inr) := b.injective.comp Sum.inr_injective
  set W : (Fin (m₁ + 1) ≃ Fin (m₁ + 1)) → (Fin (m₂ + 1) ≃ Fin (m₂ + 1)) →
      ∀ col : Fin s → Fin n, (LegPair col → SignType) → ℝ := fun π₁ π₂ col σ =>
    numberingWeight (col ∘ b ∘ Sum.inl) π₁ (σ ∘ legPairMap _ hi₁) *
      numberingWeight (col ∘ b ∘ Sum.inr) π₂ (σ ∘ legPairMap _ hi₂) with hW
  set X : (Fin (m₁ + 1) → Fin n) → (Fin (m₂ + 1) → Fin n) → Diagram (Fin t₁) (Fin (m₁ + 1)) →
      Diagram (Fin t₂) (Fin (m₂ + 1)) → ℝ := fun c₁ c₂ E₁ E₂ =>
    if h₁ : Monotone c₁ ∧ E₁ ∈ connectedLoopFree t₁ (m₁ + 1) then
      if h₂ : Monotone c₂ ∧ E₂ ∈ connectedLoopFree t₂ (m₂ + 1) then
        ((t₁.factorial * 6 ^ t₁ * (t₂.factorial * 6 ^ t₂) : ℕ) : ℝ) *
          pairEndValue (pieceOf h₁) (pieceOf h₂) f p v w ψ'
      else 0
    else 0 with hX
  have hstep : ∀ π₁ π₂ (col : Fin s → Fin n), ∀ E₁ ∈ connectedLoopFree t₁ (m₁ + 1),
      ∀ E₂ ∈ connectedLoopFree t₂ (m₂ + 1), ∀ D,
      D = insertBlock e b (E₁.map (halfEdgeEquiv (Equiv.refl _) π₁))
        (E₂.map (halfEdgeEquiv (Equiv.refl _) π₂)) →
      endValue p v w col D D.edgeTails (fun σ => W π₁ π₂ col σ * orderWeight D col f σ)
        (fun x => ψ' (planeParameter x)) =
        X (col ∘ b ∘ Sum.inl ∘ π₁) (col ∘ b ∘ Sum.inr ∘ π₂) E₁ E₂ := by
    intro π₁ π₂ col E₁ hE₁ E₂ hE₂ D hD
    subst hD
    rw [insertBlock_map]
    set g := finSumFinEquiv.symm.trans ((Equiv.sumCongr π₁ π₂).trans b) with hg
    set U := insertBlock finSumFinEquiv finSumFinEquiv E₁ E₂
    rw [endValue_rename p v w col (finSumFinEquiv.symm.trans e) g U _ _ ψ'
      (isEdgeDirection_edgeTails U) (isEdgeDirection_edgeTails _), hX]
    by_cases h₁ : Monotone (col ∘ b ∘ Sum.inl ∘ π₁)
    swap
    · simp only [dif_neg (mt And.left h₁)]
      refine (endValue_congr p v w _ _ _ _ (Φ' := fun _ => 0 * 0) fun σ _ => ?_).trans ?_
      · simp [hW, numberingWeight, Function.comp_assoc, h₁]
      · rw [endValue_const_mul, zero_mul]
    by_cases h₂ : Monotone (col ∘ b ∘ Sum.inr ∘ π₂)
    swap
    · simp only [dif_neg (mt And.left h₂), dite_eq_ite, ite_self]
      refine (endValue_congr p v w _ _ _ _ (Φ' := fun _ => 0 * 0) fun σ _ => ?_).trans ?_
      · simp [hW, numberingWeight, Function.comp_assoc, h₂]
      · rw [endValue_const_mul, zero_mul]
    simp only [dif_pos (⟨h₁, hE₁⟩ : _ ∧ _), dif_pos (⟨h₂, hE₂⟩ : _ ∧ _)]
    set P : Piece n := pieceOf (col := col ∘ b ∘ Sum.inl ∘ π₁) (D := E₁) ⟨h₁, hE₁⟩
    set Q : Piece n := pieceOf (col := col ∘ b ∘ Sum.inr ∘ π₂) (D := E₂) ⟨h₂, hE₂⟩
    have hgl : ∀ x, g (Fin.castAdd (m₂ + 1) x) = b (Sum.inl (π₁ x)) := fun x => by simp [hg]
    have hgr : ∀ x, g (Fin.natAdd (m₁ + 1) x) = b (Sum.inr (π₂ x)) := fun x => by simp [hg]
    set Φ : ∀ c : Fin ((m₁ + 1) + (m₂ + 1)) → Fin n, (LegPair c → SignType) → ℝ := fun c σ =>
      indexOrder (c ∘ Fin.castAdd (m₂ + 1)) (σ ∘ legPairMap _ (Fin.castAdd_injective _ _)) *
        indexOrder (c ∘ Fin.natAdd (m₁ + 1)) (σ ∘ legPairMap _ (Fin.natAdd_injective _ _)) *
          orderWeight U c f σ
    have hcol : col ∘ g = pairCol P Q := funext fun x => by
      induction x using Fin.addCases with
      | left x => exact (congrArg col (hgl x)).trans (Fin.append_left P.col Q.col x).symm
      | right x => exact (congrArg col (hgr x)).trans (Fin.append_right P.col Q.col x).symm
    have hpair : ∀ σ, Φ (pairCol P Q) σ = pairWeight P Q f σ := fun σ => by
      refine congrArg (· * _) (congrArg₂ (· * ·) ?_ ?_)
      · exact indexOrder_congr (funext fun x => Fin.append_left P.col Q.col x) fun q q' h =>
          congrArg σ (Subtype.ext (congrArg (Prod.map (Fin.castAdd (m₂ + 1)) (Fin.castAdd (m₂ + 1))) h))
      · exact indexOrder_congr (funext fun x => Fin.append_right P.col Q.col x) fun q q' h =>
          congrArg σ (Subtype.ext (congrArg (Prod.map (Fin.natAdd (m₁ + 1)) (Fin.natAdd (m₁ + 1))) h))
    have hend : endValue p v w (col ∘ g) U U.edgeTails (Φ (col ∘ g)) (fun x => ψ' (planeParameter x)) =
        ((P.namingCount * Q.namingCount : ℕ) : ℝ) * pairEndValue P Q f p v w ψ' := by
      rw [endValue_col_congr p v w hcol U _ Φ, pairEndValue, funext hpair, ← mul_assoc,
        mul_inv_cancel₀, one_mul]
      · rfl
      · have := Nat.factorial_ne_zero P.t
        have := Nat.factorial_ne_zero Q.t
        simp [Piece.namingCount, *]
    refine Eq.trans ?_ hend
    refine endValue_congr p v w _ _ _ _ fun σ hσ => ?_
    rw [orderWeight_rename col (finSumFinEquiv.symm.trans e) g U f hσ]
    simp only [hW, numberingWeight, Function.comp_assoc, h₁, h₂, if_true, Φ]
    refine congrArg (· * _) (congrArg₂ (· * ·) ?_ ?_)
    · refine indexOrder_congr (funext fun x => (congrArg col (hgl x)).symm) fun q q' h =>
        congrArg σ ((Equiv.symm_apply_eq _).2 (Subtype.ext ?_))
      exact Prod.ext ((congrArg (b ∘ Sum.inl ∘ π₁) (congrArg Prod.fst h)).trans (hgl _).symm)
        ((congrArg (b ∘ Sum.inl ∘ π₁) (congrArg Prod.snd h)).trans (hgl _).symm)
    · refine indexOrder_congr (funext fun x => (congrArg col (hgr x)).symm) fun q q' h =>
        congrArg σ ((Equiv.symm_apply_eq _).2 (Subtype.ext ?_))
      exact Prod.ext ((congrArg (b ∘ Sum.inr ∘ π₂) (congrArg Prod.fst h)).trans (hgr _).symm)
        ((congrArg (b ∘ Sum.inr ∘ π₂) (congrArg Prod.snd h)).trans (hgr _).symm)
  have hmain : ∑ col : Fin s → Fin n, ∑ D₁ ∈ connectedLoopFree t₁ (m₁ + 1),
      ∑ D₂ ∈ connectedLoopFree t₂ (m₂ + 1),
        endValue p v w col (insertBlock e b D₁ D₂) (insertBlock e b D₁ D₂).edgeTails
          (orderWeight (insertBlock e b D₁ D₂) col f) (fun x => ψ' (planeParameter x)) =
      ∑ _π : Equiv.Perm (Fin (m₁ + 1)) × Equiv.Perm (Fin (m₂ + 1)),
        ∑ c₁ : Fin (m₁ + 1) → Fin n, ∑ c₂ : Fin (m₂ + 1) → Fin n,
          ∑ E₁ ∈ connectedLoopFree t₁ (m₁ + 1), ∑ E₂ ∈ connectedLoopFree t₂ (m₂ + 1),
            X c₁ c₂ E₁ E₂ := by
    calc _ = ∑ col : Fin s → Fin n, ∑ π : Equiv.Perm (Fin (m₁ + 1)) × Equiv.Perm (Fin (m₂ + 1)),
          ∑ D₁ ∈ connectedLoopFree t₁ (m₁ + 1), ∑ D₂ ∈ connectedLoopFree t₂ (m₂ + 1),
            endValue p v w col (insertBlock e b D₁ D₂) (insertBlock e b D₁ D₂).edgeTails
              (fun σ => W π.1 π.2 col σ * orderWeight (insertBlock e b D₁ D₂) col f σ)
              (fun x => ψ' (planeParameter x)) := by
          refine Finset.sum_congr rfl fun col _ => ?_
          symm
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun D₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun D₂ _ => ?_
          rw [← endValue_sum p v w col _ _ _ Finset.univ _ (isEdgeDirection_edgeTails _)
            (measurable_test hψ) fun x => hM _]
          refine endValue_congr p v w col _ _ _ fun σ hσ => ?_
          rw [← Finset.sum_mul, ← Finset.univ_product_univ, Finset.sum_product]
          simp only [hW, ← Finset.mul_sum, ← Finset.sum_mul]
          rw [(hσ.comap (b ∘ Sum.inl) (legPairMap _ hi₁) fun _ => rfl).sum_numberingWeight,
            (hσ.comap (b ∘ Sum.inr) (legPairMap _ hi₂) fun _ => rfl).sum_numberingWeight, one_mul,
            one_mul]
      _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun π _ => ?_
        rw [← Fintype.sum_prod_type']
        refine Fintype.sum_equiv ((Equiv.arrowCongr ((Equiv.sumCongr π.1 π.2).trans b).symm
          (Equiv.refl _)).trans (Equiv.sumArrowEquivProdArrow _ _ _)) _ _ fun col => ?_
        rw [← sum_connectedLoopFree_map π.1]
        refine Finset.sum_congr rfl fun E₁ hE₁ => ?_
        rw [← sum_connectedLoopFree_map π.2]
        exact Finset.sum_congr rfl fun E₂ hE₂ => hstep π.1 π.2 col E₁ hE₁ E₂ hE₂ _ rfl
  rw [hmain, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_perm,
    Fintype.card_perm, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, sum_piecesWith,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c₁ _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun E₁ _ => ?_
  simp only [hX]
  by_cases h₁ : Monotone c₁ ∧ E₁ ∈ connectedLoopFree t₁ (m₁ + 1)
  · simp only [dif_pos h₁, sum_piecesWith, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c₂ _ => Finset.sum_congr rfl fun E₂ _ => ?_
    split_ifs
    · push_cast
      ring
    · simp
  · simp [dif_neg h₁]

end Jacobi.Strands

end
