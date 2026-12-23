/-
Blocks at two trivalent vertices cancel by IHX.
-/
import Canon.Lemmas.Jacobi.Strands.Plane.Blocks
import Canon.Lemmas.Jacobi.Strands.Plane.Order

/-!
# Blocks at two trivalent vertices

An exchange of two half-edges outside the collapsed edge keeps the collapsed configurations and
reverses the jump.  So IHX makes the blocks at two vertices cancel in the sum over the diagrams.

## Main definitions

* `Jacobi.Strands.IsSingleEdge`: two vertices joined by one edge in given slots.

## Main results

* `Jacobi.Strands.blockValue_conj`
* `Jacobi.Strands.sum_vertices_blockValue_eq_zero`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set Module
open scoped Classical

noncomputable section

namespace Jacobi.Strands

open Diagram

variable {t s n : ℕ} (p v w : Feet n) (col : Fin s → Fin n) (ψ : PlaneCoord t s → ℝ)

/-- Two vertices joined by one edge in given slots, without small loops at them. -/
structure IsSingleEdge (D : Diagram (Fin t) (Fin s)) (a b : Fin t) (i j : Fin 3) : Prop where
  ne : a ≠ b
  edge : D.pair (Sum.inl (a, i)) = Sum.inl (b, j)
  left : ∀ x, x ≠ i → vertexOf (D.pair (Sum.inl (a, x))) ∉
    ({Sum.inl a, Sum.inl b} : Finset (Fin t ⊕ Fin s))
  right : ∀ y, y ≠ j → vertexOf (D.pair (Sum.inl (b, y))) ∉
    ({Sum.inl a, Sum.inl b} : Finset (Fin t ⊕ Fin s))

namespace IsSingleEdge

variable {D : Diagram (Fin t) (Fin s)} {a b : Fin t} {i j x y : Fin 3}
  (h : IsSingleEdge D a b i j)
include h

/-- The inner half-edges. -/
theorem innerSlots_eq :
    innerSlots D ({Sum.inl a, Sum.inl b} : Finset (Fin t ⊕ Fin s)) =
      {Sum.inl (a, i), Sum.inl (b, j)} := by
  ext z
  rw [innerSlots, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
  constructor
  · rintro ⟨h1, h2⟩
    rcases z with ⟨c, k⟩ | l
    · rcases Finset.mem_insert.1 h1 with e | e
      · obtain rfl : c = a := Sum.inl_injective e
        exact Finset.mem_insert.2
          (Or.inl (by_contra fun hk => h.left k (fun e => hk (by rw [e])) h2))
      · obtain rfl : c = b := Sum.inl_injective (Finset.mem_singleton.1 e)
        exact Finset.mem_insert.2 (Or.inr (Finset.mem_singleton.2
          (by_contra fun hk => h.right k (fun e => hk (by rw [e])) h2)))
    · rcases Finset.mem_insert.1 h1 with e | e
      · exact absurd e Sum.inr_ne_inl
      · exact absurd (Finset.mem_singleton.1 e) Sum.inr_ne_inl
  · intro hz
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact ⟨Finset.mem_insert_self _ _, by rw [h.edge]; simp [vertexOf]⟩
    · rw [Finset.mem_singleton] at hz
      subst hz
      refine ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ?_⟩
      rw [← h.edge, D.pair_pair]
      exact Finset.mem_insert_self _ _

/-- The collapse costs one dimension more than the slopes of the edge. -/
theorem card_moved : (movedSlots (setRepresentative ({Sum.inl a, Sum.inl b} :
    Finset (Fin t ⊕ Fin s)) (Sum.inl a))).card = 3 := by
  have e : movedSlots (setRepresentative ({Sum.inl a, Sum.inl b} : Finset (Fin t ⊕ Fin s))
      (Sum.inl a)) = Finset.univ.image fun k : Fin 3 => Sum.inl (b, k) := by
    ext z
    rw [mem_movedSlots, setRepresentative, Finset.mem_image]
    constructor
    · intro hz
      split_ifs at hz with hm
      · rcases z with ⟨c, k⟩ | l
        · rcases Finset.mem_insert.1 hm with e | e
          · exact absurd e.symm hz
          · exact ⟨k, Finset.mem_univ _, by rw [Sum.inl_injective (Finset.mem_singleton.1 e)]⟩
        · rcases Finset.mem_insert.1 hm with e | e
          · exact absurd e.symm hz
          · exact absurd (Finset.mem_singleton.1 e) Sum.inr_ne_inl
      · exact absurd rfl hz
    · rintro ⟨k, -, rfl⟩
      rw [if_pos (show vertexOf (Sum.inl (b, k) : HalfEdge (Fin t) (Fin s)) ∈
        ({Sum.inl a, Sum.inl b} : Finset (Fin t ⊕ Fin s)) from
          Finset.mem_insert_of_mem (Finset.mem_singleton_self _))]
      exact fun e => h.ne (Sum.inl_injective e)
  rw [e, Finset.card_image_of_injective _ fun k l e => by simpa using e, Finset.card_fin]

variable (hx : x ≠ i) (hy : y ≠ j)
include hx hy

omit hx hy in
theorem slots_ne (x y : Fin 3) :
    (Sum.inl (a, x) : HalfEdge (Fin t) (Fin s)) ≠ Sum.inl (b, y) := fun e =>
  h.ne (Prod.ext_iff.1 (Sum.inl_injective e)).1

/-- The exchanged diagram again has a single edge. -/
theorem conj : IsSingleEdge (D.conj (Equiv.swap (Sum.inl (a, x)) (Sum.inl (b, y)))) a b i j := by
  set g := Equiv.swap (Sum.inl (a, x) : HalfEdge (Fin t) (Fin s)) (Sum.inl (b, y))
  have hfix : ∀ z, z ≠ Sum.inl (a, x) → z ≠ Sum.inl (b, y) → g z = z := fun z h1 h2 =>
    Equiv.swap_apply_of_ne_of_ne h1 h2
  have hout : ∀ z : HalfEdge (Fin t) (Fin s),
      vertexOf z ∉ ({Sum.inl a, Sum.inl b} : Finset (Fin t ⊕ Fin s)) → g z = z := fun z hz =>
    hfix z (fun e => hz (e ▸ Finset.mem_insert_self _ _))
      (fun e => hz (e ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  have hpair : ∀ z, (D.conj g).pair (g z) = g (D.pair z) := fun z => map_pair_apply g D z
  have hgi : g (Sum.inl (a, i)) = Sum.inl (a, i) :=
    hfix _ (fun e => hx (Prod.ext_iff.1 (Sum.inl_injective e)).2.symm) (h.slots_ne i y)
  have hgj : g (Sum.inl (b, j)) = Sum.inl (b, j) :=
    hfix _ (h.slots_ne x j).symm (fun e => hy (Prod.ext_iff.1 (Sum.inl_injective e)).2.symm)
  have key : ∀ z z', g z' = z → vertexOf (D.pair z') ∉
      ({Sum.inl a, Sum.inl b} : Finset (Fin t ⊕ Fin s)) →
      vertexOf ((D.conj g).pair z) ∉ ({Sum.inl a, Sum.inl b} : Finset (Fin t ⊕ Fin s)) :=
    fun z z' e hz => by rw [← e, hpair, hout _ hz]; exact hz
  refine ⟨h.ne, ?_, fun k hk => ?_, fun k hk => ?_⟩
  · rw [← hgi, hpair, h.edge, hgj]
  · by_cases e : k = x
    · exact key _ (Sum.inl (b, y)) (by rw [e]; exact Equiv.swap_apply_right _ _) (h.right y hy)
    · exact key _ (Sum.inl (a, k)) (hfix _ (fun e' => e (Prod.ext_iff.1 (Sum.inl_injective e')).2)
        (h.slots_ne k y)) (h.left k hk)
  · by_cases e : k = y
    · exact key _ (Sum.inl (a, x)) (by rw [e]; exact Equiv.swap_apply_left _ _) (h.left x hx)
    · exact key _ (Sum.inl (b, k)) (hfix _ (h.slots_ne x k).symm
        (fun e' => e (Prod.ext_iff.1 (Sum.inl_injective e')).2)) (h.right k hk)

/-- The jumps of the exchanged diagram at the block. -/
theorem blockSum_conj {T : Finset (HalfEdge (Fin t) (Fin s))} (hT : D.IsEdgeDirection T)
    (Φ : (LegPair col → SignType) → ℝ) {u : HalfEdge (Fin t) (Fin s) → ℝ}
    (hne : blockSum p v w col D Φ ψ T {Sum.inl a, Sum.inl b} u ≠ 0) :
    blockSum p v w col (D.conj (Equiv.swap (Sum.inl (a, x)) (Sum.inl (b, y)))) Φ ψ
        (T.map (Equiv.swap (Sum.inl (a, x)) (Sum.inl (b, y))).toEmbedding)
        {Sum.inl a, Sum.inl b} (u ∘ Equiv.swap (Sum.inl (a, x)) (Sum.inl (b, y))) =
      -blockSum p v w col D Φ ψ T {Sum.inl a, Sum.inl b} u := by
  set g := Equiv.swap (Sum.inl (a, x) : HalfEdge (Fin t) (Fin s)) (Sum.inl (b, y)) with hg
  set D' := D.conj g with hD'
  set T' := T.map g.toEmbedding with hTg
  have hT' : D'.IsEdgeDirection T' := Invariance.isEdgeDirection_map g hT
  set S : Finset (Fin t ⊕ Fin s) := {Sum.inl a, Sum.inl b} with hSdef
  obtain ⟨ξ, c₀, hξ, hSξ, hc₀, hr₀, heq⟩ :=
    exists_point_of_blockSum_ne_zero p v w col D Φ ψ hT hne
  set L := planeSystem p v w col D T with hL
  set L' := planeSystem p v w col D' T' with hL'
  set r := setRepresentative S (Sum.inl a) with hr
  have hrep : IsRepresentative col r := by
    refine ⟨fun c => ?_, fun l => ⟨l, ?_, rfl⟩⟩
    · by_cases hc : c ∈ S
      · simp only [r, setRepresentative, if_pos hc,
          if_pos (show Sum.inl a ∈ S from Finset.mem_insert_self _ _)]
      · simp only [r, setRepresentative, if_neg hc]
    · simp [r, setRepresentative, hSdef]
  set Z := innerSlots D S with hZdef
  set V := LinearMap.ker (offset p v w col r).linear
  have hdim : finrank ℝ V + Z.card + 1 = Fintype.card (LineIndex (HalfEdge (Fin t) (Fin s))) := by
    have h1 := finrank_offset_ker p v w col hrep
    have h2 : (movedSlots r).card = 3 := h.card_moved
    have h3 : Z.card = 2 := by rw [hZdef, h.innerSlots_eq, Finset.card_pair (h.slots_ne i j)]
    have h4 : finrank ℝ V = finrank ℝ (LinearMap.ker (offset p v w col r).linear) := rfl
    omega
  have hgg : ∀ z, g (g z) = z := fun z => Equiv.swap_apply_self _ _ z
  have hgS : ∀ z, r (vertexOf (g z)) = r (vertexOf z) ∧
      (vertexOf z ∉ S → g z = z) := fun z => by
    have hab : ∀ z', z' = Sum.inl (a, x) ∨ z' = Sum.inl (b, y) → vertexOf z' ∈ S := by
      rintro z' (rfl | rfl) <;> simp [hSdef, vertexOf]
    by_cases e : z = Sum.inl (a, x) ∨ z = Sum.inl (b, y)
    · refine ⟨?_, fun hz => absurd (hab z e) hz⟩
      rcases e with rfl | rfl <;> simp [g, r, setRepresentative, hab]
    · rw [not_or] at e
      rw [hg, Equiv.swap_apply_of_ne_of_ne e.1 e.2]
      exact ⟨rfl, fun _ => rfl⟩
  have hpair : ∀ z, D'.pair (g z) = g (D.pair z) := fun z => map_pair_apply g D z
  have hmem : ∀ z, z ∈ T' ↔ g z ∈ T := fun z => by
    rw [hTg, Finset.mem_map_equiv, hg, Equiv.symm_swap]
  have htail : ∀ z, tailIn D' T' z = g (tailIn D T (g z)) := fun z => by
    simp only [tailIn, hmem, apply_ite g, hgg]
    refine if_congr Iff.rfl rfl ?_
    conv_lhs => rw [← hgg z, hpair]
  -- the differences along the edges where the vertices coincide
  have hlin : ∀ z k, ∀ q, (offset p v w col r).linear q = 0 →
      (planeDiff p v w col D' (g z) k).linear q = (planeDiff p v w col D z k).linear q := by
    intro z k q hq
    simp only [planeDiff, AffineMap.sub_linear, LinearMap.sub_apply, hpair]
    rw [linear_planePoint_eq_of_offset p v w col hrep hq (vertexOf (g (D.pair z))),
      linear_planePoint_eq_of_offset p v w col hrep hq (vertexOf (g z)),
      linear_planePoint_eq_of_offset p v w col hrep hq (vertexOf (D.pair z)),
      linear_planePoint_eq_of_offset p v w col hrep hq (vertexOf z), (hgS (D.pair z)).1, (hgS z).1]
  have hpt : ∀ c k, planePoint p v w col c k ξ = planePoint p v w col (r c) k ξ := fun c k => by
    by_cases hc : c ∈ S
    · simp only [r, setRepresentative, if_pos hc]
      exact (hSξ _ _).2 (Or.inr ⟨hc, Finset.mem_insert_self _ _⟩) k
    · simp [r, setRepresentative, hc]
  have hval : ∀ z k, planeDiff p v w col D' (g z) k ξ = planeDiff p v w col D z k ξ := by
    intro z k
    simp only [planeDiff, AffineMap.coe_sub, Pi.sub_apply, hpair]
    rw [hpt (vertexOf (g (D.pair z))), hpt (vertexOf (g z)), hpt (vertexOf (D.pair z)),
      hpt (vertexOf z), (hgS (D.pair z)).1, (hgS z).1]
  have hgZ : ∀ z ∈ Z, g z = z := fun z hz => by
    rw [hZdef, h.innerSlots_eq, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact Equiv.swap_apply_of_ne_of_ne
        (fun e => hx (Prod.ext_iff.1 (Sum.inl_injective e)).2.symm) (h.slots_ne i y)
    · exact Equiv.swap_apply_of_ne_of_ne (h.slots_ne x j).symm
        (fun e => hy (Prod.ext_iff.1 (Sum.inl_injective e)).2.symm)
  have hZpair : ∀ z ∈ Z, D.pair z ∈ Z := fun z hz => by
    rw [hZdef, h.innerSlots_eq, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
    rcases hz with rfl | rfl
    · exact Or.inr h.edge
    · exact Or.inl (by rw [← h.edge, D.pair_pair])
  have hperm : ∀ z, g z ∈ Z ↔ z ∈ Z := fun z =>
    ⟨fun hz => by
      have := hgZ _ hz
      rw [hgg] at this
      rwa [this],
    fun hz => (hgZ z hz).symm ▸ hz⟩
  have hsame : ∀ z ∈ Z, ∀ k, planeDiff p v w col D' z k = planeDiff p v w col D z k := fun z hz k => by
    have e : D'.pair z = D.pair z := by
      conv_lhs => rw [← hgZ z hz, hpair, hgZ _ (hZpair z hz)]
    simp only [planeDiff, e]
  have htailZ : ∀ z ∈ Z, tailIn D T z ∈ Z := fun z hz => by
    simp only [tailIn]
    split_ifs
    · exact hz
    · exact hZpair z hz
  have htl : ∀ z ∈ Z, tailIn D' T' z = tailIn D T z := fun z hz => by
    rw [htail, hgZ z hz, hgZ _ (htailZ z hz)]
  let E : LineSystem.Exchange L L' Z V :=
    { map := LinearMap.id
      perm := g
      sign := fun _ => 1
      perm_mem := hperm
      num_map := fun z hz q => by
        simp only [hL, hL', planeSystem_num, LinearMap.id_apply, one_mul, htl z hz,
          hsame _ (htailZ z hz), hmem, hgZ z hz]
      den_map := fun z hz q => by
        simp only [hL, hL', planeSystem_den, LinearMap.id_apply, one_mul, htl z hz,
          hsame _ (htailZ z hz), hgZ z hz]
      fixed := fun _ _ => rfl
      num_fixed := fun z _ q hq => by
        simp only [hL, hL', planeSystem_num, one_mul, htail, hmem]
        exact hlin _ _ q hq
      den_fixed := fun z _ q hq => by
        simp only [hL, hL', planeSystem_den, one_mul, htail]
        exact hlin _ _ q hq
      norm_fixed := fun _ _ => rfl
      collapsed := fun q hq z hz => by
        refine (planeSystem_eq_zero_of_offset p v w col D hrep T ?_).2 q hq
        obtain ⟨e1, e2⟩ := (Finset.mem_filter.1 hz).2
        simp only [r, setRepresentative, S] at e1 e2 ⊢
        rw [if_pos e1, if_pos e2] }
  set cc := planeDiff p v w col D (Sum.inl (a, i)) 2
  have hiZ : Sum.inl (a, i) ∈ Z := by rw [hZdef, h.innerSlots_eq]; exact Finset.mem_insert_self _ _
  have hjZ : Sum.inl (b, j) ∈ Z := by
    rw [hZdef, h.innerSlots_eq]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hcV : ∀ q ∈ V, cc.linear q = 0 := fun q hq =>
    (planeDiff_eq_zero_of_offset p v w col D hrep (by rw [h.edge]; simp [r, setRepresentative, S, vertexOf]) 2).2 q hq
  -- the constraints that vanish are the two halves of the edge
  have honly : ∀ c, planeConstraint p v w col D c ξ = 0 →
      ∃ z ∈ Z, c = Sum.inl z := by
    intro c hc
    rcases c with z | q
    · refine ⟨z, ?_, rfl⟩
      rcases (planeConstraint_eq_zero_iff p v w col D hT hξ hSξ _).1 hc with e | e
      · exfalso
        have e : vertexOf z = vertexOf (D.pair z) := e
        rcases z with ⟨c', k⟩ | l
        · by_cases hcS : (Sum.inl c' : Fin t ⊕ Fin s) ∈ S
          · have hz : (Sum.inl (c', k) : HalfEdge (Fin t) (Fin s)) ∈ Z :=
              mem_innerSlots.2 ⟨hcS, by rw [← e]; exact hcS⟩
            rw [hZdef, h.innerSlots_eq, Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with e' | e'
            · rw [e'] at e
              rw [h.edge] at e
              exact h.ne (Sum.inl_injective e)
            · rw [e'] at e
              rw [← h.edge, D.pair_pair] at e
              exact h.ne (Sum.inl_injective (by rw [h.edge] at e; exact e.symm))
          · refine hne (heq.trans (pointJump_eq_zero p v w col D Φ ψ (c := Sum.inl (Sum.inl (c', k))) hc ?_))
            change (planeDiff p v w col D (Sum.inl (c', k)) 2).linear _ = 0
            simp only [planeDiff, AffineMap.sub_linear, LinearMap.sub_apply]
            rw [← e, sub_self]
        · refine hne (heq.trans (pointJump_eq_zero p v w col D Φ ψ (c := Sum.inl (Sum.inr l)) hc ?_))
          change (planeDiff p v w col D (Sum.inr l) 2).linear _ = 0
          simp only [planeDiff, AffineMap.sub_linear, LinearMap.sub_apply]
          rw [← e, sub_self]
      · exact mem_innerSlots.2 e
    · exfalso
      rcases (planeConstraint_eq_zero_iff p v w col D hT hξ hSξ _).1 hc with e | e
      · exact q.2.1 (Sum.inr_injective e)
      · simp [constraintEnds, hSdef] at e
  have hcc : cc.linear (L.direction u) ≠ 0 := by
    obtain ⟨z, hz, rfl⟩ := honly c₀ hc₀
    rw [hZdef, h.innerSlots_eq, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hr₀
    · intro e0
      refine hr₀ ?_
      change (planeDiff p v w col D (Sum.inl (b, j)) 2).linear (L.direction u) = 0
      rw [← h.edge, planeDiff_pair, AffineMap.neg_linear, LinearMap.neg_apply, neg_eq_zero]
      exact e0
  have hd : (L.borderedMatrix cc u).det ≠ 0 := by rwa [← LineSystem.linear_direction]
  have hdet := E.det_mul hd hcV (η := 1) (fun q => by simp [E]) hdim
  change (L'.borderedMatrix cc (u ∘ g)).det * LinearMap.det (LinearMap.id : PlaneCoord t s →ₗ[ℝ] _) =
    1 * (∏ _z, (1 : ℝ)) * ((Equiv.Perm.sign g : ℤ) : ℝ) * (L.borderedMatrix cc u).det at hdet
  rw [LinearMap.det_id, mul_one, Finset.prod_const_one, mul_one, one_mul,
    Equiv.Perm.sign_swap (h.slots_ne x y), Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
    neg_one_mul] at hdet
  have hd' : (L'.borderedMatrix cc (u ∘ g)).det ≠ 0 := by rw [hdet]; exact neg_ne_zero.2 hd
  have hξ' : L'.OnLine (u ∘ g) ξ := by
    refine ⟨fun z => ?_, hξ.2⟩
    simp only [hL', planeSystem_num, planeSystem_den, htail, hval, hmem, Function.comp_apply]
    exact hξ.1 (g z)
  set τ : Constraint t col → Constraint t col := Sum.map g id
  have hcon : ∀ c, planeConstraint p v w col D' (τ c) ξ = planeConstraint p v w col D c ξ := fun c => by
    rcases c with z | q
    · exact hval z 2
    · rfl
  have hττ : ∀ c, τ (τ c) = c := fun c => by
    rcases c with z | q
    · exact congrArg Sum.inl (hgg z)
    · rfl
  have hrate : ∀ z ∈ Z, constraintRate p v w col D' T' (u ∘ g) (Sum.inl z) =
      -constraintRate p v w col D T u (Sum.inl z) := by
    intro z hz
    have hzc : planeDiff p v w col D z 2 = cc ∨ planeDiff p v w col D z 2 = -cc := by
      have hz' := hz
      rw [hZdef, h.innerSlots_eq, Finset.mem_insert, Finset.mem_singleton] at hz'
      rcases hz' with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (by rw [← h.edge, planeDiff_pair])
    change (planeDiff p v w col D' z 2).linear (L'.direction (u ∘ g)) =
      -(planeDiff p v w col D z 2).linear (L.direction u)
    rw [hsame z hz]
    rcases hzc with e | e
    · rw [e, L'.linear_direction, L.linear_direction, hdet]
    · rw [e, AffineMap.neg_linear, LinearMap.neg_apply, LinearMap.neg_apply, L'.linear_direction,
        L.linear_direction, hdet]
  set a₁ := fun c => planeConstraint p v w col D c ξ
  set b₁ := constraintRate p v w col D T u
  have hside : ∀ sg c, sideSigns (fun c => planeConstraint p v w col D' c ξ)
      (constraintRate p v w col D' T' (u ∘ g)) sg (τ c) = sideSigns a₁ b₁ (-sg) c := by
    intro sg c
    simp only [sideSigns, hcon, a₁]
    split_ifs with hc
    · obtain ⟨z, hz, rfl⟩ := honly c hc
      have e : τ (Sum.inl z) = Sum.inl z := congrArg Sum.inl (hgZ z hz)
      rw [e, hrate z hz, Left.sign_neg, mul_neg, neg_mul]
    · rfl
  have hflip : ∀ sg, orientedWeight col T' Φ (sideSigns (fun c => planeConstraint p v w col D' c ξ)
      (constraintRate p v w col D' T' (u ∘ g)) sg) = orientedWeight col T Φ (sideSigns a₁ b₁ (-sg)) := by
    intro sg
    set σ' := sideSigns (fun c => planeConstraint p v w col D' c ξ)
      (constraintRate p v w col D' T' (u ∘ g)) sg
    rw [orientedWeight, orientedWeight]
    have hiff : (∃ c, σ' c = 0) ↔ ∃ c, sideSigns a₁ b₁ (-sg) c = 0 :=
      ⟨fun ⟨c, e⟩ => ⟨τ c, (hside sg (τ c)).symm.trans (by rw [hττ]; exact e)⟩,
        fun ⟨c, e⟩ => ⟨τ c, (hside sg c).trans e⟩⟩
    rw [if_congr hiff rfl rfl]
    split_ifs
    · rfl
    congr 1
    · rw [hTg, Finset.prod_map]
      exact Finset.prod_congr rfl fun z _ => by
        rw [← hside sg (Sum.inl z)]
        rfl
    · exact congrArg Φ (funext fun q => hside sg (Sum.inr q))
  have hpj : pointJump p v w col D' Φ ψ T' ξ (u ∘ g) = -pointJump p v w col D Φ ψ T ξ u := by
    simp only [pointJump, jump]
    rw [hflip 1, hflip (-1), neg_neg]
    ring
  rw [blockSum_eq p v w col D' Φ ψ hT' hξ' hSξ (c₀ := Sum.inl (Sum.inl (a, i))) ?_ ?_, hpj, heq]
  · change planeDiff p v w col D' (Sum.inl (a, i)) 2 ξ = 0
    rw [hsame _ hiZ]
    obtain ⟨z, hz, rfl⟩ := honly c₀ hc₀
    rw [hZdef, h.innerSlots_eq, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hc₀
    · have e : planeDiff p v w col D (Sum.inl (b, j)) 2 ξ = 0 := hc₀
      rw [← h.edge, planeDiff_pair] at e
      simpa using e
  · rw [hrate _ hiZ]
    exact neg_ne_zero.2 hcc

/-- **The exchange changes the sign of the value of the block.** -/
theorem blockValue_conj {T : Finset (HalfEdge (Fin t) (Fin s))} (hT : D.IsEdgeDirection T)
    {T' : Finset (HalfEdge (Fin t) (Fin s))}
    (hT' : (D.conj (Equiv.swap (Sum.inl (a, x)) (Sum.inl (b, y)))).IsEdgeDirection T')
    (Φ : (LegPair col → SignType) → ℝ) :
    blockValue p v w col (D.conj (Equiv.swap (Sum.inl (a, x)) (Sum.inl (b, y)))) Φ ψ T'
        {Sum.inl a, Sum.inl b} =
      -blockValue p v w col D Φ ψ T {Sum.inl a, Sum.inl b} := by
  set g := Equiv.swap (Sum.inl (a, x) : HalfEdge (Fin t) (Fin s)) (Sum.inl (b, y)) with hg
  set D' := D.conj g with hD'
  have hT₁ : D'.IsEdgeDirection (T.map g.toEmbedding) := Invariance.isEdgeDirection_map g hT
  rw [blockValue_tails p v w col D' Φ ψ hT₁ hT', blockValue, blockValue, ← integral_neg,
    ← integral_comp_perm g
    (fun u => slopeProduct D' (T.map g.toEmbedding) u *
      blockSum p v w col D' Φ ψ (T.map g.toEmbedding) {Sum.inl a, Sum.inl b} u)]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  have hgg : ∀ z, g (g z) = z := fun z => Equiv.swap_apply_self _ _ z
  have hρ : slopeProduct D' (T.map g.toEmbedding) (u ∘ g) = slopeProduct D T u := by
    rw [slopeProduct, slopeProduct, Finset.prod_map]
    refine Finset.prod_congr rfl fun z _ => ?_
    simp only [Function.comp_apply, Equiv.coe_toEmbedding]
    rw [show D'.pair (g z) = g (D.pair z) from map_pair_apply g D z, hgg, hgg]
  simp only [hρ]
  by_cases h0 : blockSum p v w col D Φ ψ T {Sum.inl a, Sum.inl b} u = 0
  · rw [h0]
    by_cases h1 : blockSum p v w col D' Φ ψ (T.map g.toEmbedding) {Sum.inl a, Sum.inl b} (u ∘ g) = 0
    · rw [h1]; ring
    have h2 := (h.conj hx hy).blockSum_conj p v w col ψ hx hy hT₁ Φ h1
    rw [show (u ∘ g) ∘ g = u from funext fun z => congrArg u (hgg z),
      show D'.conj g = D by rw [hD', ← conj_mul, Equiv.swap_mul_self, conj_one],
      show (T.map g.toEmbedding).map g.toEmbedding = T by
        ext z; simp [Finset.mem_map_equiv, hg], h0] at h2
    exact absurd (neg_eq_zero.1 h2.symm) h1
  · rw [h.blockSum_conj p v w col ψ hx hy hT Φ h0]
    ring

end IsSingleEdge

variable {p v w col ψ}

/-- The value of a block is additive in the weight of the order. -/
theorem blockValue_add (D : Diagram (Fin t) (Fin s)) {T : Finset (HalfEdge (Fin t) (Fin s))}
    (hT : D.IsEdgeDirection T) (hψ : Measurable ψ) {M : ℝ} (hM : ∀ x, |ψ x| ≤ M)
    (Φ Φ' : (LegPair col → SignType) → ℝ) (S : Finset (Fin t ⊕ Fin s)) :
    blockValue p v w col D (Φ + Φ') ψ T S =
      blockValue p v w col D Φ ψ T S + blockValue p v w col D Φ' ψ T S := by
  rw [blockValue, blockValue, blockValue, ← integral_add
    (integrable_blockSum p v w col D Φ ψ hT hψ hM S) (integrable_blockSum p v w col D Φ' ψ hT hψ hM S)]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only [blockSum, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs
  · simp only [endTerm]
    split_ifs
    · rw [add_zero]
    · have e : ∀ σ, orientedWeight col T (Φ + Φ') σ =
          orientedWeight col T Φ σ + orientedWeight col T Φ' σ := fun σ => by
        simp only [orientedWeight, Pi.add_apply]
        split_ifs <;> ring
      simp only [jump, e]
      ring
  · rw [add_zero]

/-- **Blocks at two vertices joined by one edge in given slots cancel by IHX.** -/
theorem sum_vertices_blockValue_eq_zero [Fintype (Diagram (Fin t) (Fin s))] (hψ : Measurable ψ)
    {M : ℝ} (hM : ∀ x, |ψ x| ≤ M)
    (f : TangleSpace ℝ (fun _ : Fin n => SiteKind.interval) →ₗ[ℝ] ℝ) (a b : Fin t) (i j : Fin 3) :
    ∑ D ∈ Finset.univ.filter (fun D : Diagram (Fin t) (Fin s) => IsSingleEdge D a b i j),
      blockValue p v w col D (orderWeight D col f) ψ D.edgeTails {Sum.inl a, Sum.inl b} = 0 := by
  set 𝒟 := Finset.univ.filter (fun D : Diagram (Fin t) (Fin s) => IsSingleEdge D a b i j)
  set B : Diagram (Fin t) (Fin s) → ((LegPair col → SignType) → ℝ) → ℝ := fun D Φ =>
    blockValue p v w col D Φ ψ D.edgeTails {Sum.inl a, Sum.inl b}
  have hne : ∀ k : Fin 3, k + 1 ≠ k ∧ k + 2 ≠ k := by decide
  have hterm : ∀ x y, x ≠ i → y ≠ j →
      ∑ D ∈ 𝒟, B D (orderWeight (D.conj (Equiv.swap (Sum.inl (a, x)) (Sum.inl (b, y)))) col f) =
        -∑ D ∈ 𝒟, B D (orderWeight D col f) := by
    intro x y hx hy
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij' (fun D => D.conj (Equiv.swap (Sum.inl (a, x)) (Sum.inl (b, y))))
      (fun D => D.conj (Equiv.swap (Sum.inl (a, x)) (Sum.inl (b, y))))
      (fun D hD => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hD).2.conj hx hy⟩)
      (fun D hD => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hD).2.conj hx hy⟩)
      (fun D _ => by rw [← conj_mul, Equiv.swap_mul_self, conj_one])
      (fun D _ => by rw [← conj_mul, Equiv.swap_mul_self, conj_one]) fun D hD => ?_
    simp only [B]
    rw [(Finset.mem_filter.1 hD).2.blockValue_conj p v w col ψ hx hy
      (Invariance.isEdgeDirection_edgeTails D) (Invariance.isEdgeDirection_edgeTails _), neg_neg]
  have h3 : ∑ D ∈ 𝒟, B D (orderWeight D col f) =
      -∑ D ∈ 𝒟, B D (orderWeight D col f) + -∑ D ∈ 𝒟, B D (orderWeight D col f) := by
    refine Eq.trans ?_ (congrArg₂ (· + ·) (hterm (i + 2) (j + 1) (hne i).2 (hne j).1)
      (hterm (i + 2) (j + 2) (hne i).2 (hne j).2))
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun D hD => ?_
    obtain ⟨-, hD⟩ := Finset.mem_filter.1 hD
    simp only [B]
    rw [← blockValue_add D (Invariance.isEdgeDirection_edgeTails D) hψ hM]
    congr 1
    funext σ
    simp only [orderWeight, Pi.add_apply, ← map_add, ← orderClass_ihx D col σ hD.ne hD.edge]
  change ∑ D ∈ 𝒟, B D (orderWeight D col f) = 0
  linarith

end Jacobi.Strands

end
