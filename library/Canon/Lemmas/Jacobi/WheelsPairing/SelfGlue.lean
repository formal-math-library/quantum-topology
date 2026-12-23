import Canon.Lemmas.Jacobi.GaussianParts.Glued
import Canon.Lemmas.Jacobi.GaussianParts.PairWeights
import Canon.Lemmas.Jacobi.GlueStages
import Canon.Lemmas.Jacobi.JoinEmbSum
import Canon.Lemmas.Jacobi.WheelsPairing.PseudoLinear

/-!
# Gluing the legs of one graph to each other

The operator of a product of open diagrams is the composite of the operators. The operator of `s`
struts glues pairs of legs, each set of `s` pairs in `2 ^ s * s!` ways. So the sum, over all
pairings of some legs of a graph, of the glued graphs is a combination of the operators of powers
of the strut.

## Main definitions and results

* `Jacobi.FullOpenSpace.diffOp_mul`: `∂_{xy} = ∂_x ∂_y`.
* `Jacobi.GaussianParts.selfGlue a c`: all pairings of some legs, weighted by `a` for a pair and
  by `c` for a free leg.
* `Jacobi.GaussianParts.selfGlue_eq_sum_diffOp`: it is a combination of operators of struts.
-/

noncomputable section

namespace Jacobi

open Diagram TangleDiagram

namespace FullOpenSpace

variable {k : Type*} [CommRing k]

/-- The operator of a product is the composite of the operators. -/
theorem diffOp_mul (x y z : FullOpenSpace k) :
    diffOp k (x * y) z = diffOp k x (diffOp k y z) := by
  induction x using induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [add_mul, map_add, LinearMap.add_apply, ha, hb]
  | hsmul r a ha => simp only [smul_mul_assoc, map_smul, LinearMap.smul_apply, ha]
  | hof n₁ l₁ C₁ =>
    induction y using induction_on with
    | h0 => simp
    | hadd a b ha hb => simp only [mul_add, map_add, LinearMap.add_apply, ha, hb]
    | hsmul r a ha => simp only [mul_smul_comm, map_smul, LinearMap.smul_apply, ha]
    | hof n₂ l₂ C₂ =>
      induction z using induction_on with
      | h0 => simp
      | hadd a b ha hb => simp only [map_add, ha, hb]
      | hsmul r a ha => simp only [map_smul, ha]
      | hof n₃ l₃ D =>
        simp only [← cls_fin]
        rw [cls_mul_cls, diffOp_cls_cls, diffOp_cls_cls, map_sum, sum_joinEmb]
        refine Finset.sum_congr rfl fun φ₂ _ => ?_
        rw [diffOp_cls_cls]
        refine Finset.sum_congr rfl fun φ₁ _ => ?_
        rw [glue_sum_sum C₁ C₂ D φ₂ φ₁ _ _
          (glueValid_of_involutive _ (matching_matching φ₁)), cls_map]

variable {W M : Type*} [Fintype W] [DecidableEq W] [Fintype M] [DecidableEq M]

/-- A graph without legs passes unchanged through an operator. -/
theorem diffOp_cls_mul (c : FullOpenSpace k) (K : Diagram W M) [IsEmpty M]
    (x : FullOpenSpace k) : diffOp k c (cls k K * x) = cls k K * diffOp k c x := by
  induction c using induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb, mul_add]
  | hsmul r a ha => simp only [map_smul, LinearMap.smul_apply, ha, mul_smul_comm]
  | hof n l C =>
    induction x using induction_on with
    | h0 => simp
    | hadd a b ha hb => simp only [mul_add, map_add, ha, hb]
    | hsmul r a ha => simp only [mul_smul_comm, map_smul, ha]
    | hof n' l' D =>
      simp only [← cls_fin]
      rw [cls_mul_cls, diffOp_cls_cls, diffOp_cls_cls, Finset.mul_sum]
      refine (Fintype.sum_bijective (fun ψ : Fin l ↪ Fin l' => ψ.trans Function.Embedding.inr)
        ⟨fun a b e => Function.Embedding.ext fun i => Sum.inr_injective (DFunLike.congr_fun e i),
          fun φ => ?_⟩ _ _ fun ψ => ?_).symm
      · have h : ∀ i, ∃ j, φ i = Sum.inr j := fun i => by
          rcases hi : φ i with a | a
          · exact isEmptyElim a
          · exact ⟨a, rfl⟩
        choose f hf using h
        exact ⟨⟨f, fun a b e => φ.injective ((hf a).trans ((congrArg Sum.inr e).trans
           (hf b).symm))⟩,
          Function.Embedding.ext fun i => (hf i).symm⟩
      · rw [glue_sum_right ψ C D K ((C.sum D).glueValid_of_involutive (matching_matching ψ)),
          cls_map, cls_mul_cls]

/-- A combination of graphs without legs passes unchanged through an operator. -/
theorem diffOp_ofSpace_mul (c : FullOpenSpace k) (b : Space k Empty) (x : FullOpenSpace k) :
    diffOp k c (ofSpace k Empty b * x) = ofSpace k Empty b * diffOp k c x := by
  induction b using Space.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, add_mul, ha, hb]
  | hsmul r a ha => simp only [map_smul, smul_mul_assoc, ha]
  | hof n K => rw [← Diagram.cls_fin, ofSpace_cls, diffOp_cls_mul]

end FullOpenSpace

/-- The graph of `s` struts whose ends are named by their strut and a side. -/
def Diagram.strutEnds (s : ℕ) : Diagram (Fin 0) (Fin s × Bool) where
  pair := Equiv.sumCongr (Equiv.refl _)
    (Equiv.prodCongr (Equiv.refl _) ⟨not, not, Bool.not_not, Bool.not_not⟩)
  pair_pair := by rintro (⟨v, _⟩ | ⟨i, b⟩) <;> simp
  pair_ne := by
    rintro (⟨v, _⟩ | ⟨i, b⟩)
    · exact v.elim0
    · simp

namespace GaussianParts

open FullOpenSpace

section struts

variable {k : Type*} [CommRing k]

/-- The class of `s` struts is the power of the strut. -/
theorem cls_strutEnds (s : ℕ) :
    FullOpenSpace.cls k (strutEnds s) = FullOpenSpace.of k 0 2 OpenGraph.strut ^ s := by
  induction s with
  | zero =>
    rw [pow_zero, FullOpenSpace.cls_eq_of _ (Equiv.refl (Fin 0)) (Equiv.equivOfIsEmpty _ (Fin 0)),
      of_zero_zero]
  | succ s ih =>
    let g : (Fin s × Bool) ⊕ Fin 2 ≃ Fin (s + 1) × Bool :=
      (Equiv.sumCongr (Equiv.refl _) (finTwoEquiv.trans (Equiv.uniqueProd Bool (Fin 1)).symm)).trans
        ((Equiv.sumProdDistrib _ _ _).symm.trans (Equiv.prodCongr finSumFinEquiv (Equiv.refl Bool)))
    rw [pow_succ, ← ih, ← FullOpenSpace.cls_fin (R := k) 0 2 OpenGraph.strut,
       FullOpenSpace.cls_mul_cls,
      ← FullOpenSpace.cls_map ((strutEnds s).sum OpenGraph.strut) (Equiv.sumEmpty (Fin 0) (Fin 0))
         g]
    congr 1
    refine Diagram.ext fun z => ?_
    obtain ⟨z, rfl⟩ := (Equiv.sumCongr (Equiv.prodCongr (Equiv.sumEmpty (Fin 0) (Fin 0))
      (Equiv.refl (Fin 3))) g).surjective z
    rw [Diagram.map_pair_apply]
    rcases z with ⟨v, i⟩ | ⟨i, b⟩ | j
    · exact (v.elim Fin.elim0 Fin.elim0)
    · rfl
    · fin_cases j <;> rfl

variable {L : Type*} [Fintype L] [DecidableEq L] {s : ℕ}

open Classical in
/-- The pairing of the legs at which the two ends of the struts arrive. -/
def strutPairs (e : Fin s × Bool ↪ L) : LegPairs L :=
  ⟨fun l => if h : l ∈ Set.range e then e (flipEnds h.choose) else l, fun l => by
    by_cases h : l ∈ Set.range e
    · have h' : e (flipEnds h.choose) ∈ Set.range e := ⟨_, rfl⟩
      simp only [dif_pos h, dif_pos h']
      rw [e.injective h'.choose_spec, flipEnds_flipEnds, h.choose_spec]
    · simp only [dif_neg h]⟩

omit [Fintype L] in
/-- The two ends of a strut are paired. -/
theorem strutPairs_apply (e : Fin s × Bool ↪ L) (z : Fin s × Bool) :
    (strutPairs e).1 (e z) = e (flipEnds z) := by
  have h : e z ∈ Set.range e := ⟨z, rfl⟩
  simp only [strutPairs, dif_pos h, e.injective h.choose_spec]

omit [Fintype L] in
/-- A leg at which no strut arrives stays free. -/
theorem strutPairs_apply_of_notMem (e : Fin s × Bool ↪ L) {l : L} (h : l ∉ Set.range e) :
    (strutPairs e).1 l = l :=
  dif_neg h

omit [Fintype L] in
/-- The legs that are paired are those at which the struts arrive. -/
theorem strutPairs_ne_iff (e : Fin s × Bool ↪ L) (l : L) :
    (strutPairs e).1 l ≠ l ↔ l ∈ Set.range e := by
  refine ⟨fun h => by_contra fun h' => h (strutPairs_apply_of_notMem e h'), ?_⟩
  rintro ⟨z, rfl⟩ h
  rw [strutPairs_apply] at h
  exact (isEmpty_fixed_flipEnds s).false ⟨z, e.injective h⟩

/-- The legs left free by the struts. -/
def strutFreeEquiv (e : Fin s × Bool ↪ L) :
    {l : L // (strutPairs e).1 l = l} ≃
      {x : (Fin s × Bool) ⊕ L // matching e x = x} where
  toFun l := ⟨Sum.inr l.1, matching_inr_of_not_exists e fun h =>
    (strutPairs_ne_iff e l.1).mpr h l.2⟩
  invFun x := ⟨freeLeg e x, strutPairs_apply_of_notMem e fun ⟨z, hz⟩ => by
    obtain ⟨y, hy, hy'⟩ := (matching_eq_self_iff e x.1).mp x.2
    exact hy' ⟨z, Sum.inr_injective ((congrArg Sum.inr hz).trans ((inr_freeLeg e x).trans hy))⟩⟩
  left_inv _ := rfl
  right_inv x := Subtype.ext (inr_freeLeg e x)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Gluing struts to legs is pairing the legs. -/
theorem glue_strutEnds (G : Diagram V L) (e : Fin s × Bool ↪ L) :
    ((strutEnds s).sum G).glue (matching e)
        ((glueValid_of_involutive _ (matching_matching e))) =
      (G.glue (strutPairs e).1 (G.glueValid_of_involutive (strutPairs e).2)).map
        (halfEdgeEquiv (Equiv.emptySum (Fin 0) V).symm (strutFreeEquiv e)) := by
  set G' := (strutEnds s).sum G
  set ι : HalfEdge V L → HalfEdge (Fin 0 ⊕ V) ((Fin s × Bool) ⊕ L) :=
    fun y => sumEquiv (Fin 0) V (Fin s × Bool) L (Sum.inr y) with hι
  refine G'.glue_eq_map_of_reach (matching_matching e) _ _ _ fun a => ?_
  have hincl : ∀ b : HalfEdge V {l : L // (strutPairs e).1 l = l},
      glueIncl (matching e)
        (halfEdgeEquiv (Equiv.emptySum (Fin 0) V).symm (strutFreeEquiv e) b) =
        ι (glueIncl (strutPairs e).1 b) := by
    rintro (⟨v, i⟩ | l) <;> rfl
  rw [hincl, hincl, glueIncl_glue_pair]
  have key : ∀ {u v : HalfEdge V L}, G.Reach (strutPairs e).1 u v →
      G'.Reach (matching e) (ι u) (ι v) := by
    intro u v h
    induction h with
    | refl => exact Reach.refl _ _ _
    | @tail b c _ hbc ih =>
      refine ih.trans ?_
      rcases hbc with rfl | rfl
      · rw [hι]
        simp only
        rw [← sum_pair_inr (strutEnds s) G]
        exact reach_pair _ _ _
      · rcases b with b | l
        · exact Reach.refl _ _ _
        by_cases hl : l ∈ Set.range e
        swap
        · rw [legMap_inr, strutPairs_apply_of_notMem e hl]
          exact Reach.refl _ _ _
        obtain ⟨z, rfl⟩ := hl
        have h1 : G'.Reach (matching e) (ι (Sum.inr (e z)))
            (Sum.inr (Sum.inl z)) := by
          have := reach_legMap G' (matching e) (ι (Sum.inr (e z)))
          rwa [show legMap (matching e) (ι (Sum.inr (e z))) = Sum.inr (Sum.inl z) from
            congrArg Sum.inr (matching_inr_apply e z)] at this
        have h2 : G'.Reach (matching e) (Sum.inr (Sum.inl z))
            (Sum.inr (Sum.inl (flipEnds z))) := by
          have := reach_pair G' (matching e) (Sum.inr (Sum.inl z))
          rwa [show G'.pair (Sum.inr (Sum.inl z)) = Sum.inr (Sum.inl (flipEnds z)) from
            (sum_pair_inl (strutEnds s) G (Sum.inr z)).trans rfl] at this
        have h3 := reach_legMap G' (matching e) (Sum.inr (Sum.inl (flipEnds z)))
        rw [legMap_inr, matching_inl, ← strutPairs_apply] at h3
        exact h1.trans (h2.trans h3)
  exact key (reach_glueEnd G _ _)

end struts

section counting

variable {k : Type*} [Field k] [CharZero k] {L : Type} [Fintype L] [DecidableEq L]

omit [CharZero k] in
open Classical in
/-- Each set of `s` pairs is reached by `2 ^ s * s!` injections of the ends of `s` struts. -/
theorem card_fibre_strutPairs (s : ℕ) (m : LegPairs L) :
    ((Finset.univ.filter fun e : Fin s × Bool ↪ L => strutPairs e = m).card : k) =
      if (movedPairs m.1).card = s then (2 : k) ^ s * (s.factorial : k) else 0 := by
  split_ifs with hs
  · let M := {l : L // m.1 l ≠ l}
    let ι : Fin s ≃ movedPairs m.1 := (Fintype.equivFinOfCardEq (by simpa using hs)).symm
    let e₀ : Fin s × Bool ≃ M := (Equiv.prodCongr ι (Equiv.refl Bool)).trans (pairEnds m)
    have hm : ∀ j b, (e₀ (j, !b)).1 = m.1 (e₀ (j, b)).1 := fun j b => pairEnds_not m (ι j) b
    have h0 := sum_fibre_strutLegPairs (p := 1) (fun _ _ => (1 : k)) (fun _ : M => 0) e₀
    simp only [Finset.prod_const_one, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, one_add_one_eq_two] at h0
    have hm0 : ∀ l : M, ((strutLegPairs e₀).1 l).1 = m.1 l.1 := fun l => by
      obtain ⟨⟨j, b⟩, rfl⟩ := e₀.surjective l
      simp only [strutLegPairs, Equiv.symm_apply_apply]
      exact hm j b
    rw [mul_comm, ← h0]
    congr 1
    refine (Finset.card_bij (fun (e : Fin s × Bool ≃ M) _ =>
      e.toEmbedding.trans (Function.Embedding.subtype _)) (fun e he => ?_)
      (fun e _ e' _ h => Equiv.ext fun z => Subtype.ext (DFunLike.congr_fun h z))
      fun f hf => ?_).symm
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext (funext fun l => ?_)⟩
      set f : Fin s × Bool ↪ L := e.toEmbedding.trans (Function.Embedding.subtype _)
      by_cases hl : m.1 l = l
      · rw [strutPairs_apply_of_notMem f fun ⟨z, hz⟩ => (e z).2 (by
          have : (e z).1 = l := hz
          rw [this, hl]), hl]
      · obtain ⟨z, hz⟩ := e.surjective ⟨l, hl⟩
        have h1 := hm0 ⟨l, hl⟩
        rw [← (Finset.mem_filter.mp he).2, ← hz] at h1
        simp only [strutLegPairs, Equiv.symm_apply_apply] at h1
        have hzl : f z = l := congrArg Subtype.val hz
        rw [← hzl, strutPairs_apply]
        exact h1.trans (congrArg m.1 (rfl : (e z).1 = f z))
    · obtain rfl := (Finset.mem_filter.mp hf).2
      let f' : Fin s × Bool ≃ M := Equiv.ofBijective
        (fun z => ⟨f z, (strutPairs_ne_iff f _).mpr ⟨z, rfl⟩⟩)
        ⟨fun a b h => f.injective (congrArg Subtype.val h), fun l => by
          obtain ⟨z, hz⟩ := (strutPairs_ne_iff f l.1).mp l.2
          exact ⟨z, Subtype.ext hz⟩⟩
      refine ⟨f', Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext (funext fun l =>
        Subtype.ext ?_)⟩, Function.Embedding.ext fun z => rfl⟩
      obtain ⟨z, rfl⟩ := f'.surjective l
      rw [hm0]
      simp only [strutLegPairs, Equiv.symm_apply_apply]
      exact (strutPairs_apply f z).symm
  · rw [Finset.filter_eq_empty_iff.mpr fun e _ he => hs ?_, Finset.card_empty, Nat.cast_zero]
    have h2 := Fintype.card_congr ((pairEnds m).trans (Equiv.subtypeEquivRight fun l =>
      (show m.1 l ≠ l ↔ l ∈ Set.range e from he ▸ strutPairs_ne_iff e l)))
    rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_coe,
      Set.card_range_of_injective e.injective, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool] at h2
    omega

/-- Gluing all pairings of some legs of a graph, with the weight `a` for every pair and `c` for
every free leg. -/
def selfGlueAt (a c : k) (L : Type) [Fintype L] [DecidableEq L] :
    Space k L →ₗ[k] FullOpenSpace k :=
  ∑ m : LegPairs L, (a ^ (movedPairs m.1).card * c ^ Fintype.card {l : L // m.1 l = l}) •
    (ofSpace k _).comp (Space.contract k 0 m.1 m.2)

omit [CharZero k] in
/-- Renaming the legs does not change the value. -/
theorem selfGlueAt_relabelLegs (a c : k) {M : Type} [Fintype M] [DecidableEq M] (g : L ≃ M)
    (x : Space k L) : selfGlueAt a c M (Space.relabelLegs k g x) = selfGlueAt a c L x := by
  simp only [selfGlueAt, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]
  let e : LegPairs L ≃ LegPairs M := (g.arrowCongr g).subtypeEquiv fun m => by
    refine ⟨fun h l => by simp [h], fun h l => ?_⟩
    simpa using h (g l)
  refine (Fintype.sum_equiv e _ _ fun m => ?_).symm
  have hm : ∀ l, (e m).1 (g l) = g (m.1 l) := fun l => by simp [e]
  rw [movedPairs_congr g m (e m) hm,
    Finset.card_image_of_injective _ (Sym2.map.injective g.injective),
    Space.contract_relabelLegs k 0 g m.2 (e m).2 hm, ofSpace_relabelLegs,
    Fintype.card_congr (g.subtypeEquiv (q := fun l => (e m).1 l = l) fun l => by
      rw [hm, g.apply_eq_iff_eq])]

/-- Gluing all pairings of some legs, on the space of all open diagrams. -/
def selfGlue (a c : k) : FullOpenSpace k →ₗ[k] FullOpenSpace k :=
  liftSpace (fun n => selfGlueAt a c (Fin n)) fun _ σ x => selfGlueAt_relabelLegs a c σ x

omit [CharZero k] in
/-- The value on graphs with named legs. -/
theorem selfGlue_ofSpace (a c : k) (x : Space k L) :
    selfGlue a c (ofSpace k L x) = selfGlueAt a c L x := by
  rw [ofSpace_eq_ofNamed (Fintype.equivFin L), selfGlue, liftSpace_ofNamed, selfGlueAt_relabelLegs]

variable {V : Type} [Fintype V] [DecidableEq V] {G : Diagram V L}

omit [CharZero k] in
/-- The value on a graph with its legs on vertices. -/
theorem selfGlueAt_cls (hG : G.LegsOnVertices) (a c : k) :
    selfGlueAt a c L (G.cls k) = ∑ m : LegPairs L,
      (a ^ (movedPairs m.1).card * c ^ Fintype.card {l : L // m.1 l = l}) •
        FullOpenSpace.cls k (G.glue m.1 (G.glueValid_of_involutive m.2)) := by
  simp only [selfGlueAt, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    Space.contract_cls_of_legsOnVertices hG, ofSpace_cls]

omit [Fintype V] [DecidableEq V] in
/-- The free legs of a pairing are all legs but twice as many as the pairs. -/
theorem card_fixed_add (m : LegPairs L) :
    Fintype.card {l : L // m.1 l = l} + 2 * (movedPairs m.1).card = Fintype.card L := by
  have h := Fintype.card_congr (pairEnds m)
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_coe] at h
  rw [← Fintype.card_congr (Equiv.sumCompl fun l => m.1 l = l), Fintype.card_sum, ← h]
  ring

open Classical in
/-- **The pairings of some legs are operators of struts.** -/
theorem selfGlue_eq_sum_diffOp (hG : G.LegsOnVertices) (a c : k) :
    selfGlue a c (FullOpenSpace.cls k G) = ∑ s ∈ Finset.range (Fintype.card L / 2 + 1),
      (a ^ s * c ^ (Fintype.card L - 2 * s) / ((2 : k) ^ s * (s.factorial : k))) •
        FullOpenSpace.diffOp k (FullOpenSpace.of k 0 2 OpenGraph.strut ^ s)
           (FullOpenSpace.cls k G) := by
  have hs : ∀ s, (a ^ s * c ^ (Fintype.card L - 2 * s) / ((2 : k) ^ s * (s.factorial : k))) •
      FullOpenSpace.diffOp k (FullOpenSpace.of k 0 2 OpenGraph.strut ^ s) (FullOpenSpace.cls k G) =
      ∑ m : LegPairs L, if (movedPairs m.1).card = s then
        (a ^ (movedPairs m.1).card * c ^ Fintype.card {l : L // m.1 l = l}) •
          FullOpenSpace.cls k (G.glue m.1 (G.glueValid_of_involutive m.2)) else 0 := fun s => by
    rw [← cls_strutEnds, diffOp_cls_cls]
    simp only [glue_strutEnds, FullOpenSpace.cls_map]
    rw [← Finset.sum_fiberwise Finset.univ strutPairs, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_congr rfl fun e he =>
      (show FullOpenSpace.cls k
         (G.glue (strutPairs e).1 (G.glueValid_of_involutive (strutPairs e).2)) =
        FullOpenSpace.cls k (G.glue m.1 (G.glueValid_of_involutive m.2)) from by
          obtain rfl := (Finset.mem_filter.mp he).2
          rfl),
      Finset.sum_const, ← Nat.cast_smul_eq_nsmul k, card_fibre_strutPairs, smul_smul]
    split_ifs with h
    · subst h
      congr 1
      rw [← card_fixed_add m, Nat.add_sub_cancel]
      exact div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero _ two_ne_zero)
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
    · rw [mul_zero, zero_smul]
  rw [← ofSpace_cls, selfGlue_ofSpace, selfGlueAt_cls hG, ofSpace_cls,
    Finset.sum_congr rfl fun s _ => hs s, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr (by have := card_fixed_add m; omega))]

end counting

end GaussianParts

end Jacobi

end
