/-
The trace of one more loop on the ground states of the Walker–Wang model.
-/
import Canon.Lemmas.LatticeConjectures.WalkerWang.VertexCommute
import Canon.Lemmas.FurtherNotions.WalkerWangBoundary.GroundDimension

/-!
# The trace of one more loop on the ground states

Let a solid torus, or any manifold whose boundary is one torus, be cellulated with the curves `L`,
and let `K` have the same curves and one more, `none`, on the boundary, such that a disc on it
closes the manifold. The loops along `none` then keep the ground states of `L`, and the loop with
the label `s` has the trace that multiplication by `s` has on the fusion algebra.

The trace is a state sum in which the label of one curve is not summed over.

## Main results

* `FurtherNotions.WalkerWang.loopOp_none_mem_groundSpace`: the loops keep the ground states.
* `FurtherNotions.WalkerWang.trace_loopOp_none_eq_ite`: their trace, for any curve.
* `FurtherNotions.WalkerWang.trace_loopOp_none_eq_sum_card`: their trace for a torus as boundary.
-/

namespace FurtherNotions.WalkerWang

open CombinatorialMapB FusionTheory LatticeConjectures LatticeConjectures.Modular

universe u

section Labellings

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

/-- The sum over the labellings of three-cells in which a curve with the label `s` separates `c₁`
from `c₂`. -/
theorem mul_sum_labellings_junctions {C : Type*} [Fintype C] [DecidableEq C] (c₁ c₂ : C)
    (s : M) :
    (∑ t, T.qdim t * T.qdim t) * ∑ m : C → M, (∏ c, T.qdim (m c) ^ 2) *
        ((Fintype.card (T.V s (m c₁) (m c₂)) : ℝ) / (T.qdim (m c₂) * T.qdim (m c₁))) =
      (∑ t, T.qdim t * T.qdim t) ^ Fintype.card C *
        if c₁ = c₂ then ∑ a, (Fintype.card (T.V s a a) : ℝ) else T.qdim s := by
  set q := ∑ t, T.qdim t * T.qdim t with hq
  have hcard : 0 < Fintype.card C := Fintype.card_pos_iff.2 ⟨c₁⟩
  have hd : ∀ a, T.qdim a ≠ 0 := fun a => (T.qdim_pos a).ne'
  split_ifs with h
  · subst h
    have hm : ∀ m : C → M, (∏ c, T.qdim (m c) ^ 2) *
        ((Fintype.card (T.V s (m c₁) (m c₁)) : ℝ) / (T.qdim (m c₁) * T.qdim (m c₁))) =
        ∏ c, if c = c₁ then (Fintype.card (T.V s (m c) (m c)) : ℝ) else T.qdim (m c) ^ 2 := by
      intro m
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ c₁),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ c₁), if_pos rfl,
        Finset.prod_congr rfl fun c hc => if_neg (Finset.ne_of_mem_erase hc)]
      field_simp [hd (m c₁)]
    rw [Finset.sum_congr rfl fun m _ => hm m, ← Fintype.prod_sum fun c a =>
      if c = c₁ then (Fintype.card (T.V s a a) : ℝ) else T.qdim a ^ 2,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ c₁),
      Finset.prod_congr rfl fun c hc => Finset.sum_congr rfl fun a _ =>
        if_neg (Finset.ne_of_mem_erase hc)]
    simp only [if_true, pow_two, ← hq, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    rw [mul_left_comm, mul_pow_sub_one hcard.ne', mul_comm]
  · let f : M → C → M → ℝ := fun x c a => if c = c₁ then if a = x then T.qdim x else 0 else
      if c = c₂ then Fintype.card (T.V s x a) * T.qdim a else T.qdim a ^ 2
    have hc₂ : c₂ ∈ Finset.univ.erase c₁ := Finset.mem_erase.2 ⟨Ne.symm h, Finset.mem_univ _⟩
    have hsplit : ∀ g : C → ℝ,
        ∏ c, g c = g c₁ * (g c₂ * ∏ c ∈ (Finset.univ.erase c₁).erase c₂, g c) := fun g => by
      rw [Finset.mul_prod_erase _ _ hc₂, Finset.mul_prod_erase _ _ (Finset.mem_univ _)]
    have hrest : ∀ c ∈ (Finset.univ.erase c₁).erase c₂, ∀ x a, f x c a = T.qdim a ^ 2 := by
      intro c hc x a
      obtain ⟨h2, h1⟩ := Finset.mem_erase.1 hc
      simp [f, h2, Finset.ne_of_mem_erase h1]
    have hm : ∀ m : C → M, (∏ c, T.qdim (m c) ^ 2) *
        ((Fintype.card (T.V s (m c₁) (m c₂)) : ℝ) / (T.qdim (m c₂) * T.qdim (m c₁))) =
        ∑ x, ∏ c, f x c (m c) := by
      intro m
      rw [Finset.sum_eq_single (m c₁) (fun x _ hx => Finset.prod_eq_zero (Finset.mem_univ c₁)
        (by simp [f, hx.symm])) (by simp), hsplit, hsplit fun c => f (m c₁) c (m c),
        Finset.prod_congr rfl fun c hc => hrest c hc _ _]
      simp only [f, if_true, Ne.symm h, if_false]
      field_simp [hd (m c₁), hd (m c₂)]
    have hx : ∀ x, ∑ m : C → M, ∏ c, f x c (m c) =
        T.qdim x * (T.qdim s * T.qdim x) * q ^ (Fintype.card C - 2) := by
      intro x
      rw [← Fintype.prod_sum (f x), hsplit,
        Finset.prod_congr rfl fun c hc => Finset.sum_congr rfl fun a _ => hrest c hc x a,
        Finset.prod_const, Finset.card_erase_of_mem hc₂,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Nat.sub_sub]
      simp only [f, if_true, Ne.symm h, if_false, Finset.sum_ite_eq', Finset.mem_univ, pow_two,
        ← hq, T.sum_card_V_mul_qdim]
      ring
    have h2 : Fintype.card C = Fintype.card C - 2 + 2 := by
      have := Fintype.one_lt_card_iff.2 ⟨c₁, c₂, h⟩
      omega
    simp only [hm]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun x _ => hx x, ← Finset.sum_mul, h2, pow_add, sq]
    simp only [mul_left_comm _ (T.qdim s), ← Finset.mul_sum, ← hq]
    simp only [Nat.add_sub_cancel]
    ring

end Labellings

section Projector

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {Γ : CombinatorialMapB D V E F} {T : FusionTheory M} {B : T.Braiding}
  {b : {dir : E → D // Γ.IsBranching dir}} {P : Type*}

/-- The product of some plaquette operators maps admissible states to admissible states that all of
them fix. -/
theorem plaquetteOp_list_prod (L : PlaquetteCurves Γ P) (l : List P)
    {x : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)} (hx : ∀ v, T.vertexProj Γ b v x = x) :
    (∀ v, T.vertexProj Γ b v ((l.map fun p => (L.plaquetteOp T B b p).toLinearMap).prod x) =
        (l.map fun p => (L.plaquetteOp T B b p).toLinearMap).prod x) ∧
      ∀ p ∈ l, L.plaquetteOp T B b p
          ((l.map fun p => (L.plaquetteOp T B b p).toLinearMap).prod x) =
        (l.map fun p => (L.plaquetteOp T B b p).toLinearMap).prod x := by
  classical
  induction l with
  | nil => exact ⟨hx, by simp⟩
  | cons q l ih =>
    obtain ⟨h1, h2⟩ := ih
    simp only [List.map_cons, List.prod_cons, Module.End.mul_apply, ContinuousLinearMap.coe_coe]
    refine ⟨fun v => ?_, fun p hp => ?_⟩
    · rw [← mul_apply_eq_comp, (L.commute_vertexProj_plaquetteOp T B b v q).eq,
        mul_apply_eq_comp, h1 v]
    · rcases List.mem_cons.1 hp with rfl | hp
      · exact plaquetteOp_apply_plaquetteOp_self L.trivalent
          (fun p s => loopOp_mul_admissibleProjection_eq L.trivalent p s)
          (fun p s t => netOperator_mul_eq_sum B (p₀ := p) (act := fun q => decide (q = p))
            fun _ => decide_eq_true_iff) h1 p
      · rw [plaquetteOp_apply_comm L.trivalent
          (fun p s => loopOp_mul_admissibleProjection_eq L.trivalent p s)
          (fun lab act₁ act₂ hd => netOperator_mul_netOperator L lab B L.trivalent b hd) h1 p q,
          h2 p hp]

variable {L : PlaquetteCurves Γ P} {K : PlaquetteCurves Γ (Option P)}

/-- The loops of one more curve keep the ground states. -/
theorem loopOp_none_mem_groundSpace
    (hK : ∀ p, K.plaquetteOp T B b (some p) = L.plaquetteOp T B b p) (s : M)
    {x : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)} (hx : x ∈ L.groundSpace T B b) :
    K.loopOp T B b none s x ∈ L.groundSpace T B b := by
  let _ : DecidableEq (Option P) := fun _ _ => Classical.propDecidable _
  simp only [PlaquetteCurves.groundSpace, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero, ContinuousLinearMap.coe_coe] at hx ⊢
  obtain ⟨h1, h2⟩ := hx
  refine ⟨fun v => ?_, fun p => ?_⟩
  · rw [← mul_apply_eq_comp, (PlaquetteCurves.commute_vertexProj_loopOp K.trivalent v none s).eq,
      mul_apply_eq_comp, h1 v]
  · have hq := (admissibleProjection_apply_eq_iff T b x).2 h1
    have hc : ∀ t, K.loopOp T B b (some p) t (K.loopOp T B b none s x) =
        K.loopOp T B b none s (K.loopOp T B b (some p) t x) := fun t => by
      have h := LinearMap.congr_fun (loopOp_mul_loopOp_comm (L := K) (B := B) (b := b) K.trivalent
        (fun p s => loopOp_mul_admissibleProjection_eq K.trivalent p s)
        (fun lab act₁ act₂ hd => netOperator_mul_netOperator K lab B K.trivalent b hd)
        (Option.some_ne_none p) t s) x
      simpa only [Module.End.mul_apply, hq, ContinuousLinearMap.coe_coe] using h
    have hp := h2 p
    rw [← hK p] at hp ⊢
    conv_rhs => rw [← hp]
    simp only [PlaquetteCurves.plaquetteOp, smul_apply, sum_apply, map_smul, map_sum, hc]

open Classical in
/-- The trace of the loops of one more curve on the ground states, from the nets of all curves. -/
theorem trace_loopOp_none_eq_sum [Fintype P]
    (hK : ∀ p, K.plaquetteOp T B b (some p) = L.plaquetteOp T B b p) (s : M) :
    LinearMap.trace ℂ (L.groundSpace T B b) ((K.loopOp T B b none s).toLinearMap.restrict
        fun _ hx => loopOp_none_mem_groundSpace hK s hx) =
      ((∑ t : M, T.qdim t * T.qdim t : ℝ) : ℂ)⁻¹ ^ Fintype.card P *
        ∑ σ : P → M, (∏ p, (T.qdim (σ p) : ℂ)) *
          LinearMap.trace ℂ _
            (netOperator K (fun _ => true) (fun o => o.elim s σ) B b).toLinearMap := by
  let _ : DecidableEq (Option P) := fun _ _ => Classical.propDecidable _
  set q := admissibleProjection T b with hq_def
  set c := ((∑ s : M, T.qdim s * T.qdim s : ℝ) : ℂ)⁻¹ with hc_def
  set W := (K.loopOp T B b none s).toLinearMap with hW
  let e := (Fintype.equivFin P).symm
  let R : Module.End ℂ (EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)) :=
    ((List.ofFn e).map fun p => (L.plaquetteOp T B b p).toLinearMap).prod * q
  have hmem : ∀ x, R x ∈ L.groundSpace T B b := fun x => by
    have hx := (admissibleProjection_apply_eq_iff T b (q x)).1
      (LinearMap.congr_fun (admissibleProjection_mul_self T b) x)
    obtain ⟨h1, h2⟩ := plaquetteOp_list_prod (B := B) L (List.ofFn e) hx
    simp only [PlaquetteCurves.groundSpace, Submodule.mem_inf, Submodule.mem_iInf,
      LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero,
      ContinuousLinearMap.coe_coe]
    exact ⟨h1, fun p => h2 p (List.mem_ofFn.2 ⟨e.symm p, e.apply_symm_apply p⟩)⟩
  have hfix : ∀ x ∈ L.groundSpace T B b, R x = x := fun x hx => by
    simp only [PlaquetteCurves.groundSpace, Submodule.mem_inf, Submodule.mem_iInf,
      LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero,
      ContinuousLinearMap.coe_coe] at hx
    rw [Module.End.mul_apply, (admissibleProjection_apply_eq_iff T b x).2 hx.1]
    generalize List.ofFn e = l
    induction l with
    | nil => rfl
    | cons p l ih =>
      rw [List.map_cons, List.prod_cons, Module.End.mul_apply, ih]
      exact hx.2 p
  have htrace : LinearMap.trace ℂ (L.groundSpace T B b) (W.restrict
      fun _ hx => loopOp_none_mem_groundSpace hK s hx) = LinearMap.trace ℂ _ (W * R) := by
    have h1 : W.restrict (fun _ hx => loopOp_none_mem_groundSpace hK s hx) =
        (R.codRestrict _ hmem).comp (W.comp (L.groundSpace T B b).subtype) :=
      LinearMap.ext fun x => Subtype.ext (hfix _ (loopOp_none_mem_groundSpace hK s x.2)).symm
    rw [h1, LinearMap.trace_comp_comm']
    rfl
  have hR : R = (List.ofFn fun i => ∑ t, (c * (T.qdim t : ℂ)) •
      (K.loopOp T B b (some (e i)) t).toLinearMap).prod * q := by
    simp only [R, List.map_ofFn, Function.comp_def, ← hK, toLinearMap_plaquetteOp T b K B]
    rfl
  rw [htrace, hR, list_prod_ofFn_sum, Finset.sum_mul, Finset.mul_sum, map_sum, Finset.mul_sum,
    ← (Equiv.arrowCongr e (Equiv.refl M)).symm.sum_comp]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hl : (none :: (List.ofFn e).map some : List (Option P)).Nodup :=
    List.nodup_cons.2 ⟨by simp, (List.nodup_ofFn.2 e.injective).map (Option.some_injective P)⟩
  have hall : ∀ o : Option P, o ∈ none :: (List.ofFn e).map some := by
    rintro (_ | p)
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _
        (List.mem_map.2 ⟨p, List.mem_ofFn.2 ⟨e.symm p, e.apply_symm_apply p⟩, rfl⟩)
  have h := prod_loopOp_mul_admissibleProjection (L := K) (B := B) (b := b)
    (fun p s => loopOp_mul_admissibleProjection_eq K.trivalent p s)
    (fun lab act₁ act₂ hd => netOperator_mul_netOperator K lab B K.trivalent b hd)
    (fun lab => netOperator_none K lab B K.trivalent b) (fun o => o.elim s σ) hl
  simp only [hall, decide_true] at h
  rw [List.map_cons, List.prod_cons, List.map_map, List.map_ofFn] at h
  rw [smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_assoc]
  congr 1
  refine congrArg₂ (· * ·) (e.prod_comp fun p => (T.qdim (σ p) : ℂ)) ?_
  refine Eq.trans ?_ (LinearMap.trace_conj' _ (fusionScale T b))
  exact congrArg _ ((mul_assoc _ _ _).symm.trans h)

open Classical in
/-- **The trace of the loops of one more curve on the ground states**, when all curves together
cellulate a closed manifold. If the two sides of the curve lie in one piece, it is the trace of
fusion with the label, otherwise the dimension of the label. -/
theorem trace_loopOp_none_eq_ite [Fintype P] [Fintype (Quot K.AreAdjacent)] (hB : B.IsNondegenerate)
    (hK : ∀ p, K.plaquetteOp T B b (some p) = L.plaquetteOp T B b p)
    (hcell : Nat.card V + Nat.card (Option P) = Nat.card E + Nat.card (Quot K.AreAdjacent))
    (s : M) :
    LinearMap.trace ℂ (L.groundSpace T B b) ((K.loopOp T B b none s).toLinearMap.restrict
        fun _ hx => loopOp_none_mem_groundSpace hK s hx) =
      ((if sidePiece K (none, false) = sidePiece K (none, true) then
        ∑ a, (Fintype.card (T.V s a a) : ℝ) else T.qdim s : ℝ) : ℂ) := by
  set q : ℝ := ∑ s, T.qdim s * T.qdim s with hq
  have hq0 : q ≠ 0 := (Finset.sum_pos (fun a _ => mul_pos (T.qdim_pos a) (T.qdim_pos a))
    ⟨T.one, Finset.mem_univ _⟩).ne'
  have hgen : ∀ c, pieceGenus K c = 0 := by
    have h := card_add_sum_pieceGenus K
    have h0 : ∑ c, pieceGenus K c = 0 := by omega
    exact fun c => Finset.sum_eq_zero_iff.1 h0 c (Finset.mem_univ c)
  rw [trace_loopOp_none_eq_sum hK s]
  simp only [trace_netOperator_all_eq K b hB, ← hq, hgen, mul_zero, pow_zero, div_one,
    Fintype.prod_option, Option.elim]
  have key := mul_sum_labellings_junctions (T := T) (sidePiece K (none, false))
    (sidePiece K (none, true)) s
  set x : ℝ := if sidePiece K (none, false) = sidePiece K (none, true) then
    ∑ a, (Fintype.card (T.V s a a) : ℝ) else T.qdim s
  set A : (Quot K.AreAdjacent → M) → ℝ := fun m => (∏ c, T.qdim (m c) ^ 2) *
    ((Fintype.card (T.V s (m (sidePiece K (none, false))) (m (sidePiece K (none, true)))) : ℝ) /
      (T.qdim (m (sidePiece K (none, true))) * T.qdim (m (sidePiece K (none, false))))) with hA
  have hsum : ∑ σ : P → M, (∏ p, T.qdim (σ p)) * (q⁻¹ ^ Fintype.card E * (q ^ 2) ^ Fintype.card V *
      ∑ m : Quot K.AreAdjacent → M, (∏ c, T.qdim (m c) ^ 2) *
        ((Fintype.card (T.V s (m (sidePiece K (none, false))) (m (sidePiece K (none, true)))) : ℝ) /
          (T.qdim (m (sidePiece K (none, true))) * T.qdim (m (sidePiece K (none, false)))) *
        ∏ p, (Fintype.card (T.V (σ p) (m (sidePiece K (some p, false)))
            (m (sidePiece K (some p, true)))) : ℝ) /
          (T.qdim (m (sidePiece K (some p, true))) * T.qdim (m (sidePiece K (some p, false)))))) =
      q⁻¹ ^ Fintype.card E * (q ^ 2) ^ Fintype.card V * ∑ m, A m := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← mul_one (_ * A m), ← sum_labels_eq_one T (fun p => m (sidePiece K (some p, false)))
      fun p => m (sidePiece K (some p, true)), Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ => by simp only [hA]; ring
  have h3 := card_darts_eq_three_mul (Γ := Γ) K.trivalent
  have h2 := card_darts_eq_two_mul_edges Γ
  simp only [Nat.card_eq_fintype_card, Fintype.card_option] at hcell h3 h2
  have hreal : q⁻¹ ^ Fintype.card P *
      (q⁻¹ ^ Fintype.card E * (q ^ 2) ^ Fintype.card V * ∑ m, A m) = x := by
    have hA' : ∑ m, A m = q ^ Fintype.card (Quot K.AreAdjacent) * x / q := by
      rw [← key, mul_div_cancel_left₀ _ hq0]
    have hexp : q ^ (2 * Fintype.card V) * q ^ Fintype.card (Quot K.AreAdjacent) =
        q ^ Fintype.card P * q ^ Fintype.card E * q := by
      rw [← pow_add, ← pow_add, ← pow_succ]
      congr 1
      omega
    rw [hA', inv_pow, inv_pow, ← pow_mul]
    field_simp
    linear_combination x * hexp
  rw [← hreal, ← hsum]
  push_cast
  rfl

open Classical in
/-- **One torus as boundary.** If the outside of the cellulation `L` is one torus and one more curve
closes it, the loops of this curve have on the ground states the trace of fusion with their label.
The loop with the vacuum label has to be the identity. -/
theorem trace_loopOp_none_eq_sum_card [Fintype P] [Fintype (Quot K.AreAdjacent)]
    [Fintype (Quot L.AreAdjacent)] (hB : B.IsNondegenerate)
    (hK : ∀ p, K.plaquetteOp T B b (some p) = L.plaquetteOp T B b p)
    (hcell : Nat.card V + Nat.card (Option P) = Nat.card E + Nat.card (Quot K.AreAdjacent))
    (hL : Nat.card V + Nat.card P + 1 = Nat.card E + Nat.card (Quot L.AreAdjacent))
    (hone : ∀ x ∈ L.groundSpace T B b, K.loopOp T B b none T.one x = x) (s : M) :
    LinearMap.trace ℂ (L.groundSpace T B b) ((K.loopOp T B b none s).toLinearMap.restrict
        fun _ hx => loopOp_none_mem_groundSpace hK s hx) =
      ∑ a, (Fintype.card (T.V s a a) : ℂ) := by
  rw [trace_loopOp_none_eq_ite hB hK hcell]
  split_ifs with h
  · push_cast
    rfl
  have h1 := trace_loopOp_none_eq_ite (s := T.one) hB hK hcell
  rw [if_neg h, show (K.loopOp T B b none T.one).toLinearMap.restrict
      (fun _ hx => loopOp_none_mem_groundSpace hK T.one hx) = LinearMap.id from
    LinearMap.ext fun x => Subtype.ext (hone x x.2), LinearMap.trace_id,
    finrank_groundSpace_eq_card L b hB hL, qdim_vacuum, Complex.ofReal_one, Nat.cast_eq_one] at h1
  obtain ⟨x, hx⟩ := Fintype.card_eq_one_iff.1 h1
  have := T.sum_card_V_mul_qdim s s
  have hs := (T.qdim_pos s).ne'
  simp only [Fintype.sum_eq_single s fun a ha => absurd ((hx a).trans (hx s).symm) ha] at this ⊢
  exact_mod_cast (mul_right_cancel₀ hs this).symm

end Projector

end FurtherNotions.WalkerWang
