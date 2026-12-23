import Canon.Lemmas.FloerLinks.Webster.RedKLR.Presentation

/-!
# The map given by values of bare crossings

The value of a list of pieces does not see exchanges of heights, satisfies the local relations of
`B̃_w` and vanishes on violated diagrams if the violated idempotents act as zero.

## Main results

* `FloerLinks.Webster.RedKLR.CrossingData.rawEval_relation`: the local relations of `T̃`.
* `FloerLinks.Webster.RedKLR.CrossingData.rawEval_move`: the moves through the crossing point.
-/

universe u v x

namespace FloerLinks.Webster.RedKLR.CrossingData

open KLR KLR.StendhalAlgebra
open KLR.WStendhalDiagram (IsStack IsReducedFor genPieces isStack_genPieces Raw rawWord rawGen
  rawGenBottom prepend toSpan redCross redPerm CrossingMove Slide Exchange)
open KLRAlgebra (lo hi)
open FoamCat.Webster (crossingPerm)

variable {I : Type u} {k : Type v} [CommRing k] {l : ℕ}
  {Q : I → I → MvPolynomial (Fin 2) k} {lam : Fin l → I → ℕ} {i : Fin (l - 1)} {ν : Multiset I}
  {N : Type x} [AddCommGroup N] [Module k N] (d : CrossingData Q lam i ν N)

/-- Crossings of red strands do not count among the lists of black pieces. -/
theorem black_map_inl (u : List (StendhalDiagram.Piece lam ν)) :
    ∀ p ∈ u.map Sum.inl, WStendhalDiagram.Piece.redCount p = 0 := by
  intro p hp
  obtain ⟨q, -, rfl⟩ := List.mem_map.1 hp
  rfl

/-- The value of a bare crossing at `i` between pieces below it. -/
theorem eval_redCross (m : Fin (l - 1)) (s : StendhalTriple lam ν)
    (D : List (WStendhalDiagram.Piece lam ν)) :
    d.eval (redCross m s :: D) =
      if m = i then (d.bot (listVal Q (lam ∘ ⇑(crossingPerm i)⁻¹) D)).unop (d.eltJoined s) else 0 := rfl

/-- The value of a black piece over a crossing at `i`. -/
theorem eval_piece_redCross (p : StendhalDiagram.Piece lam ν) (m : Fin (l - 1))
    (s : StendhalTriple lam ν) (D : List (WStendhalDiagram.Piece lam ν)) :
    d.eval (Sum.inl p :: redCross m s :: D) = if m = i then
      (d.bot (listVal Q (lam ∘ ⇑(crossingPerm i)⁻¹) D)).unop (d.top (pieceVal Q lam (Sum.inl p)) (d.eltJoined s))
      else 0 := by
  rw [eval, eval_redCross]
  split_ifs
  · exact d.comm _ _ _
  · exact map_zero _

/-- A piece and a crossing of red strands that exchange heights, over further pieces. -/
theorem eval_pair (p p' : StendhalDiagram.Piece lam ν) (m : Fin (l - 1))
    (s s' : StendhalTriple lam ν) (D : List (WStendhalDiagram.Piece lam ν))
    (h : m = i → (d.bot (pieceVal Q (lam ∘ ⇑(crossingPerm i)⁻¹) (Sum.inl p))).unop (d.eltJoined s) =
      d.top (pieceVal Q lam (Sum.inl p')) (d.eltJoined s')) :
    d.eval (redCross m s :: Sum.inl p :: D) = d.eval (Sum.inl p' :: redCross m s' :: D) := by
  rw [eval_piece_redCross, eval_redCross]
  split_ifs with hm
  · rw [← h hm, ← Module.End.mul_apply, ← MulOpposite.unop_mul, ← map_mul, ← listVal_cons]
  · rfl

/-- Exchanging the heights of pieces keeps the value. -/
theorem eval_exchange {p q : List (WStendhalDiagram.Piece lam ν)} (he : Exchange p q)
    {a b a' b' : StendhalTriple lam ν} (hp : IsStack p a b) (hq : IsStack q a' b')
    (D : List (WStendhalDiagram.Piece lam ν)) : d.eval (p ++ D) = d.eval (q ++ D) := by
  classical
  rcases he with ⟨p', q', he, rfl, rfl⟩ | ⟨m, x, s, rfl, rfl⟩ | ⟨m, x, s, rfl, rfl⟩ |
    ⟨m, m', s, t, h1, h2, rfl, rfl⟩ | ⟨m, m', s, t, h1, h2, rfl, rfl⟩ |
    ⟨m, m', s, -, -, -, rfl, rfl⟩
  · rw [d.eval_append_of_black (black_map_inl p'), d.eval_append_of_black (black_map_inl q'),
      listVal_exchange Q he hp hq]
  · refine d.eval_pair _ _ m s s D fun hm => ?_
    show (d.bot (dot Q (lam ∘ ⇑(crossingPerm i)⁻¹) x (s.relabel _))).unop _ = d.top (dot Q lam x s) _
    rw [eltJoined]
    split_ifs with hj
    · exact d.dot_elt x s hj
    · simp
  · have ha : s.Adjacent x := StendhalTriple.adjacent_of_neighbours hq.1
    refine d.eval_pair _ _ m (s.swap x) s D fun hm => ?_
    simp only [pieceVal, StendhalDiagram.cross, Sum.elim_inl, Sum.elim_inr]
    rw [dif_pos (show (s.relabel (lam ∘ ⇑(crossingPerm i)⁻¹)).Adjacent x from ha),
      dif_pos (show (s.relabel lam).Adjacent x from ha), eltJoined, eltJoined]
    by_cases hj : IsJoined i s
    · rw [if_pos (show IsJoined i (s.swap x) from hj), if_pos hj]
      exact d.cross_elt x s ha hj
    · rw [if_neg (show ¬ IsJoined i (s.swap x) from hj), if_neg hj]
      simp
  · have h : s.Step m' t := hq.1
    refine d.eval_pair _ _ m t s D fun hm => ?_
    rw [hm] at h1 h2
    simp only [pieceVal, StendhalDiagram.left, Sum.elim_inl, Sum.elim_inr]
    rw [dif_pos (show (s.relabel (lam ∘ ⇑(crossingPerm i)⁻¹)).Step m' (t.relabel _) from h),
      dif_pos (show (s.relabel lam).Step m' (t.relabel _) from h), eltJoined, eltJoined]
    by_cases hj : IsJoined i s
    · rw [if_pos ((isJoined_iff_of_step h h1 h2).1 hj), if_pos hj]
      exact d.up_elt m' s t h h1 h2 hj
    · rw [if_neg fun e => hj ((isJoined_iff_of_step h h1 h2).2 e), if_neg hj]
      simp
  · have h : s.Step m' t := hq.1
    refine d.eval_pair _ _ m s t D fun hm => ?_
    rw [hm] at h1 h2
    simp only [pieceVal, StendhalDiagram.right, Sum.elim_inl, Sum.elim_inr]
    rw [dif_pos (show (s.relabel (lam ∘ ⇑(crossingPerm i)⁻¹)).Step m' (t.relabel _) from h),
      dif_pos (show (s.relabel lam).Step m' (t.relabel _) from h), eltJoined, eltJoined]
    by_cases hj : IsJoined i s
    · rw [if_pos hj, if_pos ((isJoined_iff_of_step h h1 h2).1 hj)]
      exact d.down_elt m' s t h h1 h2 hj
    · rw [if_neg hj, if_neg fun e => hj ((isJoined_iff_of_step h h1 h2).2 e)]
      simp
  · simp only [redCross, List.cons_append, List.nil_append, eval, listVal_cons, pieceVal_inr,
      zero_mul, map_zero, MulOpposite.unop_zero, LinearMap.zero_apply, ite_self]

/-- Exchanging heights inside a stack keeps the value. -/
theorem eval_slide {D D' : List (WStendhalDiagram.Piece lam ν)} (h : Slide D D')
    {a b : StendhalTriple lam ν} (hD : IsStack D a b) (hD' : IsStack D' a b) :
    d.eval D = d.eval D' := by
  obtain ⟨u, v, p, q, he, rfl, rfl⟩ := h
  obtain ⟨_, hp, -⟩ := IsStack.split hD
  obtain ⟨_, -, hp⟩ := IsStack.split hp
  obtain ⟨_, hq, -⟩ := IsStack.split hD'
  obtain ⟨_, -, hq⟩ := IsStack.split hq
  rw [List.append_assoc, List.append_assoc]
  by_cases hu : ∀ z ∈ u, z.redCount = 0
  · rw [d.eval_append_of_black hu, d.eval_append_of_black hu, d.eval_exchange he hp hq]
  · rw [d.eval_append_of_red hu, d.eval_append_of_red hu, listVal_append, listVal_append]
    have : listVal Q (lam ∘ ⇑(crossingPerm i)⁻¹) p = listVal Q (lam ∘ ⇑(crossingPerm i)⁻¹) q := by
      rcases he with ⟨p', q', he, rfl, rfl⟩ | ⟨m, x, s, rfl, rfl⟩ | ⟨m, x, s, rfl, rfl⟩ |
        ⟨m, m', s, t, -, -, rfl, rfl⟩ | ⟨m, m', s, t, -, -, rfl, rfl⟩ |
        ⟨m, m', s, -, -, -, rfl, rfl⟩
      · exact listVal_exchange Q he hp hq
      all_goals simp [redCross]
    rw [this]

/-- The map on the span of the diagrams. -/
noncomputable def spanEval : WStendhalModule k lam (crossingPerm i) ν →ₗ[k] N :=
  Finsupp.linearCombination k fun z =>
    Quot.lift (fun D => d.rawEval (Finsupp.single (z.1.relabel lam, D.1, z.2.1) 1))
      (fun D D' h => by rw [d.rawEval_single, d.rawEval_single, d.eval_slide h D.2.1 D'.2.1])
      z.2.2

/-- The map on the class of a combination of lists is their value. -/
theorem spanEval_toSpan (y : Raw lam ν →₀ k) :
    d.spanEval (toSpan (crossingPerm i) y) = d.rawEval y := by
  refine LinearMap.congr_fun (WStendhalDiagram.raw_ext (f := d.spanEval ∘ₗ toSpan _)
    (g := d.rawEval) fun ⟨a, D, b⟩ => ?_) y
  rw [LinearMap.comp_apply]
  by_cases h : IsStack D a b ∧ IsReducedFor (crossingPerm i) D
  · rw [WStendhalDiagram.toSpan_of h.1 h.2]
    exact (Finsupp.linearCombination_single _ _ _).trans (one_smul _ _)
  · rw [WStendhalDiagram.toSpan_of_not h, map_zero]
    by_contra hne
    exact h (d.isStack_of_rawEval_ne_zero (Ne.symm hne))

/-- A list read between two triples is zero or a stack. -/
theorem top_idem_bot_idem_eval_eq_zero {u : List (WStendhalDiagram.Piece lam ν)}
    {a b : StendhalTriple lam ν} (h : ¬ IsStack u a b) :
    d.top (idem Q lam b) ((d.bot (idem Q _ (a.relabel _))).unop (d.eval u)) = 0 := by
  rw [← d.rawEval_single]
  by_contra hc
  exact h (d.isStack_of_rawEval_ne_zero hc).1

/-- Pieces without crossings of red strands put above lists act at the top. -/
theorem rawEval_prepend_of_black {u : List (WStendhalDiagram.Piece lam ν)}
    (hu : ∀ p ∈ u, p.redCount = 0) (t : StendhalTriple lam ν) (y : Raw lam ν →₀ k) :
    d.rawEval (prepend u t y) = d.top (idem Q lam t * listVal Q lam u) (d.rawEval y) := by
  classical
  refine LinearMap.congr_fun (WStendhalDiagram.raw_ext (f := d.rawEval ∘ₗ prepend u t)
    (g := d.top (idem Q lam t * listVal Q lam u) ∘ₗ d.rawEval) fun ⟨a, D, b⟩ => ?_) y
  simp only [LinearMap.comp_apply, prepend, Finsupp.linearCombination_single, one_smul]
  rw [d.rawEval_single, ← Module.End.mul_apply (d.top _) (d.top _), ← map_mul]
  by_cases h : IsStack u b t
  · rw [if_pos h, d.rawEval_single, d.eval_append_of_black hu, ← d.comm,
      ← Module.End.mul_apply (d.top _) (d.top _), ← map_mul]
    exact congrArg (fun z => d.top z _) (idem_mul_listVal_mul_idem Q (μ := lam) h).symm
  · rw [if_neg h, map_zero]
    by_contra hne
    refine hne (Eq.symm ?_)
    have : idem Q lam t * listVal Q lam u * idem Q lam b = 0 := by
      by_contra hc
      exact h (isStack_of_ne_zero Q (μ := lam) (b := t) (a := b) hc).1
    rw [this, map_zero, LinearMap.zero_apply]

/-- The value at the bottom of lists of pieces read between their triples. -/
noncomputable def bottomVal : (Raw lam ν →₀ k) →ₗ[k] StendhalAlgebra Q (lam ∘ ⇑(crossingPerm i)⁻¹) ν :=
  Finsupp.linearCombination k fun x =>
    idem Q (lam ∘ ⇑(crossingPerm i)⁻¹) (x.2.2.relabel _) * listVal Q (lam ∘ ⇑(crossingPerm i)⁻¹) x.2.1 * idem Q (lam ∘ ⇑(crossingPerm i)⁻¹) (x.1.relabel _)

/-- Pieces with a crossing of red strands put above lists: the lists act at the bottom. -/
theorem rawEval_prepend_of_red {u : List (WStendhalDiagram.Piece lam ν)}
    (hu : ¬ ∀ p ∈ u, p.redCount = 0) (t : StendhalTriple lam ν) (y : Raw lam ν →₀ k) :
    d.rawEval (prepend u t y) =
      (d.bot (bottomVal (Q := Q) (i := i) y)).unop (d.top (idem Q lam t) (d.eval u)) := by
  classical
  refine LinearMap.congr_fun (WStendhalDiagram.raw_ext (f := d.rawEval ∘ₗ prepend u t)
    (g :=
      { toFun := fun y => (d.bot (bottomVal (Q := Q) (i := i) y)).unop
          (d.top (idem Q lam t) (d.eval u))
        map_add' := fun y y' => by
          rw [map_add, map_add d.bot, MulOpposite.unop_add, LinearMap.add_apply]
        map_smul' := fun c y => by
          rw [map_smul, map_smul d.bot, MulOpposite.unop_smul, LinearMap.smul_apply]
          rfl }) fun ⟨a, D, b⟩ => ?_) y
  simp only [LinearMap.comp_apply, prepend, bottomVal, Finsupp.linearCombination_single,
    one_smul, LinearMap.coe_mk, AddHom.coe_mk, map_mul, MulOpposite.unop_mul, Module.End.mul_apply]
  rw [← d.comm _ _ (d.eval u)]
  by_cases h : IsStack u b t
  · rw [if_pos h, d.rawEval_single, d.eval_append_of_red hu, d.bot_idem_eval h, ← d.comm,
      ← d.comm]
  · rw [if_neg h, map_zero, d.top_idem_bot_idem_eval_eq_zero h, map_zero, map_zero]

/-- Words stacked on lists multiply their values at the bottom on the left. -/
theorem bottomVal_rawWord (p : FreeAlgebra k (Gen (lam ∘ ⇑(crossingPerm i)⁻¹) ν)) (y : Raw lam ν →₀ k) :
    bottomVal (Q := Q) (i := i) (rawWord p y) =
      StendhalAlgebra.mk Q (lam ∘ ⇑(crossingPerm i)⁻¹) p * bottomVal (Q := Q) (i := i) y := by
  classical
  induction p using FreeAlgebra.induction generalizing y with
  | grade0 r =>
    rw [AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply, map_smul, ← Algebra.smul_def]
  | grade1 g =>
    refine LinearMap.congr_fun (WStendhalDiagram.raw_ext
      (f := bottomVal (Q := Q) (i := i) ∘ₗ rawWord (FreeAlgebra.ι k g))
      (g := Algebra.lmul k (StendhalAlgebra Q (lam ∘ ⇑(crossingPerm i)⁻¹) ν)
        (StendhalAlgebra.mk Q (lam ∘ ⇑(crossingPerm i)⁻¹) (FreeAlgebra.ι k g)) ∘ₗ bottomVal (Q := Q) (i := i))
      fun ⟨a, D, b⟩ => ?_) y
    simp only [LinearMap.comp_apply, Algebra.coe_lmul_eq_mul, LinearMap.mul_apply', bottomVal,
      Finsupp.linearCombination_single, one_smul, rawWord, FreeAlgebra.lift_ι_apply, rawGen]
    rw [← idem_mul_listVal_genPieces Q (lam := lam) g]
    by_cases hb : b = (genBottom g).relabel lam
    · subst hb
      rw [if_pos rfl]
      simp only [Finsupp.linearCombination_single, one_smul, listVal_append, ← mul_assoc]
      rw [mul_assoc _ (idem Q (lam ∘ ⇑(crossingPerm i)⁻¹) (genBottom g)) (idem Q (lam ∘ ⇑(crossingPerm i)⁻¹) (genBottom g)), idem_mul_idem]
      have h := idem_mul_listVal_mul_idem Q (μ := (lam ∘ ⇑(crossingPerm i)⁻¹)) (isStack_genPieces lam g)
      exact congrArg (· * listVal Q (lam ∘ ⇑(crossingPerm i)⁻¹) D * _) h.symm
    · rw [if_neg hb, map_zero, ← mul_assoc, ← mul_assoc, mul_assoc _ (idem Q (lam ∘ ⇑(crossingPerm i)⁻¹) (genBottom g)),
        idem_mul_idem_of_ne Q (lam ∘ ⇑(crossingPerm i)⁻¹)
          (fun e => hb (congrArg (StendhalTriple.relabel lam) e).symm), mul_zero, zero_mul,
        zero_mul]
  | mul a b ha hb => rw [map_mul, Module.End.mul_apply, ha, hb, map_mul, mul_assoc]
  | add a b ha hb => rw [map_add, LinearMap.add_apply, map_add, ha, hb, map_add, add_mul]

/-- Words stacked on lists act at the top. -/
theorem rawEval_rawWord (p : FreeAlgebra k (Gen lam ν)) (y : Raw lam ν →₀ k) :
    d.rawEval (rawWord p y) = d.top (StendhalAlgebra.mk Q lam p) (d.rawEval y) := by
  classical
  induction p using FreeAlgebra.induction generalizing y with
  | grade0 r => simp
  | grade1 g =>
    refine LinearMap.congr_fun (WStendhalDiagram.raw_ext
      (f := d.rawEval ∘ₗ rawWord (FreeAlgebra.ι k g))
      (g := d.top (StendhalAlgebra.mk Q lam (FreeAlgebra.ι k g)) ∘ₗ d.rawEval) fun ⟨a, D, b⟩ => ?_) y
    simp only [LinearMap.comp_apply, rawWord, FreeAlgebra.lift_ι_apply, rawGen,
      Finsupp.linearCombination_single, one_smul]
    rw [← idem_mul_listVal_genPieces Q (lam := lam) g]
    rw [d.rawEval_single a b, ← Module.End.mul_apply (d.top _) (d.top _), ← map_mul]
    by_cases hb : b = (genBottom g).relabel lam
    · subst hb
      rw [if_pos rfl, d.rawEval_single, d.eval_append_of_black (black_map_inl _), ← d.comm,
        ← Module.End.mul_apply (d.top _) (d.top _), ← map_mul]
      refine congrArg (fun z => d.top z _) ?_
      have h := idem_mul_listVal_mul_idem Q (μ := lam) (isStack_genPieces lam g)
      rw [mul_assoc _ (idem Q lam (genBottom g)), idem_mul_idem]
      exact h.symm
    · rw [if_neg hb, map_zero, mul_assoc _ (idem Q lam (genBottom g)),
        idem_mul_idem_of_ne Q lam (show genBottom g ≠ b from Ne.symm hb)]
      simp
  | mul a b ha hb => rw [map_mul, Module.End.mul_apply, ha, hb, map_mul, map_mul,
      Module.End.mul_apply]
  | add a b ha hb => rw [map_add, LinearMap.add_apply, map_add, ha, hb, map_add, map_add,
      LinearMap.add_apply]

/-- The local relations of `T̃` hold for the values. -/
theorem rawEval_relation (u : List (WStendhalDiagram.Piece lam ν)) (t : StendhalTriple lam ν)
    (y : Raw lam ν →₀ k) {μ : Fin l → I → ℕ} (hμ : μ = lam ∘ ⇑(redPerm u))
    {p q : FreeAlgebra k (Gen μ ν)} (h : StendhalAlgebra.Rel Q μ ν p q) :
    d.rawEval (prepend u t (rawWord p y)) = d.rawEval (prepend u t (rawWord q y)) := by
  by_cases hu : ∀ z ∈ u, z.redCount = 0
  · have h1 : redPerm u = 1 := by
      refine List.prod_eq_one fun x hx => ?_
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
      rcases z with z | z
      · rfl
      · exact absurd (hu _ hz) Nat.one_ne_zero
    obtain rfl : μ = lam := by rw [hμ, h1]; rfl
    rw [d.rawEval_prepend_of_black hu, d.rawEval_prepend_of_black hu, d.rawEval_rawWord,
      d.rawEval_rawWord, StendhalAlgebra.mk_rel Q μ h]
  · rw [d.rawEval_prepend_of_red hu, d.rawEval_prepend_of_red hu]
    by_cases hp : redPerm u = (crossingPerm i)⁻¹
    · obtain rfl : μ = (lam ∘ ⇑(crossingPerm i)⁻¹) := by rw [hμ, hp]
      rw [bottomVal_rawWord, bottomVal_rawWord, StendhalAlgebra.mk_rel Q (lam ∘ ⇑(crossingPerm i)⁻¹) h]
    · suffices hz : d.top (idem Q lam t) (d.eval u) = 0 by rw [hz, map_zero, map_zero]
      calc d.top (idem Q lam t) (d.eval u)
          = (d.bot (∑ c, idem Q (lam ∘ ⇑(crossingPerm i)⁻¹) c)).unop (d.top (idem Q lam t) (d.eval u)) := by
            rw [sum_idem, map_one]; rfl
        _ = 0 := by
            rw [map_sum, Finset.unop_sum, LinearMap.sum_apply]
            refine Finset.sum_eq_zero fun c _ => ?_
            rw [← d.comm]
            by_contra hc
            refine hp (d.isStack_of_rawEval_ne_zero (a := c.relabel lam) (b := t) ?_).2.1
            rw [d.rawEval_single]
            exact hc

/-- The moves through the crossing point hold for the values. -/
theorem rawEval_move {p q : List (WStendhalDiagram.Piece lam ν)} (h : CrossingMove p q)
    (u D : List (WStendhalDiagram.Piece lam ν)) (s t : StendhalTriple lam ν) :
    d.rawEval (Finsupp.single (s, u ++ p ++ D, t) 1) =
      d.rawEval (Finsupp.single (s, u ++ q ++ D, t) 1) := by
  classical
  rw [d.rawEval_single, d.rawEval_single, List.append_assoc, List.append_assoc]
  by_cases hu : ∀ z ∈ u, z.redCount = 0
  swap
  · rw [d.eval_append_of_red hu, d.eval_append_of_red hu, listVal_append, listVal_append]
    rcases h with ⟨m, a, b, c, -, -, rfl, rfl⟩ | ⟨m, a, b, c, -, -, rfl, rfl⟩ |
      ⟨m, a, b, c, -, -, rfl, rfl⟩ | ⟨m, m', a, -, -, -, rfl, rfl⟩ <;>
      simp [redCross]
  rw [d.eval_append_of_black hu, d.eval_append_of_black hu]
  refine congrArg (fun z => d.top (idem Q lam t) ((d.bot _).unop (d.top (listVal Q lam u) z))) ?_
  rcases h with ⟨m, a, b, c, g1, g2, rfl, rfl⟩ | ⟨m, a, b, c, g1, g2, rfl, rfl⟩ |
    ⟨m, a, b, c, g1, g2, rfl, rfl⟩ | ⟨m, m', a, -, -, -, rfl, rfl⟩
  rotate_left 3
  · simp only [redCross, List.cons_append, List.nil_append, eval, listVal_cons, pieceVal_inr,
      zero_mul, map_zero, MulOpposite.unop_zero, LinearMap.zero_apply, ite_self]
  all_goals
    simp only [List.cons_append, List.nil_append, eval, redCross, listVal_cons, pieceVal,
      StendhalDiagram.left, StendhalDiagram.right, Sum.elim_inl, Sum.elim_inr,
      dif_pos (show (a.relabel lam).Step (hi m) (b.relabel lam) from g1),
      dif_pos (show (b.relabel lam).Step (lo m) (c.relabel lam) from g2),
      dif_pos (show (a.relabel (lam ∘ ⇑(crossingPerm i)⁻¹)).Step (hi m) (b.relabel _) from g1),
      dif_pos (show (b.relabel (lam ∘ ⇑(crossingPerm i)⁻¹)).Step (lo m) (c.relabel _) from g2)]
    split_ifs with hm
    swap
    · simp
    subst hm
    rw [eltJoined, eltJoined]
    by_cases hj : IsJoined m a
    swap
    · rw [if_neg hj, if_neg fun e => hj ((isJoined_iff_of_two_steps g1 g2).2 e)]
      simp
    rw [if_pos hj, if_pos ((isJoined_iff_of_two_steps g1 g2).1 hj)]
  · rw [← mul_assoc, map_mul d.bot (_ * _), MulOpposite.unop_mul, Module.End.mul_apply,
      ← d.slide_left a b c g1 g2 hj, map_mul, Module.End.mul_apply, ← d.comm, ← d.comm]
  · rw [← mul_assoc, map_mul d.bot (_ * _), MulOpposite.unop_mul, Module.End.mul_apply,
      ← d.slide_right a b c g1 g2 hj, map_mul, Module.End.mul_apply, ← d.comm, ← d.comm]
  · rw [map_mul d.bot, map_mul d.bot, MulOpposite.unop_mul, MulOpposite.unop_mul,
      Module.End.mul_apply, Module.End.mul_apply, d.comm, d.slide_mid a b c g1 g2 hj, ← d.comm]

end FloerLinks.Webster.RedKLR.CrossingData
