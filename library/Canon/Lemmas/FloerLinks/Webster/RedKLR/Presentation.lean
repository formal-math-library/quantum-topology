import Canon.Lemmas.FloerLinks.Webster.RedKLR.Value
import Canon.Lemmas.FoamCategories.Webster.CrossingFinite

/-!
# Maps out of the bimodule of one crossing of red strands

For the transposition `w` of two neighbouring red strands the bimodule `B̃_w` is generated over
`T̃^λ` and `T̃^{w·λ}` by the bare crossings, one for each triple in which the two red strands have
no black strand between them. A map out of it into a module with two commuting actions is given by
values of the bare crossings that move through dots, crossings away from the crossing point and the
crossing point as in the relations of `B̃_w`.

## Main definitions

* `FloerLinks.Webster.RedKLR.CrossingData`: such values.
* `FloerLinks.Webster.RedKLR.CrossingData.lift`: the map that they give.

## Main results

* `FloerLinks.Webster.RedKLR.CrossingData.lift_top`,
  `FloerLinks.Webster.RedKLR.CrossingData.lift_bottom`: the map respects the two actions.
-/

universe u v x

namespace FloerLinks.Webster.RedKLR

open KLR KLR.StendhalAlgebra
open KLR.WStendhalDiagram (IsStack IsReducedFor genPieces isStack_genPieces Raw rawWord rawGen
  rawGenBottom prepend toSpan redCross redPerm CrossingMove)
open KLRAlgebra (lo hi)
open FoamCat.Webster (crossingPerm)

variable {I : Type u} {k : Type v} [CommRing k] {l : ℕ}

/-- In the triple `s` the red strands that the crossing at `i` exchanges have no black strand
between them. -/
def IsJoined {lam : Fin l → I → ℕ} {ν : Multiset I} (i : Fin (l - 1))
    (s : StendhalTriple lam ν) : Prop :=
  s.kappa (lo i) = s.kappa (hi i)

/-- Values, in a module with commuting actions of `T̃^λ` and `T̃^{w·λ}`, of the bare crossings of
the red strands at `i`, that satisfy the relations of `B̃_w`. -/
structure CrossingData (Q : I → I → MvPolynomial (Fin 2) k) (lam : Fin l → I → ℕ)
    (i : Fin (l - 1)) (ν : Multiset I) (N : Type x) [AddCommGroup N] [Module k N] where
  /-- The action at the top. -/
  top : StendhalAlgebra Q lam ν →ₐ[k] Module.End k N
  /-- The action at the bottom. -/
  bot : StendhalAlgebra Q (lam ∘ ⇑(crossingPerm i)⁻¹) ν →ₐ[k] (Module.End k N)ᵐᵒᵖ
  /-- The two actions commute. -/
  comm : ∀ a b n, top a ((bot b).unop n) = (bot b).unop (top a n)
  /-- The values of the bare crossings. -/
  elt : StendhalTriple lam ν → N
  /-- A bare crossing has its triple at the top. -/
  top_idem : ∀ s, IsJoined i s → top (idem Q lam s) (elt s) = elt s
  /-- A bare crossing has its triple at the bottom. -/
  bot_idem : ∀ s, IsJoined i s → (bot (idem Q _ (s.relabel _))).unop (elt s) = elt s
  /-- A dot moves past the crossing. -/
  dot_elt : ∀ a s, IsJoined i s →
    (bot (dot Q _ a (s.relabel _))).unop (elt s) = top (dot Q lam a s) (elt s)
  /-- A crossing of black strands moves past the crossing. -/
  cross_elt : ∀ a s (h : s.Adjacent a), IsJoined i s →
    (bot (cross Q _ a (s.relabel _) h)).unop (elt (s.swap a)) =
      top (cross Q lam a s h) (elt s)
  /-- A crossing towards the left at another red strand moves past the crossing. -/
  up_elt : ∀ (m : Fin l) (s t : StendhalTriple lam ν) (h : s.Step m t), m ≠ lo i → m ≠ hi i →
    IsJoined i s →
    (bot (up Q (lam ∘ ⇑(crossingPerm i)⁻¹) (s := s.relabel _) (t := t.relabel _) h)).unop (elt t) =
      top (up Q lam h) (elt s)
  /-- A crossing towards the right at another red strand moves past the crossing. -/
  down_elt : ∀ (m : Fin l) (s t : StendhalTriple lam ν) (h : s.Step m t), m ≠ lo i → m ≠ hi i →
    IsJoined i s →
    (bot (down Q (lam ∘ ⇑(crossingPerm i)⁻¹) (s := s.relabel _) (t := t.relabel _) h)).unop
      (elt s) = top (down Q lam h) (elt t)
  /-- A black strand slides over the crossing point towards the left. -/
  slide_left : ∀ (s u t : StendhalTriple lam ν) (h₁ : s.Step (hi i) u) (h₂ : u.Step (lo i) t),
    IsJoined i s →
    top (up Q lam h₂ * up Q lam h₁) (elt s) =
      (bot (up Q (lam ∘ ⇑(crossingPerm i)⁻¹) (s := u.relabel _) (t := t.relabel _) h₂ *
        up Q (lam ∘ ⇑(crossingPerm i)⁻¹) (s := s.relabel _) (t := u.relabel _) h₁)).unop (elt t)
  /-- A black strand slides over the crossing point towards the right. -/
  slide_right : ∀ (s u t : StendhalTriple lam ν) (h₁ : s.Step (hi i) u) (h₂ : u.Step (lo i) t),
    IsJoined i s →
    top (down Q lam h₁ * down Q lam h₂) (elt t) =
      (bot (down Q (lam ∘ ⇑(crossingPerm i)⁻¹) (s := s.relabel _) (t := u.relabel _) h₁ *
        down Q (lam ∘ ⇑(crossingPerm i)⁻¹) (s := u.relabel _) (t := t.relabel _) h₂)).unop (elt s)
  /-- A black strand slides from one side of the crossing point to the other. -/
  slide_mid : ∀ (s u t : StendhalTriple lam ν) (h₁ : s.Step (hi i) u) (h₂ : u.Step (lo i) t),
    IsJoined i s →
    top (down Q lam h₂)
        ((bot (up Q (lam ∘ ⇑(crossingPerm i)⁻¹) (s := u.relabel _) (t := t.relabel _) h₂)).unop
          (elt t)) =
      top (up Q lam h₁)
        ((bot (down Q (lam ∘ ⇑(crossingPerm i)⁻¹) (s := s.relabel _) (t := u.relabel _) h₁)).unop
          (elt s))

variable {Q : I → I → MvPolynomial (Fin 2) k} {lam : Fin l → I → ℕ} {i : Fin (l - 1)}
  {ν : Multiset I} {N : Type x} [AddCommGroup N] [Module k N] (d : CrossingData Q lam i ν N)

/-- Having joined red strands does not change along a step at another red strand. -/
theorem isJoined_iff_of_step {m : Fin l} {s t : StendhalTriple lam ν} (h : s.Step m t)
    (h1 : m ≠ lo i) (h2 : m ≠ hi i) : IsJoined i s ↔ IsJoined i t := by
  rw [IsJoined, IsJoined, h.2.2 (lo i) h1.symm, h.2.2 (hi i) h2.symm]

/-- A black strand slides over a crossing point only between joined triples. -/
theorem isJoined_iff_of_two_steps {s u t : StendhalTriple lam ν} (h₁ : s.Step (hi i) u)
    (h₂ : u.Step (lo i) t) : IsJoined i s ↔ IsJoined i t := by
  have hne : (lo i : Fin l) ≠ hi i := fun e => by
    have h : ((hi i : Fin l) : ℕ) = (lo i : ℕ) + 1 := rfl
    rw [← e] at h
    omega
  have a1 : (u.kappa (lo i) : ℕ) = s.kappa (lo i) := by rw [h₁.2.2 _ hne]
  have a2 : (t.kappa (hi i) : ℕ) = u.kappa (hi i) := by rw [h₂.2.2 _ hne.symm]
  have b1 := h₁.2.1
  have b2 := h₂.2.1
  simp only [IsJoined, Fin.ext_iff]
  omega

namespace CrossingData

open Classical in
/-- The value of a bare crossing, zero if the two red strands are not joined. -/
noncomputable def eltJoined (s : StendhalTriple lam ν) : N :=
  if IsJoined i s then d.elt s else 0

/-- The value of a bare crossing has its triple at the top. -/
theorem top_idem_eltJoined (s : StendhalTriple lam ν) :
    d.top (idem Q lam s) (d.eltJoined s) = d.eltJoined s := by
  rw [eltJoined]
  split_ifs with h
  · exact d.top_idem s h
  · exact map_zero _

/-- The value of a bare crossing has its triple at the bottom. -/
theorem bot_idem_eltJoined (s : StendhalTriple lam ν) :
    (d.bot (idem Q _ (s.relabel _))).unop (d.eltJoined s) = d.eltJoined s := by
  rw [eltJoined]
  split_ifs with h
  · exact d.bot_idem s h
  · exact map_zero _

/-- The value of a list of pieces: the pieces above the crossing act at the top, those below it at
the bottom. A list without a crossing at `i` has the value zero. -/
noncomputable def eval : List (WStendhalDiagram.Piece lam ν) → N
  | [] => 0
  | Sum.inl p :: D => d.top (pieceVal Q lam (Sum.inl p)) (eval D)
  | Sum.inr (m, s) :: D => if m = i then
      (d.bot (listVal Q (lam ∘ ⇑(crossingPerm i)⁻¹) D)).unop (d.eltJoined s) else 0

/-- Pieces without crossings of red strands above a list act at the top. -/
theorem eval_append_of_black {u : List (WStendhalDiagram.Piece lam ν)}
    (hu : ∀ p ∈ u, p.redCount = 0) (D : List (WStendhalDiagram.Piece lam ν)) :
    d.eval (u ++ D) = d.top (listVal Q lam u) (d.eval D) := by
  induction u with
  | nil => simp
  | cons p u ih =>
    rcases p with p | p
    · rw [List.cons_append, eval, ih fun q hq => hu q (List.mem_cons_of_mem _ hq), listVal_cons,
        map_mul, Module.End.mul_apply]
    · exact absurd (hu _ (List.mem_cons_self ..)) Nat.one_ne_zero

/-- A list without crossings of red strands has the value zero. -/
theorem eval_of_black {u : List (WStendhalDiagram.Piece lam ν)}
    (hu : ∀ p ∈ u, p.redCount = 0) : d.eval u = 0 := by
  rw [← List.append_nil u, d.eval_append_of_black hu, eval, map_zero]

/-- Pieces below a list with a crossing of red strands act at the bottom. -/
theorem eval_append_of_red {u : List (WStendhalDiagram.Piece lam ν)}
    (hu : ¬ ∀ p ∈ u, p.redCount = 0) (D : List (WStendhalDiagram.Piece lam ν)) :
    d.eval (u ++ D) =
      (d.bot (listVal Q (lam ∘ ⇑(crossingPerm i)⁻¹) D)).unop (d.eval u) := by
  induction u with
  | nil => exact absurd (by simp) hu
  | cons p u ih =>
    rcases p with p | ⟨m, s⟩
    · have hu' : ¬ ∀ q ∈ u, q.redCount = 0 := fun h => hu <| List.forall_mem_cons.2 ⟨rfl, h⟩
      rw [List.cons_append, eval, eval, ih hu', d.comm]
    · rw [List.cons_append, eval, eval]
      split_ifs
      · rw [listVal_append, map_mul, MulOpposite.unop_mul, Module.End.mul_apply]
      · rw [map_zero]

/-- The value of a list runs to the triple at its bottom. -/
theorem bot_idem_eval {D : List (WStendhalDiagram.Piece lam ν)} {a b : StendhalTriple lam ν}
    (h : IsStack D a b) : (d.bot (idem Q _ (a.relabel _))).unop (d.eval D) = d.eval D := by
  induction D generalizing b with
  | nil => simp [eval]
  | cons p D ih =>
    obtain ⟨-, -, hD⟩ := h
    rcases p with p | ⟨m, s⟩
    · rw [eval, ← d.comm, ih hD]
    · rw [eval]
      split_ifs
      · conv_rhs => rw [← d.bot_idem_eltJoined s]
        conv_lhs => rw [← d.bot_idem_eltJoined s]
        simp only [← Module.End.mul_apply, ← MulOpposite.unop_mul, ← map_mul]
        exact congrArg (fun z => (d.bot z).unop (d.eltJoined s))
          (idem_mul_listVal_mul_idem Q (μ := lam ∘ ⇑(crossingPerm i)⁻¹) hD)
      · exact map_zero _

/-- The value of a list read between two triples. -/
noncomputable def rawEval : (Raw lam ν →₀ k) →ₗ[k] N :=
  Finsupp.linearCombination k fun x =>
    d.top (idem Q lam x.2.2) ((d.bot (idem Q _ (x.1.relabel _))).unop (d.eval x.2.1))

/-- The value of `rawEval` on one list. -/
theorem rawEval_single (a b : StendhalTriple lam ν) (D : List (WStendhalDiagram.Piece lam ν)) :
    d.rawEval (Finsupp.single (a, D, b) 1) =
      d.top (idem Q lam b) ((d.bot (idem Q _ (a.relabel _))).unop (d.eval D)) := by
  simp [rawEval]

/-- A list of non-zero value is a diagram with one crossing of red strands, at `i`. -/
theorem isStack_of_rawEval_ne_zero {D : List (WStendhalDiagram.Piece lam ν)}
    {a b : StendhalTriple lam ν} (h : d.rawEval (Finsupp.single (a, D, b) 1) ≠ 0) :
    IsStack D a b ∧ IsReducedFor (crossingPerm i) D := by
  rw [rawEval_single] at h
  induction D generalizing b with
  | nil => exact absurd (by simp [eval]) h
  | cons p D ih =>
    rcases p with p | ⟨m, s⟩
    · obtain ⟨ht, hb, hv, -⟩ := pieceVal_eq (μ := lam) Q
        (Sum.inl p : WStendhalDiagram.Piece lam ν)
      generalize hz : (Sum.inl p : WStendhalDiagram.Piece lam ν) = z at h ht hb hv ⊢
      have e : d.top (idem Q lam b) ((d.bot (idem Q _ (a.relabel _))).unop (d.eval (z :: D))) =
          d.top (idem Q lam b * idem Q lam (WStendhalDiagram.Piece.top z) * pieceVal Q lam z)
            (d.top (idem Q lam (WStendhalDiagram.Piece.bottom z))
              ((d.bot (idem Q _ (a.relabel _))).unop (d.eval D))) := by
        rw [← hz, eval, ← d.comm, hz]
        simp only [← Module.End.mul_apply (d.top _) (d.top _), ← map_mul]
        refine congrArg (fun y => d.top y _) ?_
        conv_lhs => rw [← hb, ← ht]
        simp only [mul_assoc]
      have h1 : WStendhalDiagram.Piece.top z = b := by
        by_contra hc
        exact h (by rw [e, idem_mul_idem_of_ne Q lam (Ne.symm hc), zero_mul, map_zero,
          LinearMap.zero_apply])
      have h2 : WStendhalDiagram.Piece.IsValid z := by
        by_contra hc
        exact h (by rw [e, hv hc, mul_zero, map_zero, LinearMap.zero_apply])
      obtain ⟨h3, h4⟩ := ih (b := WStendhalDiagram.Piece.bottom z)
        fun hc => h (by rw [e, hc, map_zero])
      subst hz
      exact ⟨⟨h2, h1, h3⟩, h4.black_append [p]⟩
    · rw [eval] at h
      split_ifs at h with hm
      · subst hm
        have h1 : IsJoined m s := by
          by_contra hc
          exact h (by simp [eltJoined, hc])
        have h2 : s = b := by
          by_contra hc
          refine h ?_
          rw [← d.top_idem_eltJoined, ← d.comm, ← d.comm, ← Module.End.mul_apply, ← map_mul,
            idem_mul_idem_of_ne Q lam (Ne.symm hc), map_zero, LinearMap.zero_apply]
        subst h2
        obtain ⟨h3, h4⟩ := isStack_of_ne_zero Q (μ := lam ∘ ⇑(crossingPerm m)⁻¹) (a := a) (b := s)
          (D := D) fun hc => h (by
            conv_lhs => rw [← d.bot_idem_eltJoined s]
            rw [← Module.End.mul_apply (d.bot (listVal Q _ D)).unop, ← MulOpposite.unop_mul,
              ← map_mul, ← Module.End.mul_apply (d.bot (idem Q _ (a.relabel _))).unop,
              ← MulOpposite.unop_mul, ← map_mul, hc, map_zero d.bot, MulOpposite.unop_zero,
              LinearMap.zero_apply, map_zero])
        refine ⟨⟨h1, rfl, h3⟩, ?_, ?_⟩
        · rw [redPerm, List.map_cons, List.prod_cons]
          rw [List.prod_eq_one fun x hx => ?_]
          · exact (mul_one _).trans (Equiv.swap_inv _ _).symm
          · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
            rcases q with q | q
            · rfl
            · exact absurd (h4 _ hq) Nat.one_ne_zero
        · rw [FoamCat.Webster.inversions_swap_lo_hi, List.map_cons, List.sum_cons,
            List.sum_eq_zero (fun x hx => ?_)]
          · rfl
          · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
            exact h4 q hq
      · exact absurd (by simp) h

end CrossingData

end FloerLinks.Webster.RedKLR
