import Canon.Lemmas.FloerLinks.Webster.BraidingBlack
import Canon.Lemmas.FloerLinks.Webster.RedKLR.Universal

/-!
# The relations of the bare crossings in `B̃_w`

The classes of the bare crossings themselves satisfy the relations under which values of bare
crossings define a map out of `B̃_w`, with the two actions of the bimodule.

## Main definitions

* `FloerLinks.Webster.RedKLR.classData`: the bare crossings as values in `B̃_w`.

## Main results

* `FloerLinks.Webster.RedKLR.crossingClass_of_not`: red strands that are not joined do not
  cross bare.
-/

universe u v

namespace FloerLinks.Webster.RedKLR

open KLR KLR.StendhalAlgebra
open KLR.WStendhalDiagram (IsStack genPieces Raw rawGen rawWord rawGenBottom rawWordBottom toSpan
  redCross redPerm CrossingMove)
open KLRAlgebra (lo hi)
open FoamCat.Webster (crossingPerm)

variable {I : Type u} {k : Type v} [CommRing k] {l : ℕ}
  (Q : I → I → MvPolynomial (Fin 2) k) {lam : Fin l → I → ℕ} {i : Fin (l - 1)}
  {ν : Multiset I}

/-- A bare crossing of red strands that are not joined is zero. -/
theorem crossingClass_of_not {s : StendhalTriple lam ν} (h : ¬ IsJoined i s) :
    crossingClass Q i s = 0 := by
  rw [crossingClass, rawClass, LinearMap.comp_apply,
    WStendhalDiagram.toSpan_of_not fun e => h (show IsStack [redCross i s] s s from e.1).1,
      map_zero]

/-- A generating diagram at the top is put over the list of pieces of a class. -/
theorem topAction_gen_rawClass (g : Gen lam ν) (a : StendhalTriple lam ν)
    (D : List (WStendhalDiagram.Piece lam ν)) {b : StendhalTriple lam ν}
    (hb : b = genBottom g) :
    LocalWQuotient.topAction Q lam (crossingPerm i) ν
        (StendhalAlgebra.mk Q lam (FreeAlgebra.ι k g))
        (rawClass Q lam ν i (Finsupp.single (a, D, b) 1)) =
      rawClass Q lam ν i
        (Finsupp.single (a, (genPieces lam g).map Sum.inl ++ D, (genTop g).relabel lam) 1) := by
  classical
  subst hb
  rw [topAction_rawClass, rawWord, FreeAlgebra.lift_ι_apply, rawGen,
    Finsupp.linearCombination_single, one_smul, if_pos rfl]

/-- A generating diagram at the bottom is put under the list of pieces of a class. -/
theorem bottomAction_gen_rawClass (g : Gen (lam ∘ ⇑(crossingPerm i)⁻¹) ν)
    {a : StendhalTriple lam ν} (D : List (WStendhalDiagram.Piece lam ν))
    (b : StendhalTriple lam ν) (ha : a = (genTop g).relabel lam) :
    (LocalWQuotient.bottomAction Q lam (crossingPerm i) ν
        (StendhalAlgebra.mk Q _ (FreeAlgebra.ι k g))).unop
        (rawClass Q lam ν i (Finsupp.single (a, D, b) 1)) =
      rawClass Q lam ν i
        (Finsupp.single ((genBottom g).relabel lam, D ++ (genPieces lam g).map Sum.inl, b) 1) := by
  classical
  rw [bottomAction_rawClass, rawWordBottom, FreeAlgebra.lift_ι_apply, MulOpposite.unop_op,
    rawGenBottom, Finsupp.linearCombination_single, one_smul, if_pos ha]

/-- A black piece that keeps the places of the joined red strands passes their crossing. -/
theorem rawClass_exchange {p : StendhalDiagram.Piece lam ν} (hp : p.IsValid)
    (hlo : p.bottom.kappa (lo i) = p.top.kappa (lo i))
    (hhi : p.bottom.kappa (hi i) = p.top.kappa (hi i)) (hj : IsJoined i p.bottom) :
    rawClass Q lam ν i (Finsupp.single (p.bottom, [redCross i p.top, Sum.inl p], p.top) 1) =
      rawClass Q lam ν i (Finsupp.single (p.bottom, [Sum.inl p, redCross i p.bottom], p.top) 1)
          := by
  have hj' : IsJoined i p.top := by rw [IsJoined, ← hlo, ← hhi]; exact hj
  refine congrArg LocalWQuotient.mk (toSpan_slide ⟨hj', rfl, hp, rfl, rfl⟩
    ⟨hp, rfl, hj, rfl, rfl⟩ (isReducedFor_congr ?_ (by simp [WStendhalDiagram.Piece.redCount,
      redCross]))
    ⟨[], [], _, _, exchange_redCross i hp hlo hhi, rfl, rfl⟩)
  simp [redPerm, WStendhalDiagram.Piece.redPerm, redCross]

/-- A move through a crossing point keeps the class. -/
theorem rawClass_move {p q : List (WStendhalDiagram.Piece lam ν)} (h : CrossingMove p q)
    (a b : StendhalTriple lam ν) :
    rawClass Q lam ν i (Finsupp.single (a, p, b) 1) =
      rawClass Q lam ν i (Finsupp.single (a, q, b) 1) :=
  (Submodule.Quotient.eq _).2 <| by
    rw [← map_sub]
    exact Submodule.subset_span (Or.inr ⟨[], [], p, q, a, b, h, by simp⟩)

variable (lam i ν) in
/-- The bare crossings as values in `B̃_w` with its two actions. -/
noncomputable def classData :
    CrossingData Q lam i ν (LocalWQuotient Q lam (crossingPerm i) ν) where
  top := LocalWQuotient.topAction Q lam (crossingPerm i) ν
  bot := LocalWQuotient.bottomAction Q lam (crossingPerm i) ν
  comm a b y := smul_comm a (MulOpposite.op b) y
  elt := crossingClass Q i
  top_idem s _ := topAction_gen_rawClass Q _ _ _ rfl
  bot_idem s _ := bottomAction_gen_rawClass Q _ _ _ rfl
  dot_elt a s h := by
    simp only [crossingClass, StendhalAlgebra.dot, StendhalAlgebra.dotF]
    rw [bottomAction_gen_rawClass Q _ _ _ (rfl : s = (genTop
        (Sum3.in₁ (a, s.relabel _) : Gen (lam ∘ ⇑(crossingPerm i)⁻¹) ν)).relabel lam),
      topAction_gen_rawClass Q _ _ _ (rfl : s = genBottom (Sum3.in₁ (a, s) : Gen lam ν))]
    exact rawClass_exchange Q (p := StendhalDiagram.dot a s) trivial rfl rfl h
  cross_elt a s ha h := by
    simp only [crossingClass, StendhalAlgebra.cross, StendhalAlgebra.crossF]
    rw [bottomAction_gen_rawClass Q _ _ _ (rfl : s.swap a = (genTop
        (Sum3.in₂ (Sum3.in₀ ⟨(a, s.relabel _), ha⟩) :
          Gen (lam ∘ ⇑(crossingPerm i)⁻¹) ν)).relabel lam),
      topAction_gen_rawClass Q _ _ _
        (rfl : s = genBottom (Sum3.in₂ (Sum3.in₀ ⟨(a, s), ha⟩) : Gen lam ν))]
    exact rawClass_exchange Q (p := StendhalDiagram.cross a s)
      (StendhalTriple.neighbours_of_adjacent ha) rfl rfl h
  up_elt m s t hs h1 h2 h := by
    simp only [crossingClass, StendhalAlgebra.up, StendhalAlgebra.upF]
    rw [bottomAction_gen_rawClass Q _ _ _ (rfl : t = (genTop
        (Sum3.in₂ (Sum3.in₁ ⟨(m, s.relabel _, t.relabel _), hs⟩) :
          Gen (lam ∘ ⇑(crossingPerm i)⁻¹) ν)).relabel lam),
      topAction_gen_rawClass Q _ _ _
        (rfl : s = genBottom (Sum3.in₂ (Sum3.in₁ ⟨(m, s, t), hs⟩) : Gen lam ν))]
    exact rawClass_exchange Q (p := StendhalDiagram.left m s t) hs (hs.2.2 _ h1.symm).symm
      (hs.2.2 _ h2.symm).symm h
  down_elt m s t hs h1 h2 h := by
    simp only [crossingClass, StendhalAlgebra.down, StendhalAlgebra.downF]
    rw [bottomAction_gen_rawClass Q _ _ _ (rfl : s = (genTop
        (Sum3.in₂ (Sum3.in₂ ⟨(m, s.relabel _, t.relabel _), hs⟩) :
          Gen (lam ∘ ⇑(crossingPerm i)⁻¹) ν)).relabel lam),
      topAction_gen_rawClass Q _ _ _
        (rfl : t = genBottom (Sum3.in₂ (Sum3.in₂ ⟨(m, s, t), hs⟩) : Gen lam ν))]
    exact rawClass_exchange Q (p := StendhalDiagram.right m s t) hs (hs.2.2 _ h1.symm)
      (hs.2.2 _ h2.symm) ((isJoined_iff_of_step hs h1 h2).1 h)
  slide_left s u t h₁ h₂ _ := by
    simp only [crossingClass, StendhalAlgebra.up, StendhalAlgebra.upF, map_mul,
      MulOpposite.unop_mul, Module.End.mul_apply]
    erw [topAction_gen_rawClass Q (Sum3.in₂ (Sum3.in₁ ⟨(hi i, s, u), h₁⟩)) _ _ rfl,
      topAction_gen_rawClass Q (Sum3.in₂ (Sum3.in₁ ⟨(lo i, u, t), h₂⟩)) _ _ rfl,
      bottomAction_gen_rawClass Q
        (Sum3.in₂ (Sum3.in₁ ⟨(lo i, u.relabel _, t.relabel _), h₂⟩)) _ _ rfl,
      bottomAction_gen_rawClass Q
        (Sum3.in₂ (Sum3.in₁ ⟨(hi i, s.relabel _, u.relabel _), h₁⟩)) _ _ rfl]
    exact rawClass_move Q (Or.inl ⟨i, s, u, t, h₁, h₂, rfl, rfl⟩) _ _
  slide_right s u t h₁ h₂ _ := by
    simp only [crossingClass, StendhalAlgebra.down, StendhalAlgebra.downF, map_mul,
      MulOpposite.unop_mul, Module.End.mul_apply]
    erw [topAction_gen_rawClass Q (Sum3.in₂ (Sum3.in₂ ⟨(lo i, u, t), h₂⟩)) _ _ rfl,
      topAction_gen_rawClass Q (Sum3.in₂ (Sum3.in₂ ⟨(hi i, s, u), h₁⟩)) _ _ rfl,
      bottomAction_gen_rawClass Q
        (Sum3.in₂ (Sum3.in₂ ⟨(hi i, s.relabel _, u.relabel _), h₁⟩)) _ _ rfl,
      bottomAction_gen_rawClass Q
        (Sum3.in₂ (Sum3.in₂ ⟨(lo i, u.relabel _, t.relabel _), h₂⟩)) _ _ rfl]
    exact rawClass_move Q (Or.inr (Or.inl ⟨i, s, u, t, h₁, h₂, rfl, rfl⟩)) _ _
  slide_mid s u t h₁ h₂ _ := by
    simp only [crossingClass, StendhalAlgebra.up, StendhalAlgebra.upF, StendhalAlgebra.down,
      StendhalAlgebra.downF]
    erw [bottomAction_gen_rawClass Q
        (Sum3.in₂ (Sum3.in₁ ⟨(lo i, u.relabel _, t.relabel _), h₂⟩)) _ _ rfl,
      topAction_gen_rawClass Q (Sum3.in₂ (Sum3.in₂ ⟨(lo i, u, t), h₂⟩)) _ _ rfl,
      bottomAction_gen_rawClass Q
        (Sum3.in₂ (Sum3.in₂ ⟨(hi i, s.relabel _, u.relabel _), h₁⟩)) _ _ rfl,
      topAction_gen_rawClass Q (Sum3.in₂ (Sum3.in₁ ⟨(hi i, s, u), h₁⟩)) _ _ rfl]
    exact rawClass_move Q (Or.inr (Or.inr (Or.inl ⟨i, s, u, t, h₁, h₂, rfl, rfl⟩))) _ _

end FloerLinks.Webster.RedKLR
