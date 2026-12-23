import Canon.Bridge.Proofs.GilmerMasbaum.LollipopStates.VertexBox
import Canon.Lemmas.Links2.Proofs.TemperleyLieb.RowBend
import Canon.Lemmas.Links2.Proofs.TemperleyLieb.StableDiagram
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.PetalSlide

/-!
# Bent diagrams as stable tangles

The official bending moves the bottom points of a diagram around the left side of the strip to the
top. On the stable tangles of the proofs this is a product with nested cups, and an element on the
left leg of nested cups may be moved to the right leg, where it is turned by a half turn.

## Main results

* `stableDiagram_rainbowCup`, `stableDiagram_bendLeft`: nested cups and bent diagrams.
* `sh_mul_arcCup`: half turns.
-/

noncomputable section

namespace Published2.Links.TemperleyLieb

open Canon Canon.TL Sum
open TemperleyLiebB (Diagram)
open PlanarMatching (leftBend leftPlace leftPlace_inl nestedCup outer stackSetoid
  stackSetoid_rel_lower stackSetoid_rel_upper tensorEquiv tensor_partner)

section Bend

variable {R : Type*} [CommRing R] {δ : R} {m n : ℕ}

/-- Nested cups, in the two versions. -/
theorem stableDiagram_rainbowCup (n : ℕ) :
    stableDiagram δ (Diagram.rainbowCup n) = (stableStrands δ).arcCup n := by
  rw [arcCup_stableStrands]
  refine congrArg (fun D => stableOf (diagram δ D)) (PlanarMatching.ext (funext fun x => ?_))
  rcases x with i | i
  · exact i.elim0
  · rw [PlanarMatching.nestedCup_partner]
    rfl

/-! ### Bending around the left side -/

/-- In the stack of nested cups and a matching with strands on its left, every boundary point of the
matching is connected with its place in the row. -/
theorem rel_leftPlace (D : PlanarMatching m n) (y : Fin m ⊕ Fin n) :
    (stackSetoid (nestedCup m) ((PlanarMatching.id m).tensor D)).r
      (outer (inr (leftPlace m n y))) (inr (tensorEquiv m m m n (inr y))) := by
  rcases y with i | k
  · have h₁ := stackSetoid_rel_upper (nestedCup m) ((PlanarMatching.id m).tensor D)
      (tensorEquiv m m m n (inl (inl i.rev)))
    have h₂ := stackSetoid_rel_lower (nestedCup m) ((PlanarMatching.id m).tensor D)
      (inr (Fin.natAdd m i))
    rw [tensor_partner] at h₁
    rw [PlanarMatching.nestedCup_partner, show (Fin.natAdd m i).rev = Fin.castAdd m i.rev from
      Fin.ext (by simp; omega)] at h₂
    rw [show leftPlace m n (inl i) = Fin.castAdd n i.rev from
      Fin.ext (by simp [leftPlace_inl]; omega)]
    exact Setoid.symm' _ (Setoid.trans' _ h₂ h₁)
  · exact Setoid.refl' _ _

/-- Bending a planar matching around the left side puts it, with strands on its left, on nested
cups. -/
theorem nestedCup_comp_id_tensor (D : PlanarMatching m n) :
    (nestedCup m).comp ((PlanarMatching.id m).tensor D) = leftBend D := by
  refine PlanarMatching.comp_eq_of_forall fun x => ?_
  rcases x with i | r
  · exact i.elim0
  · obtain ⟨y, rfl⟩ := (leftPlace m n).surjective r
    rw [PlanarMatching.partner_inr_eq, PlanarMatching.rowMap_leftBend]
    have h := stackSetoid_rel_upper (nestedCup m) ((PlanarMatching.id m).tensor D)
      (tensorEquiv m m m n (inr y))
    rw [tensor_partner] at h
    exact Setoid.trans' _ (rel_leftPlace D y)
      (Setoid.trans' _ h (Setoid.symm' _ (rel_leftPlace D _)))

/-- No closed loop appears when a planar matching is bent. -/
theorem loopCount_nestedCup_id_tensor (D : PlanarMatching m n) :
    (nestedCup m).loopCount ((PlanarMatching.id m).tensor D) = 0 := by
  refine PlanarMatching.loopCount_eq_zero fun j => ?_
  obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective j
  · have h := stackSetoid_rel_upper (nestedCup m) ((PlanarMatching.id m).tensor D)
      (tensorEquiv m m m n (inl (inl i)))
    rw [tensor_partner] at h
    exact ⟨inr (Fin.castAdd n i), h⟩
  · exact ⟨_, Setoid.symm' _ (rel_leftPlace D (inl i))⟩

/-- A diagram that is bent around the left side, so that all its points are at the top, is a product
with nested cups. -/
theorem stableDiagram_bendLeft (a : Diagram m n) :
    stableDiagram δ (Published2.TemperleyLieb.bendLeft (Nat.zero_add (m + n)).symm a) =
      (stableStrands δ).sh m (stableDiagram δ a) * (stableStrands δ).arcCup m := by
  obtain ⟨D, rfl⟩ := (matchingEquiv m n).surjective a
  rw [← matchingEquiv_leftBend, stableDiagram, stableDiagram, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply, arcCup_stableStrands, sh_stableOf, tensorHom_id_diagram, stableOf_mul,
    diagram_comp, loopCount_nestedCup_id_tensor, nestedCup_comp_id_tensor, pow_zero, one_smul]

end Bend

/-! ### Half turns -/

variable {K : Type*} [Field K] {δ : K} {A : Type*} [Ring A] [Algebra K A] {S : StrandShift δ A}
  {c d : ℕ} {f f' : A}

/-- An element on the left leg of nested cups is its half turn on the right leg. -/
theorem sh_mul_arcCup (h : S.IsTurn c d f f') : S.sh d f' * S.arcCup d = f * S.arcCup c := by
  induction h with
  | id c => rw [map_one]
  | @cup c k hk =>
    have h := S.op.arcCap_mul_sh_cup_right (i := c - k) (j := k) (c := c + 2) (by omega)
    rw [S.op_arcCap, S.op_arcCap, Nat.sub_add_cancel hk, show S.op.cup = .op S.cap from rfl,
      show S.op.cap = .op S.cup from rfl, S.op_sh, S.op_sh] at h
    rw [S.sh_sh rfl]
    exact congrArg MulOpposite.unop h
  | @cap c k hk =>
    have h := S.op.arcCap_mul_sh_cup_left (i := c - k) (j := k) (c := c + 2) (by omega)
    rw [S.op_arcCap, S.op_arcCap, Nat.sub_add_cancel hk, show S.op.cup = .op S.cap from rfl,
      show S.op.cap = .op S.cup from rfl, S.op_sh, S.op_sh] at h
    rw [S.sh_sh rfl]
    exact (congrArg MulOpposite.unop h).symm
  | comp hf hg hf' hg' =>
    rw [map_mul, mul_assoc, hg', ← mul_assoc, ← hg.isHom.1, mul_assoc, hf', mul_assoc]
  | add _ _ hf hg => rw [map_add, add_mul, hf, hg, add_mul]
  | smul a _ hf => rw [map_smul, smul_mul_assoc, hf, smul_mul_assoc]

end Published2.Links.TemperleyLieb
