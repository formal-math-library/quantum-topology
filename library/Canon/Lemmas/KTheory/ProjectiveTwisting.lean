/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.Twisting
import Canon.Lemmas.KTheory.Frames

/-!
# Twistings from projective unitary representations

Let `G` act on a space `X`, and let `s` be a projective unitary representation of `G` on a
Hilbert space `H`.  The trivial bundle `X × K(H)` of algebras of compact operators, with `G`
acting on the fibre `K(H)` by conjugation with `s g`, is a twisting of the equivariant
`K`-theory of `X`.  Its frames over a point are the automorphisms `T ↦ w⁻¹ T w` of the algebra
of operators, for unitary `w`.
-/

noncomputable section

namespace KTheory

variable {G X H : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X]

namespace ProjectiveRep

variable (s : ProjectiveRep G H)

/-- The twisting of the trivial bundle `X × K(H)` of algebras of compact operators on which the
group acts through a projective unitary representation `s`, by conjugation on the fibre.  The
condition `hs` says that the action on the frames is continuous; it holds for a discrete group
and for the trivial representation. -/
def twisting (hs : Continuous fun q : G × Frame H => q.2.conj (s.1 q.1)) : CompactOperatorBundle G X H (s.Frames X) where
  proj p := p.1
  continuous_proj := continuous_fst
  act p u := (p.1, p.2.act u)
  act_one p := Prod.ext rfl (Frame.act_one p.2)
  act_mul p u v := Prod.ext rfl (Frame.act_mul p.2 u v)
  proj_act _ _ := rfl
  exists_trivialization x := by
    refine ⟨Set.univ, isOpen_univ, Set.mem_univ x, Homeomorph.trans
      (Homeomorph.setCongr Set.preimage_univ) ((Homeomorph.Set.univ (X × Frame H)).trans
        ((Homeomorph.Set.univ X).symm.prodCongr (Homeomorph.refl (Frame H)))),
      fun p => rfl, fun p u h => rfl⟩
  proj_smul _ _ := rfl
  smul_act _ _ _ := rfl
  continuous_smul := by
    have h : (fun q : G × s.Frames X => q.1 • q.2) =
        fun q : G × s.Frames X => (q.1 • q.2.1, q.2.2.conj (s.1 q.1)) :=
      funext fun q => smul_def s q.1 q.2
    rw [h]
    exact (continuous_smul.comp
      (Continuous.prodMk continuous_fst (continuous_fst.comp continuous_snd))).prodMk
      (hs.comp (Continuous.prodMk continuous_fst (continuous_snd.comp continuous_snd)))

end ProjectiveRep

/-- The trivial twisting: the trivial bundle `X × K(H)`, with the group acting on `X` alone. -/
def trivialTwisting (G X H : Type*) [Group G] [TopologicalSpace G] [TopologicalSpace X]
    [MulAction G X] [ContinuousSMul G X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Nontrivial H] :
    CompactOperatorBundle G X H ((trivialProjectiveRep G H).Frames X) :=
  (trivialProjectiveRep G H).twisting (by
    have h : (fun q : G × Frame H => q.2.conj ((trivialProjectiveRep G H).1 q.1)) =
        Prod.snd := funext fun q => Subtype.ext (funext fun T => by
      change q.2.1 (star ((1 : unitary (H →L[ℂ] H)) : H →L[ℂ] H) * T *
        ((1 : unitary (H →L[ℂ] H)) : H →L[ℂ] H)) = q.2.1 T
      rw [OneMemClass.coe_one, star_one, one_mul, mul_one])
    rw [h]
    exact continuous_snd)

end KTheory

end
