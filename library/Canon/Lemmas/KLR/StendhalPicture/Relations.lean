import Canon.Lemmas.KLR.StendhalPicture.Algebra

/-!
# The relations between drawn Stendhal diagrams

The defining relations of the algebra `KLR.StendhalAlgebra Q lam ν` are relations between words in
the generating diagrams. They generate the congruence of the words whose pictures agree up to
isotopy and the local relations: no relation between drawn diagrams is missing, and none is added.

## Main results

* `KLR.StendhalAlgebra.ringConGen_rel_iff`: the congruence that the relations generate.
-/

universe u v

noncomputable section

namespace KLR.StendhalAlgebra

open StendhalPicture

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) {l : ℕ}
  {lam : Fin l → I → ℕ} {ν : Multiset I}

/-- Two words are congruent by the relations exactly when their classes in `T̃^λ` agree. -/
theorem ringConGen_rel_iff_mk {p q : FreeAlgebra k (Gen lam ν)} :
    ringConGen (Rel Q lam ν) p q ↔ mk Q lam p = mk Q lam q := by
  constructor
  · have h : ringConGen (Rel Q lam ν) ≤ RingCon.ker (mk Q lam).toRingHom :=
      RingCon.ringConGen_le.2 fun _ _ h => (RingCon.ker_apply _).2 (RingQuot.mkAlgHom_rel k h)
    exact fun hpq => (RingCon.ker_apply _).1 (h hpq)
  · intro h
    let f : StendhalAlgebra Q lam ν →ₐ[k] (ringConGen (Rel Q lam ν)).Quotient :=
      RingQuot.liftAlgHom k ⟨RingCon.mkₐ k _, fun x y h => (RingCon.eq _).2 (.of x y h)⟩
    exact (RingCon.eq _).1 (((RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).symm.trans
      (congrArg f h)).trans (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _))

/-- **The relations are those of the drawn diagrams.** Two words in the generating diagrams are
congruent by the relations of `T̃^λ` exactly when their pictures, up to isotopy, agree modulo the
local relations of Webster. -/
theorem ringConGen_rel_iff {p q : FreeAlgebra k (Gen lam ν)} :
    ringConGen (Rel Q lam ν) p q ↔
      drawWord k p - drawWord k q ∈ TwoSidedIdeal.span (localRelations Q lam ν) := by
  rw [ringConGen_rel_iff_mk, ← StendhalDiagramAlgebra.mem_span_image_iff (equivBlock k lam ν),
    image_localRelations, map_sub, equivBlock_drawWord, equivBlock_drawWord, ← sub_eq_zero,
    ← StendhalDiagramAlgebra.toStendhal_mk k lam Q p,
    ← StendhalDiagramAlgebra.toStendhal_mk k lam Q q, ← map_sub]
  exact StendhalDiagramAlgebra.toStendhal_eq_zero_iff Q

end KLR.StendhalAlgebra

end
