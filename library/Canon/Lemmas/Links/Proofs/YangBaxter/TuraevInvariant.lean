import Canon.Lemmas.Links.Proofs.YangBaxter.EnhancedOperator

/-!
# The numbers of a braid and of its words

An enhanced Yang–Baxter operator attaches a number to every braid. Over the complex numbers it is
`YangBaxter.EnhancedYangBaxterOperator.invariant`; that `Canon.EnhancedYangBaxterOperator.invariant`
gives the same number is `Published.Links.EnhancedOperator.invariant_complexEquiv`. Over any field
the number of a braid word is `EnhancedYangBaxterOperator.turaevInvariant`, and
`Canon.EnhancedYangBaxterOperator.invariant` gives it too.

## Main result

* `Published.Links.TuraevInvariant.turaevInvariant_fieldEquiv`: the number of a braid word over a
  field.
-/

open TensorProduct

namespace Published.Links.TuraevInvariant

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The operator that `EnhancedYangBaxterOperator.braidRepresentation` gives to the braid of a word
is the operator `QuantumGroup.braidWordHom` of the word. -/
theorem braidRepresentation_mk (S : EnhancedYangBaxterOperator K V) (n : ℕ)
    (w : FreeGroup (Fin (n - 1))) :
    S.braidRepresentation n (Braid.BraidGroup.mk n w) = QuantumGroup.braidWordHom S.R n w := by
  refine DFunLike.congr_fun (FreeGroup.ext_hom
    ((S.braidRepresentation n).comp (Braid.BraidGroup.mk n)) (QuantumGroup.braidWordHom S.R n)
    fun i => LinearEquiv.toLinearMap_injective
      (PiTensorProduct.ext (MultilinearMap.ext fun v => ?_))) w
  have h1 : S.braidRepresentation n (Braid.BraidGroup.σ i) =
      LinearMap.GeneralLinearGroup.generalLinearEquiv K (⨂[K]^n V)
        (Units.map (YangBaxter.adjacentSite K V n i).toMonoidHom
          (LinearMap.GeneralLinearGroup.ofLinearEquiv S.R)) := by
    rw [EnhancedYangBaxterOperator.braidRepresentation, MonoidHom.comp_apply,
      Braid.BraidGroup.lift_σ]
    rfl
  have h2 : QuantumGroup.braidWordHom S.R n (FreeGroup.of i) =
      QuantumGroup.braidGeneratorAction S.R n i := FreeGroup.lift_apply_of
  rw [MonoidHom.comp_apply, Braid.BraidGroup.mk_of, h1, h2]
  refine Eq.trans (YangBaxter.adjacentSite_tprod n i S.R.toLinearMap v) ?_
  refine Eq.trans ?_ (TuraevBraid.braidGeneratorAction_tprod S.R n i v).symm
  exact DFunLike.congr_fun (YangBaxter.eq_insertTwo _ v _
    (TuraevBraid.insertPair_tmul n i v)).symm _

/-- `Canon.EnhancedYangBaxterOperator.invariant` agrees with
`EnhancedYangBaxterOperator.turaevInvariant`: over a field and on a non-zero space, the number of
the braid of a word is the number of the word. -/
theorem turaevInvariant_fieldEquiv [Nontrivial V] (e : Canon.EnhancedYangBaxterOperator K V)
    (n : ℕ) (w : List (Fin (n - 1) × Bool)) :
    (EnhancedOperator.fieldEquiv e).turaevInvariant n w =
      e.invariant (Bridge.Braid.groupEquiv n (Braid.BraidGroup.mk n (FreeGroup.mk w))) := by
  have h : Multiplicative.toAdd (Braid.BraidGroup.exponentSum n
      (Braid.BraidGroup.mk n (FreeGroup.mk w))) = GeometricBraid.wordWrithe w := by
    rw [Braid.BraidGroup.toAdd_exponentSum_mk]
    induction w with
    | nil => rfl
    | cons l w ih =>
      obtain ⟨i, _ | _⟩ := l <;>
        simp_all [GeometricBraid.wordWrithe] <;> omega
  rw [EnhancedYangBaxterOperator.turaevInvariant, Canon.EnhancedYangBaxterOperator.invariant,
    SharedLemmasB.exponentSum_groupEquiv, h, ← braidRepresentation_mk,
    EnhancedOperator.braidRepresentation_fieldEquiv]
  simp [Module.End.mul_eq_comp]

end Published.Links.TuraevInvariant
