/-
Twist equivalence for the algebraic and for the completed tensor product.
-/
import Canon.Lemmas.FurtherNotions.AdicTwist.Equivalence
import Canon.Lemmas.FurtherNotions.AdicTwist.Free

/-!
# Twist equivalence for the algebraic and for a completed tensor product

Let `I` be an ideal of a commutative ring `k`. Quasi-bialgebras over `k` that are twist equivalent
are twist equivalent for the `I`-adically completed tensor product
(`FurtherNotions.AdicTwist.completed_ofQuasiBialgebra`). The converse holds when `H ⊗ H` is separated
and complete and `H` and `(H ⊗ H) ⊗ H` are separated
(`FurtherNotions.AdicTwist.completed_ofQuasiBialgebra_iff`): for `I = ⊥`, and for a finite free module
`H` over a ring `k` that is separated and complete
(`FurtherNotions.AdicTwist.completed_ofQuasiBialgebra_iff_of_free`).
-/

open scoped TensorProduct

open AdicAlgebra Hopf Hopf.QuasiBialgebra Hopf.AdicQuasiBialgebra

namespace FurtherNotions.AdicTwist

noncomputable section

variable {k : Type*} [CommRing k] (I : Ideal k) {H H' : Type*} [Ring H] [Algebra k H] [Ring H']
  [Algebra k H']

/-- The twist of a quasi-bialgebra over `k` is its twist for the completed tensor product. -/
theorem isTwistedBy_ofQuasiBialgebra {Q P : QuasiBialgebra k H} {J : (H ⊗[k] H)ˣ}
    (h : Q.IsTwistBy J P) :
    (ofQuasiBialgebra I Q).IsTwistedBy (Units.map (of I (H ⊗[k] H)).toMonoidHom J)
      (ofQuasiBialgebra I P).comul (ofQuasiBialgebra I P).associator.val where
  counit_left := (map_of I _ J.val).trans ((congrArg (of I H) h.1.1).trans (map_one _))
  counit_right := (map_of I _ J.val).trans ((congrArg (of I H) h.1.2).trans (map_one _))
  comul x := (congrArg (of I (H ⊗[k] H)) (h.2.2.1 x)).trans (by rw [map_mul, map_mul]; rfl)
  associator := (congrArg (fun u => (Units.map (of I ((H ⊗[k] H) ⊗[k] H)).toMonoidHom u).val)
    h.2.2.2).trans (congrArg Units.val (twistAssociator_of I Q J)).symm

/-- Twist equivalent quasi-bialgebras over `k` are twist equivalent for the completed tensor
product. -/
theorem completed_ofQuasiBialgebra {Q : QuasiBialgebra k H} {Q' : QuasiBialgebra k H'}
    (h : Q.IsTwistEquivalent Q') :
    IsTwistEquivalent.completed (ofQuasiBialgebra I Q) (ofQuasiBialgebra I Q') := by
  obtain ⟨J, P, e, hJ, hΔ, hε, hΦ⟩ := h
  refine ⟨_, ofQuasiBialgebra I P, e, isTwistedBy_ofQuasiBialgebra I hJ, hJ.2.1, fun x => ?_, hε,
    ?_⟩
  · exact (congrArg (of I (H' ⊗[k] H')) (hΔ x)).trans (map_of I _ (P.comul x)).symm
  · exact (map_of I _ P.associator.val).trans (congrArg (of I ((H' ⊗[k] H') ⊗[k] H')) hΦ)

/-- The canonical map to the completion is injective on an algebra that is isomorphic to a separated
one. -/
theorem of_injective_of_equiv {S T : Type*} [Ring S] [Algebra k S] [Ring T] [Algebra k T]
    [IsHausdorff I S] (f : S ≃ₐ[k] T) : Function.Injective (of I T) := by
  intro x y h
  have h' := congrArg (map I f.symm.toAlgHom) h
  rw [map_of, map_of] at h'
  exact f.symm.injective (of_injective I S h')

/-- When `H ⊗ H` is separated and complete and `H` and `(H ⊗ H) ⊗ H` are separated, quasi-bialgebras
over `k` are twist equivalent for the completed tensor product exactly when they are twist
equivalent for the algebraic one. -/
theorem completed_ofQuasiBialgebra_iff [IsHausdorff I H] [IsAdicComplete I (H ⊗[k] H)]
    [IsHausdorff I ((H ⊗[k] H) ⊗[k] H)] {Q : QuasiBialgebra k H} {Q' : QuasiBialgebra k H'} :
    IsTwistEquivalent.completed (ofQuasiBialgebra I Q) (ofQuasiBialgebra I Q') ↔
      Q.IsTwistEquivalent Q' := by
  refine ⟨fun h => ?_, completed_ofQuasiBialgebra I⟩
  obtain ⟨J, P', e, h, hP', hΔ, hε, hΦ⟩ := h
  obtain ⟨J₀, rfl⟩ : ∃ J₀ : (H ⊗[k] H)ˣ, Units.map (of I (H ⊗[k] H)).toMonoidHom J₀ = J :=
    ⟨Units.map (ofEquiv I (H ⊗[k] H)).symm.toAlgHom.toMonoidHom J,
      Units.ext ((ofEquiv I (H ⊗[k] H)).apply_symm_apply J.val)⟩
  obtain ⟨P, hP⟩ := QuasiBialgebra.exists_isTwistBy Q J₀
    ⟨of_injective I H ((map_of I _ J₀.val).symm.trans (h.counit_left.trans (map_one _).symm)),
      of_injective I H ((map_of I _ J₀.val).symm.trans (h.counit_right.trans (map_one _).symm))⟩
  have h' := isTwistedBy_ofQuasiBialgebra I hP
  refine ⟨J₀, P, e, hP, fun x => ?_, fun x => ?_, ?_⟩
  · refine of_injective_of_equiv I (Algebra.TensorProduct.congr e e) ((hΔ x).trans ?_)
    exact (congrArg (map I _) ((h.comul x).trans (h'.comul x).symm)).trans (map_of I _ _)
  · exact (hε x).trans ((AlgHom.congr_fun hP' x).trans (AlgHom.congr_fun hP.2.1 x).symm)
  · refine of_injective_of_equiv I (Algebra.TensorProduct.congr (Algebra.TensorProduct.congr e e) e)
      (Eq.trans ?_ hΦ)
    exact (map_of I _ _).symm.trans (congrArg (map I _) (h'.associator.trans h.associator.symm))

/-- Over a ring `k` that is separated and complete for `I`, such as `K⟦ℏ⟧` for `I = (ℏ)`,
quasi-bialgebras whose underlying module is finite and free are twist equivalent for the completed
tensor product exactly when they are twist equivalent for the algebraic one. -/
theorem completed_ofQuasiBialgebra_iff_of_free [IsAdicComplete I k] [Module.Free k H]
    [Module.Finite k H] {Q : QuasiBialgebra k H} {Q' : QuasiBialgebra k H'} :
    IsTwistEquivalent.completed (ofQuasiBialgebra I Q) (ofQuasiBialgebra I Q') ↔
      Q.IsTwistEquivalent Q' :=
  have := isAdicComplete_of_free I H
  have := isAdicComplete_of_free I (H ⊗[k] H)
  have := isAdicComplete_of_free I ((H ⊗[k] H) ⊗[k] H)
  completed_ofQuasiBialgebra_iff I

end

end FurtherNotions.AdicTwist
