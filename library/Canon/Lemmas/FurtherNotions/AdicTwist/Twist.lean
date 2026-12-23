/-
The twist of a quasi-bialgebra for a completed tensor product is a quasi-bialgebra.
-/
import Canon.Lemmas.FurtherNotions.AdicTwist.Reduction
import Canon.Lemmas.QuasiHopf.Reconstruction

/-!
# The twist of a quasi-bialgebra for a completed tensor product

Let `I` be an ideal of a commutative ring `k` and `Q` a quasi-bialgebra structure on a `k`-algebra
`H` for the `I`-adically completed tensor product. For an invertible element `J` of the completion
of `H ⊗ H` with `(ε ⊗ id)(J) = 1 = (id ⊗ ε)(J)` the conjugated comultiplication and the twisted
associator satisfy the laws of a quasi-bialgebra again (`FurtherNotions.AdicTwist.twist`). Modulo `Iⁿ`
this is the statement for the algebraic tensor product over `k ⧸ Iⁿ`, and an equation in a completed
tensor power holds if it holds modulo `Iⁿ` for all `n`.
-/

open scoped TensorProduct

open AdicAlgebra Hopf

set_option maxSynthPendingDepth 3

namespace FurtherNotions.AdicTwist

noncomputable section

variable {k : Type*} [CommRing k] {I : Ideal k} {H : Type*} [Ring H] [Algebra k H]

/-- Elements of the completed fourth tensor power of `H` are equal if their reductions modulo `Iⁿ`
are equal for all `n`. -/
theorem eq_of_reduceFour {x y : completion I (((H ⊗[k] H) ⊗[k] H) ⊗[k] H)}
    (h : ∀ n, reduceFour (k ⧸ I ^ n) (quotient_eq_zero I n) H x =
      reduceFour (k ⧸ I ^ n) (quotient_eq_zero I n) H y) : x = y :=
  reduce_ext fun n => (splitFour (k ⧸ I ^ n) H).injective (h n)

section Reduction

variable {n : ℕ} (R : Type*) [CommRing R] [Algebra k R] (hR : ∀ r ∈ I ^ n, algebraMap k R r = 0)

/-- The extension of scalars of the conjugated comultiplication `J⁻¹ Δ J` is the conjugate of the
extension of scalars of `Δ` by the reduction of `J`. -/
theorem comulScalars_conjHom (Δ : H →ₐ[k] completion I (H ⊗[k] H))
    (J : (completion I (H ⊗[k] H))ˣ) :
    comulScalars R hR (conjHom Δ J) =
      conjHom (comulScalars R hR Δ) (Units.map (reduceTwo R hR H) J) := by
  refine AlgHom.ext fun x => ?_
  induction x with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul r h =>
    rw [conjHom_apply, comulScalars_tmul, comulScalars_tmul, mul_smul_comm, smul_mul_assoc]
    exact congrArg (r • ·) (((reduceTwo R hR H).map_mul _ _).trans
      (congrArg (· * _) ((reduceTwo R hR H).map_mul _ _)))

variable (Δ : H →ₐ[k] completion I (H ⊗[k] H)) (Φ : completion I ((H ⊗[k] H) ⊗[k] H))
  {P : QuasiBialgebra R (R ⊗[k] H)} (hΔ : P.comul = comulScalars R hR Δ)
  (hΦ : P.associator.val = reduceThree R hR H Φ)

include hΔ hΦ

/-- Quasi-coassociativity holds after extension of scalars when the extension of scalars is a
quasi-bialgebra. -/
theorem reduceThree_comul_associator (x : H) :
    reduceThree R hR H (comulRight I H Δ (Δ x) * Φ) =
      reduceThree R hR H (Φ * comulLeft I Δ (Δ x)) := by
  have e := P.comul_associator (1 ⊗ₜ[k] x)
  rw [hΔ, hΦ, comulScalars_tmul, one_smul] at e
  rw [map_mul, map_mul]
  refine (congrArg (· * _) ?_).trans (e.trans (congrArg (_ * ·) ?_))
  · exact splitThree_comulRight _ _ Δ (Δ x)
  · exact (splitThree_comulLeft _ _ Δ (Δ x)).symm

/-- The pentagon identity holds after extension of scalars when the extension of scalars is a
quasi-bialgebra. -/
theorem reduceFour_pentagon :
    reduceFour R hR H (comulRight I (H ⊗[k] H) Δ Φ *
      tensorMap I ((comulLeft I Δ).comp (of I (H ⊗[k] H))) (of I H) Φ) =
    reduceFour R hR H (map I (Algebra.TensorProduct.map (Algebra.TensorProduct.map
        (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H))
        (AlgHom.id k H)) Φ *
      tensorMap I ((comulRight I H Δ).comp (of I (H ⊗[k] H))) (of I H) Φ *
      map I (Algebra.TensorProduct.includeLeft :
        (H ⊗[k] H) ⊗[k] H →ₐ[k] ((H ⊗[k] H) ⊗[k] H) ⊗[k] H) Φ) := by
  have e := P.pentagon
  rw [hΔ, hΦ] at e
  have e₁ := splitFour_includeLeft R (reduce R hR Φ)
  have e₂ := splitFour_includeRight R (reduce R hR Φ)
  rw [← reduce_map] at e₁ e₂
  rw [map_mul, map_mul, map_mul]
  exact (congrArg₂ (· * ·) (splitFour_comulRight R hR Δ Φ)
    (splitFour_comulLeft R hR Δ Φ)).trans (e.trans (congrArg₂ (· * ·)
      (congrArg₂ (· * ·) e₂ (splitFour_comulMiddle R hR Δ Φ)) e₁).symm)

omit hΔ in
/-- The associator is normalised after extension of scalars when the extension of scalars is a
quasi-bialgebra. -/
theorem reduceTwo_counit_associator {ε : H →ₐ[k] k} (hε : P.counit = counitScalars R ε) :
    reduceTwo R hR H (map I (Algebra.TensorProduct.map
      ((Algebra.TensorProduct.rid k k H).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id k H) ε)) (AlgHom.id k H)) Φ) = 1 := by
  have e := P.counit_associator
  rw [hΦ, hε] at e
  refine Eq.trans ?_ ((map_rid_counitScalars R ε (reduce R hR Φ)).symm.trans e)
  exact congrArg (split R H H) (reduce_map R hR _ Φ)

omit hΦ in
/-- The left counit law holds after extension of scalars when the extension of scalars is a
quasi-bialgebra. -/
theorem reduce_counit_comul {ε : H →ₐ[k] k} (hε : P.counit = counitScalars R ε) (x : H) :
    reduce R hR (map I ((Algebra.TensorProduct.lid k H).toAlgHom.comp
      (Algebra.TensorProduct.map ε (AlgHom.id k H))) (Δ x)) = reduce R hR (of I H x) := by
  have e := P.counit_comul (1 ⊗ₜ[k] x)
  rw [hΔ, hε, comulScalars_tmul, one_smul, lid_counitScalars] at e
  rw [reduce_map, reduce_of]
  exact e

omit hΦ in
/-- The right counit law holds after extension of scalars when the extension of scalars is a
quasi-bialgebra. -/
theorem reduce_comul_counit {ε : H →ₐ[k] k} (hε : P.counit = counitScalars R ε) (x : H) :
    reduce R hR (map I ((Algebra.TensorProduct.rid k k H).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id k H) ε)) (Δ x)) = reduce R hR (of I H x) := by
  have e := P.comul_counit (1 ⊗ₜ[k] x)
  rw [hΔ, hε, comulScalars_tmul, one_smul, rid_counitScalars] at e
  rw [reduce_map, reduce_of]
  exact e

end Reduction

/-- **Quasi-bialgebras for a completed tensor product from their reductions.** Let `Δ`, `ε` and `Φ`
be a comultiplication, a counit and an associator on `H` for the completed tensor product. If, for
every `n`, their extensions of scalars to `k ⧸ Iⁿ` are those of a quasi-bialgebra for the algebraic
tensor product, then they form a quasi-bialgebra for the completed tensor product. -/
def ofReductions (Δ : H →ₐ[k] completion I (H ⊗[k] H)) (ε : H →ₐ[k] k)
    (Φ : (completion I ((H ⊗[k] H) ⊗[k] H))ˣ)
    (h : ∀ n, ∃ P : QuasiBialgebra (k ⧸ I ^ n) ((k ⧸ I ^ n) ⊗[k] H),
      P.comul = comulScalars (k ⧸ I ^ n) (quotient_eq_zero I n) Δ ∧
      P.counit = counitScalars (k ⧸ I ^ n) ε ∧
      P.associator.val = reduceThree (k ⧸ I ^ n) (quotient_eq_zero I n) H Φ.val) :
    AdicQuasiBialgebra I H where
  comul := Δ
  counit := ε
  associator := Φ
  comul_associator x := eq_of_reduceThree fun n =>
    (h n).elim fun _ hP => reduceThree_comul_associator _ _ Δ Φ.val hP.1 hP.2.2 x
  pentagon := eq_of_reduceFour fun n =>
    (h n).elim fun _ hP => reduceFour_pentagon _ _ Δ Φ.val hP.1 hP.2.2
  counit_comul x := reduce_ext fun n =>
    (h n).elim fun _ hP => reduce_counit_comul _ _ Δ hP.1 hP.2.1 x
  comul_counit x := reduce_ext fun n =>
    (h n).elim fun _ hP => reduce_comul_counit _ _ Δ hP.1 hP.2.1 x
  counit_associator := eq_of_reduceTwo fun n =>
    ((h n).elim fun _ hP => reduceTwo_counit_associator _ _ Φ.val hP.2.2 hP.2.1).trans
      (map_one _).symm

/-- **The twist `H^J` for a completed tensor product.** For a quasi-bialgebra `Q` on `H` for the
`I`-adically completed tensor product and an invertible element `J` of the completion of `H ⊗ H`
with `(ε ⊗ id)(J) = 1 = (id ⊗ ε)(J)`, the comultiplication `x ↦ J⁻¹ Δ(x) J`, the counit of `Q` and
the twisted associator form a quasi-bialgebra. -/
theorem exists_isTwistedBy (Q : AdicQuasiBialgebra I H) (J : (completion I (H ⊗[k] H))ˣ)
    (hl : map I ((Algebra.TensorProduct.lid k H).toAlgHom.comp
      (Algebra.TensorProduct.map Q.counit (AlgHom.id k H))) J.val = 1)
    (hr : map I ((Algebra.TensorProduct.rid k k H).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id k H) Q.counit)) J.val = 1) :
    ∃ Q' : AdicQuasiBialgebra I H, Q'.counit = Q.counit ∧
      Q.IsTwistedBy J Q'.comul Q'.associator.val := by
  refine ⟨ofReductions (conjHom Q.comul J) Q.counit (twistedAssociator Q J) fun n => ?_, rfl,
    hl, hr, fun _ => rfl, rfl⟩
  obtain ⟨P, hP⟩ := QuasiBialgebra.exists_isTwistBy
    (reduction (k ⧸ I ^ n) (quotient_eq_zero I n) Q)
    (Units.map (reduceTwo (k ⧸ I ^ n) (quotient_eq_zero I n) H) J)
    ((isTwist_iff Q J).1 ⟨hl, hr⟩ n)
  refine ⟨P, AlgHom.ext fun x => ?_, hP.2.1, ?_⟩
  · rw [hP.2.2.1, comulScalars_conjHom]
    rfl
  · rw [hP.2.2.2, twistAssociator_reduction]
    rfl

end

end FurtherNotions.AdicTwist
