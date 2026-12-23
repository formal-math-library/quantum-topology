/-
The decorated trace of a closed braid and the operator with the first strand open.
-/
import Canon.Lemmas.Links3.Proofs.CableFormula.BraidAction
import Canon.Lemmas.YangBaxter.OpenStrand
import Canon.RepresentationTheory.QuantumGroup.AkutsuDeguchiOhtsuki

/-!
# Decorated traces of closed braids

The proof of the cabling formula closes a braid of labelled strands by the weights
`(-A ^ 2) ^ (-n)`, after an endomorphism of the space of the first strand.  The closing matrix is
the tensor power of an automorphism of one space.  The decorated trace is the trace of the operator
that the braid leaves on its first strand when the other strands are closed, together with the
decoration and the weights of the first strand.

## Main definitions

* `Published3.Links.DecoratedTrace.closingEquiv`: the closing weights of one strand.

## Main results

* `Published3.Links.DecoratedTrace.closingMatrix_eq_toMatrix`: all strands.
* `Published3.Links.DecoratedTrace.decoratedTrace_eq_trace`: the trace over the first strand.
* `Published3.Links.DecoratedTrace.decoratedTrace_eq_alexanderTypeOperator`: the same for the
  normalised operator of an enhanced Yang–Baxter operator.
* `Published3.Links.DecoratedTrace.decoratedTrace_one_eq_turaevInvariant`: the trace without
  decoration.
-/

open Matrix TensorProduct

noncomputable section

namespace Published3.Links.DecoratedTrace

open Canon.QHolonomicity Canon.QHolonomicity.WeightModule Canon.CableFormula CrossingOperator
  BraidAction

variable {K : Type*} [Field K] {A : Kˣ} {ι : Type*} [Fintype ι] [DecidableEq ι]

variable (A) in
/-- The weights with which a strand is closed, as an automorphism of the space of a module: the
basis vector of weight `n` is multiplied by `(-A ^ 2) ^ (-n)`. -/
def closingEquiv (M : WeightModule K ι) : (ι → K) ≃ₗ[K] (ι → K) :=
  LinearEquiv.piCongrRight fun i => LinearEquiv.smulOfUnit ((-A ^ 2) ^ (-M.wt i))

/-- The matrix of the closing weights of one strand. -/
theorem toMatrix_closingEquiv (M : WeightModule K ι) :
    LinearMap.toMatrix (Pi.basisFun K ι) (Pi.basisFun K ι) (closingEquiv A M).toLinearMap =
      diagonal fun i => (((-A ^ 2) ^ (-M.wt i) : Kˣ) : K) := by
  ext i j
  rw [LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply, diagonal_apply]
  change (((-A ^ 2) ^ (-M.wt i) : Kˣ) : K) * (Pi.single j 1 : ι → K) i = _
  rw [Pi.single_apply, mul_ite, mul_one, mul_zero]

/-- **The closing weights.** The matrix that closes all strands of a braid is that of the tensor
power of the closing weights of one strand. -/
theorem closingMatrix_eq_toMatrix (M : WeightModule K ι) (m : ℕ) :
    closingMatrix A M m = LinearMap.toMatrix (labelBasis K ι (m + 1)) (labelBasis K ι (m + 1))
      (PiTensorProduct.map fun _ => (closingEquiv A M).toLinearMap) := by
  ext f g
  rw [LinearMap.toMatrix_apply, labelBasis, Basis.piTensorProduct_apply,
    PiTensorProduct.map_tprod, Basis.piTensorProduct_repr_tprod_apply, closingMatrix,
    diagonal_apply]
  have h : ∀ j, (Pi.basisFun K ι).repr ((closingEquiv A M).toLinearMap (Pi.basisFun K ι (g j)))
      (f j) = if f j = g j then (((-A ^ 2) ^ (-M.wt (f j)) : Kˣ) : K) else 0 := fun j => by
    rw [← LinearMap.toMatrix_apply, toMatrix_closingEquiv, diagonal_apply]
  simp only [h]
  split_ifs with hfg
  · subst hfg
    simp only [if_true]
    rw [Canon.MelvinMorton.prod_val_zpow, Finset.sum_neg_distrib]
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 hfg
    exact (Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)).symm

/-- A map at the first position is an endomorphism of the first tensor factor. -/
theorem headMap_eq_toMatrix (m : ℕ) (X : Matrix ι ι K) :
    headMap m X = LinearMap.toMatrix (labelBasis K ι (m + 1)) (labelBasis K ι (m + 1))
      (YangBaxter.oneSite K (ι → K) 0 (Matrix.toLin' X)) := by
  ext f g
  rw [LinearMap.toMatrix_apply, labelBasis, Basis.piTensorProduct_apply,
    YangBaxter.oneSite_tprod, Basis.piTensorProduct_repr_tprod_apply, Fin.prod_univ_succ,
    Function.update_self, headMap, submatrix_apply, kroneckerMap_apply]
  congr 1
  · simp
  · have h : ∀ j : Fin m, (Pi.basisFun K ι).repr (Function.update
        (fun i : Fin (m + 1) => Pi.basisFun K ι (g i)) 0
          (Matrix.toLin' X (Pi.basisFun K ι (g 0))) j.succ) (f j.succ) =
        if f j.succ = g j.succ then 1 else 0 := fun j => by
      rw [Function.update_of_ne (Fin.succ_ne_zero j), Module.Basis.repr_self,
        Finsupp.single_apply]
      exact if_congr eq_comm rfl rfl
    simp only [h, one_apply]
    split_ifs with hfg
    · refine (Finset.prod_eq_one fun j _ => if_pos ?_).symm
      exact congrFun hfg j
    · obtain ⟨j, hj⟩ := Function.ne_iff.1 hfg
      exact (Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)).symm

/-- Closing all strands but the first and then the first one, after an endomorphism of its space,
is closing all strands. -/
theorem trace_mul_conj_partialTraceToOne {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (m : ℕ) (μ X : Module.End K V)
    (Y : Module.End K (⨂[K]^(m + 1) V)) :
    LinearMap.trace K V (X * μ *
        (PiTensorProduct.subsingletonEquiv (s := fun _ : Fin 1 => V) 0).conj
          (TensorPower.partialTraceToOne m
            (Y ∘ₗ PiTensorProduct.map fun j => if j = 0 then LinearMap.id else μ))) =
      LinearMap.trace K (⨂[K]^(m + 1) V)
        ((PiTensorProduct.map fun _ => μ) * Y * YangBaxter.oneSite K V 0 X) := by
  set Z := Y ∘ₗ PiTensorProduct.map fun j : Fin (m + 1) => if j = 0 then LinearMap.id else μ
    with hZ
  have hs : ∀ n, TensorPower.partialTraceToOne (K := K) (V := V) (n + 1) =
      TensorPower.partialTraceToOne n ∘ₗ TensorPower.partialTrace (n + 1) := fun _ => rfl
  have h1 : X * μ * (PiTensorProduct.subsingletonEquiv (s := fun _ : Fin 1 => V) 0).conj
      (TensorPower.partialTraceToOne m Z) =
      (PiTensorProduct.subsingletonEquiv (s := fun _ : Fin 1 => V) 0).conj
        (YangBaxter.oneSite K V (0 : Fin 1) (X * μ) * TensorPower.partialTraceToOne m Z) := by
    rw [Module.End.mul_eq_comp (YangBaxter.oneSite K V (0 : Fin 1) (X * μ)),
      LinearEquiv.conj_comp, OpenStrand.oneSite_fin_one, OpenStrand.subsingletonEquiv_conj_map]
    rfl
  rw [h1, LinearMap.trace_conj', ← OpenStrand.iterated_oneSite_mul rfl hs,
    OpenStrand.trace_iterated rfl hs, hZ, ← Module.End.mul_eq_comp,
    map_mul (YangBaxter.oneSite K V (0 : Fin (m + 1))), OpenStrand.map_eq_map_ite_mul_oneSite m μ]
  set D := PiTensorProduct.map fun j : Fin (m + 1) => if j = 0 then LinearMap.id else μ
  have hc : YangBaxter.oneSite K V 0 X * D = D * YangBaxter.oneSite K V 0 X := by
    refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
    simp only [LinearMap.compMultilinearMap_apply, Module.End.mul_apply, D,
      PiTensorProduct.map_tprod, YangBaxter.oneSite_tprod]
    congr 1
    funext j
    by_cases hj : j = 0
    · subst hj
      simp
    · simp [hj]
  set P := YangBaxter.oneSite K V (0 : Fin (m + 1)) μ
  calc LinearMap.trace K _ (YangBaxter.oneSite K V 0 X * P * (Y * D))
      = LinearMap.trace K _ (Y * (D * YangBaxter.oneSite K V 0 X * P)) := by
        rw [LinearMap.trace_mul_comm]
        simp only [mul_assoc]
    _ = LinearMap.trace K _ (D * P * Y * YangBaxter.oneSite K V 0 X) := by
        rw [← hc, LinearMap.trace_mul_comm K _ (YangBaxter.oneSite K V 0 X),
          LinearMap.trace_mul_comm]
        simp only [mul_assoc]

/-- **Decorated traces.** For every weight module the decorated trace closes all strands of the
braid but the first, and then the first one after the decoration. -/
theorem decoratedTrace_eq_trace (hA : ∀ n : ℕ, n ≠ 0 → (A : K) ^ n ≠ 1) (M : WeightModule K ι)
    {m : ℕ} (w : List (Fin m × Bool)) (X : Matrix ι ι K) :
    decoratedTrace A M w X = LinearMap.trace K (ι → K)
      (Matrix.toLin' X * (closingEquiv A M).toLinearMap *
        (PiTensorProduct.subsingletonEquiv (s := fun _ : Fin 1 => ι → K) 0).conj
          (TensorPower.partialTraceToOne m
            ((QuantumGroup.braidWordHom (crossingEquiv hA M) (m + 1)
                (FreeGroup.mk w)).toLinearMap ∘ₗ
              PiTensorProduct.map fun j =>
                if j = 0 then LinearMap.id else (closingEquiv A M).toLinearMap))) := by
  rw [trace_mul_conj_partialTraceToOne, decoratedTrace, closingMatrix_eq_toMatrix,
    braidAction_eq_toMatrix_braidWordHom hA M w, headMap_eq_toMatrix, ← LinearMap.toMatrix_mul,
    ← LinearMap.toMatrix_mul, LinearMap.trace_eq_matrix_trace K (labelBasis K ι (m + 1))]

section Enhanced

variable {M : WeightModule K ι} {hA : ∀ n : ℕ, n ≠ 0 → (A : K) ^ n ≠ 1}
  {S : EnhancedYangBaxterOperator K (ι → K)} {m : ℕ}

/-- **Decorated traces and enhanced Yang–Baxter operators.** When the crossing and the closing
weights of a module belong to an enhanced Yang–Baxter operator, the decorated trace of a braid
is the trace of the decoration, the enhancement and the operator of the braid with its first
strand open, up to the normalising scalars. -/
theorem decoratedTrace_eq_alexanderTypeOperator (hR : S.R = crossingEquiv hA M)
    (hμ : S.μ = closingEquiv A M) (w : List (Fin m × Bool)) (X : Matrix ι ι K) :
    decoratedTrace A M w X =
      ((S.a ^ GeometricBraid.wordWrithe w * S.b ^ ((m : ℤ) + 1) : Kˣ) : K) *
        LinearMap.trace K (ι → K)
          (Matrix.toLin' X * S.μ.toLinearMap * S.alexanderTypeOperator m w) := by
  rw [decoratedTrace_eq_trace hA M w X, EnhancedYangBaxterOperator.alexanderTypeOperator, hR, hμ,
    mul_smul_comm, map_smul, smul_eq_mul, ← mul_assoc, ← Units.val_mul, mul_mul_mul_comm,
    ← zpow_add, ← zpow_add, add_neg_cancel, add_neg_cancel, zpow_zero, zpow_zero, one_mul,
    Units.val_one, one_mul]

/-- Without decoration the trace is the invariant of the closed braid, up to the normalising
scalars. -/
theorem decoratedTrace_one_eq_turaevInvariant (hR : S.R = crossingEquiv hA M)
    (hμ : S.μ = closingEquiv A M) (w : List (Fin m × Bool)) :
    decoratedTrace A M w 1 =
      ((S.a ^ GeometricBraid.wordWrithe w * S.b ^ ((m : ℤ) + 1) : Kˣ) : K) *
        S.turaevInvariant (m + 1) w := by
  rw [decoratedTrace_eq_trace hA M w 1, trace_mul_conj_partialTraceToOne, Matrix.toLin'_one,
    ← Module.End.one_eq_id, map_one, mul_one, LinearMap.trace_mul_comm,
    EnhancedYangBaxterOperator.turaevInvariant, hR, hμ, ← mul_assoc, ← Units.val_mul,
    mul_mul_mul_comm, ← zpow_add, ← zpow_add, add_neg_cancel, Nat.cast_add, Nat.cast_one,
    add_neg_cancel, zpow_zero, zpow_zero, one_mul, Units.val_one, one_mul]
  rfl

end Enhanced

end Published3.Links.DecoratedTrace

end
