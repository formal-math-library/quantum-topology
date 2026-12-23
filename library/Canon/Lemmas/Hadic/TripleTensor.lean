import Canon.Hadic.Module
import Canon.Hadic.TensorSquare
import Canon.Hadic.Quasitriangular
import Canon.Lemmas.QuantumGroup.UhHopf
import Canon.Lemmas.Lie.Cabling.Series

/-!
# Coassociativity and the rules of an R-matrix on `U(g)[[h]]` as identities of series

Let `U = U(g)` be the universal enveloping algebra of a Lie algebra over a commutative ring `k`.
The completed tensor square of `U[[h]]` over `k⟦X⟧` maps to the series over the tensor square of
`U` (`Hadic.FormalSeries.tensorSquare`).  For a coproduct `Δ'` of `U[[h]]` of the form
`x ↦ F Δ(x) F⁻¹`, with `Δ` the coproduct of `U` and `F` an invertible series of the tensor
square, this file turns the coassociativity of `Δ'` and the two coproduct rules of a universal
R-matrix, which are identities in triple completed tensor products, into identities of series
over the third tensor power of `U`.

The proofs go through the algebra maps `(a ⊗̂ b) ⊗̂ c ↦ a₁ b₂ c₃` and `a ⊗̂ (b ⊗̂ c) ↦ a₁ b₂ c₃`
from the two triple completed tensor products to `U^{⊗ 3}[[h]]`, which send `(f ⊗̂ id)(z)` and
`(id ⊗̂ f)(z)` to the leg notation `z₁₃`, `z₂₃`, `z₁₂` for the inclusions `f` and to
`F₁₂ (Δ ⊗ id)(z) F₁₂⁻¹` and `F₂₃ (id ⊗ Δ)(z) F₂₃⁻¹` for `f = Δ'`.

## Main results

* `UniversalEnvelopingAlgebra.seriesLeg`: a series of `U` placed in one factor of a tensor power.
* `UniversalEnvelopingAlgebra.tensorSquare_completedTensorComm`: the flip of the completed
  tensor square is the exchange of the two factors.
* `UniversalEnvelopingAlgebra.map_comulAt_tensorSquare_of_isCoassociative`: coassociativity,
  `F₁₂ (Δ ⊗ id)(Δ' x) F₁₂⁻¹ = F₂₃ (id ⊗ Δ)(Δ' x) F₂₃⁻¹`.
* `UniversalEnvelopingAlgebra.map_comulAt_zero_tensorSquare_of_isUniversalRMatrix`,
  `UniversalEnvelopingAlgebra.map_comulAt_one_tensorSquare_of_isUniversalRMatrix`: the rules
  `F₁₂ (Δ ⊗ id)(R) F₁₂⁻¹ = R₁₃ R₂₃` and `F₂₃ (id ⊗ Δ)(R) F₂₃⁻¹ = R₁₃ R₁₂`.

## Implementation notes

The values of the two algebra maps `UniversalEnvelopingAlgebra.tripleLeft` and
`UniversalEnvelopingAlgebra.tripleRight` on elements of the triple completed tensor products are
auxiliary.  Those that are used again, for the antipode of a twisted quasi-Hopf algebra,
are in the namespace
`UniversalEnvelopingAlgebra.Internal`; the others are private.
-/

open PowerSeries
open scoped TensorProduct

namespace UniversalEnvelopingAlgebra

universe u v

variable (k : Type u) [CommRing k] (g : Type v) [LieRing g] [LieAlgebra k g]

/-- The coefficientwise map of series induced by placing `U(g)` in the factor `i` of the `n`-th
tensor power. -/
noncomputable def seriesLeg (n : ℕ) (i : Fin n) :
    (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)) →ₐ[k⟦X⟧] Hadic.FormalSeries
    (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g) :=
  Hadic.FormalSeries.map
    (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin n => UniversalEnvelopingAlgebra k g) i)

/-- Series placed in different factors commute. -/
theorem seriesLeg_commute (n : ℕ) {i j : Fin n} (hij : i ≠ j) (a b : Hadic.FormalSeries
    (UniversalEnvelopingAlgebra k g)) :
    Commute (seriesLeg k g n i a) (seriesLeg k g n j b) := by
  have h : Commute (Hadic.FormalSeries.toPowerSeries (seriesLeg k g n i a))
      (Hadic.FormalSeries.toPowerSeries (seriesLeg k g n j b)) := by
    rw [seriesLeg, seriesLeg, Hadic.FormalSeries.toPowerSeries_map,
      Hadic.FormalSeries.toPowerSeries_map]
    refine PowerSeries.commute_of_forall_commute_coeff fun p q => ?_
    rw [coeff_map, coeff_map]
    exact single_commute k g n hij _ _
  refine Hadic.FormalSeries.toPowerSeries.injective ?_
  rw [map_mul, map_mul]
  exact h.eq

/-- The algebra map `(U[[h]] ⊗̂ U[[h]]) ⊗̂ U[[h]] → U^{⊗ 3}[[h]]` over `k⟦X⟧` with
`(a ⊗̂ b) ⊗̂ c ↦ a₁ b₂ c₃`. -/
noncomputable def tripleLeft :
    Hadic.completedTensor k (Hadic.completedTensor k
        (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
        (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)))
        (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)) →ₐ[k⟦X⟧] Hadic.FormalSeries
        (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g) :=
  Hadic.completedTensorLift k
    (Hadic.completedTensorLift k (seriesLeg k g 3 0) (seriesLeg k g 3 1)
      (seriesLeg_commute k g 3 (by decide)))
    (seriesLeg k g 3 2)
    (fun x c => Hadic.commute_completedTensorLift k _ _ _ _
      (fun a => seriesLeg_commute k g 3 (by decide) a c)
      (fun b => seriesLeg_commute k g 3 (by decide) b c) x)

/-- The algebra map `U[[h]] ⊗̂ (U[[h]] ⊗̂ U[[h]]) → U^{⊗ 3}[[h]]` over `k⟦X⟧` with
`a ⊗̂ (b ⊗̂ c) ↦ a₁ b₂ c₃`. -/
noncomputable def tripleRight :
    Hadic.completedTensor k (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
        (Hadic.completedTensor k (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
        (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))) →ₐ[k⟦X⟧] Hadic.FormalSeries
        (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g) :=
  Hadic.completedTensorLift k (seriesLeg k g 3 0)
    (Hadic.completedTensorLift k (seriesLeg k g 3 1) (seriesLeg k g 3 2)
      (seriesLeg_commute k g 3 (by decide)))
    (fun a x => (Hadic.commute_completedTensorLift k _ _ _ _
      (fun b => seriesLeg_commute k g 3 (by decide) b a)
      (fun c => seriesLeg_commute k g 3 (by decide) c a) x).symm)

/-- The map `tripleLeft` sends `(a ⊗̂ b) ⊗̂ c` to `a₁ b₂ c₃`. -/
private theorem tripleLeft_tmul (a b c : Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)) :
    tripleLeft k g (Hadic.tmul k (Hadic.tmul k a b) c) =
      seriesLeg k g 3 0 a * seriesLeg k g 3 1 b * seriesLeg k g 3 2 c :=
  Hadic.completedTensorLift_completedTensorLift_tmul k _ _ _ _ _ a b c

/-- The map `tripleRight` sends `a ⊗̂ (b ⊗̂ c)` to `a₁ (b₂ c₃)`. -/
theorem Internal.tripleRight_tmul (a b c : Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)) :
    tripleRight k g (Hadic.tmul k a (Hadic.tmul k b c)) =
      seriesLeg k g 3 0 a * (seriesLeg k g 3 1 b * seriesLeg k g 3 2 c) :=
  (Hadic.completedTensorLift_tmul k _ _ _ a (Hadic.tmul k b c)).trans
    (congrArg (seriesLeg k g 3 0 a * ·) (Hadic.completedTensorLift_tmul k _ _ _ b c))

/-- On `(a ⊗̂ b) ⊗̂ c` the associativity map of the completed tensor product carries
`tripleLeft` to `tripleRight`. -/
private theorem tripleRight_completedTensorAssoc_tmul (a b c : Hadic.FormalSeries
    (UniversalEnvelopingAlgebra k g)) :
    tripleRight k g (Hadic.completedTensorAssoc k
        (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)) (Hadic.tmul k (Hadic.tmul k a b) c)) =
      tripleLeft k g (Hadic.tmul k (Hadic.tmul k a b) c) :=
  (congrArg (tripleRight k g) (Hadic.completedTensorAssoc_tmul k
      (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)) a b c)).trans
    ((Internal.tripleRight_tmul k g a b c).trans
      ((mul_assoc _ _ _).symm.trans (tripleLeft_tmul k g a b c).symm))

/-- The associativity map of the completed tensor product carries `tripleLeft` to
`tripleRight`. -/
theorem Internal.tripleRight_completedTensorAssoc
    (z : Hadic.completedTensor k (Hadic.completedTensor k
        (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
        (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)))
        (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))) :
    tripleRight k g (Hadic.completedTensorAssoc k
        (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)) z) = tripleLeft k g z := by
  have e : (tripleRight k g).comp (Hadic.completedTensorAssoc k
      (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))) = tripleLeft k g := by
    refine Hadic.completedTensor_algHom_ext k (fun x => ?_) fun c => ?_
    · have e' : ((tripleRight k g).comp (Hadic.completedTensorAssoc k
        (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)))).comp
          (Hadic.inl k (Hadic.completedTensor k
              (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
              (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)))
              (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))) =
          (tripleLeft k g).comp (Hadic.inl k (Hadic.completedTensor k
              (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
              (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)))
              (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))) := by
        refine Hadic.completedTensor_algHom_ext k (fun a => ?_) fun b => ?_
        · exact tripleRight_completedTensorAssoc_tmul k g a 1 1
        · exact tripleRight_completedTensorAssoc_tmul k g 1 b 1
      exact AlgHom.congr_fun e' x
    · have h1 : Hadic.inr k (Hadic.completedTensor k
        (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
        (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)))
        (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)) c =
          Hadic.tmul k (Hadic.tmul k (1 : Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
              (1 : Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))) c :=
        (Hadic.inr_apply k c).trans
          (congrArg (fun x => Hadic.tmul k x c) (Hadic.tmul_one_one k (A :=
              (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))) (B :=
              (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)))).symm)
      exact (congrArg (fun y => tripleRight k g (Hadic.completedTensorAssoc k
          (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)) y)) h1).trans
        ((tripleRight_completedTensorAssoc_tmul k g 1 1 c).trans
          (congrArg (fun y => tripleLeft k g y) h1).symm)
  exact AlgHom.congr_fun e z

/-- Moving the tensor factors along an injection `e` of indices sends a series placed in the
factor `i` to the same series placed in the factor `e i`. -/
theorem map_legs_seriesLeg {m n : ℕ} (e : Fin m ↪ Fin n) (i : Fin m) (a : Hadic.FormalSeries
    (UniversalEnvelopingAlgebra k g)) :
    Hadic.FormalSeries.map (legs k g e) (seriesLeg k g m i a) = seriesLeg k g n (e i) a := by
  refine Hadic.FormalSeries.toPowerSeries.injective ?_
  rw [seriesLeg, seriesLeg, Hadic.FormalSeries.toPowerSeries_map,
    Hadic.FormalSeries.toPowerSeries_map, Hadic.FormalSeries.toPowerSeries_map]
  ext d
  rw [coeff_map, coeff_map, coeff_map]
  exact legs_singleAlgHom k g e i _

/-- The flip of the completed tensor square is the exchange of the two factors. -/
theorem tensorSquare_completedTensorComm (z : Hadic.completedTensor k
    (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
    (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))) :
    Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g) (Hadic.completedTensorComm k
        (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
        (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)) z) =
      Hadic.FormalSeries.map (legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding)
        (Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g) z) := by
  have key : ∀ a b : (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)),
      Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g)
      (Hadic.completedTensorComm k (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
          (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)) (Hadic.tmul k a b)) =
      Hadic.FormalSeries.map (legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding)
        (Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g) (Hadic.tmul k a b)) :=
            by
    intro a b
    rw [Hadic.completedTensorComm_tmul, Hadic.FormalSeries.tensorSquare,
      Hadic.FormalSeries.tensorLift_tmul, Hadic.FormalSeries.tensorLift_tmul, map_mul]
    have h0 := map_legs_seriesLeg k g (Equiv.swap (0 : Fin 2) 1).toEmbedding 0 a
    have h1 := map_legs_seriesLeg k g (Equiv.swap (0 : Fin 2) 1).toEmbedding 1 b
    rw [Equiv.coe_toEmbedding, Equiv.swap_apply_left] at h0
    rw [Equiv.coe_toEmbedding, Equiv.swap_apply_right] at h1
    rw [seriesLeg, seriesLeg] at h0 h1
    rw [h0, h1]
    exact (seriesLeg_commute k g 2 (by decide) b a).eq
  have e : (Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g)).comp
      (Hadic.completedTensorComm k (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
      (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))) =
      (Hadic.FormalSeries.map (legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding)).comp
        (Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g)) :=
    Hadic.completedTensor_algHom_ext k (fun a => key a 1) fun b => key 1 b
  exact AlgHom.congr_fun e z

/-- An algebra map from the completed tensor square to the series over the third tensor power
that sends `a ⊗̂ b` to `a` in the factor `e 0` times `b` in the factor `e 1` is the
identification with the series over the tensor square followed by the leg map of `e`. -/
private theorem eq_map_legs_tensorSquare (e : Fin 2 ↪ Fin 3) {i j : Fin 3} (hi : e 0 =
    i) (hj : e 1 = j)
    (φ : Hadic.completedTensor k (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
        (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)) →ₐ[k⟦X⟧] Hadic.FormalSeries
        (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))
    (hφ : ∀ a b : (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)), φ (Hadic.tmul k a b) =
        seriesLeg k g 3 i a * seriesLeg k g 3 j b)
    (z : Hadic.completedTensor k (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
        (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))) :
    φ z = Hadic.FormalSeries.map (legs k g e) (Hadic.FormalSeries.tensorSquare k
        (UniversalEnvelopingAlgebra k g) z) := by
  have h : φ = (Hadic.FormalSeries.map (legs k g e)).comp
      (Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g)) := by
    refine Hadic.completedTensor_algHom_ext k (fun a => ?_) fun b => ?_
    · rw [Hadic.inl_apply, hφ, map_one (seriesLeg k g 3 j), mul_one, AlgHom.comp_apply,
        Hadic.FormalSeries.tensorSquare, Hadic.FormalSeries.tensorLift_tmul,
        map_one (Hadic.FormalSeries.map _), mul_one, ← hi]
      exact (map_legs_seriesLeg k g e 0 a).symm
    · rw [Hadic.inr_apply, hφ, map_one (seriesLeg k g 3 i), one_mul, AlgHom.comp_apply,
        Hadic.FormalSeries.tensorSquare, Hadic.FormalSeries.tensorLift_tmul,
        map_one (Hadic.FormalSeries.map _), one_mul, ← hj]
      exact (map_legs_seriesLeg k g e 1 b).symm
  rw [h, AlgHom.comp_apply]

/-- The value of `tripleLeft` on `(a ⊗̂ 1) ⊗̂ b`. -/
private theorem tripleLeft_map_inl_tmul (a b : Hadic.FormalSeries
    (UniversalEnvelopingAlgebra k g)) :
    ((tripleLeft k g).comp
        (Hadic.completedTensorMap k (Hadic.inl k
            (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
            (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))) (AlgHom.id k⟦X⟧
            (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))))) (Hadic.tmul k a b) =
      seriesLeg k g 3 0 a * seriesLeg k g 3 2 b :=
  (tripleLeft_tmul k g a 1 b).trans (by rw [map_one, mul_one])

/-- `(a ⊗̂ 1) ⊗̂ b ↦ z₁₃`: the image of `z` under `a ⊗̂ b ↦ (a ⊗̂ 1) ⊗̂ b`. -/
private theorem tripleLeft_map_inl (z : Hadic.completedTensor k
    (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
    (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))) :
    tripleLeft k g (Hadic.completedTensorMap k (Hadic.inl k
        (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
        (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))) (AlgHom.id k⟦X⟧
        (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))) z) =
      Hadic.FormalSeries.map (legs k g (Fin.succAboveEmb 1))
        (Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g) z) :=
  eq_map_legs_tensorSquare k g (Fin.succAboveEmb 1) rfl rfl _ (tripleLeft_map_inl_tmul k g) z

/-- The value of `tripleLeft` on `(1 ⊗̂ a) ⊗̂ b`. -/
private theorem tripleLeft_map_inr_tmul (a b : Hadic.FormalSeries
    (UniversalEnvelopingAlgebra k g)) :
    ((tripleLeft k g).comp
        (Hadic.completedTensorMap k (Hadic.inr k
            (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
            (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))) (AlgHom.id k⟦X⟧
            (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))))) (Hadic.tmul k a b) =
      seriesLeg k g 3 1 a * seriesLeg k g 3 2 b :=
  (tripleLeft_tmul k g 1 a b).trans (by rw [map_one, one_mul])

/-- `(1 ⊗̂ a) ⊗̂ b ↦ z₂₃`. -/
private theorem tripleLeft_map_inr (z : Hadic.completedTensor k
    (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
    (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))) :
    tripleLeft k g (Hadic.completedTensorMap k (Hadic.inr k
        (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
        (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))) (AlgHom.id k⟦X⟧
        (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))) z) =
      Hadic.FormalSeries.map (legs k g (Fin.succEmb 2))
        (Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g) z) :=
  eq_map_legs_tensorSquare k g (Fin.succEmb 2) rfl rfl _ (tripleLeft_map_inr_tmul k g) z

/-- The value of `tripleRight` on `a ⊗̂ (1 ⊗̂ b)`. -/
private theorem tripleRight_map_inr_tmul (a b : Hadic.FormalSeries
    (UniversalEnvelopingAlgebra k g)) :
    ((tripleRight k g).comp
        (Hadic.completedTensorMap k (AlgHom.id k⟦X⟧
            (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))) (Hadic.inr k
            (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
            (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))))) (Hadic.tmul k a b) =
      seriesLeg k g 3 0 a * seriesLeg k g 3 2 b :=
  (Internal.tripleRight_tmul k g a 1 b).trans (by rw [map_one, one_mul])

/-- `a ⊗̂ (1 ⊗̂ b) ↦ z₁₃`. -/
private theorem tripleRight_map_inr (z : Hadic.completedTensor k
    (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
    (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))) :
    tripleRight k g (Hadic.completedTensorMap k (AlgHom.id k⟦X⟧
        (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))) (Hadic.inr k
        (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
        (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))) z) =
      Hadic.FormalSeries.map (legs k g (Fin.succAboveEmb 1))
        (Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g) z) :=
  eq_map_legs_tensorSquare k g (Fin.succAboveEmb 1) rfl rfl _ (tripleRight_map_inr_tmul k g) z

/-- The value of `tripleRight` on `a ⊗̂ (b ⊗̂ 1)`. -/
private theorem tripleRight_map_inl_tmul (a b : Hadic.FormalSeries
    (UniversalEnvelopingAlgebra k g)) :
    ((tripleRight k g).comp
        (Hadic.completedTensorMap k (AlgHom.id k⟦X⟧
            (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))) (Hadic.inl k
            (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
            (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))))) (Hadic.tmul k a b) =
      seriesLeg k g 3 0 a * seriesLeg k g 3 1 b :=
  (Internal.tripleRight_tmul k g a b 1).trans (by rw [map_one, mul_one])

/-- `a ⊗̂ (b ⊗̂ 1) ↦ z₁₂`. -/
private theorem tripleRight_map_inl (z : Hadic.completedTensor k
    (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
    (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))) :
    tripleRight k g (Hadic.completedTensorMap k (AlgHom.id k⟦X⟧
        (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))) (Hadic.inl k
        (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
        (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))) z) =
      Hadic.FormalSeries.map (legs k g Fin.castSuccEmb)
        (Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g) z) :=
  eq_map_legs_tensorSquare k g Fin.castSuccEmb rfl rfl _ (tripleRight_map_inl_tmul k g) z

variable {k g}

section Comul

attribute [local instance] LieRing.ofAssociativeRing

/-- Coefficientwise maps of series compose. -/
private theorem map_map_comulAux {S₁ S₂ S₃ : Type*} [Ring S₁] [Algebra k S₁] [Ring S₂]
    [Algebra k S₂] [Ring S₃] [Algebra k S₃] (f : S₁ →ₐ[k] S₂) (f' : S₂ →ₐ[k] S₃)
    (x : PowerSeries S₁) :
    PowerSeries.map f'.toRingHom (PowerSeries.map f.toRingHom x) =
      PowerSeries.map (f'.comp f).toRingHom x := by
  ext n
  rw [coeff_map, coeff_map, coeff_map]
  rfl

/-- The completed tensor square maps to the series of the tensor square by placing the two
factors in the factors `0` and `1`. -/
private theorem tensorSquare_tmul_comulAux (a b : Hadic.FormalSeries
    (UniversalEnvelopingAlgebra k g)) :
    Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g) (Hadic.tmul k a b) =
      seriesLeg k g 2 0 a * seriesLeg k g 2 1 b :=
  Hadic.FormalSeries.tensorLift_tmul _ _ _ a b

/-- The map out of the completed tensor square that places the two factors in the factors
`e 0` and `e 1` of the third tensor power is leg notation along `e` after `tensorSquare`. -/
private theorem lift_seriesLeg_comulAux {i j : Fin 3} (e : Fin 2 ↪ Fin 3) (hi : e 0 = i)
    (hj : e 1 = j) (h : ∀ a b, Commute (seriesLeg k g 3 i a) (seriesLeg k g 3 j b))
    (w : Hadic.completedTensor k (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
        (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))) :
    Hadic.completedTensorLift k (seriesLeg k g 3 i) (seriesLeg k g 3 j) h w =
      Hadic.FormalSeries.map (legs k g e) (Hadic.FormalSeries.tensorSquare k
          (UniversalEnvelopingAlgebra k g) w) :=
  eq_map_legs_tensorSquare k g e hi hj _
    (fun a b => Hadic.completedTensorLift_tmul k _ _ h a b) w

/-- A series of the tensor square placed along `e` commutes with a series placed in a factor
outside the range of `e`. -/
private theorem commute_map_legs_seriesLeg_comulAux (e : Fin 2 ↪ Fin 3) (j : Fin 3)
    (hj : ∀ i,
        e i ≠ j) (t : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))
        (c : Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)) :
    Commute (PowerSeries.map (legs k g e).toRingHom t)
      (Hadic.FormalSeries.toPowerSeries (seriesLeg k g 3 j c)) := by
  refine PowerSeries.commute_of_forall_commute_coeff fun m n => ?_
  rw [seriesLeg, Hadic.FormalSeries.toPowerSeries_map, coeff_map, coeff_map]
  have h := PiTensorProduct.algHom_mem_of_forall_single (legs k g e)
    (Subalgebra.centralizer k {PiTensorProduct.singleAlgHom (R := k)
      (A := fun _ : Fin 3 => UniversalEnvelopingAlgebra k g) j
        (coeff n (Hadic.FormalSeries.toPowerSeries c))})
    (fun i a => by
      rw [Subalgebra.mem_centralizer_iff]
      rintro _ rfl
      rw [legs_singleAlgHom]
      exact (single_commute k g 3 (hj i) a _).symm.eq) (coeff m t)
  rw [Subalgebra.mem_centralizer_iff] at h
  exact (h _ rfl).symm

/-- The coproduct in the first factor, on the first factor, is the coproduct placed in the
factors `0` and `1`. -/
private theorem comulAt_zero_comp_single_zero_comulAux :
    (comulAt k g (0 : Fin 2)).comp (PiTensorProduct.singleAlgHom (R := k)
        (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) 0) =
      (legs k g Fin.castSuccEmb).comp (comul k g) := by
  refine hom_ext (R := k) (L := g) (LieHom.ext fun x => ?_)
  change comulAt k g (0 : Fin 2) (legι k g 2 0 x) =
    legs k g Fin.castSuccEmb (lift k (legSum k g 2 Finset.univ) (ι k x))
  rw [comulAt_zero_legι_zero, lift_ι_apply, legSum_apply, Fin.sum_univ_two, map_add,
    legs_apply_legι, legs_apply_legι]
  rfl

/-- The coproduct in the first factor moves the second factor to the third. -/
private theorem comulAt_zero_comp_single_one_comulAux :
    (comulAt k g (0 : Fin 2)).comp (PiTensorProduct.singleAlgHom (R := k)
        (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) 1) =
      PiTensorProduct.singleAlgHom (R := k)
        (A := fun _ : Fin 3 => UniversalEnvelopingAlgebra k g) 2 := by
  refine hom_ext (R := k) (L := g) (LieHom.ext fun x => ?_)
  exact comulAt_zero_legι_one k g x

/-- The coproduct in the second factor fixes the first factor. -/
private theorem comulAt_one_comp_single_zero_comulAux :
    (comulAt k g (1 : Fin 2)).comp (PiTensorProduct.singleAlgHom (R := k)
        (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) 0) =
      PiTensorProduct.singleAlgHom (R := k)
        (A := fun _ : Fin 3 => UniversalEnvelopingAlgebra k g) 0 := by
  refine hom_ext (R := k) (L := g) (LieHom.ext fun x => ?_)
  exact comulAt_one_legι_zero k g x

/-- The coproduct in the second factor, on the second factor, is the coproduct placed in the
factors `1` and `2`. -/
private theorem comulAt_one_comp_single_one_comulAux :
    (comulAt k g (1 : Fin 2)).comp (PiTensorProduct.singleAlgHom (R := k)
        (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) 1) =
      (legs k g (Fin.succEmb 2)).comp (comul k g) := by
  refine hom_ext (R := k) (L := g) (LieHom.ext fun x => ?_)
  change comulAt k g (1 : Fin 2) (legι k g 2 1 x) =
    legs k g (Fin.succEmb 2) (lift k (legSum k g 2 Finset.univ) (ι k x))
  rw [comulAt_one_legι_one, lift_ι_apply, legSum_apply, Fin.sum_univ_two, map_add,
    legs_apply_legι, legs_apply_legι]
  rfl

/-- If `x u = u m` and `u u' = 1` then `x = u m u'`. -/
private theorem eq_mul_mul_of_mul_eq_comulAux {R : Type*} [Ring R] {x m u u' : R}
    (h : x * u = u * m) (huu' : u * u' = 1) : x = u * m * u' := by
  rw [← h, mul_assoc, huu', mul_one]

/-- The identification with Mathlib's power series is multiplicative. -/
private theorem toPowerSeries_mul_comulAux {S : Type*} [Ring S] (x y : Hadic.FormalSeries S) :
    Hadic.FormalSeries.toPowerSeries (x * y) =
      Hadic.FormalSeries.toPowerSeries x * Hadic.FormalSeries.toPowerSeries y :=
  map_mul _ x y

/-- Two algebra maps from a completed tensor product to an algebra of series are intertwined by
a series as soon as they are so on the two factors. -/
private theorem toPowerSeries_mul_eq_comulAux {A B S : Type*} [Ring A] [Algebra k⟦X⟧ A]
    [Ring B] [Algebra k⟦X⟧ B] [Ring S] [Algebra k S]
    (G₁ G₂ : Hadic.completedTensor k A B →ₐ[k⟦X⟧] Hadic.FormalSeries S) (u : PowerSeries S)
    (hl : ∀ a, Hadic.FormalSeries.toPowerSeries (G₁ (Hadic.inl k A B a)) * u =
      u * Hadic.FormalSeries.toPowerSeries (G₂ (Hadic.inl k A B a)))
    (hr : ∀ b, Hadic.FormalSeries.toPowerSeries (G₁ (Hadic.inr k A B b)) * u =
      u * Hadic.FormalSeries.toPowerSeries (G₂ (Hadic.inr k A B b)))
    (z : Hadic.completedTensor k A B) :
    Hadic.FormalSeries.toPowerSeries (G₁ z) * u = u * Hadic.FormalSeries.toPowerSeries (G₂ z) := by
  have h : LinearMap.mulRight k⟦X⟧ (Hadic.FormalSeries.toPowerSeries.symm u) ∘ₗ G₁.toLinearMap =
      LinearMap.mulLeft k⟦X⟧ (Hadic.FormalSeries.toPowerSeries.symm u) ∘ₗ G₂.toLinearMap :=
    Hadic.completedTensor_linearMap_ext k fun a b => by
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulRight_apply,
        LinearMap.mulLeft_apply]
      apply Hadic.FormalSeries.toPowerSeries.injective
      rw [toPowerSeries_mul_comulAux, toPowerSeries_mul_comulAux, RingEquiv.apply_symm_apply,
        ← Hadic.inl_mul_inr, map_mul G₁, map_mul G₂, toPowerSeries_mul_comulAux,
        toPowerSeries_mul_comulAux, mul_assoc, hr, ← mul_assoc, hl, mul_assoc]
  have h' := congrArg Hadic.FormalSeries.toPowerSeries (LinearMap.congr_fun h z)
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulRight_apply,
    LinearMap.mulLeft_apply] at h'
  rwa [toPowerSeries_mul_comulAux, toPowerSeries_mul_comulAux, RingEquiv.apply_symm_apply] at h'

/-- `tripleLeft` on `w ⊗̂ 1` is `w₁₂`. -/
theorem Internal.tripleLeft_tmul_one_comulAux (w : Hadic.completedTensor k
    (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
    (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))) :
    tripleLeft k g (Hadic.tmul k w 1) =
      Hadic.FormalSeries.map (legs k g Fin.castSuccEmb)
        (Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g) w) := by
  refine (Hadic.completedTensorLift_tmul k _ _ _ w 1).trans ?_
  rw [map_one (seriesLeg k g 3 2), mul_one]
  exact lift_seriesLeg_comulAux Fin.castSuccEmb rfl rfl _ w

/-- `tripleLeft` on `1 ⊗̂ c` is `c` in the third factor. -/
private theorem tripleLeft_one_tmul_comulAux (c : Hadic.FormalSeries
    (UniversalEnvelopingAlgebra k g)) :
    tripleLeft k g (Hadic.tmul k 1 c) = seriesLeg k g 3 2 c := by
  refine (Hadic.completedTensorLift_tmul k _ _ _ 1 c).trans ?_
  rw [map_one, one_mul]

/-- `tripleRight` on `1 ⊗̂ w` is `w₂₃`. -/
theorem Internal.tripleRight_one_tmul_comulAux (w : Hadic.completedTensor k
    (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
    (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))) :
    tripleRight k g (Hadic.tmul k 1 w) =
      Hadic.FormalSeries.map (legs k g (Fin.succEmb 2))
        (Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g) w) := by
  refine (Hadic.completedTensorLift_tmul k _ _ _ 1 w).trans ?_
  rw [map_one (seriesLeg k g 3 0), one_mul]
  exact lift_seriesLeg_comulAux (Fin.succEmb 2) rfl rfl _ w

/-- `tripleRight` on `a ⊗̂ 1` is `a` in the first factor. -/
private theorem tripleRight_tmul_one_comulAux (a : Hadic.FormalSeries
    (UniversalEnvelopingAlgebra k g)) :
    tripleRight k g (Hadic.tmul k a 1) = seriesLeg k g 3 0 a := by
  refine (Hadic.completedTensorLift_tmul k _ _ _ a 1).trans ?_
  rw [map_one, mul_one]

/-- For a coproduct `Δ'` on `U[[h]]` of the form `x ↦ F Δ(x) F⁻¹`, the image of
`(Δ' ⊗̂ id)(z)` in `U^{⊗ 3}[[h]]` is `F₁₂ (Δ ⊗ id)(z) F₁₂⁻¹`. -/
theorem Internal.tripleLeft_map_comul (Δ' :
    (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)) →ₐ[k⟦X⟧] Hadic.completedTensor k
    (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
    (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)))
    (F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
    (hΔ : ∀ x : (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)),
        Hadic.FormalSeries.toPowerSeries (Hadic.FormalSeries.tensorSquare k
        (UniversalEnvelopingAlgebra k g) (Δ' x)) =
      (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
        PowerSeries.map (comul k g).toRingHom (Hadic.FormalSeries.toPowerSeries x) *
        ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) : PowerSeries
            (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)))
    (z : Hadic.completedTensor k (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
        (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))) :
    Hadic.FormalSeries.toPowerSeries
        (tripleLeft k g (Hadic.completedTensorMap k Δ' (AlgHom.id k⟦X⟧
            (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))) z)) =
      PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom (F : PowerSeries
          (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
        PowerSeries.map (comulAt k g 0).toRingHom
          (Hadic.FormalSeries.toPowerSeries (Hadic.FormalSeries.tensorSquare k
              (UniversalEnvelopingAlgebra k g) z)) *
        PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom
          ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) : PowerSeries
              (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) := by
  have huu' : PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom (F : PowerSeries
      (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
      PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom
        ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) : PowerSeries
            (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  have hu'u : PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom
        ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) : PowerSeries
            (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
      PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom (F : PowerSeries
          (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  refine eq_mul_mul_of_mul_eq_comulAux (toPowerSeries_mul_eq_comulAux
    ((tripleLeft k g).comp (Hadic.completedTensorMap k Δ' (AlgHom.id k⟦X⟧
        (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)))))
    ((Hadic.FormalSeries.map (comulAt k g 0)).comp (Hadic.FormalSeries.tensorSquare k
        (UniversalEnvelopingAlgebra k g)))
    (PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom (F : PowerSeries
        (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)))
    (fun a => ?_) (fun b => ?_) z) huu'
  · have e2 : Hadic.FormalSeries.toPowerSeries
        (((Hadic.FormalSeries.map (comulAt k g 0)).comp (Hadic.FormalSeries.tensorSquare k
            (UniversalEnvelopingAlgebra k g)))
          (Hadic.inl k (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
              (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)) a)) =
              PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom
            (PowerSeries.map (comul k g).toRingHom (Hadic.FormalSeries.toPowerSeries a)) := by
      rw [AlgHom.comp_apply, Hadic.inl_apply, tensorSquare_tmul_comulAux,
        map_one (seriesLeg k g 2 1), mul_one, seriesLeg, Hadic.FormalSeries.toPowerSeries_map,
        Hadic.FormalSeries.toPowerSeries_map, map_map_comulAux,
        comulAt_zero_comp_single_zero_comulAux, map_map_comulAux]
    have h1 : Hadic.FormalSeries.toPowerSeries (Hadic.FormalSeries.map (legs k g Fin.castSuccEmb)
          (Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g) (Δ' a))) *
        PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom (F : PowerSeries
            (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) =
        PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom (F : PowerSeries
            (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
          PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom
            (PowerSeries.map (comul k g).toRingHom (Hadic.FormalSeries.toPowerSeries a)) := by
      rw [Hadic.FormalSeries.toPowerSeries_map, hΔ a,
        map_mul (PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom),
        map_mul (PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom), mul_assoc, hu'u, mul_one]
    exact (congrArg (fun t => Hadic.FormalSeries.toPowerSeries t *
        PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom (F : PowerSeries
            (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)))
      (Internal.tripleLeft_tmul_one_comulAux (Δ' a))).trans (h1.trans (congrArg (fun t =>
        PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom (F : PowerSeries
            (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) * t)
          e2.symm))
  · have e2 : Hadic.FormalSeries.toPowerSeries
        (((Hadic.FormalSeries.map (comulAt k g 0)).comp (Hadic.FormalSeries.tensorSquare k
            (UniversalEnvelopingAlgebra k g)))
          (Hadic.inr k (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
              (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)) b)) =
              Hadic.FormalSeries.toPowerSeries (seriesLeg k g 3 2 b) := by
      rw [AlgHom.comp_apply, Hadic.inr_apply, tensorSquare_tmul_comulAux,
        map_one (seriesLeg k g 2 0), one_mul, seriesLeg, seriesLeg,
        Hadic.FormalSeries.toPowerSeries_map, Hadic.FormalSeries.toPowerSeries_map,
        Hadic.FormalSeries.toPowerSeries_map, map_map_comulAux,
        comulAt_zero_comp_single_one_comulAux]
    have e1 : Hadic.completedTensorMap k Δ' (AlgHom.id k⟦X⟧
        (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))) (Hadic.inr k
        (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
        (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)) b) =
        Hadic.tmul k 1 b := congrArg (fun t => Hadic.tmul k t b) (map_one Δ')
    exact (congrArg (fun t => Hadic.FormalSeries.toPowerSeries t *
        PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom (F : PowerSeries
            (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)))
      ((congrArg (tripleLeft k g) e1).trans (tripleLeft_one_tmul_comulAux b))).trans
        ((commute_map_legs_seriesLeg_comulAux Fin.castSuccEmb 2 (by decide) _ b).symm.eq.trans
          (congrArg (fun t =>
            PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom (F : PowerSeries
                (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) * t)
              e2.symm))

/-- For a coproduct `Δ'` on `U[[h]]` of the form `x ↦ F Δ(x) F⁻¹`, the image of
`(id ⊗̂ Δ')(z)` in `U^{⊗ 3}[[h]]` is `F₂₃ (id ⊗ Δ)(z) F₂₃⁻¹`. -/
theorem Internal.tripleRight_map_comul (Δ' :
    (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)) →ₐ[k⟦X⟧] Hadic.completedTensor k
    (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
    (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)))
    (F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
    (hΔ : ∀ x : (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)),
        Hadic.FormalSeries.toPowerSeries (Hadic.FormalSeries.tensorSquare k
        (UniversalEnvelopingAlgebra k g) (Δ' x)) =
      (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
        PowerSeries.map (comul k g).toRingHom (Hadic.FormalSeries.toPowerSeries x) *
        ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) : PowerSeries
            (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)))
    (z : Hadic.completedTensor k (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
        (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))) :
    Hadic.FormalSeries.toPowerSeries
        (tripleRight k g (Hadic.completedTensorMap k (AlgHom.id k⟦X⟧
            (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))) Δ' z)) =
      PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom (F : PowerSeries
          (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
        PowerSeries.map (comulAt k g 1).toRingHom
          (Hadic.FormalSeries.toPowerSeries (Hadic.FormalSeries.tensorSquare k
              (UniversalEnvelopingAlgebra k g) z)) *
        PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom
          ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) : PowerSeries
              (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) := by
  have huu' : PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom (F : PowerSeries
      (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
      PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom
        ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) : PowerSeries
            (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  have hu'u : PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom
        ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) : PowerSeries
            (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
      PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom (F : PowerSeries
          (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  refine eq_mul_mul_of_mul_eq_comulAux (toPowerSeries_mul_eq_comulAux
    ((tripleRight k g).comp (Hadic.completedTensorMap k (AlgHom.id k⟦X⟧
        (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))) Δ'))
    ((Hadic.FormalSeries.map (comulAt k g 1)).comp (Hadic.FormalSeries.tensorSquare k
        (UniversalEnvelopingAlgebra k g)))
    (PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom (F : PowerSeries
        (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)))
    (fun a => ?_) (fun b => ?_) z) huu'
  · have e2 : Hadic.FormalSeries.toPowerSeries
        (((Hadic.FormalSeries.map (comulAt k g 1)).comp (Hadic.FormalSeries.tensorSquare k
            (UniversalEnvelopingAlgebra k g)))
          (Hadic.inl k (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
              (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)) a)) =
              Hadic.FormalSeries.toPowerSeries (seriesLeg k g 3 0 a) := by
      rw [AlgHom.comp_apply, Hadic.inl_apply, tensorSquare_tmul_comulAux,
        map_one (seriesLeg k g 2 1), mul_one, seriesLeg, seriesLeg,
        Hadic.FormalSeries.toPowerSeries_map, Hadic.FormalSeries.toPowerSeries_map,
        Hadic.FormalSeries.toPowerSeries_map, map_map_comulAux,
        comulAt_one_comp_single_zero_comulAux]
    have e1 : Hadic.completedTensorMap k (AlgHom.id k⟦X⟧
        (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))) Δ' (Hadic.inl k
        (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
        (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)) a) =
        Hadic.tmul k a 1 := congrArg (fun t => Hadic.tmul k a t) (map_one Δ')
    exact (congrArg (fun t => Hadic.FormalSeries.toPowerSeries t *
        PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom (F : PowerSeries
            (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)))
      ((congrArg (tripleRight k g) e1).trans (tripleRight_tmul_one_comulAux a))).trans
        ((commute_map_legs_seriesLeg_comulAux (Fin.succEmb 2) 0 (by decide) _ a).symm.eq.trans
          (congrArg (fun t =>
            PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom (F : PowerSeries
                (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) * t)
              e2.symm))
  · have e2 : Hadic.FormalSeries.toPowerSeries
        (((Hadic.FormalSeries.map (comulAt k g 1)).comp (Hadic.FormalSeries.tensorSquare k
            (UniversalEnvelopingAlgebra k g)))
          (Hadic.inr k (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
              (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)) b)) =
              PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom
            (PowerSeries.map (comul k g).toRingHom (Hadic.FormalSeries.toPowerSeries b)) := by
      rw [AlgHom.comp_apply, Hadic.inr_apply, tensorSquare_tmul_comulAux,
        map_one (seriesLeg k g 2 0), one_mul, seriesLeg, Hadic.FormalSeries.toPowerSeries_map,
        Hadic.FormalSeries.toPowerSeries_map, map_map_comulAux,
        comulAt_one_comp_single_one_comulAux, map_map_comulAux]
    have h1 : Hadic.FormalSeries.toPowerSeries
          (Hadic.FormalSeries.map (legs k g (Fin.succEmb 2))
            (Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g) (Δ' b))) *
        PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom (F : PowerSeries
            (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) =
        PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom (F : PowerSeries
            (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
          PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom
            (PowerSeries.map (comul k g).toRingHom (Hadic.FormalSeries.toPowerSeries b)) := by
      rw [Hadic.FormalSeries.toPowerSeries_map, hΔ b,
        map_mul (PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom),
        map_mul (PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom), mul_assoc, hu'u, mul_one]
    exact (congrArg (fun t => Hadic.FormalSeries.toPowerSeries t *
        PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom (F : PowerSeries
            (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)))
      (Internal.tripleRight_one_tmul_comulAux (Δ' b))).trans (h1.trans (congrArg (fun t =>
        PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom (F : PowerSeries
            (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) * t)
          e2.symm))

/-- **Coassociativity on series.**  For a coassociative coproduct `Δ'` on `U[[h]]` of the form
`x ↦ F Δ(x) F⁻¹`, the two iterated coproducts agree as series of the third tensor power:
`F₁₂ (Δ ⊗ id)(Δ' x) F₁₂⁻¹ = F₂₃ (id ⊗ Δ)(Δ' x) F₂₃⁻¹`. -/
theorem map_comulAt_tensorSquare_of_isCoassociative
    (Δ' : (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)) →ₐ[k⟦X⟧] Hadic.completedTensor k
        (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
        (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))) (F : (PowerSeries
        (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
    (hΔ : ∀ x : (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)),
        Hadic.FormalSeries.toPowerSeries (Hadic.FormalSeries.tensorSquare k
        (UniversalEnvelopingAlgebra k g) (Δ' x)) =
      (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
        PowerSeries.map (comul k g).toRingHom (Hadic.FormalSeries.toPowerSeries x) *
        ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) : PowerSeries
            (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)))
    (hcoassoc : Hadic.IsCoassociative k (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)) Δ')
        (x : Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)) :
    PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom (F : PowerSeries
        (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
        PowerSeries.map (comulAt k g 0).toRingHom
          (Hadic.FormalSeries.toPowerSeries (Hadic.FormalSeries.tensorSquare k
              (UniversalEnvelopingAlgebra k g) (Δ' x))) *
        PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom
          ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) : PowerSeries
              (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) =
      PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom (F : PowerSeries
          (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
        PowerSeries.map (comulAt k g 1).toRingHom
          (Hadic.FormalSeries.toPowerSeries (Hadic.FormalSeries.tensorSquare k
              (UniversalEnvelopingAlgebra k g) (Δ' x))) *
        PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom
          ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) : PowerSeries
              (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) := by
  have e1 : tripleRight k g (Hadic.completedTensorAssoc k
      (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
        (Hadic.completedTensorMap k Δ' (AlgHom.id k⟦X⟧
            (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))) (Δ' x))) =
      tripleRight k g (Hadic.completedTensorMap k (AlgHom.id k⟦X⟧
          (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))) Δ' (Δ' x)) :=
    congrArg (tripleRight k g) (DFunLike.congr_fun hcoassoc x)
  have e2 := (Internal.tripleRight_completedTensorAssoc k g _).symm.trans e1
  exact ((Internal.tripleLeft_map_comul Δ' F hΔ _).symm.trans
    (congrArg Hadic.FormalSeries.toPowerSeries e2)).trans (Internal.tripleRight_map_comul Δ' F hΔ _)

/-- **The first coproduct rule of a universal R-matrix on series.**  For a coproduct `Δ'` on
`U[[h]]` of the form `x ↦ F Δ(x) F⁻¹` and a universal R-matrix `R` for it, the series `R` of the
tensor square satisfies `F₁₂ (Δ ⊗ id)(R) F₁₂⁻¹ = R₁₃ R₂₃`. -/
theorem map_comulAt_zero_tensorSquare_of_isUniversalRMatrix
    (Δ' : (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)) →ₐ[k⟦X⟧] Hadic.completedTensor k
        (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
        (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))) (F : (PowerSeries
        (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
    (hΔ : ∀ x : (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)),
        Hadic.FormalSeries.toPowerSeries (Hadic.FormalSeries.tensorSquare k
        (UniversalEnvelopingAlgebra k g) (Δ' x)) =
      (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
        PowerSeries.map (comul k g).toRingHom (Hadic.FormalSeries.toPowerSeries x) *
        ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) : PowerSeries
            (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)))
    {R : Hadic.completedTensor k (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
        (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))}
        (hR : Hadic.IsUniversalRMatrix k Δ' R) :
    PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom (F : PowerSeries
        (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
        PowerSeries.map (comulAt k g 0).toRingHom
          (Hadic.FormalSeries.toPowerSeries (Hadic.FormalSeries.tensorSquare k
              (UniversalEnvelopingAlgebra k g) R)) *
        PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom
          ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) : PowerSeries
              (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) =
      PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom
          (Hadic.FormalSeries.toPowerSeries (Hadic.FormalSeries.tensorSquare k
              (UniversalEnvelopingAlgebra k g) R)) *
        PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom
          (Hadic.FormalSeries.toPowerSeries (Hadic.FormalSeries.tensorSquare k
              (UniversalEnvelopingAlgebra k g) R)) := by
  have e1 : Hadic.FormalSeries.toPowerSeries
      (tripleLeft k g (Hadic.completedTensorMap k Δ' (AlgHom.id k⟦X⟧
          (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))) R)) =
      Hadic.FormalSeries.toPowerSeries (tripleLeft k g
        (Hadic.completedTensorMap k (Hadic.inl k
            (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
            (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))) (AlgHom.id k⟦X⟧
            (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))) R *
          Hadic.completedTensorMap k (Hadic.inr k
              (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
              (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))) (AlgHom.id k⟦X⟧
              (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))) R)) :=
    congrArg (fun z => Hadic.FormalSeries.toPowerSeries (tripleLeft k g z)) hR.comul_fst
  refine ((Internal.tripleLeft_map_comul Δ' F hΔ R).symm.trans e1).trans ?_
  refine (congrArg Hadic.FormalSeries.toPowerSeries (map_mul (tripleLeft k g) _ _)).trans ?_
  refine (map_mul Hadic.FormalSeries.toPowerSeries _ _).trans ?_
  exact congrArg₂ (· * ·)
    (congrArg Hadic.FormalSeries.toPowerSeries (tripleLeft_map_inl k g R))
    (congrArg Hadic.FormalSeries.toPowerSeries (tripleLeft_map_inr k g R))

/-- **The second coproduct rule of a universal R-matrix on series.**  For a coproduct `Δ'` on
`U[[h]]` of the form `x ↦ F Δ(x) F⁻¹` and a universal R-matrix `R` for it, the series `R` of the
tensor square satisfies `F₂₃ (id ⊗ Δ)(R) F₂₃⁻¹ = R₁₃ R₁₂`. -/
theorem map_comulAt_one_tensorSquare_of_isUniversalRMatrix
    (Δ' : (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)) →ₐ[k⟦X⟧] Hadic.completedTensor k
        (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
        (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))) (F : (PowerSeries
        (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
    (hΔ : ∀ x : (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)),
        Hadic.FormalSeries.toPowerSeries (Hadic.FormalSeries.tensorSquare k
        (UniversalEnvelopingAlgebra k g) (Δ' x)) =
      (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
        PowerSeries.map (comul k g).toRingHom (Hadic.FormalSeries.toPowerSeries x) *
        ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) : PowerSeries
            (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)))
    {R : Hadic.completedTensor k (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
        (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))}
        (hR : Hadic.IsUniversalRMatrix k Δ' R) :
    PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom (F : PowerSeries
        (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
        PowerSeries.map (comulAt k g 1).toRingHom
          (Hadic.FormalSeries.toPowerSeries (Hadic.FormalSeries.tensorSquare k
              (UniversalEnvelopingAlgebra k g) R)) *
        PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom
          ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) : PowerSeries
              (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) =
      PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom
          (Hadic.FormalSeries.toPowerSeries (Hadic.FormalSeries.tensorSquare k
              (UniversalEnvelopingAlgebra k g) R)) *
        PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom
          (Hadic.FormalSeries.toPowerSeries (Hadic.FormalSeries.tensorSquare k
              (UniversalEnvelopingAlgebra k g) R)) := by
  have e1 : Hadic.FormalSeries.toPowerSeries
      (tripleRight k g (Hadic.completedTensorMap k (AlgHom.id k⟦X⟧
          (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))) Δ' R)) =
      Hadic.FormalSeries.toPowerSeries (tripleRight k g
        (Hadic.completedTensorMap k (AlgHom.id k⟦X⟧
            (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))) (Hadic.inr k
            (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
            (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))) R *
          Hadic.completedTensorMap k (AlgHom.id k⟦X⟧
              (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))) (Hadic.inl k
              (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
              (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))) R)) :=
    congrArg (fun z => Hadic.FormalSeries.toPowerSeries (tripleRight k g z)) hR.comul_snd
  refine ((Internal.tripleRight_map_comul Δ' F hΔ R).symm.trans e1).trans ?_
  refine (congrArg Hadic.FormalSeries.toPowerSeries (map_mul (tripleRight k g) _ _)).trans ?_
  refine (map_mul Hadic.FormalSeries.toPowerSeries _ _).trans ?_
  exact congrArg₂ (· * ·)
    (congrArg Hadic.FormalSeries.toPowerSeries (tripleRight_map_inr k g R))
    (congrArg Hadic.FormalSeries.toPowerSeries (tripleRight_map_inl k g R))

end Comul

end UniversalEnvelopingAlgebra
