import Canon.Lemmas.FurtherTheory.ClusterRealisation.AdRMatrix
import Canon.Lemmas.FurtherTheory.ClusterRealisation.CoproductIntertwining
import Canon.Lemmas.QuantumTorus.OreDomain
import Canon.Lemmas.StatementNotions.ClusterRealisation.GradedDisplay

/-!
# The universal R-matrix and the coproducts

The universal R-matrix carries every coproduct to the opposite coproduct.  For `E i` and `F i` this
is an equation for the quasi R-matrix; the rest of `D_q(𝔟)` follows, as the completion of
`D_n ⊗ D_n` has no zero divisors.

## Main results

* `FurtherTheory.ClusterRealisation.universalRImage_mul_comulImage`: `R Δ(x) = Δᵒᵖ(x) R`.
* `FurtherTheory.ClusterRealisation.quasiRMatrix_mul_comulImage`: the same for the quasi R-matrix,
  `R̄ Ad_𝒦(Δ(x)) = Δᵒᵖ(x) R̄`.
-/

namespace FurtherTheory.ClusterRealisation

open QuantumGroup QuantumGroup.ClusterRealisation Cluster Skein QuasiRFactorisation

variable {k : Type*} [Field k] {n : ℕ}

/-- Maps from `D_q(𝔟)` to an algebra without zero divisors that tell `K i` from `K' i` agree if they
agree at the `E i` and `F i`. -/
theorem algHom_eq_of_E_F {q : kˣ} (h₂ : (q : k) ^ 2 ≠ 1) (h₄ : (q : k) ^ 4 ≠ 1) {A : Type*} [Ring A]
    [Algebra k A] [NoZeroDivisors A] {f g : BorelDouble k q n →ₐ[k] A}
    (hE : ∀ i, f (BorelDouble.E k q n i) = g (BorelDouble.E k q n i))
    (hF : ∀ i, f (BorelDouble.F k q n i) = g (BorelDouble.F k q n i))
    (hK : ∀ i, g (BorelDouble.K k q n i) ≠ g (BorelDouble.K' k q n i)) : f = g := by
  have rel {x y} (h : BorelDouble.Rel k q n x y) (φ : BorelDouble k q n →ₐ[k] A) :=
    congrArg φ (BorelDouble.mk_eq_of_rel h)
  have hA (i : Fin n) : CartanMatrix.A n i i = 2 := by simp [CartanMatrix.A]
  have hKE (φ : BorelDouble k q n →ₐ[k] A) (i : Fin n) :
      φ (BorelDouble.K k q n i) * φ (BorelDouble.E k q n i) =
        ((q ^ (2 : ℤ) : kˣ) : k) • (φ (BorelDouble.E k q n i) * φ (BorelDouble.K k q n i)) := by
    simpa [hA, BorelDouble.E, BorelDouble.K] using rel (.K_E i i) φ
  have hK'E (φ : BorelDouble k q n →ₐ[k] A) (i : Fin n) :
      φ (BorelDouble.K' k q n i) * φ (BorelDouble.E k q n i) =
        ((q ^ (-2 : ℤ) : kˣ) : k) • (φ (BorelDouble.E k q n i) * φ (BorelDouble.K' k q n i)) := by
    simpa [hA, BorelDouble.E, BorelDouble.K'] using rel (.K'_E i i) φ
  have hEF (φ : BorelDouble k q n →ₐ[k] A) (i : Fin n) :
      φ (BorelDouble.E k q n i) * φ (BorelDouble.F k q n i) -
          φ (BorelDouble.F k q n i) * φ (BorelDouble.E k q n i) =
        ((q : k) - (q⁻¹ : kˣ)) • (φ (BorelDouble.K k q n i) - φ (BorelDouble.K' k q n i)) := by
    simpa [BorelDouble.E, BorelDouble.F, BorelDouble.K, BorelDouble.K'] using rel (.E_F i) φ
  have hc : (q : k) - (q⁻¹ : kˣ) ≠ 0 := fun h => h₂ <| by
    rw [sq, ← Units.val_mul, mul_eq_one_iff_eq_inv.2 (Units.ext (sub_eq_zero.1 h)), Units.val_one]
  have hc' : ((q ^ (2 : ℤ) : kˣ) : k) - ((q ^ (-2 : ℤ) : kˣ) : k) ≠ 0 := fun h => h₄ <| by
    have h := congrArg (q ^ (2 : ℤ) * ·) (Units.ext (sub_eq_zero.1 h))
    simp only [← zpow_add] at h
    simpa using congrArg Units.val h
  have hE0 (i : Fin n) : g (BorelDouble.E k q n i) ≠ 0 := fun h => hK i <| by
    have := hEF g i
    rw [h, zero_mul, mul_zero, sub_zero] at this
    exact sub_eq_zero.1 ((smul_eq_zero.1 this.symm).resolve_left hc)
  have key (i : Fin n) : f (BorelDouble.K k q n i) = g (BorelDouble.K k q n i) ∧
      f (BorelDouble.K' k q n i) = g (BorelDouble.K' k q n i) := by
    have hd := hEF f i
    rw [hE, hF, hEF g, ← sub_eq_zero, ← smul_sub, smul_eq_zero, or_iff_right hc, sub_sub_sub_comm,
      sub_eq_zero] at hd
    have h₁ : (g (BorelDouble.K k q n i) - f (BorelDouble.K k q n i)) * g (BorelDouble.E k q n i) =
        ((q ^ (2 : ℤ) : kˣ) : k) • (g (BorelDouble.E k q n i) *
          (g (BorelDouble.K k q n i) - f (BorelDouble.K k q n i))) := by
      rw [sub_mul, mul_sub, smul_sub, ← hKE g, ← hE, hKE f]
    have h₁' : (g (BorelDouble.K' k q n i) - f (BorelDouble.K' k q n i)) *
        g (BorelDouble.E k q n i) = ((q ^ (-2 : ℤ) : kˣ) : k) • (g (BorelDouble.E k q n i) *
          (g (BorelDouble.K' k q n i) - f (BorelDouble.K' k q n i))) := by
      rw [sub_mul, mul_sub, smul_sub, ← hK'E g, ← hE, hK'E f]
    rw [← hd, h₁, ← sub_eq_zero, ← sub_smul, smul_eq_zero, or_iff_right hc', mul_eq_zero,
      or_iff_right (hE0 i)] at h₁'
    exact ⟨(sub_eq_zero.1 h₁').symm, (sub_eq_zero.1 (hd ▸ h₁')).symm⟩
  have hinv {u : (BorelDouble k q n)ˣ} (h : f u = g u) : f ↑u⁻¹ = g ↑u⁻¹ :=
    congrArg (fun z : Aˣ => (z⁻¹).val)
      (Units.ext h : Units.map (f : BorelDouble k q n →* A) u = Units.map g u)
  refine RingQuot.ringQuot_ext' _ _ _ (FreeAlgebra.hom_ext (funext fun x => ?_))
  cases x with
  | E i => exact hE i
  | F i => exact hF i
  | K i => exact (key i).1
  | K' i => exact (key i).2
  | Kinv i => exact hinv (u := BorelDouble.unitK q i) (key i).1
  | K'inv i => exact hinv (u := BorelDouble.unitK' q i) (key i).2

/-- **The universal R-matrix carries every coproduct to the opposite coproduct**:
`R Δ(x) = Δᵒᵖ(x) R` for all `x` in `D_q(𝔟)`. -/
theorem universalRImage_mul_comulImage {v : kˣ} (hv : ∀ j : ℕ, 0 < j → (v : k) ^ j ≠ 1)
    (x : BorelDouble k (v ^ 2) n) :
    universalRImage v * ofCompletion v (toCompletion v (comulImage v x)) =
      ofCompletion v (toCompletion v (ClusterRealisation.flip v (comulImage v x))) *
        universalRImage v := by
  have hq := isGeneric_sq hv
  have hR := isUnit_quasiRMatrix_image (n := n) hq
  let D := (tensorEmbedding v (signedHom v)).comp (BorelDouble.comul k (v ^ 2) n)
  suffices h : (adRMatrix v hv).comp D =
      ((toCompletion v).comp (ClusterRealisation.flip v)).comp D by
    rw [universalRImage_mul_ofCompletion hv]
    exact congrArg (ofCompletion v · * universalRImage v) (AlgHom.congr_fun h x)
  refine algHom_eq_of_E_F ?_ ?_
    (fun i => hR.mul_right_cancel ((adRMatrix_mul_quasiRMatrix hv _).trans
      (quasiRMatrix_mul_comul_E hq i)))
    (fun i => hR.mul_right_cancel ((adRMatrix_mul_quasiRMatrix hv _).trans
      (quasiRMatrix_mul_comul_F hq i))) fun i h => ?_
  · simpa [← pow_mul] using hv 4 (by norm_num)
  · simpa [← pow_mul] using hv 8 (by norm_num)
  · have hflip (a : DiscVertex n → ℤ) : ClusterRealisation.flip v (firstFactor v
        (QuantumTorus.e v _ a) * secondFactor v (QuantumTorus.e v _ a)) =
          QuantumTorus.e v _ (Sum.elim a a) := by
      rw [map_mul, (flip_factors _).1, (flip_factors _).2,
        ← (commute_firstFactor_secondFactor v _ _).eq,
        StatementNotions.ClusterRealisation.firstFactor_mul_secondFactor_e]
    have h' : toCompletion v (ClusterRealisation.flip v (comulImage v (BorelDouble.K k _ n i))) =
      toCompletion v (ClusterRealisation.flip v (comulImage v (BorelDouble.K' k _ n i))) := h
    rw [(comulImage_values v i).2.2.1, (comulImage_values v i).2.2.2,
      (signedHom_values v i).2.2.1, (signedHom_values v i).2.2.2, imageK, imageK', hflip, hflip,
      toCompletion_eq_torusToHahn] at h'
    have e : exponentK i = exponentK' i := funext fun y =>
      congrFun (QuantumTorus.e_injective (torusToHahn_injective h')) (.inl y)
    have h₁ := form_exponentK_eq (pathExponent false i 1) i
    rw [e, form_exponentK'_eq, pathWeight_pathExponent false i (by omega), pieceWeight,
      if_pos (by omega)] at h₁
    simp [Pi.single_apply, CartanMatrix.A] at h₁

/-- **The quasi R-matrix carries the coproducts, conjugated by the Cartan factor, to the opposite
coproducts**: `R̄ Ad_𝒦(Δ(x)) = Δᵒᵖ(x) R̄` for all `x` in `D_q(𝔟)`. -/
theorem quasiRMatrix_mul_comulImage {v : kˣ} (hv : ∀ j : ℕ, 0 < j → (v : k) ^ j ≠ 1)
    (x : BorelDouble k (v ^ 2) n) :
    quasiRMatrix v * toCompletion v (adCartan v (comulImage v x)) =
      toCompletion v (ClusterRealisation.flip v (comulImage v x)) * quasiRMatrix v := by
  have h := universalRImage_mul_comulImage hv x
  rw [universalRImage, mul_assoc, cartanFactor_mul_ofCompletion, ← mul_assoc, ← mul_assoc,
    ← map_mul, ← map_mul] at h
  exact ofCompletion_injective v n ((cartanFactor v).isUnit.mul_right_cancel h)

end FurtherTheory.ClusterRealisation
