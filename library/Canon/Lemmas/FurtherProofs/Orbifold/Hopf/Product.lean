/-
Hopf bundles, one function of which is replaced by the product of both.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Factor
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.OfFrames

/-!
# Products of the functions of Hopf bundles

In the bundle of two complex functions a change of sign of the first root acts on the quaternions as
conjugation by `i`, and one of the second root as conjugation by `j`.  An automorphism of the
quaternions exchanges `i` and `k`.  So the second function may be multiplied by the first one.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.IsHopfBy.exists_of_mul_snd`
-/

open scoped Manifold ContDiff Quaternion
open Set

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

/-- An automorphism of the quaternions which exchanges `i` and `k`. -/
private def productMap (p : ℍ[ℝ]) : ℍ[ℝ] := ⟨p.re, p.imK, -p.imJ, p.imI⟩

@[simp] private theorem re_productMap (p : ℍ[ℝ]) : (productMap p).re = p.re := rfl

@[simp] private theorem imI_productMap (p : ℍ[ℝ]) : (productMap p).imI = p.imK := rfl

@[simp] private theorem imJ_productMap (p : ℍ[ℝ]) : (productMap p).imJ = -p.imJ := rfl

@[simp] private theorem imK_productMap (p : ℍ[ℝ]) : (productMap p).imK = p.imI := rfl

/-- An automorphism of the quaternions which exchanges `i` and `k`. -/
private def productTurn : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] where
  toFun := productMap
  invFun := productMap
  map_add' p q := by ext <;> simp [add_comm]
  map_smul' c p := by ext <;> simp
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  norm_map' p := by
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    show ‖productMap p‖ ^ 2 = ‖p‖ ^ 2
    rw [sq, sq, ← Quaternion.normSq_eq_norm_mul_self, ← Quaternion.normSq_eq_norm_mul_self,
      Quaternion.normSq_def', Quaternion.normSq_def']
    simp
    ring

private theorem productTurn_mul (p q : ℍ[ℝ]) :
    productTurn (p * q) = productTurn p * productTurn q := by
  show productMap (p * q) = productMap p * productMap q
  ext <;> simp <;> ring

private theorem signTurn_productTurn (a b : ℤˣ) (p : ℍ[ℝ]) :
    signTurn a b (productTurn p) = productTurn (signTurn a (a * b) p) := by
  have h : (a : ℤ) * ((a * b : ℤˣ) : ℤ) = (b : ℤ) := by
    rw [← Units.val_mul, ← mul_assoc, Int.units_mul_self, one_mul]
  refine Quaternion.ext _ _ rfl ?_ ?_ ?_
  · show (b : ℤ) * p.imK = (a : ℤ) * ((a * b : ℤˣ) : ℤ) * p.imK
    exact_mod_cast congrArg (fun c : ℤ => (c : ℝ) * p.imK) h.symm
  · exact mul_neg _ _
  · show (a : ℤ) * (b : ℤ) * p.imI = ((a * b : ℤˣ) : ℤ) * p.imI
    push_cast
    rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] [ChartedSpace H X] {n : ℕ} {T : MetricFrame I X n} {F : QuaternionBundle T}
  {ψ : X → ℂ × ℂ} {U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- **Products.**  In a bundle which is given by two functions the second one may be multiplied by
the first one. -/
theorem QuaternionBundle.IsHopfBy.exists_of_mul_snd (h : F.IsHopfBy ψ U) (hψ : IsHopfSpace I ψ) :
    ∃ U', F.IsHopfBy (fun x => ((ψ x).1, (ψ x).1 * (ψ x).2)) U' := by
  choose c hc using exists_rootSign_eq_one
  refine QuaternionBundle.exists_isHopfBy (D := {x | (ψ x).1 ≠ 0 ∧ (ψ x).2 ≠ 0})
    (U₀ := fun x => (signTurn 1 (rootSign (c (ψ x).1 * c (ψ x).2))).trans (productTurn.trans (U x)))
    (dense_regular.mono fun y hy => hψ.mem_regular_iff.1 hy) (fun y hy => ?_)
    (fun x _ p q => ?_) fun x => ?_
  · have h1 := hψ.mem_regular_iff.1 hy
    exact ⟨h1.1, mul_ne_zero h1.1 h1.2⟩
  · simp only [LinearIsometryEquiv.trans_apply, signTurn_map_mul, productTurn_mul, h.map_mul]
  · obtain ⟨W, r, V, hx, hr, hV, hVU⟩ := h.exists_frame x
    refine ⟨W, fun y => ((r y).1, (r y).1 * (r y).2), fun y => productTurn.trans (V y), hx,
      ⟨hr.isOpen, ?_, fun hy => ?_⟩, fun p => hV _, fun y hy hyD => ?_⟩
    · have h1 : ContDiff ℝ ∞ fun p : ℂ × ℂ => (p.1, p.1 * p.2) := by fun_prop
      exact h1.contMDiff.comp_contMDiffOn hr.contMDiffOn
    · rw [← hr.sq_eq hy, mul_pow]
    · have h1 := hr.sq_eq hy
      have h2 : (r y).1 ≠ 0 := fun h2 => hyD.1 (by rw [← h1, h2, zero_pow two_ne_zero])
      have h3 : c (ψ (proj y)).2 ≠ 0 := fun h3 =>
        hyD.2 ((hc _).1.symm.trans (by rw [h3, zero_pow two_ne_zero]))
      refine LinearIsometryEquiv.ext fun p => (congrArg (· (productTurn p))
        (hVU y hy (.inr (hψ.mem_regular_iff.2 hyD)))).trans (congrArg (U (proj y)) ?_)
      show signTurn _ _ (productTurn p) = productTurn (signTurn _ _ (signTurn _ _ p))
      rw [signTurn_productTurn, signTurn_signTurn, rootSign_mul_of_sq_eq h2
        ((congrArg Prod.snd h1).trans (hc _).1.symm) (hc _).2, mul_comm (r y).1,
        rootSign_mul_of_sq_eq h3 ((congrArg Prod.fst h1).trans (hc _).1.symm) (hc _).2,
        mul_comm (c _), one_mul, ← mul_assoc, ← mul_assoc, Int.units_mul_self, one_mul]

end FurtherProofs.Orbifold
