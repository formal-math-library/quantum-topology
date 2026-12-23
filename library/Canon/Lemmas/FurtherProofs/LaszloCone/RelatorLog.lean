/-
The logarithm of the relator near a tuple in SU(n) where it is central.
-/
import Canon.Lemmas.FurtherProofs.LaszloCone.LocalInverse
import Canon.Lemmas.FurtherProofs.LaszloCone.MomentForm

/-!
# The logarithm of the relator

Near a tuple in `SU(n)` with a central value at the relator of the surface group, the value at the
relator is that of the tuple times the exponential of a smooth function with values in the Lie
algebra.  The function commutes with the stabiliser of the tuple, and its derivative is the
differential of the relator.

## Main results

* `LaszloCone.exists_relatorLog`: the logarithm of the relator.
* `LaszloCone.exists_suExp_mul`: products of exponentials from complementary subspaces.
-/

open Filter Topology Matrix FlatConnection FurtherTheory.Faithful
open scoped ContDiff Matrix.Norms.L2Operator

noncomputable section

namespace LaszloCone

variable {g n : ℕ} {a : Tuple g n}

/-- The adjoint action preserves the norm. -/
theorem norm_suAd (k : specialUnitaryGroup (Fin n) ℂ) (X : suAlgebra n) : ‖suAd n k X‖ = ‖X‖ := by
  rw [Submodule.coe_norm, coe_suAd, CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem k.2.1),
    CStarRing.norm_mem_unitary_mul _ k.2.1, Submodule.coe_norm]

/-- The adjoint action preserves the norm of velocities. -/
theorem norm_suAd_pi (k : specialUnitaryGroup (Fin n) ℂ) (u : Fin g × Fin 2 → suAlgebra n) :
    ‖fun x => suAd n k (u x)‖ = ‖u‖ :=
  congrArg NNReal.toReal (Finset.sup_congr rfl fun x _ => NNReal.eq (norm_suAd k (u x)))

/-- The exponential of an element that a tuple fixes is in the stabiliser. -/
theorem suExp_mem_stabiliser {X : suAlgebra n} (hX : orbitMap a X = 0) :
    suExp X ∈ stabiliser a := funext fun x => by
  have h : suExp X = a x * suExp X * (a x)⁻¹ := by
    rw [← suExp_suAd, ← sub_eq_zero.1 (congrFun hX x), LinearMap.id_apply]
  exact mul_inv_eq_iff_eq_mul.2 (eq_mul_inv_iff_mul_eq.1 h)

/-- The derivative at the identity of a logarithm of `SU(n)`. -/
theorem fderiv_suLog {log : Matrix (Fin n) (Fin n) ℂ → suAlgebra n}
    (h : ∀ᶠ X : suAlgebra n in 𝓝 0, log (suExp X).1 = X) (hd : DifferentiableAt ℝ log 1)
    (Y : suAlgebra n) : fderiv ℝ log 1 Y.1 = Y := by
  have h1 : HasFDerivAt log (fderiv ℝ log 1) (suExp (0 : suAlgebra n)).1 := by
    rw [suExp_zero]
    exact hd.hasFDerivAt
  exact DFunLike.congr_fun ((h1.comp (0 : suAlgebra n) hasFDerivAt_suExp).unique
    ((hasFDerivAt_id (0 : suAlgebra n)).congr_of_eventuallyEq h)) Y

/-- **The logarithm of the relator** near a tuple where the relator is central. -/
theorem exists_relatorLog {z : ℂ}
    (hz : (FreeGroup.lift a (FreeGroup.mk (surfaceWord g))).1 = z • 1) :
    ∃ R : (Fin g × Fin 2 → suAlgebra n) → suAlgebra n,
      (∀ᶠ X in 𝓝 0, ContDiffAt ℝ ∞ R X) ∧ (∀ V, fderiv ℝ R 0 V = relatorMap a V) ∧
      (∀ᶠ X in 𝓝 0, FreeGroup.lift (moved a X) (FreeGroup.mk (surfaceWord g)) =
        suExp (R X) * FreeGroup.lift a (FreeGroup.mk (surfaceWord g))) ∧
      (∀ X, FreeGroup.lift (moved a X) (FreeGroup.mk (surfaceWord g)) =
        FreeGroup.lift a (FreeGroup.mk (surfaceWord g)) → R X = 0) ∧
      ∀ᶠ X in 𝓝 0, ∀ k ∈ stabiliser a, R (fun x => suAd n k (X x)) = suAd n k (R X) := by
  obtain ⟨log, hl1, hl2, hl3, hl4⟩ := exists_suLog n
  set r : FreeGroup (Fin g × Fin 2) := FreeGroup.mk (surfaceWord g)
  let B : (Fin g × Fin 2 → suAlgebra n) → specialUnitaryGroup (Fin n) ℂ := fun X =>
    FreeGroup.lift (moved a X) r * (FreeGroup.lift a r)⁻¹
  have hB0 : B 0 = 1 := by simp [B]
  have hBs : ContDiff ℝ ∞ fun X => (B X).1 := contDiff_iff_contDiffAt.2 fun X =>
    (contDiffAt_lift (fun x => (contDiff_moved a x).contDiffAt) r).mul contDiffAt_const
  have hBt : Tendsto B (𝓝 0) (𝓝 1) :=
    (continuous_induced_rng.2 hBs.continuous : Continuous B).tendsto' _ _ hB0
  have hBt' : Tendsto (fun X => (B X).1) (𝓝 0) (𝓝 1) :=
    hBs.continuous.tendsto' _ _ (congrArg Subtype.val hB0)
  have hRs : ∀ᶠ X in 𝓝 0, ContDiffAt ℝ ∞ (fun X => log (B X).1) X :=
    (hBt'.eventually hl4).mono fun X hX => hX.comp X hBs.contDiffAt
  have hlog : DifferentiableAt ℝ log 1 := hl4.self_of_nhds.differentiableAt (by simp)
  have hR0 : ∀ X, FreeGroup.lift (moved a X) r = FreeGroup.lift a r → log (B X).1 = 0 :=
    fun X hX => by rw [show B X = 1 from mul_inv_eq_one.2 hX, ← hl1]; rfl
  have hRt : Tendsto (fun X => log (B X).1) (𝓝 0) (𝓝 0) := by
    have h := hRs.self_of_nhds.continuousAt.tendsto
    rwa [hR0 0 (by rw [moved_zero])] at h
  refine ⟨fun X => log (B X).1, hRs, fun V => ?_, ?_, hR0, ?_⟩
  · obtain ⟨u, hu, huc⟩ := exists_variation (U := moved a) (p := 0)
      (fun x => (contDiff_moved a x).differentiable (by simp) 0) V
    rw [moved_zero] at huc
    have hux : (fun x => u (FreeGroup.of x)) = V := funext fun x => Subtype.ext (by
      have h := (hu (FreeGroup.of x)).2
      simp only [FreeGroup.lift_apply_of, moved_zero, hasFDerivAt_moved] at h
      have h' := congrArg (fun M => M * star (a x).1) h
      simpa [mul_assoc, su_mul_star] using h'.symm)
    rw [← hux, relatorMap_apply huc, hux]
    have h1 : HasFDerivAt log (fderiv ℝ log 1) (B 0).1 := by
      rw [hB0]
      exact hlog.hasFDerivAt
    have h2 : HasFDerivAt (fun X => log (B X).1) _ 0 := h1.comp (0 : Fin g × Fin 2 → suAlgebra n)
      ((hu r).1.hasFDerivAt.mul_const' (star (FreeGroup.lift a r).1))
    rw [h2.fderiv, ← fderiv_suLog hl2 hlog (u r)]
    show fderiv ℝ log 1 (fderiv ℝ (fun X => (FreeGroup.lift (moved a X) r).1) 0 V *
      star (FreeGroup.lift a r).1) = _
    rw [(hu r).2, moved_zero, mul_assoc, su_mul_star, mul_one]
  · filter_upwards [hBt.eventually hl3] with X hX
    rw [hX, inv_mul_cancel_right]
  · filter_upwards [hBt.eventually hl3, hRt.eventually (eventually_forall_of_norm_eq
      (φ := fun k X => suAd n k X) norm_suAd hl2)] with X hX hX' k hk
    have hr : Commute k (FreeGroup.lift a r) := Subtype.ext (by simp [hz])
    have h : B (fun x => suAd n k (X x)) = suExp (suAd n k (log (B X).1)) := by
      rw [suExp_suAd, hX]
      show FreeGroup.lift (moved a fun x => suAd n k (X x)) r * (FreeGroup.lift a r)⁻¹ =
        k * (FreeGroup.lift (moved a X) r * (FreeGroup.lift a r)⁻¹) * k⁻¹
      rw [moved_suAd ⟨k, hk⟩, lift_conjTuple, mul_assoc, hr.inv_inv.eq]
      simp only [mul_assoc]
    rw [h, hX']

/-- Near the identity, `SU(n)` is the product of the exponentials of complementary subspaces. -/
theorem exists_suExp_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {j j' : E →L[ℝ] suAlgebra n}
    (h : Function.Bijective fun p => j p + j' p) {N : Set E} (hN : N ∈ 𝓝 0) :
    ∀ᶠ k in 𝓝 (1 : specialUnitaryGroup (Fin n) ℂ), ∃ p ∈ N, k = suExp (j p) * suExp (j' p) := by
  obtain ⟨log, hl1, hl2, hl3, hl4⟩ := exists_suLog n
  have hlog : DifferentiableAt ℝ log 1 := hl4.self_of_nhds.differentiableAt (by simp)
  let Φ : E → specialUnitaryGroup (Fin n) ℂ := fun p => suExp (j p) * suExp (j' p)
  have hΦ0 : Φ 0 = 1 := by simp [Φ]
  have hΦs : ContDiff ℝ ∞ fun p => (Φ p).1 :=
    (contDiff_suExp.comp j.contDiff).mul (contDiff_suExp.comp j'.contDiff)
  have hΦt : Tendsto Φ (𝓝 0) (𝓝 1) :=
    (continuous_induced_rng.2 hΦs.continuous : Continuous Φ).tendsto' _ _ hΦ0
  have hc : Tendsto (fun k : specialUnitaryGroup (Fin n) ℂ => log k.1) (𝓝 1) (𝓝 0) := by
    have h1 := hlog.continuousAt.tendsto
    rw [hl1] at h1
    exact h1.comp (continuous_subtype_val.tendsto' _ _ rfl)
  have hd : ∀ p, fderiv ℝ (fun p => log (Φ p).1) 0 p = j p + j' p := fun p => by
    have h1 : ∀ j : E →L[ℝ] suAlgebra n, HasFDerivAt (fun p => (suExp (j p)).1)
        ((suAlgebra n).subtypeL ∘L j) 0 := fun j =>
      HasFDerivAt.comp (0 : E) (g := fun X : suAlgebra n => (suExp X).1) (f := j)
        (map_zero j ▸ hasFDerivAt_suExp) j.hasFDerivAt
    have h2 : HasFDerivAt log (fderiv ℝ log 1) (Φ 0).1 := by
      rw [hΦ0]
      exact hlog.hasFDerivAt
    have h3 : HasFDerivAt (fun p => log (Φ p).1) _ 0 := h2.comp (0 : E) ((h1 j).mul' (h1 j'))
    rw [h3.fderiv, ← fderiv_suLog hl2 hlog (j p + j' p)]
    simp [add_comm]
  obtain ⟨ψ, hψ, hψ', -⟩ := exists_chartInverse hΦt hc hl3 (by rw [hΦ0, ← hl1]; rfl)
    (((hΦs.continuous.tendsto' 0 1 (congrArg Subtype.val hΦ0)).eventually hl4).mono fun p hp =>
      hp.comp p hΦs.contDiffAt)
    (by rwa [show ⇑(fderiv ℝ (fun p => log (Φ p).1) 0) = _ from funext hd])
  filter_upwards [hψ', hψ hN] with k hk hk'
  exact ⟨_, hk', hk.symm⟩

end LaszloCone

end
