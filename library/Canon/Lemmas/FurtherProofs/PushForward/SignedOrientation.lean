/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushPull.Flip
import Canon.Lemmas.FurtherProofs.PushPull.Normalised

/-!
# Signs in the orientations of surfaces

A pull-back and push-forward along a surface is known from the values of the classes at the weights
of the level, up to signs that do not depend on the level.  A change of the orientation of the
surface takes them away.

## Main results

* `FurtherProofs.PushForward.exists_signedOrientation`: a sign can be put in the orientation.
* `FurtherProofs.PushForward.eq_of_values`: a class is determined by its values.
-/

noncomputable section

open scoped Matrix.Norms.L2Operator TensorProduct

namespace FurtherProofs.PushForward

open KTheory KTheory.ConjugationTwisting QuantumGroup PushPull

/-- A sign can be put in an orientation. -/
theorem exists_signedOrientation {n : Type} [Fintype n] [DecidableEq n]
    {G : Subgroup (Matrix.unitaryGroup n ℂ)} [CompactSpace G] {g p m d : ℕ}
    (O₀ : NormalSpinors G g p m d) (s : ℤˣ) : ∃ O' : NormalSpinors G g p m d,
      ∀ {K P : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
        [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G (Conjugation G) K P}
        (T : PowerSystem τ d) (x : T.CirclesK p) (y : T.CirclesK (m + 1)),
        IsTubePush T O' x y ↔ IsTubePush T O₀ x ((s : ℤ) • y) := by
  rcases Int.units_eq_one_or s with h | h
  · exact ⟨O₀, fun T x y => by rw [h, Units.val_one, one_zsmul]⟩
  · obtain ⟨O', hO'⟩ := exists_flip O₀
    exact ⟨O', fun T x y => by rw [h, Units.val_neg, Units.val_one, neg_one_zsmul, hO']⟩

variable {N : ℕ} {C : CartanDatum (Fin N)}

/-- The values of a surface are linear. -/
theorem surfaceValue_mul (h g : ℕ) {m : ℕ} (c : ℂ) (f : Point C h → ℂ)
    (σ : Fin (m + 1) → Point C h) :
    surfaceValue C h g (fun w => c * f w) σ = c * surfaceValue C h g f σ := by
  unfold surfaceValue
  split_ifs
  · ring
  · rw [mul_zero]

/-- The values at the weights of the level determine a tensor, for any symmetrizer. -/
theorem eq_of_forall_tensorValue_eq' (hC : C.IsFiniteType) (hI : C.IsIndecomposable) {h : ℕ}
    {A : Type*} [AddCommGroup A] (Φ : Verlinde.ring C h ≃+ A) {k : ℕ} {t t' : ⨂[ℤ]^k A}
    (H : ∀ σ : Fin k → Point C h,
      tensorValue (fun w => (ringValue C h w).comp Φ.symm.toAddMonoidHom) σ t =
        tensorValue (fun w => (ringValue C h w).comp Φ.symm.toAddMonoidHom) σ t') : t = t' := by
  obtain ⟨C', m, hm, hs⟩ := CartanDatum.exists_isMultiple_isSimple hC hI
  obtain ⟨Ψ, hΨ⟩ := hm.exists_ringEquiv h
  refine eq_of_forall_tensorValue_eq hs (Ψ.symm.toAddEquiv.trans Φ) fun σ => ?_
  have hσ : tensorValue (fun w => (ringValue C' h w).comp
      (Ψ.symm.toAddEquiv.trans Φ).symm.toAddMonoidHom) σ = tensorValue (fun w =>
        (ringValue C h w).comp Φ.symm.toAddMonoidHom) fun i => (hm.pointEquiv h).symm (σ i) := by
    simp only [tensorValue]
    congr 3
    funext i
    exact congrArg AddMonoidHom.toIntLinearMap (AddMonoidHom.ext fun a =>
      (congrArg (fun w => ringValue C' h w (Ψ (Φ.symm a)))
        ((hm.pointEquiv h).apply_symm_apply (σ i))).symm.trans (hΨ (Φ.symm a) _))
  rw [hσ, H]

/-- **The values of a class determine it**, up to the signs. -/
theorem eq_of_values (hC : C.IsFiniteType) (hI : C.IsIndecomposable) {h g p m : ℕ} {A M : Type*}
    [AddCommGroup A] [AddCommGroup M] (Φ : Verlinde.ring C h ≃+ A) (Ψ : (⨂[ℤ]^(m + 1) A) ≃+ M)
    {η η' ε : ℤˣ} {v : ⨂[ℤ]^p A} {w w' : ⨂[ℤ]^(m + 1) A} {y : M}
    (hy : Ψ w' = ((η' * ε * η : ℤˣ) : ℤ) • y) {χ : Point C h → ℂ}
    {χ' : (Fin (m + 1) → Point C h) → ℂ}
    (hv : ∀ x, tensorValue (fun x => (ringValue C h x).comp Φ.symm.toAddMonoidHom) (fun _ => x) v =
      (η : ℤ) * χ x)
    (hw' : ∀ σ, tensorValue (fun x => (ringValue C h x).comp Φ.symm.toAddMonoidHom) σ w' =
      (η' : ℤ) * χ' σ)
    (hχ : ∀ σ, χ' σ = (ε : ℤ) * surfaceValue C h g χ σ)
    (hw : ∀ σ, tensorValue (fun x => (ringValue C h x).comp Φ.symm.toAddMonoidHom) σ w =
      surfaceValue C h g (fun x =>
        tensorValue (fun x => (ringValue C h x).comp Φ.symm.toAddMonoidHom) (fun _ => x) v) σ) :
    y = Ψ w := by
  have hs : ∀ a : ℤˣ, ((a : ℤ) : ℂ) * ((a : ℤ) : ℂ) = 1 := fun a => by
    have h : (a : ℤ) * (a : ℤ) = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
    exact_mod_cast h
  have h2 : w' = ((η' * ε * η : ℤˣ) : ℤ) • w := eq_of_forall_tensorValue_eq' hC hI Φ fun σ => by
    rw [hw', hχ, map_zsmul, hw, funext hv, surfaceValue_mul, zsmul_eq_mul]
    push_cast
    linear_combination (-(η' : ℤ) * (ε : ℤ) * surfaceValue C h g χ σ : ℂ) * hs η
  have h3 : ((η' * ε * η : ℤˣ) : ℤ) • y = ((η' * ε * η : ℤˣ) : ℤ) • Ψ w := by
    rw [← hy, h2, map_zsmul]
  rcases Int.units_eq_one_or (η' * ε * η) with h | h <;> simpa [h] using h3

end FurtherProofs.PushForward
