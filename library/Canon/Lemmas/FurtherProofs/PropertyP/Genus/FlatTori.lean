/-
Flat connections on tori with half translations.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Connected
import Canon.Lemmas.FurtherProofs.PropertyP.End.LayerFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.Multiplier
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.FlatProduct
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.SignedTurn
import Canon.Lemmas.FurtherProofs.PropertyP.Index.RegularTerm
import Canon.Lemmas.FurtherProofs.PropertyP.Loops.LayerMap
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SteepLevels

/-!
# Flat connections on tori with half translations

Let a closed framed three-manifold consist of tori on which the group of the changes of two signs
acts by half translations.  A twisted flat connection has on each torus the form `u⁻¹ du`, where `u`
changes by a sign along the third coordinate, and these signs determine it up to gauge
transformations.  All flat connections are regular, and the Chern-Simons function has even values.

## Main definitions

* `FurtherProofs.PropertyP.IsHalfTorusUnion p f`: the tori have the coordinates `p k`.
* `FurtherProofs.PropertyP.IsTurned p u A`: the connection `A` is `u⁻¹ du`.

## Main results

* `FurtherProofs.PropertyP.IsHalfTorusUnion.exists_isTurned_of_curvature_eq_zero`: all flat
  connections have this form.
* `FurtherProofs.PropertyP.IsHalfTorusUnion.isGaugeEquivalent`,
  `FurtherProofs.PropertyP.IsHalfTorusUnion.eq_of_isGaugeEquivalent`: the signs determine them.
* `FurtherProofs.PropertyP.IsHalfTorusUnion.isRegular`: they are regular.
* `FurtherProofs.PropertyP.IsHalfTorusUnion.exists_chernSimons_eq`: the values are even.
* `FurtherProofs.PropertyP.isHalfTorusUnion_halfTori`: the slices of the product of a torus and
  the plane.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory
open InstantonFloer.Closed (OrientedFrame chernSimons l2Inner starCurvature)

noncomputable section

namespace FurtherProofs.PropertyP

/-- The derivative of the inverse of a function with values in the quaternions. -/
theorem fderiv_inv_apply {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {u : P → ℍ[ℝ]} {x : P}
    (hu : DifferentiableAt ℝ u x) (h0 : u x ≠ 0) (w : P) :
    fderiv ℝ (fun x => (u x)⁻¹) x w = -((u x)⁻¹ * fderiv ℝ u x w * (u x)⁻¹) :=
  DFunLike.congr_fun ((hasFDerivAt_inv' (𝕜 := ℝ) h0).comp x hu.hasFDerivAt).fderiv w

/-- The form `u⁻¹ du` under a translation. -/
theorem inv_mul_fderiv_add {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {u : P → ℍ[ℝ]}
    (hu : Differentiable ℝ u) {a b : ℍ[ℝ]} (ha : a ≠ 0) {v : P} (h : ∀ x, u (x + v) = a * u x * b)
    (x w : P) : (u (x + v))⁻¹ * fderiv ℝ u (x + v) w = b⁻¹ * ((u x)⁻¹ * fderiv ℝ u x w) * b := by
  have h1 : fderiv ℝ u (x + v) w = a * fderiv ℝ u x w * b := by
    rw [← fderiv_comp_add_right, funext h, fderiv_mul_const' ((hu x).const_mul a),
      fderiv_const_mul (hu x)]
    rfl
  rw [h1, h, mul_inv_rev, mul_inv_rev]
  simp only [mul_assoc, inv_mul_cancel_left₀ ha]

/-- A function which carries the form `u⁻¹ du` to `v⁻¹ dv` is constant up to `u` and `v`. -/
theorem exists_mul_mul_inv_eq {u v w : (Fin 3 → ℝ) → ℍ[ℝ]} (hu : Differentiable ℝ u)
    (hv : Differentiable ℝ v) (hw : Differentiable ℝ w) (hu0 : ∀ x, u x ≠ 0) (hv0 : ∀ x, v x ≠ 0)
    (h : ∀ i x, fderiv ℝ w x (Pi.single i 1) = w x * ((v x)⁻¹ * fderiv ℝ v x (Pi.single i 1)) -
      (u x)⁻¹ * fderiv ℝ u x (Pi.single i 1) * w x) : ∃ C, ∀ x, u x * w x * (v x)⁻¹ = C := by
  have h1 : ∀ x, HasFDerivAt (fun x => u x * w x * (v x)⁻¹) (0 : (Fin 3 → ℝ) →L[ℝ] ℍ[ℝ]) x :=
    fun x => by
      refine (((hu x).hasFDerivAt.mul' (hw x).hasFDerivAt).mul' ((hasFDerivAt_inv' (𝕜 := ℝ)
        (hv0 x)).comp x (hv x).hasFDerivAt)).congr_fderiv (ContinuousLinearMap.coe_injective
          ((Pi.basisFun ℝ (Fin 3)).ext fun i => ?_))
      rw [Pi.basisFun_apply]
      show u x * w x * -((v x)⁻¹ * fderiv ℝ v x (Pi.single i 1) * (v x)⁻¹) +
        (u x * fderiv ℝ w x (Pi.single i 1) + fderiv ℝ u x (Pi.single i 1) * w x) * (v x)⁻¹ = 0
      have h2 : u x * ((u x)⁻¹ * fderiv ℝ u x (Pi.single i 1) * w x) =
          fderiv ℝ u x (Pi.single i 1) * w x := by
        rw [mul_assoc, mul_inv_cancel_left₀ (hu0 x)]
      rw [h, mul_sub, h2]
      noncomm_ring
  exact ⟨_, fun x => is_const_of_fderiv_eq_zero (𝕜 := ℝ) (fun x => (h1 x).differentiableAt)
    (fun x => (h1 x).fderiv) x 0⟩

/-- Functions with the periods one are invariant under the integral translations. -/
theorem apply_add_int {W : Type*} {F : (Fin 3 → ℝ) → W} (h : ∀ i x, F (x + Pi.single i 1) = F x)
    (x : Fin 3 → ℝ) (n : Fin 3 → ℤ) : F (fun i => x i + n i) = F x := by
  let S : AddSubgroup (Fin 3 → ℝ) :=
    { carrier := {v | ∀ x, F (x + v) = F x}
      zero_mem' := fun x => by rw [add_zero]
      add_mem' := fun {a b} ha hb x => by rw [← add_assoc, hb, ha]
      neg_mem' := fun {a} ha x => by
        have h1 := ha (x + -a)
        rwa [neg_add_cancel_right, eq_comm] at h1 }
  have h1 : (fun i => x i + n i) = x + ∑ i, n i • Pi.single i (1 : ℝ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [h1]
  exact S.sum_mem (fun i _ => S.zsmul_mem (h i) (n i)) x

section Union

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] {κ W : Type*}
  {p : κ → (Fin 3 → ℝ) → N} {F : κ → (Fin 3 → ℝ) → W}

/-- Periodic functions of the coordinates are functions on the tori. -/
theorem IsTorusUnion.exists_comp_eq (h : IsTorusUnion J p)
    (hF : ∀ k i x, F k (x + Pi.single i 1) = F k x) : ∃ f : N → W, ∀ k x, f (p k x) = F k x := by
  choose k' q hq using h.exists_eq
  refine ⟨fun y => F (k' y) (q y), fun k x => ?_⟩
  obtain ⟨h1, n, hn⟩ := (h.eq_iff _ _ _ _).1 (hq (p k x))
  show F (k' (p k x)) (q (p k x)) = F k x
  rw [h1, show q (p k x) = fun i => x i + n i from funext hn]
  exact apply_add_int (hF k) x n

/-- Functions on the tori are smooth if they are smooth in the coordinates. -/
theorem IsTorusUnion.contMDiff (h : IsTorusUnion J p) {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {f : N → V} (hf : ∀ k, ContDiff ℝ ∞ fun x => f (p k x)) :
    ContMDiff J 𝓘(ℝ, V) ∞ f := fun y => by
  obtain ⟨k, x, rfl⟩ := h.exists_eq y
  exact contMDiffAt_of_comp_isLocalDiffeomorphAt (h.isLocalDiffeomorph k x) ((hf k).contMDiff x)

end Union

/-- The one-form `A` is `u⁻¹ du` in the coordinates. -/
def IsTurned {N κ : Type*} (p : κ → (Fin 3 → ℝ) → N) (u : κ → (Fin 3 → ℝ) → ℍ[ℝ])
    (A : Fin 3 → N → ℍ[ℝ]) : Prop :=
  ∀ k i x, A i (p k x) = (u k x)⁻¹ * fderiv ℝ (u k) x (Pi.single i 1)

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [MulAction (Fin 2 → ℤˣ) N] {κ : Type*} {p : κ → (Fin 3 → ℝ) → N}
  {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y}

/-- The framed three-manifold `N` consists of tori with the coordinates `p k`, the frame consists of
the coordinate fields, and the group acts by half translations. -/
structure IsHalfTorusUnion (p : κ → (Fin 3 → ℝ) → N)
    (f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y) : Prop extends IsTorusUnion (𝓡 3) p where
  mfderiv_eq (k : κ) (x : Fin 3 → ℝ) (i : Fin 3) :
    mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (p k) x (stdFrame i x) = f i (p k x)
  smul_eq (g : Fin 2 → ℤˣ) (k : κ) (x : Fin 3 → ℝ) : g • p k x = p k fun i => x i + halfShift g i

namespace IsHalfTorusUnion

variable (h : IsHalfTorusUnion p f) {σ τ : κ → ℤˣ} {u v : κ → (Fin 3 → ℝ) → ℍ[ℝ]}
  {A B : Fin 3 → N → ℍ[ℝ]}

include h

/-- The group preserves the frame. -/
theorem isTwist : IsTwist f pairTwist := by
  have hp : ∀ k x, MDifferentiableAt 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (p k) x := fun k x =>
    (h.isLocalDiffeomorph k x).mdifferentiableAt (by simp)
  have hg : ∀ (g : Fin 2 → ℤˣ) k, (fun x => g • p k x) = p k ∘ fun x => x + halfShift g :=
    fun g k => funext fun x => h.smul_eq g k x
  have hs : ∀ g : Fin 2 → ℤˣ, ContMDiff (𝓡 3) (𝓡 3) ∞ fun y : N => g • y := fun g y => by
    obtain ⟨k, x, rfl⟩ := h.exists_eq y
    refine contMDiffAt_of_comp_isLocalDiffeomorphAt (h.isLocalDiffeomorph k x) ?_
    rw [hg]
    exact ((h.isLocalDiffeomorph k).contMDiff.comp (contDiff_id.add contDiff_const).contMDiff) x
  refine ⟨hs, fun g y hy => ?_, fun g i y => ?_, norm_pairTwist, pairTwist_mul⟩
  · obtain ⟨k, x, rfl⟩ := h.exists_eq y
    rw [h.smul_eq] at hy
    obtain ⟨-, n, hn⟩ := (h.eq_iff _ _ _ _).1 hy
    funext i
    by_contra hi
    rw [Pi.one_apply] at hi
    have h1 := hn i.castSucc
    rw [halfShift_castSucc, if_neg hi, add_right_inj] at h1
    have h2 : (1 : ℤ) = 2 * n i.castSucc := by
      exact_mod_cast (show (1 : ℝ) = 2 * n i.castSucc by rw [← h1]; norm_num)
    omega
  · obtain ⟨k, x, rfl⟩ := h.exists_eq y
    have h1 := ((hs g (p k x)).mdifferentiableAt (by simp)).hasMFDerivAt.comp x
      (hp k x).hasMFDerivAt
    have h2 : HasMFDerivAt 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (fun x => x + halfShift g) x
      (ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) := ((hasFDerivAt_id x).add_const _).hasMFDerivAt
    rw [show (fun y : N => g • y) ∘ p k = _ from hg g k] at h1
    have h3 := DFunLike.congr_fun (hasMFDerivAt_unique h1 ((hp k _).hasMFDerivAt.comp x h2))
      (stdFrame i x)
    have h4 := h.mfderiv_eq k (x + halfShift g) i
    rw [← h.mfderiv_eq k x i]
    refine (h3.trans h4).trans ?_
    exact congrArg (fun z => (f i z : EuclideanSpace ℝ (Fin 3))) (h.smul_eq g k x).symm

/-- Derivatives along the frame in the coordinates. -/
theorem frameDeriv_eq {g : N → ℍ[ℝ]} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g) (k : κ) (i : Fin 3)
    (x : Fin 3 → ℝ) :
    frameDeriv f i g (p k x) = fderiv ℝ (fun x => g (p k x)) x (Pi.single i 1) := by
  rw [← frameDeriv_stdFrame_apply]
  exact (frameDeriv_eq_of_mfderiv (e' := stdFrame)
    ((h.isLocalDiffeomorph k x).mdifferentiableAt (by simp)) (h.mfderiv_eq k x i)
      ((hg _).mdifferentiableAt (by simp))).symm

/-- A flat connection on the tori. -/
theorem exists_isTurned (hu : ∀ k, IsSignedTurn (σ k) (u k)) :
    ∃ A, IsConnection (𝓡 3) pairTwist A ∧ IsTurned p u A := by
  set F : Fin 3 → κ → (Fin 3 → ℝ) → ℍ[ℝ] := fun i k x =>
    (u k x)⁻¹ * fderiv ℝ (u k) x (Pi.single i 1)
  have hd : ∀ k, Differentiable ℝ (u k) := fun k => (hu k).contDiff.differentiable (by simp)
  have hF : ∀ i k j x, F i k (x + Pi.single j 1) = F i k x := fun i k j x => by
    obtain ⟨τ, -, hτ⟩ := (hu k).exists_add_single_eq j
    have h1 := inv_mul_fderiv_add (hd k) (a := (τ : ℤ)) (b := 1) (v := Pi.single j 1)
      (by rcases Int.units_eq_one_or τ with h | h <;> simp [h])
      (fun x => by rw [hτ, mul_one, zsmul_eq_mul]) x (Pi.single i 1)
    rwa [inv_one, one_mul, mul_one] at h1
  choose A hA using fun i => h.exists_comp_eq (hF i)
  refine ⟨A, fun i => ⟨h.contMDiff fun k => ?_, fun y => ?_, fun g y => ?_⟩, fun k i x => hA i k x⟩
  · simp only [hA]
    exact (hu k).inv.contDiff.mul (((hu k).contDiff.fderiv_right (m := ∞) le_rfl).clm_apply
      contDiff_const)
  · obtain ⟨k, x, rfl⟩ := h.exists_eq y
    simp only [hA, F, ← frameDeriv_stdFrame_apply]
    exact re_inv_mul_frameDeriv ((hu k).contDiff.contMDiff.mdifferentiable (by simp))
      (hu k).norm_eq_one i x
  · obtain ⟨k, x, rfl⟩ := h.exists_eq y
    rw [h.smul_eq, hA, hA]
    have h1 := inv_mul_fderiv_add (hd k) (v := halfShift g) (pairTwist_ne_zero g)
      (fun x => (hu k).add_halfShift_eq g x) x (Pi.single i 1)
    rw [inv_inv] at h1
    exact h1

/-- Functions with the sign one are gauge transformations. -/
theorem exists_mem_gaugeGroup (hu : ∀ k, IsSignedTurn 1 (u k)) :
    ∃ g ∈ gaugeGroup (𝓡 3) pairTwist, ∀ k x, g (p k x) = u k x := by
  obtain ⟨g, hg⟩ := h.exists_comp_eq (F := u) fun k i x => by
    obtain ⟨τ, hτ, h1⟩ := (hu k).exists_add_single_eq i
    rw [h1, hτ rfl, Units.val_one, one_smul]
  refine ⟨g, ⟨h.contMDiff fun k => ?_, fun y => ?_, fun a y => ?_⟩, hg⟩
  · simp only [hg]
    exact (hu k).contDiff
  · obtain ⟨k, x, rfl⟩ := h.exists_eq y
    rw [hg, (hu k).norm_eq_one]
  · obtain ⟨k, x, rfl⟩ := h.exists_eq y
    rw [h.smul_eq, hg, hg, (hu k).add_halfShift]

/-- **Flat connections with the same signs are gauge equivalent.** -/
theorem isGaugeEquivalent (hu : ∀ k, IsSignedTurn (σ k) (u k)) (hv : ∀ k, IsSignedTurn (σ k) (v k))
    (hA : IsTurned p u A) (hB : IsTurned p v B) : IsGaugeEquivalent f pairTwist A B := by
  have hw : ∀ k, IsSignedTurn 1 fun x => (u k x)⁻¹ * v k x := fun k => by
    have h1 := (hu k).inv.mul (hv k)
    rwa [Int.units_mul_self] at h1
  obtain ⟨g, hg, hgw⟩ := h.exists_mem_gaugeGroup hw
  refine ⟨g, hg, funext fun i => funext fun y => ?_⟩
  obtain ⟨k, x, rfl⟩ := h.exists_eq y
  have h0 := (hu k).ne_zero x
  have h1 : HasFDerivAt (fun x => u k x * ((u k x)⁻¹ * v k x)) _ x :=
    ((hu k).contDiff.differentiable (by simp) x).hasFDerivAt.mul'
      ((hw k).contDiff.differentiable (by simp) x).hasFDerivAt
  have h2 : (fun x => u k x * ((u k x)⁻¹ * v k x)) = v k :=
    funext fun x => mul_inv_cancel_left₀ ((hu k).ne_zero x) _
  rw [h2] at h1
  have h3 : fderiv ℝ (v k) x (Pi.single i 1) =
      u k x * fderiv ℝ (fun x => (u k x)⁻¹ * v k x) x (Pi.single i 1) +
        fderiv ℝ (u k) x (Pi.single i 1) * ((u k x)⁻¹ * v k x) := by
    rw [h1.fderiv]
    rfl
  rw [gaugeTransform, h.frameDeriv_eq hg.1, hA, hB, h3, hgw]
  simp only [hgw, mul_inv_rev, inv_inv, mul_add, mul_assoc, mul_inv_cancel_left₀ h0]
  rw [add_comm]

/-- **The signs are invariant** under gauge transformations. -/
theorem eq_of_isGaugeEquivalent (hu : ∀ k, IsSignedTurn (σ k) (u k))
    (hv : ∀ k, IsSignedTurn (τ k) (v k)) (hA : IsTurned p u A) (hB : IsTurned p v B)
    (hAB : IsGaugeEquivalent f pairTwist A B) : σ = τ := by
  obtain ⟨g, hg, hgB⟩ := hAB
  funext k
  have hgp : ContDiff ℝ ∞ fun x => g (p k x) :=
    (hg.1.comp (h.isLocalDiffeomorph k).contMDiff).contDiff
  obtain ⟨C, hC⟩ := exists_mul_mul_inv_eq ((hu k).contDiff.differentiable (by simp))
    ((hv k).contDiff.differentiable (by simp)) (hgp.differentiable (by simp)) (hu k).ne_zero
    (hv k).ne_zero fun i x => by
      have h1 := congrFun (congrFun hgB i) (p k x)
      rw [← hA, ← hB, ← h1, ← h.frameDeriv_eq hg.1, gaugeTransform]
      have h2 := ne_zero_of_mem_gaugeGroup hg (p k x)
      simp only [mul_add, mul_assoc, mul_inv_cancel_left₀ h2]
      abel
  have h1 : g (p k (0 + Pi.single 2 1)) = g (p k 0) := congrArg g ((h.eq_iff _ _ _ _).2
    ⟨rfl, Pi.single 2 1, fun i => by fin_cases i <;> simp⟩)
  have h2 : C ≠ 0 := hC 0 ▸ mul_ne_zero (mul_ne_zero ((hu k).ne_zero 0)
    (ne_zero_of_mem_gaugeGroup hg _)) (inv_ne_zero ((hv k).ne_zero 0))
  have h3 := hC (0 + Pi.single 2 1)
  rw [(hu k).add_single, (hv k).add_single, h1] at h3
  have h4 : C + C ≠ 0 := by
    rw [← two_smul ℝ]
    exact smul_ne_zero two_ne_zero h2
  rcases Int.units_eq_one_or (σ k) with h5 | h5 <;>
    rcases Int.units_eq_one_or (τ k) with h6 | h6 <;> rw [h5, h6] at h3 ⊢ <;>
    exact (h4 (neg_eq_iff_add_eq_zero.1 (by simpa [hC 0] using h3))).elim

/-- **Flat connections have no parallel functions.** -/
theorem eq_zero_of_covDeriv (hu : ∀ k, IsSignedTurn (σ k) (u k)) (hA : IsTurned p u A)
    {φ : N → ℍ[ℝ]} (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ) (hre : ∀ y, (φ y).re = 0)
    (hφt : IsTwisted pairTwist φ) (h0 : ∀ i y, covDeriv f A φ i y = 0) : φ = 0 := by
  funext y
  obtain ⟨k, x, rfl⟩ := h.exists_eq y
  have hφp : ContDiff ℝ ∞ fun x => φ (p k x) :=
    (hφ.comp (h.isLocalDiffeomorph k).contMDiff).contDiff
  have hd := (hu k).contDiff.differentiable (by simp)
  obtain ⟨C, hC⟩ := exists_mul_mul_inv_eq hd hd (hφp.differentiable (by simp)) (hu k).ne_zero
    (hu k).ne_zero fun i x => by
      rw [← hA, ← h.frameDeriv_eq hφ]
      have h1 := h0 i (p k x)
      rw [covDeriv, Ring.lie_def] at h1
      rw [eq_neg_of_add_eq_zero_left h1, neg_sub]
  have h1 : C = 0 := hasNoInvariants_pairTwist C (by
    rw [← hC x, re_mul_comm, inv_mul_cancel_left₀ ((hu k).ne_zero x), hre]) fun g => by
      have h2 := hC fun i => x i + halfShift g i
      have h3 := pairTwist_ne_zero g
      rw [← h.smul_eq, hφt, (hu k).add_halfShift_eq, mul_inv_rev, mul_inv_rev, inv_inv] at h2
      nth_rw 2 [← h2]
      rw [← hC x]
      simp only [mul_assoc, inv_mul_cancel_left₀ h3, inv_mul_cancel₀ h3, mul_one]
  have h2 := hC x
  rw [h1, mul_eq_zero, mul_eq_zero, inv_eq_zero] at h2
  exact (h2.resolve_right ((hu k).ne_zero x)).resolve_left ((hu k).ne_zero x)

variable [IsManifold (𝓡 3) ∞ N]

/-- It is flat. -/
theorem curvature_eq_zero (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ)
    (hu : ∀ k, IsSignedTurn (σ k) (u k)) (hA : IsTurned p u A)
    (hA' : IsConnection (𝓡 3) pairTwist A) (i j : Fin 3) (y : N) : curvature he A i j y = 0 := by
  obtain ⟨k, x, rfl⟩ := h.exists_eq y
  rw [← curvature_eq_of_mfderiv he isLocalFrameOn_stdFrame (h.isLocalDiffeomorph k).contMDiff
    (h.mfderiv_eq k) fun i => ((hA' i).1 _).mdifferentiableAt (by simp)]
  have h1 : (fun i x => A i (p k x)) = gaugeTransform stdFrame (u k) 0 := by
    funext i x
    rw [hA, gaugeTransform, Pi.zero_apply, Pi.zero_apply, mul_zero, zero_mul, zero_add,
      frameDeriv_stdFrame_apply]
  rw [h1, curvature_gaugeTransform isLocalFrameOn_stdFrame (hu k).contDiff.contMDiff (hu k).ne_zero
    (A := 0) fun _ => contMDiff_const, curvature_zero, mul_zero, zero_mul]

/-- **Flat connections have turns.** -/
theorem exists_isTurned_of_curvature_eq_zero
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ)
    (hA : IsConnection (𝓡 3) pairTwist A) (hF : ∀ i j y, curvature he A i j y = 0) :
    ∃ (σ : κ → ℤˣ) (u : κ → (Fin 3 → ℝ) → ℍ[ℝ]), (∀ k, IsSignedTurn (σ k) (u k)) ∧
      IsTurned p u A := by
  have key : ∀ k, ∃ (σ : ℤˣ) (u : (Fin 3 → ℝ) → ℍ[ℝ]), IsSignedTurn σ u ∧ ∀ i x,
      A i (p k x) = (u x)⁻¹ * fderiv ℝ u x (Pi.single i 1) := fun k => by
    have hp := (h.isLocalDiffeomorph k).contMDiff
    have ht := h.isTwist
    let g (j : Fin 2) : Fin 2 → ℤˣ := Pi.mulSingle j (-1)
    have hk : IsOddMap (𝓡 3) pairTwist (p k) (fun j => halfShift (g j)) g :=
      ⟨hp, fun j y => (h.smul_eq (g j) k y).symm, isUnitPair_pairTwist.anticommute⟩
    obtain ⟨v, hv, hvg⟩ := hk.exists_isFrameAlong ht hA hF
    have hv0 : ∀ x, v x ≠ 0 := fun x => norm_ne_zero_iff.1 (by simp [hv.norm_eq_one])
    obtain ⟨τ, hτ⟩ : ∃ τ : ℤˣ, ∀ x, v (x + Pi.single 2 1) = (τ : ℤ) • v x := by
      have h1 : p k ∘ (fun x => x + Pi.single 2 1) = p k := funext fun x => (h.eq_iff _ _ _ _).2
        ⟨rfl, Pi.single 2 1, fun i => by fin_cases i <;> simp⟩
      have h2 : IsFrameAlong (.id ℝ _) (formPullback he (p k) A) univ
          (v ∘ fun x => x + Pi.single 2 1) :=
        hv.comp isOpen_univ isOpen_univ (contDiff_id.add contDiff_const).contDiffOn
          (mapsTo_univ _ _) fun x _ => by
            have h2 := formPullback_comp (he := he) (A := A) (p := p k)
              (φ := fun x => x + Pi.single 2 1) (y := x) ((hp _).mdifferentiableAt (by simp))
              (differentiableAt_id.add_const _)
            rwa [h1] at h2
      have h3 : IsConnectionOn (formPullback he (p k) A) univ :=
        ⟨contDiffOn_formPullback isOpen_univ hp.contMDiffOn fun i => (hA i).1,
          fun x v _ => re_formPullback (fun i => (hA i).2.1) v⟩
      rcases hv.eq_or_eq_neg h3 h2 isUnitPair_pairTwist hvg fun j x => by
        show v (x + halfShift (g j) + Pi.single 2 1) * _ = _
        rw [add_right_comm]
        exact hvg j _ with h4 | h4
      · exact ⟨1, fun x => by simpa using congrFun h4 x⟩
      · exact ⟨-1, fun x => by simpa using congrFun h4 x⟩
    have hu : IsSignedTurn τ v := by
      refine ⟨contDiffOn_univ.1 hv.contDiffOn, fun x => hv.norm_eq_one x (mem_univ x),
        fun a x => hk.mul_eq_of_apply_add ht hvg (h.smul_eq a k x).symm
          ⟨fun j => if a j = 1 then 0 else 1, ?_⟩, hτ⟩
      funext i
      by_cases h1 : a 0 = 1 <;> by_cases h2 : a 1 = 1 <;> fin_cases i <;>
        simp [halfShift, g, h1, h2, Fin.sum_univ_two]
    refine ⟨τ, _, hu.inv, fun i x => ?_⟩
    have h2 : formPullback he (p k) A x (stdFrame i x) = A i (p k x) :=
      (congrArg (fun z => Manifold.ofFrame he A (p k x) ![z]) (h.mfderiv_eq k x i)).trans
        (Manifold.ofFrame_apply_frame he A i (p k x))
    have h3 : fderiv ℝ v x (Pi.single i 1) = -(A i (p k x) * v x) := by
      rw [← h2, ← frameDeriv_stdFrame_apply]
      exact (DFunLike.congr_fun (mfderiv_eq_fderiv (f := v)) _).trans
        (hv.fderiv_eq x _ (mem_univ x))
    rw [fderiv_inv_apply (hu.contDiff.differentiable (by simp) x) (hv0 x), h3, inv_inv]
    simp [mul_assoc, hv0 x]
  choose σ u hu hA using key
  exact ⟨σ, u, hu, hA⟩

/-- The fields commute. -/
theorem structureFunction_eq_zero (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ)
    (i j l : Fin 3) (y : N) : structureFunction he i j l y = 0 := by
  obtain ⟨k, x, rfl⟩ := h.exists_eq y
  rw [← structureFunction_eq_of_mfderiv he isLocalFrameOn_stdFrame
    ((h.isLocalDiffeomorph k).contMDiff x) (.of_forall (h.mfderiv_eq k)), structureFunction,
    mlieBracket_stdFrame, map_zero]

variable [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N]

/-- **Flat connections are regular.** -/
theorem isRegular (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ)
    (hu : ∀ k, IsSignedTurn (σ k) (u k)) (hA : IsTurned p u A)
    (hA' : IsConnection (𝓡 3) pairTwist A) : (0 : SliceTerm he pairTwist).IsRegular A := by
  obtain ⟨o, e, rfl⟩ := exists_orientedFrame he
  have key : ∀ {φ : N → ℍ[ℝ]} {b : Fin 3 → N → ℍ[ℝ]}, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ →
      (∀ y, (φ y).re = 0) → IsTwisted pairTwist φ → IsConnection (𝓡 3) pairTwist b →
      (∀ i y, covExtDeriv he A b (i + 1) (i + 2) y = covDeriv e.toFun A φ i y) → φ = 0 :=
    fun hφ hre hφt hb hbφ => h.eq_zero_of_covDeriv hu hA hφ hre hφt
      (SliceTerm.covDeriv_eq_zero (P := 0) h.isTwist hA'
        (fun y i => h.curvature_eq_zero he hu hA hA' _ _ y) (fun _ _ => rfl) hφ hre hφt hb
          fun i y => (add_zero _).trans (hbφ i y))
  set D : Fin 3 → (N → ℍ[ℝ]) → N → ℍ[ℝ] := fun i φ => covDeriv e.toFun A φ i
  have hD : ∀ (b : Fin 3 → N → ℍ[ℝ]) i l y, covExtDeriv he A b i l y = D i (b l) y - D l (b i) y :=
    fun b i l y => by
      simp only [D, covExtDeriv, extDeriv, covDeriv, h.structureFunction_eq_zero, zero_smul,
        Finset.sum_const_zero]
      abel
  intro φ a hφ hre hφt ha hdiv hcurl
  have h0 : φ = 0 := key hφ hre hφt ha fun i y => (add_zero _).symm.trans (hcurl i y)
  have hD0 : ∀ i y, D i 0 y = 0 := fun i y => by
    have h1 : frameDeriv e.toFun i (0 : N → ℍ[ℝ]) y = 0 := frameDeriv_fun_const ..
    simp [D, covDeriv, h1, Ring.lie_def]
  have hneg : ∀ i j y, D i (-a j) y = -D i (a j) y := fun i j y => covDeriv_neg (ha j).1 i y
  have h1 : ∀ y, D 0 (a 0) y + D 1 (a 1) y + D 2 (a 2) y = 0 := fun y => by
    have h2 := hdiv y
    simpa only [covDivergence, D, covDeriv, frameDivergence, h.structureFunction_eq_zero,
      Finset.sum_const_zero, zero_smul, add_zero, Fin.sum_univ_three] using h2
  have h2 : ∀ i y, D (i + 1) (a (i + 2)) y = D (i + 2) (a (i + 1)) y := fun i y => by
    rw [← sub_eq_zero, ← hD, ← hD0 i y, ← h0]
    exact (add_zero _).symm.trans (hcurl i y)
  have h3 : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (-a i) ∧ (∀ y, ((-a i) y).re = 0) ∧
      IsTwisted pairTwist (-a i) := fun i => ⟨(ha i).1.neg, fun y => by simp [(ha i).2.1 y],
        fun g y => by simp [(ha i).2.2 g y]⟩
  have h4 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (0 : N → ℍ[ℝ]) ∧ (∀ y, ((0 : N → ℍ[ℝ]) y).re = 0) ∧
      IsTwisted pairTwist (0 : N → ℍ[ℝ]) := ⟨contMDiff_const, fun y => rfl, fun g y => by simp⟩
  have h5 : ∀ y, D 0 (a 0) y = -D 1 (a 1) y - D 2 (a 2) y := fun y => by
    rw [← sub_eq_zero, ← h1 y]
    abel
  have h6 : ∀ y, D 1 (a 2) y = D 2 (a 1) y ∧ D 2 (a 0) y = D 0 (a 2) y ∧
    D 0 (a 1) y = D 1 (a 0) y := fun y => ⟨h2 0 y, h2 1 y, h2 2 y⟩
  have key' : ∀ {j : Fin 3} {b : Fin 3 → N → ℍ[ℝ]}, IsConnection (𝓡 3) pairTwist b →
      (∀ y, D 1 (b 2) y - D 2 (b 1) y = D 0 (a j) y ∧ D 2 (b 0) y - D 0 (b 2) y = D 1 (a j) y ∧
        D 0 (b 1) y - D 1 (b 0) y = D 2 (a j) y) → a j = 0 := fun {j b} hb hba =>
    key (ha j).1 (ha j).2.1 (ha j).2.2 hb fun i y => by
      rw [hD]
      fin_cases i
      exacts [(hba y).1, (hba y).2.1, (hba y).2.2]
  refine ⟨h0, funext fun j => ?_⟩
  fin_cases j
  · refine key' (b := ![0, a 2, -a 1]) (fun i => ?_) fun y => ?_
    · fin_cases i
      exacts [h4, ha 2, h3 1]
    · simp [hneg, hD0, h5, (h6 y).2]
  · refine key' (b := ![-a 2, 0, a 0]) (fun i => ?_) fun y => ?_
    · fin_cases i
      exacts [h3 2, h4, ha 0]
    · simp [hneg, hD0, h5, h6 y]
      abel
  · refine key' (b := ![a 1, -a 0, 0]) (fun i => ?_) fun y => ?_
    · fin_cases i
      exacts [ha 1, h3 0, h4]
    · simp [hneg, hD0, h5, h6 y]

omit h in
/-- **The Chern-Simons function** has even values at the flat connections. -/
theorem exists_chernSimons_eq {o : Manifold.Orientation (𝓡 3) N} {e : OrientedFrame o}
    (h : IsHalfTorusUnion p e.toFun) (hu : ∀ k, IsSignedTurn (σ k) (u k)) (hA : IsTurned p u A)
    (hA' : IsConnection (𝓡 3) pairTwist A) : ∃ n : ℤ, chernSimons e A = 2 * n := by
  have hu' := fun k => (hu k).inv
  obtain ⟨B, hB', hB⟩ := h.exists_isTurned hu'
  have h1 : chernSimons e B = -chernSimons e A := by
    have hF : ∀ {u : κ → (Fin 3 → ℝ) → ℍ[ℝ]} {A : Fin 3 → N → ℍ[ℝ]},
        (∀ k, IsSignedTurn (σ k) (u k)) → IsTurned p u A → IsConnection (𝓡 3) pairTwist A →
          starCurvature e A = 0 := fun hu hA hA' =>
      funext fun i => funext fun y => h.curvature_eq_zero e.isFrame hu hA hA' _ _ y
    rw [chernSimons, chernSimons, hF hu' hB hB', hF hu hA hA', ← mul_neg]
    congr 1
    rw [l2Inner, l2Inner, ← integral_neg]
    refine integral_congr_ae (.of_forall fun y => ?_)
    dsimp only
    obtain ⟨k, x, rfl⟩ := h.exists_eq y
    have h1 : ∀ i, B i (p k x) = -((u k x)⁻¹⁻¹ * A i (p k x) * (u k x)⁻¹) := fun i => by
      rw [hB, hA, fderiv_inv_apply ((hu k).contDiff.differentiable (by simp) x) ((hu k).ne_zero x),
        mul_neg, mul_assoc ((u k x)⁻¹⁻¹)]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    set w := (u k x)⁻¹
    have hw : w ≠ 0 := inv_ne_zero ((hu k).ne_zero x)
    have h2 : ⁅B (i + 1) (p k x), B (i + 2) (p k x)⁆ =
        w⁻¹ * ⁅A (i + 1) (p k x), A (i + 2) (p k x)⁆ * w := by
      simp only [h1, Ring.lie_def, neg_mul_neg, mul_sub, sub_mul, mul_assoc,
        mul_inv_cancel_left₀ hw]
    show inner ℝ (B i (p k x)) (0 - (1 / 3 : ℝ) • ⁅B (i + 1) (p k x), B (i + 2) (p k x)⁆) =
      -inner ℝ (A i (p k x)) (0 - (1 / 3 : ℝ) • ⁅A (i + 1) (p k x), A (i + 2) (p k x)⁆)
    rw [h1, h2, zero_sub, zero_sub, inner_neg_neg, inner_neg_right, neg_neg, inner_smul_right,
      inner_smul_right, inner_conj ((hu' k).norm_eq_one x)]
  obtain ⟨g, hg, rfl⟩ := h.isGaugeEquivalent hu hu' hA hB
  obtain ⟨n, hn⟩ := exists_chernSimons_gaugeTransform_eq h.isTwist hA' hg
  refine ⟨-n, ?_⟩
  have h2 : (Nat.card (Fin 2 → ℤˣ) : ℝ) = 4 := by simp
  rw [h1, h2] at hn
  push_cast
  linarith

end IsHalfTorusUnion

/-! ### The slices of the product of a torus and the plane -/

/-- The torus with half translations. -/
theorem isHalfTorusUnion_halfTorus :
    IsHalfTorusUnion (fun _ : Unit => HalfTorus.mk) HalfTorus.frame where
  isLocalDiffeomorph _ x :=
    ((EuclideanSpace.equiv (Fin 3) ℝ).symm.toDiffeomorph.isLocalDiffeomorph x).comp (𝓡 3)
      (FlatTorus 3) (Manifold.FlatTorus.isLocalDiffeomorph_proj ∞ _)
  exists_eq y := ⟨(), y.exists_mk_eq⟩
  eq_iff _ _ x x' := (Sheets.isOpenEmbedding_mk ()).injective.eq_iff.symm.trans
    (isTorusUnion_sheets.eq_iff () () x x')
  mfderiv_eq _ x i := by
    have h1 : HasMFDerivAt (𝓡 3) (𝓡 3) FlatTorus.proj (WithLp.toLp 2 x)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) := by
      rw [← Manifold.FlatTorus.mfderiv_proj]
      exact ((Manifold.FlatTorus.contMDiff_proj ∞ _).mdifferentiableAt (by simp)).hasMFDerivAt
    have h2 := h1.comp x
      (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.hasMFDerivAt
    exact (DFunLike.congr_fun h2.mfderiv (stdFrame i x)).trans
      (congrArg (EuclideanSpace.equiv (Fin 3) ℝ).symm (one_smul ℝ (Pi.single i 1 : Fin 3 → ℝ)))
  smul_eq g _ x := HalfTorus.smul_mk g x

variable {k : ℕ}

/-- The inclusion of a torus. -/
theorem isFrameEmbedding_mk (ζ : rootsOfUnity k ℂ) :
    IsFrameEmbedding (𝓡 3) (𝓡 3) (Fin 2 → ℤˣ) HalfTorus.frame (slicesFrame k) (Sheets.mk ζ) where
  isLocalDiffeomorph y := IsLocalDiffeomorphAt.of_comp_left (q := Sheets.proj)
    (Sheets.isOpenEmbedding_mk ζ).continuous.continuousAt (Sheets.isLocalDiffeomorph_proj _)
    ((Diffeomorph.refl (𝓡 3) HalfTorus ∞).isLocalDiffeomorph y)
  injective := (Sheets.isOpenEmbedding_mk ζ).injective
  map_smul _ _ := rfl
  mfderiv_eq i y := by
    have h1 : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (Sheets.proj : HalfTori k → HalfTorus) :=
      Sheets.isLocalDiffeomorph_proj
    refine ((h1 _).mfderivToContinuousLinearEquiv (by simp)).injective ?_
    refine (mfderiv_comp_apply y ((h1 _).mdifferentiableAt (by simp))
      ((Sheets.contMDiff_mk (n := ∞) ζ y).mdifferentiableAt (by simp)) _).symm.trans ?_
    refine Eq.trans ?_ (mfderiv_mpullback h1 (HalfTorus.frame i) (Sheets.mk ζ y)).symm
    exact DFunLike.congr_fun (mfderiv_id (I := 𝓡 3) (x := y)) _

/-- The copies of the torus. -/
theorem isHalfTorusUnion_halfTori :
    IsHalfTorusUnion (fun ζ x => Sheets.mk ζ (HalfTorus.mk x)) (slicesFrame k) where
  toIsTorusUnion := isTorusUnion_sheets
  mfderiv_eq ζ x i := by
    have h1 := isFrameEmbedding_mk ζ
    refine (mfderiv_comp_apply x ((h1.isLocalDiffeomorph _).mdifferentiableAt (by simp))
      ((isHalfTorusUnion_halfTorus.isLocalDiffeomorph () x).mdifferentiableAt (by simp)) _).trans ?_
    rw [isHalfTorusUnion_halfTorus.mfderiv_eq ()]
    exact h1.mfderiv_eq i _
  smul_eq g ζ x := congrArg (Sheets.mk ζ) (HalfTorus.smul_mk g x)

end FurtherProofs.PropertyP
