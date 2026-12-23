/-
The extended Hessian at the connection of a half turn.
-/
import Canon.Lemmas.InstantonFloer.UnitQuaternion
import Canon.Lemmas.FurtherProofs.Orbifold.Hessian.Automorphism
import Canon.Lemmas.FurtherProofs.Orbifold.Hessian.Perturbed
import Canon.Lemmas.FurtherProofs.SplitCircles.HolonomyDerivative
import Canon.Lemmas.FurtherProofs.SplitCircles.TurnedConnection

/-!
# The extended Hessian at the connection of a half turn

Let the Chern-Simons function be perturbed by the holonomies through the discs of split
coordinates.  A half turn of the bundle carries the extended Hessian at its connection to one at the
connection of the coordinates, where the weights of the discs with holonomy `- 1` have the other
sign.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsSplit.hessian_zero_eq`: the Hessian at the connection
  of the coordinates.
* `FurtherProofs.Orbifold.QuaternionBundle.IsHalfTurn.exists_involution`: the Hessian at the
  connection of a half turn.
-/

open scoped Manifold Quaternion
open Set Manifold MeasureTheory NormedSpace

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace SplitCircles SingularInstanton
open RegularPart (val)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {T : MetricFrame I X 3} {F : QuaternionBundle T} {K : Set ℝ} {r R : ℝ}
  {q : ℝ × ℝ × ℝ → RegularPart I X} {U : ℝ × ℝ × ℝ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {a : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {ψ : ℝ × ℝ → ℝ}

section Zero

variable [I.Boundaryless] [CompactSpace X] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X]
  [BorelSpace X] (hK : IsRow K r R) (h : F.IsSplit (discs K r) q U) {S S' : SliceTerm F}
  (hS : S.IsDiscTerm q U ψ) (hψD : tsupport ψ ⊆ discs K r)
include hK h hS hψD

/-- The derivative of the holonomies at the connection of the coordinates. -/
theorem IsSplit.pullArea_deriv_zero (ha : F.IsConnection a) {t : ℝ} (ht : t ∈ Ioo 0 (2 * Real.pi))
    (x : ℝ × ℝ) : T.onRegular.pullArea q U (S.deriv 0 a ∘ val) (t, x) (0, 1, 0) (0, 0, 1) =
      ψ x • ∫ s in 0..2 * Real.pi, T.onRegular.pullForm q U (a ∘ val) (s, x) (1, 0) := by
  have h1 (s : ℝ) : angleTransport (T.onRegular.pullForm q U
      ((0 : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) ∘ val)) x s = 1 :=
    (congrArg (angleTransport · x s) (T.onRegular.pullForm_zero q U)).trans
      (angleTransport_zero x s)
  refine ((h.pullArea_deriv hK hS hψD isConnection_zero ha ht x).2 fun _ => ?_).trans ?_
  · rw [h1]
    rfl
  · simp only [h1, star_one, one_mul, mul_one]

/-- **The extended Hessian at the connection of the coordinates** is determined by the weight. -/
theorem IsSplit.hessian_zero_eq (hS' : S'.IsDiscTerm q U ψ) :
    S.hessian (isConnection_zero (F := F)) = S'.hessian isConnection_zero := by
  refine congrArg (F.hessian _ + ·) (LinearMap.ext fun u => DFunLike.ext _ _ fun x =>
    Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext rfl (congrFun (h.eq_of_pullArea_eq
      (isOpen_discs K r) (fun _ _ => hK.add_mem_discs_iff)
      (SliceTerm.isConnection_deriv isConnection_zero (isConnection_snd u))
      (SliceTerm.isConnection_deriv isConnection_zero (isConnection_snd u)) fun p hp =>
        ⟨fun v => ?_, ?_⟩) x))))
  · exact ((h.pullArea_deriv hK hS hψD isConnection_zero (isConnection_snd u) hp.1 p.2).1 v).trans
      ((h.pullArea_deriv hK hS' hψD isConnection_zero (isConnection_snd u) hp.1 p.2).1 v).symm
  · exact (h.pullArea_deriv_zero hK hS hψD (isConnection_snd u) hp.1 p.2).trans
      (h.pullArea_deriv_zero hK hS' hψD (isConnection_snd u) hp.1 p.2).symm

end Zero

namespace IsHalfTurn

variable {e : ℍ[ℝ]} {χ : ℝ × ℝ → ℝ} {V : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {b : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hV : F.IsHalfTurn q U e χ V b)
  (hχ : IsTurnWeight (discs K r) e χ)

/-- The unit of a half turn. -/
private def unit (e : ℍ[ℝ]) (χ : ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℍ[ℝ] :=
  unitI * exp (turnAngle χ p • e)

include hχ in
private theorem norm_unit (p : ℝ × ℝ × ℝ) : ‖unit e χ p‖ = 1 := by
  have h1 : ‖unitI‖ = 1 := norm_imUnit 0
  simp [unit, h1, Quaternion.norm_exp, hχ.re_eq_zero]

include hV hχ

private theorem apply_eq_unit {p : ℝ × ℝ × ℝ} (hp : p ∈ slab) (a : ℍ[ℝ]) :
    U p (V (val (q p)) a) = unit e χ p * U p a * star (unit e χ p) := by
  rw [unit, hχ.exp_smul]
  exact hV.apply_eq hp a

/-- One-forms after the half turn. -/
private theorem pullForm_map {p : ℝ × ℝ × ℝ} (hp : p ∈ slab) (v : ℝ × ℝ × ℝ) :
    T.onRegular.pullForm q U ((fun x => WithLp.toLp 2 fun i => V x (a x i)) ∘ val) p v =
      unit e χ p * T.onRegular.pullForm q U (a ∘ val) p v * star (unit e χ p) := by
  refine Eq.trans (congrArg (U p) ?_) (hV.apply_eq_unit hχ hp _)
  refine (T.onRegular.value_apply _ _ _).trans (Eq.trans ?_
    (congrArg (V (val (q p))) (T.onRegular.value_apply _ _ _)).symm)
  simp only [map_sum, map_smul]
  rfl

/-- Two-forms after the half turn. -/
private theorem pullArea_map {p : ℝ × ℝ × ℝ} (hp : p ∈ slab) (v w : ℝ × ℝ × ℝ) :
    T.onRegular.pullArea q U ((fun x => WithLp.toLp 2 fun i => V x (a x i)) ∘ val) p v w =
      unit e χ p * T.onRegular.pullArea q U (a ∘ val) p v w * star (unit e χ p) := by
  refine Eq.trans (congrArg (U p) ?_) (hV.apply_eq_unit hχ hp _)
  simp only [map_sum, map_smul]
  rfl

variable [I.Boundaryless] [CompactSpace X] (hK : IsRow K r R) (h : F.IsSplit (discs K r) q U)
include hK h

/-- The unit is parallel along the loops through the discs. -/
private theorem angleTransport_mul_unit {x : ℝ × ℝ} (hx : x ∈ discs K r) {t : ℝ}
    (ht : t ∈ Icc 0 (2 * Real.pi)) : angleTransport (T.onRegular.pullForm q U (b ∘ val)) x t *
      unit e χ (0, x) = unit e χ (t, x) := by
  let : NormedAlgebra ℚ ℍ[ℝ] := .restrictScalars ℚ ℝ _
  have h0 : e.imI = 0 := by rcases hχ.eq_or_eq with rfl | rfl <;> rfl
  have h1 (φ : ℝ) : exp (φ • e) * unitI = unitI * exp (-φ • e) := by
    rw [hχ.exp_smul, hχ.exp_smul]
    ext <;> simp [h0, hχ.re_eq_zero]
  rw [hV.angleTransport_eq hχ h (isOpen_discs K r) (fun _ _ => hK.add_mem_discs_iff) hx ht, unit,
    unit, ← mul_assoc, h1, mul_assoc, ← exp_add_of_commute
      ((Commute.refl e).smul_left _ |>.smul_right _), ← add_smul]
  congr 3
  ring

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X] {S S' : SliceTerm F}
  (hS : S.IsDiscTerm q U ψ) (hψD : tsupport ψ ⊆ discs K r)
include hS hψD

/-- The derivative of the holonomies at the connection of the half turn. -/
private theorem pullArea_deriv (ha : F.IsConnection fun x => WithLp.toLp 2 fun i => V x (a x i))
    {t : ℝ} (ht : t ∈ Ioo 0 (2 * Real.pi)) (x : ℝ × ℝ) :
    T.onRegular.pullArea q U (S.deriv b (fun x => WithLp.toLp 2 fun i => V x (a x i)) ∘ val) (t, x)
      (0, 1, 0) (0, 0, 1) = unit e χ (t, x) * ((Real.cos (Real.pi * χ x) * ψ x) •
        ∫ s in 0..2 * Real.pi, T.onRegular.pullForm q U (a ∘ val) (s, x) (1, 0)) *
          star (unit e χ (t, x)) := by
  have hD := isOpen_discs K r
  have hD' (y z : ℝ) := hK.add_mem_discs_iff (y := y) (z := z)
  refine ((h.pullArea_deriv hK hS hψD hV.isConnection ha ht x).2 fun hx => ?_).trans ?_
  · rw [hV.angleTransport_two_pi hχ h hD hD' hx, Quaternion.im_coe]
  by_cases hx : x ∈ discs K r
  swap
  · simp [image_eq_zero_of_notMem_tsupport fun hx' => hx (hψD hx')]
  set u := angleTransport (T.onRegular.pullForm q U (b ∘ val)) x
  have hu {s : ℝ} (hs : s ∈ Icc 0 (2 * Real.pi)) : u s * unit e χ (0, x) = unit e χ (s, x) :=
    hV.angleTransport_mul_unit hχ hK h hx hs
  have hu1 {s : ℝ} (hs : s ∈ Icc 0 (2 * Real.pi)) : star (u s) * u s = 1 := by
    refine star_mul_of_norm_eq_one
      ((congrArg norm (hV.angleTransport_eq hχ h hD hD' hx hs)).trans ?_)
    simp [Quaternion.norm_exp, hχ.re_eq_zero]
  have h1 : ∫ s in 0..2 * Real.pi, star (u s) * T.onRegular.pullForm q U
      ((fun x => WithLp.toLp 2 fun i => V x (a x i)) ∘ val) (s, x) (1, 0) * u s =
        unit e χ (0, x) * (∫ s in 0..2 * Real.pi, T.onRegular.pullForm q U (a ∘ val) (s, x)
          (1, 0)) * star (unit e χ (0, x)) := by
    have h2 := norm_unit hχ (0, x)
    have h3 := conjEquiv_apply (e := star (unit e χ (0, x)))
      (by rw [star_star, mul_star_of_norm_eq_one h2])
      (by rw [star_star, star_mul_of_norm_eq_one h2])
    simp only [star_star] at h3
    rw [← h3, intervalIntegral.integral_of_le Real.two_pi_pos.le,
      intervalIntegral.integral_of_le Real.two_pi_pos.le, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo, ← ContinuousLinearEquiv.integral_comp_comm]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    have h2 : star (u s) * unit e χ (s, x) = unit e χ (0, x) := by
      rw [← hu (Ioo_subset_Icc_self hs), ← mul_assoc, hu1 (Ioo_subset_Icc_self hs), one_mul]
    dsimp only
    rw [hV.pullForm_map hχ ⟨hs, mem_univ x⟩, h3, ← h2]
    simp only [star_mul, star_star, mul_assoc]
  have h2 : u (2 * Real.pi) = (Real.cos (Real.pi * χ x) : ℍ[ℝ]) :=
    hV.angleTransport_two_pi hχ h hD hD' hx
  rw [h1, h2, ← hu (Ioo_subset_Icc_self ht), Quaternion.coe_mul_eq_smul, star_mul]
  simp only [mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm]

/-- **The involution of a half turn** carries an extended Hessian at the connection of the
coordinates to that at its connection. -/
theorem exists_involution (hS' : S'.IsDiscTerm q U fun x => Real.cos (Real.pi * χ x) * ψ x) :
    ∃ Φ : SmoothSection F.imaginaryPairs ≃ₗᵢ[ℝ] SmoothSection F.imaginaryPairs,
      (∀ u, Φ (Φ u) = u) ∧
        ∀ u, Φ (S'.hessian isConnection_zero u) = S.hessian hV.isConnection (Φ u) := by
  obtain ⟨Φ, hΦ, hΦ'⟩ := hV.isBundleMap.exists_isometry
  have hV' (x : X) (a : ℍ[ℝ]) : (V x).symm a = V x a :=
    (V x).injective (by rw [(V x).apply_symm_apply, hV.apply_apply])
  simp only [hV'] at hΦ
  have h1 (u v : SmoothSection F.imaginaryPairs) (h1 : ∀ x, (u x).1.fst = (v x).1.fst)
      (h2 : ∀ x i, (u x).1.snd i = (v x).1.snd i) : u = v :=
    DFunLike.ext _ _ fun x => Subtype.ext <| WithLp.ofLp_injective 2 <|
      Prod.ext (h1 x) (PiLp.ext (h2 x))
  refine ⟨Φ, fun u => h1 _ _ (fun x => ?_) fun x i => ?_, fun u => ?_⟩
  · rw [(hΦ _ x).1, (hΦ _ x).1, hV.apply_apply]
  · rw [(hΦ _ x).2, (hΦ _ x).2, hV.apply_apply]
  rw [SliceTerm.hessian, LinearMap.add_apply, map_add, hΦ' hV.isConnection]
  refine congrArg (F.hessian hV.isConnection.1 (Φ u) + ·)
    (h1 _ (S.hessianTerm hV.isConnection (Φ u)) (fun x => ?_) fun x i => ?_)
  · rw [(hΦ _ x).1, SliceTerm.hessianTerm_fst, SliceTerm.hessianTerm_fst, map_zero]
  have h2 (w : SmoothSection F.imaginaryPairs) : (fun x => (Φ w x).1.snd) =
      fun x => WithLp.toLp 2 fun i => V x ((w x).1.snd i) :=
    funext fun x => PiLp.ext (hΦ w x).2
  have h3 := isConnection_snd (Φ u)
  have h4 := isConnection_snd (Φ (S'.hessianTerm isConnection_zero u))
  have h5 := isConnection_snd u
  have hψD' : tsupport (fun x => Real.cos (Real.pi * χ x) * ψ x) ⊆ discs K r :=
    tsupport_mul_subset_right.trans hψD
  refine congrArg (· i) (congrFun (h.eq_of_pullArea_eq (isOpen_discs K r)
    (fun _ _ => hK.add_mem_discs_iff) h4 (SliceTerm.isConnection_deriv hV.isConnection h3)
    fun p hp => ⟨fun v => ?_, ?_⟩) x)
  · refine Eq.trans ?_ ((h.pullArea_deriv hK hS hψD hV.isConnection h3 hp.1 p.2).1 v).symm
    rw [h2, hV.pullArea_map hχ hp]
    exact (congrArg (unit e χ p * · * star (unit e χ p)) ((h.pullArea_deriv hK hS' hψD'
      isConnection_zero h5 hp.1 p.2).1 v)).trans (by rw [mul_zero, zero_mul])
  · rw [h2] at h3
    rw [h2, h2, hV.pullArea_map hχ hp]
    exact (congrArg (unit e χ p * · * star (unit e χ p)) (h.pullArea_deriv_zero hK hS' hψD' h5
      hp.1 p.2)).trans (hV.pullArea_deriv hχ hK h hS hψD h3 hp.1 p.2).symm

end IsHalfTurn

end FurtherProofs.Orbifold.QuaternionBundle
