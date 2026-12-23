/-
Automorphisms of a bundle which keep the class of an irreducible connection.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Automorphisms
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Conjugation
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.InnerMap
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.Unique
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.InnerOver
import Canon.Lemmas.FurtherProofs.Orbifold.TurnedEnds.Conjugations
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Part

/-!
# Automorphisms which keep the class of a connection

An automorphism of a bundle over a three-orbifold is a gauge transformation over a region.  If it
keeps the class of a connection which is irreducible over the region, then it is a gauge
transformation everywhere: with the one which carries the connection back it is a parallel
automorphism, which is the identity over the region.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.IsTurn.isInner_of_isGaugeEquivalent`
-/

open scoped Manifold Quaternion
open Set
open FurtherProofs.InstantonKnot (formMap formMap_one_apply)

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {X : Type*} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X] [T2Space X]
  {T : MetricFrame (𝓡 3) X 3} {F : QuaternionBundle T} {U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {b : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {R : Set X}

/-- **An automorphism which keeps the class** of a connection is a gauge transformation, if it is
one over a region where the connection is irreducible. -/
theorem IsTurn.isInner_of_isGaugeEquivalent [ConnectedSpace X] (h : F.IsTurn F U b) (hR : IsOpen R)
    (hR0 : R.Nonempty) (hU : U ∈ F.innerOver R) {a : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (ha : F.IsConnection a) (hirr : F.IsIrreducibleOver R a)
    (he : F.IsGaugeEquivalent (h.carry a) a) : h.IsInner := by
  obtain ⟨-, u, hu⟩ := hU
  obtain ⟨v, hv, hva⟩ := he
  have h0 := ne_zero_of_mem_gaugeGroup hv
  choose V hV using fun y => exists_forall_eq_mul_mul_inv (hv.2 y)
  have hV' (y : X) (q : ℍ[ℝ]) : (V y).symm q = (v y)⁻¹ * q * v y :=
    (V y).symm_apply_eq.2 (by simp [hV, mul_assoc, h0])
  -- the automorphism with the gauge transformation keeps the connection
  set D : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] := fun y => (V y).trans (U y)
  have h1 := (isBundleMap_of_mem_gaugeGroup hv hV').trans h.isBundleMap
  simp only [OpenPartialHomeomorph.refl_trans, mul_one] at h1
  have h2 (y : X) : formMap 1 ((D y).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a y) +
      (F.gaugeTransform v 0 y + formMap 1 (V y).symm (b y)) = a y := by
    refine Eq.trans (PiLp.ext fun i => ?_) (congrFun hva y)
    have h4 : (D y).symm (a y i) = (v y)⁻¹ * (U y).symm (a y i) * v y := hV' y _
    rw [PiLp.add_apply, PiLp.add_apply, formMap_one_apply, formMap_one_apply, h4, hV',
      gaugeTransform_apply, gaugeTransform_apply, h.carry_apply, PiLp.add_apply, formMap_one_apply]
    simp only [Pi.zero_apply, PiLp.zero_apply, mul_zero, zero_mul, zero_add, mul_add, add_mul]
    abel
  -- the product of the gauge transformations is real over the region
  have hu0 {x} (hx : x ∈ R) : u x ≠ 0 := norm_ne_zero_iff.1 (by simp [(hu x hx).2.1])
  have him : ∀ x ∈ R, (u x * v x).im = 0 := hirr _ fun x hx => by
    have hs := isSmoothAt_mul (hu x hx).1 (hv.1.isSmoothAt x)
    refine ⟨F.isParallel_im.isSmoothAt hs, by simp, PiLp.ext fun i => ?_⟩
    have h3 : h.carry a x = F.gaugeTransform u a x := h.carry_eq_gaugeTransform (by
      filter_upwards [hR.mem_nhds hx] with y hy using hu y hy)
    have h4 := congrArg (fun w : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => u x * (v x * w i)) (congrFun hva x)
    simp only [gaugeTransform_apply, h3, mul_add, add_mul, mul_assoc, mul_inv_cancel_left₀ (h0 x),
      mul_inv_cancel_left₀ (hu0 hx)] at h4
    rw [covForm_im hs.isDiffAt, covForm_apply, Ring.lie_def,
      deriv_mul (hu x hx).1.isDiffAt (hv.1.isDiffAt x)]
    have h5 : F.deriv i u x * v x + u x * F.deriv i v x + (a x i * (u x * v x) -
        u x * v x * a x i) = 0 := by
      rw [mul_assoc (u x), ← h4]
      abel
    rw [h5]
    rfl
  obtain ⟨x₀, hx₀⟩ := hR0
  have hD : {x | D x = .refl ℝ ℍ[ℝ]} = univ := (h1.isClopen_eq_refl ha h2).eq_univ
    ⟨x₀, LinearIsometryEquiv.ext fun q => by
      have h3 := (u x₀ * v x₀).re_add_im
      rw [him x₀ hx₀, add_zero] at h3
      show U x₀ (V x₀ q) = q
      have h4 : u x₀ * (v x₀ * q * (v x₀)⁻¹) * (u x₀)⁻¹ = u x₀ * v x₀ * q * (u x₀ * v x₀)⁻¹ := by
        simp only [mul_inv_rev, mul_assoc]
      rw [(hu x₀ hx₀).2.2, hV, h4, ← h3, Quaternion.coe_commutes, h3,
        mul_inv_cancel_right₀ (mul_ne_zero (hu0 hx₀) (h0 x₀))]⟩
  refine ⟨_, inv_mem_gaugeGroup hv, fun y q => ?_⟩
  have h3 : U y (V y q) = q :=
    congrArg (fun L : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] => L q) (hD.ge (mem_univ y) : D y = _)
  rw [(U y).symm_apply_eq, inv_inv, ← hV, h3]

end FurtherProofs.Orbifold.QuaternionBundle
