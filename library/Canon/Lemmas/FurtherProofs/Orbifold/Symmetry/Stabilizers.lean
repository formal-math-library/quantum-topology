/-
Automorphisms of bundles over orbifolds which keep a connection.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Automorphisms
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.Unique
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.MovedLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Splitting
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Squares
import Canon.Lemmas.FurtherProofs.Orbifold.TurnedEnds.Conjugations
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Part

/-!
# Automorphisms which keep a connection

An automorphism of a bundle over a three-orbifold which keeps a connection is the identity
everywhere if it is so at a point.  Let the connection be irreducible over a region.  Then only the
identity keeps it among the automorphisms which are gauge transformations over the region.  As
squares are gauge transformations, any other two which keep it commute and have order two.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.isSplitting_of_carry_eq`
-/

open scoped Manifold Quaternion
open Set

namespace FurtherProofs.Orbifold.QuaternionBundle

variable {X : Type*} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X] {T : MetricFrame (𝓡 3) X 3}
  {F : QuaternionBundle T} {A B U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {a b c : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {R : Set X}

variable [ConnectedSpace X]

/-- An automorphism which keeps a connection is the identity if it is so at a point. -/
theorem IsTurn.eq_one_of_apply_eq_one (h : F.IsTurn F U b) (ha : F.IsConnection a)
    (he : h.carry a = a) {x : X} (hx : U x = 1) : U = 1 :=
  funext fun y =>
    ((h.isBundleMap.isClopen_eq_refl ha (congrFun he)).eq_univ ⟨x, hx⟩).ge (mem_univ y)

variable [T2Space X]

/-- An automorphism which keeps a connection is the identity if it is a gauge transformation over a
region where the connection is irreducible. -/
theorem IsTurn.eq_one_of_mem_innerOver (h : F.IsTurn F U b) (ha : F.IsConnection a)
    (he : h.carry a = a) (hR : IsOpen R) (hR0 : R.Nonempty) (hirr : F.IsIrreducibleOver R a)
    (hU : U ∈ F.innerOver R) : U = 1 := by
  obtain ⟨-, u, hu⟩ := hU
  have h0 {x} (hx : x ∈ R) : u x ≠ 0 := norm_ne_zero_iff.1 (by simp [(hu x hx).2.1])
  have h1 : ∀ x ∈ R, (u x).im = 0 := hirr _ fun x hx => by
    refine ⟨F.isParallel_im.isSmoothAt (hu x hx).1, by simp, PiLp.ext fun i => ?_⟩
    have h2 : F.gaugeTransform u a x = a x := (h.carry_eq_gaugeTransform (by
      filter_upwards [hR.mem_nhds hx] with y hy using hu y hy)).symm.trans (congrFun he x)
    rw [covForm_im (hu x hx).1.isDiffAt, covForm_of_gaugeTransform (a := 0) (b := 0) (h0 hx)
      (by simpa using h2)]
    simp
  obtain ⟨x, hx⟩ := hR0
  refine h.eq_one_of_apply_eq_one ha he (x := x) (LinearIsometryEquiv.ext fun q => ?_)
  have h2 : ((u x).re : ℍ[ℝ]) = u x := by
    conv_rhs => rw [← (u x).re_add_im, h1 x hx, add_zero]
  rw [(hu x hx).2.2, ← h2, Quaternion.coe_commutes, h2, mul_inv_cancel_right₀ (h0 hx)]
  rfl

/-- **Two automorphisms which keep an irreducible connection** are a splitting of the bundle, unless
one of them or their product is a gauge transformation over the region. -/
theorem isSplitting_of_carry_eq (hA : F.IsTurn F A b) (hB : F.IsTurn F B c) (ha : F.IsConnection a)
    (hAa : hA.carry a = a) (hBa : hB.carry a = a) (hR : IsOpen R) (hirr : F.IsIrreducibleOver R a)
    (h1 : A ∉ F.innerOver R) (h2 : B ∉ F.innerOver R) (h3 : A * B ∉ F.innerOver R) :
    F.IsSplitting A B := by
  have hA' : A ∈ F.automorphisms := ⟨_, hA.isBundleMap⟩
  have hB' : B ∈ F.automorphisms := ⟨_, hB.isBundleMap⟩
  have hR0 : R.Nonempty := nonempty_iff_ne_empty.2 fun h => h1 ⟨hA', 1, by simp [h]⟩
  have key {U b} (h : F.IsTurn F U b) (he : h.carry a = a) : U * U = 1 := by
    obtain ⟨d, h4, h5⟩ := h.exists_mul h
    have h5 := (h5 a).trans ((congrArg h.carry he).trans he)
    have hU : U ∈ F.automorphisms := ⟨_, h.isBundleMap⟩
    obtain ⟨v, hv, hv'⟩ := mul_self_mem_innerAutomorphisms hU
    exact h4.eq_one_of_mem_innerOver ha h5 hR hR0 hirr
      ⟨mul_mem hU hU, v, fun x _ => ⟨hv.1.isSmoothAt x, hv.2 x, hv' x⟩⟩
  obtain ⟨d, h4, h5⟩ := hA.exists_mul hB
  have h5 := (h5 a).trans ((congrArg hB.carry hAa).trans hBa)
  have h6 := key hA hAa
  have h7 := key hB hBa
  refine ⟨hA', hB', h6, h7, ?_, fun x hx => h1 ?_, fun x hx => h2 ?_, fun x hx => h3 ?_⟩
  · rw [eq_inv_of_mul_eq_one_left (key h4 h5), mul_inv_rev, inv_eq_of_mul_eq_one_left h6,
      inv_eq_of_mul_eq_one_left h7]
  · exact hA.eq_one_of_apply_eq_one ha hAa hx ▸ one_mem _
  · exact hB.eq_one_of_apply_eq_one ha hBa hx ▸ one_mem _
  · exact h4.eq_one_of_apply_eq_one ha h5 (x := x)
      ((congrArg (· * B x) hx).trans (congrFun h7 x)) ▸ one_mem _

end FurtherProofs.Orbifold.QuaternionBundle
