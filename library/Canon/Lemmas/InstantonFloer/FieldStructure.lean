/-
The almost complex structure of a vector field on the cylinder over a link in the 3-sphere.
-/
import Canon.Lemmas.InstantonFloer.CylinderData
import Canon.Lemmas.InstantonFloer.SurfaceEquation
import Canon.Lemmas.InstantonFloer.TangentField
import Canon.Lemmas.FurtherProofs.SingularCube.Geometry.FrameStructure

/-!
# The almost complex structure of a vector field

A vector field on the 3-sphere without zeros gives an almost complex structure on `ℝ × S³`, which is
invariant under translations: `∂/∂t` goes to the field divided by its length, and the planes of the
sphere orthogonal to the field are turned by a right angle.  The cylinder over each link to which
the field is tangent is a complex curve.

## Main definitions

* `TangentField.unitComponents`: the field divided by its length.
* `TangentField.cylinderStructure`: the structure on the product cobordism of the link.
-/

open scoped Manifold Quaternion ContDiff
open Metric Matrix
open FurtherProofs.SingularCube

noncomputable section

namespace SingularInstanton

/-- The structure of a unit vector induces the orientation of the frame. -/
theorem isPositive_turnMatrix {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) : IsPositive (turnMatrix n) := by
  have h := isPositive_frameStructure (A := 1) (by simp) hn
  rwa [frameStructure, inv_one, productGram_one, Matrix.one_mul, Matrix.mul_one] at h

namespace TangentField

variable {n : ℕ} {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- The components of the field divided by its length, for the round metric. -/
def unitComponents (J : TangentField K) (x : ℍ[ℝ]) (k : Fin 3) : ℝ :=
  (Real.sqrt (∑ l, J.toFun l x ^ 2))⁻¹ * J.toFun k x

theorem sum_sq_pos (J : TangentField K) {x : ℍ[ℝ]} (hx : ‖x‖ = 1) : 0 < ∑ l, J.toFun l x ^ 2 := by
  obtain ⟨a, ha⟩ := J.exists_ne_zero x hx
  exact Finset.sum_pos' (fun l _ => sq_nonneg _) ⟨a, Finset.mem_univ a, by positivity⟩

theorem unitComponents_dotProduct (J : TangentField K) {x : ℍ[ℝ]} (hx : ‖x‖ = 1) :
    J.unitComponents x ⬝ᵥ J.unitComponents x = 1 := by
  have h := J.sum_sq_pos hx
  have h1 : (Real.sqrt (∑ l, J.toFun l x ^ 2))⁻¹ ^ 2 * ∑ l, J.toFun l x ^ 2 = 1 := by
    rw [inv_pow, Real.sq_sqrt h.le, inv_mul_cancel₀ h.ne']
  rw [← h1, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by
    rw [unitComponents]
    ring

theorem contDiffOn_unitComponents (J : TangentField K) (k : Fin 3) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => J.unitComponents (‖p.2‖⁻¹ • p.2) k) {p | p.2 ≠ 0} := by
  have hN : ∀ p ∈ {p : ℝ × ℍ[ℝ] | p.2 ≠ 0}, ‖‖p.2‖⁻¹ • p.2‖ = 1 := fun p hp =>
    norm_smul_inv_norm hp
  have h (l : Fin 3) : ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => J.toFun l (‖p.2‖⁻¹ • p.2))
      {p | p.2 ≠ 0} := by
    have h1 : ContDiffOn ℝ ∞ (fun x : ℍ[ℝ] => J.toFun l (‖x‖⁻¹ • x))
        {x | ‖x‖⁻¹ • x ∈ sphere (0 : ℍ[ℝ]) 1} := J.smoothOn l
    exact h1.comp contDiff_snd.contDiffOn fun p hp => mem_sphere_zero_iff_norm.2 (hN p hp)
  have hs : ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => ∑ l, J.toFun l (‖p.2‖⁻¹ • p.2) ^ 2)
      {p | p.2 ≠ 0} := ContDiffOn.sum fun l _ => (h l).pow 2
  exact ((hs.sqrt fun p hp => (J.sum_sq_pos (hN p hp)).ne').inv fun p hp =>
    (Real.sqrt_pos.2 (J.sum_sq_pos (hN p hp))).ne').mul (h k)

variable {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- The differential of an equation of the cylinder over a link vanishes on the time and on the
vectors of a field that is tangent to the link. -/
theorem surfaceDeriv_eq_zero (J : TangentField Γ.link) {U : Set (ℝ × ℍ[ℝ])} {ζ : ℝ → ℍ[ℝ] → ℂ}
    (hζ : IsSurfaceFunctionOn Γ.linkCylinder U ζ) {p : ℝ × ℍ[ℝ]} (hp : p ∈ Γ.linkCylinder)
    (hU : p ∈ U) (a b : ℝ) :
    surfaceDeriv ζ p (vecCons a fun k => b * J.toFun k p.2) = 0 := by
  obtain ⟨t, x⟩ := p
  obtain ⟨i, θ, hx⟩ := hp
  obtain rfl : x = toQuaternion (Γ.link i θ) := hx
  have h1 := ArcLink.norm_link (Γ := Γ) i
  have h2 : toQuaternion (Γ.link i θ) ≠ 0 := fun h => by simpa [h] using h1 θ
  obtain ⟨c, hc⟩ := J.exists_vector_eq i θ
  have hg := (hζ.2.1.contDiffAt ((isOpen_overCylinder hζ.1).mem_nhds
    (⟨h2, by rwa [toCylinder_of_norm_eq_one (h1 θ)]⟩ :
      (t, toQuaternion (Γ.link i θ)) ∈ overCylinder U))).differentiableAt (by simp)
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hl : HasDerivAt (fun u => toQuaternion (Γ.link i u))
      (toQuaternion (deriv (fun u => (Γ.link i u : EuclideanSpace ℝ (Fin 4))) θ)) θ := by
    have h3 : ContDiff ℝ ∞ fun u => (Γ.link i u : EuclideanSpace ℝ (Fin 4)) :=
      (contMDiff_coe_sphere.comp (Γ.link.contMDiff i)).contDiff
    have h4 := (h3.differentiable (by simp) θ).hasDerivAt
    simp only [toQuaternion_eq_symm]
    exact (Quaternion.linearIsometryEquivTuple.symm.toContinuousLinearEquiv :
      EuclideanSpace ℝ (Fin 4) →L[ℝ] ℍ[ℝ]).hasFDerivAt.comp_hasDerivAt θ h4
  have hs : HasDerivAt (fun s : ℝ => (t + s * a, toQuaternion (Γ.link i (θ + s * (b * c)))))
      (a, (b * c) • toQuaternion (deriv (fun u => (Γ.link i u : EuclideanSpace ℝ (Fin 4))) θ))
      0 := by
    have h3 (r u : ℝ) : HasDerivAt (fun s : ℝ => r + s * u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const u).const_add r
    refine (h3 t a).prodMk (HasDerivAt.scomp (0 : ℝ) (g₁ := fun u => toQuaternion (Γ.link i u))
      (h := fun s => θ + s * (b * c)) ?_ (h3 _ _))
    simpa using hl
  have e : SingularInstanton.ofComponents (t, toQuaternion (Γ.link i θ))
      (vecCons a fun k => b * J.toFun k (toQuaternion (Γ.link i θ))) = (a, (b * c) •
        toQuaternion (deriv (fun u => (Γ.link i u : EuclideanSpace ℝ (Fin 4))) θ)) := by
    rw [mul_smul, ← hc, vector, Finset.smul_sum]
    simp only [SingularInstanton.ofComponents, cons_val_zero, cons_val_succ, mul_smul]
  rw [surfaceDeriv_eq_fderiv (h1 θ) hg, e]
  refine HasDerivAt.unique (HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa using hg.hasFDerivAt) hs)
    ((hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq ?_)
  filter_upwards [hs.continuousAt.preimage_mem_nhds (hζ.1.mem_nhds (by simpa using hU))] with s hs'
  simp only [Function.comp_apply, h1, inv_one, one_smul]
  exact (hζ.2.2.1 _ _ (h1 _) hs').2 ⟨i, _, rfl⟩

/-- The tangent planes of the cylinder over a link are spanned by the time and each field that is
tangent to the link. -/
theorem exists_eq_of_surfaceDeriv_eq_zero (J : TangentField Γ.link) {U : Set (ℝ × ℍ[ℝ])}
    {ζ : ℝ → ℍ[ℝ] → ℂ} (hζ : IsSurfaceFunctionOn Γ.linkCylinder U ζ) {p : ℝ × ℍ[ℝ]}
    (hx : ‖p.2‖ = 1) (hp : p ∈ Γ.linkCylinder) (hU : p ∈ U) {c : Fin 4 → ℝ}
    (hc : surfaceDeriv ζ p c = 0) : ∃ a b : ℝ, c = vecCons a fun k => b * J.toFun k p.2 := by
  let L : (Fin 4 → ℝ) →ₗ[ℝ] ℂ :=
    { toFun := surfaceDeriv ζ p
      map_add' := surfaceDeriv_add_right ζ p
      map_smul' := surfaceDeriv_smul_right ζ p }
  let v : Fin 2 → Fin 4 → ℝ := ![vecCons 1 0, vecCons 0 fun k => J.toFun k p.2]
  have hL : LinearMap.range L = ⊤ := LinearMap.range_eq_top.2 fun z => hζ.2.2.2 p ⟨hp, hU⟩ z
  have h1 : Module.finrank ℝ (LinearMap.ker L) = 2 := by
    have h := L.finrank_range_add_finrank_ker
    rw [hL, finrank_top, Complex.finrank_real_complex, Module.finrank_fin_fun] at h
    omega
  have hv : LinearIndependent ℝ v := by
    obtain ⟨k, hk⟩ := J.exists_ne_zero p.2 hx
    refine LinearIndependent.pair_iff.2 fun s t h => ?_
    have h0 := congrFun h 0
    have h2 := congrFun h k.succ
    simp at h0 h2
    exact ⟨h0, h2.resolve_right hk⟩
  have hs : Submodule.span ℝ (Set.range v) ≤ LinearMap.ker L := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · have h := J.surfaceDeriv_eq_zero hζ hp hU 1 0
      simp only [zero_mul] at h
      exact h
    · have h := J.surfaceDeriv_eq_zero hζ hp hU 0 1
      simp only [one_mul] at h
      exact h
  have h2 : c ∈ Submodule.span ℝ (Set.range v) := by
    rw [Submodule.eq_of_le_of_finrank_eq hs (by rw [finrank_span_eq_card hv, h1, Fintype.card_fin])]
    exact hc
  obtain ⟨w, rfl⟩ := Submodule.mem_span_range_iff_exists_fun ℝ |>.1 h2
  refine ⟨w 0, w 1, ?_⟩
  ext μ
  refine Fin.cases ?_ (fun k => ?_) μ <;> simp [v]

/-- The almost complex structure of a field on the cylinder over its link. -/
def cylinderStructure (J : TangentField Γ.link) (hΓ : IsSurface Γ.linkCylinder) :
    AlmostComplexStructure Γ.linkCylinder J J where
  toFun _ x := turnMatrix (J.unitComponents x)
  surface_ends := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  isAlmostComplex := by
    refine hΓ.isAlmostComplex (fun μ ν => ?_)
      (fun _ _ hx => turnMatrix_mul_self (J.unitComponents_dotProduct hx))
      (fun _ _ hx => isPositive_turnMatrix (J.unitComponents_dotProduct hx)) fun p hp => ?_
    · have h := J.contDiffOn_unitComponents
      fin_cases μ <;> fin_cases ν <;> simp only [turnMatrix] <;>
        first
          | exact contDiffOn_const
          | exact h _
          | exact (h _).neg
    · obtain ⟨U, ζ, hU, hζ⟩ := hΓ.2 p.1 p.2 (hΓ.1 p hp)
      refine ⟨U, ζ, hU, hζ, fun c hc => ?_⟩
      obtain ⟨a, b, rfl⟩ := J.exists_eq_of_surfaceDeriv_eq_zero hζ (hΓ.1 p hp) hp hU hc
      rw [turnMatrix_mulVec]
      convert J.surfaceDeriv_eq_zero hζ hp hU (-(J.unitComponents p.2 ⬝ᵥ fun k =>
        b * J.toFun k p.2)) (a * (Real.sqrt (∑ l, J.toFun l p.2 ^ 2))⁻¹) using 3
      ext k
      fin_cases k <;> simp [unitComponents, cross_apply] <;> ring
  invariant := ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  field₁ x hx := ⟨_, inv_pos.2 (Real.sqrt_pos.2 (J.sum_sq_pos hx)), fun k => by
    fin_cases k <;> rfl⟩
  field₀ x hx := ⟨_, inv_pos.2 (Real.sqrt_pos.2 (J.sum_sq_pos hx)), fun k => by
    fin_cases k <;> rfl⟩

end TangentField

end SingularInstanton
