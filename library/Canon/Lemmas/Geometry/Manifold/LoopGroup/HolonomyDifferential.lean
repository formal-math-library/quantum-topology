/-
The differential of the holonomy of Sobolev connections and its contraction with gauge directions.
-/
import Canon.Lemmas.Geometry.Manifold.LoopGroup.TwoFormAction

/-!
# The differential of the holonomy

At a connection `a` the differential of the holonomy, read by `θ^L`, takes values in the Lie
algebra.  The pairing of connections and functions of class `H^s` is nondegenerate, and the two-form
on connections contracted with the gauge direction of `ξ` is expressed by this pairing, the value
`ξ(0)` and the differential.

## Main definitions

* `LoopGauge.gaugeDirection`, `LoopGauge.holDeriv`: gauge directions and the differential.
* `LoopGauge.evalZero`, `LoopGauge.connPairing`: the evaluation and the pairing.

## Main results

* `LoopGauge.coe_holDeriv`, `LoopGauge.mul_holDeriv`: the differential as a derivative.
* `LoopGauge.eq_zero_of_forall_connPairing`: nondegeneracy of the pairing.
* `LoopGauge.connForm_gaugeDirection`: the contraction.
-/

open Filter Function Topology Set NormedSpace SobolevCircle QuasiHamiltonian
open scoped ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace LoopGauge

variable {A : Type*} [CStarAlgebra A] [FiniteDimensional ℝ A] {s : ℝ} {𝔤 : Submodule ℝ A}

/-- The gauge directions at a connection. -/
def gaugeDirection (hs : 1 / 2 < s) (a : Vec 𝔤 (s - 1)) : Vec 𝔤 s →L[ℝ] Vec 𝔤 (s - 1) :=
  (Vec.map (WittenVolume.proj 𝔤)).comp
    ((infAct 1 hs (Vec.map 𝔤.subtypeL a)).comp (Vec.map 𝔤.subtypeL))

/-- The evaluation at zero. -/
def evalZero (hs : 1 / 2 < s) : Vec 𝔤 s →L[ℝ] 𝔤 :=
  (ContinuousMap.evalCLM ℝ (0 : AddCircle (1 : ℝ))).comp (Vec.vals hs)

/-- The differential of the holonomy, moved to one by the left translation. -/
def holDeriv (hs : 1 / 2 < s) (a : Vec 𝔤 (s - 1)) : Vec 𝔤 (s - 1) →L[ℝ] 𝔤 :=
  (WittenVolume.proj 𝔤).comp ((ContinuousLinearMap.mul ℝ A (star (transportPath hs a 1))).comp
    ((ContinuousMap.evalCLM ℝ (1 : Icc (0 : ℝ) 1)).comp (fderiv ℝ (transportPath hs) a)))

/-- The pairing of connections with functions of class `H^s`. -/
def connPairing (B : A →L[ℝ] A →L[ℝ] ℝ) (hs : 1 / 2 < s) :
    Vec 𝔤 (s - 1) →L[ℝ] Vec 𝔤 s →L[ℝ] ℝ :=
  (((pairing B hs).comp (Vec.map 𝔤.subtypeL)).flip).comp (Vec.map 𝔤.subtypeL)

/-- The values of the pairing. -/
theorem connPairing_apply (B : A →L[ℝ] A →L[ℝ] ℝ) (hs : 1 / 2 < s) (α : Vec 𝔤 (s - 1))
    (ξ : Vec 𝔤 s) :
    connPairing B hs α ξ = pairing B hs (Vec.map 𝔤.subtypeL ξ) (Vec.map 𝔤.subtypeL α) := rfl

/-- **The pairing is nondegenerate** when the form is positive on the Lie algebra. -/
theorem eq_zero_of_forall_connPairing {B : A →L[ℝ] A →L[ℝ] ℝ}
    (hB : ∀ X ∈ 𝔤, B X X = 0 → X = 0) (hs : 1 / 2 < s) (α : Vec 𝔤 (s - 1))
    (h : ∀ ξ, connPairing B hs α ξ = 0) : α = 0 := by
  let b : 𝔤 →L[ℝ] 𝔤 →L[ℝ] ℝ := B.bilinearComp 𝔤.subtypeL 𝔤.subtypeL
  refine Vec.eq_zero_of_forall_mean_bilin b hs (abs_sub_one_le hs)
    (fun w hw => Subtype.ext (hB w w.2 (hw w))) α fun ξ => ?_
  have e := h ξ
  rw [connPairing_apply, pairing_apply,
    ← Vec.map_bilin (L := ContinuousLinearMap.id ℝ ℝ) (B := b) (B' := B) (P := 𝔤.subtypeL)
      (Q := 𝔤.subtypeL) (fun v w => rfl) hs, Vec.map_eq_self (fun v => rfl)] at e
  exact e

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] {ι : G →* A}
  (hι : Continuous ι) (hinj : Injective ι) (hu : ∀ g, ι g ∈ unitary A)
  (h𝔤 : ∀ X, X ∈ 𝔤 ↔ X ∈ Gauge.lieAlgebra (MonoidHom.mrange ι))
include hι hinj hu h𝔤

/-- The derivative of the holonomy along a curve. -/
theorem hasDerivAt_transport_one (hs : 1 / 2 < s) {c : ℝ → Vec 𝔤 (s - 1)} {α : Vec 𝔤 (s - 1)}
    {r : ℝ} (hc : HasDerivAt c α r) :
    HasDerivAt (fun δ => transport 1 hs (Vec.map 𝔤.subtypeL (c δ)) 1)
      (fderiv ℝ (transportPath hs) (c r) α 1) r := by
  have hd := ((contDiff_transportPath hι hinj hu h𝔤 hs).differentiable (by simp) (c r)).hasFDerivAt
  exact (ContinuousMap.evalCLM ℝ (1 : Icc (0 : ℝ) 1)).hasFDerivAt.comp_hasDerivAt r
    (hd.comp_hasDerivAt r hc)

/-- The left translate of the derivative of the holonomy is in the Lie algebra. -/
theorem star_mul_fderiv_transportPath_mem (hs : 1 / 2 < s) (a α : Vec 𝔤 (s - 1)) :
    star (transportPath hs a 1) * fderiv ℝ (transportPath hs) a α 1 ∈ 𝔤 := by
  have hinv : ∀ x ∈ MonoidHom.mrange ι, ∃ y ∈ MonoidHom.mrange ι, x * y = 1 := by
    rintro _ ⟨g, rfl⟩
    exact ⟨ι g⁻¹, ⟨g⁻¹, rfl⟩, by rw [← map_mul, mul_inv_cancel, map_one]⟩
  have hcl : IsClosed (MonoidHom.mrange ι : Set A) := by
    simpa using (isCompact_range hι).isClosed
  have hc : HasDerivAt (fun δ : ℝ => a + δ • α) α 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const α).const_add a
  have hd := (hasDerivAt_transport_one hι hinj hu h𝔤 hs hc).const_mul
    (star (transportPath hs a 1))
  simp only [zero_smul, add_zero] at hd
  rw [h𝔤]
  obtain ⟨g₀, hg₀⟩ := transport_subtype_mem (T := 1) hι hu h𝔤 hs a 1
  refine mem_lieAlgebra_of_hasDerivAt hcl hinv (Eventually.of_forall fun δ => ?_) ?_ hd
  · obtain ⟨g, hg⟩ := transport_subtype_mem (T := 1) hι hu h𝔤 hs (a + δ • α) 1
    exact ⟨g₀⁻¹ * g, by
      rw [map_mul, ← hg, ← star_apply_eq_inv hu, ← hg₀]
      rfl⟩
  · simp only [zero_smul, add_zero]
    exact (Unitary.mem_iff.1 (transport_mem_unitary (T := 1) hs _ _)).1

/-- The value of the differential. -/
theorem coe_holDeriv (hs : 1 / 2 < s) (a α : Vec 𝔤 (s - 1)) :
    (holDeriv hs a α : A) =
      star (transportPath hs a 1) * fderiv ℝ (transportPath hs) a α 1 :=
  congrArg Subtype.val (WittenVolume.proj_apply 𝔤
    ⟨_, star_mul_fderiv_transportPath_mem hι hinj hu h𝔤 hs a α⟩)

/-- The derivative of the holonomy is determined by the differential. -/
theorem mul_holDeriv (hs : 1 / 2 < s) (a α : Vec 𝔤 (s - 1)) :
    transportPath hs a 1 * (holDeriv hs a α : A) =
      fderiv ℝ (transportPath hs) a α 1 := by
  rw [coe_holDeriv hι hinj hu h𝔤, ← mul_assoc,
    show transportPath hs a 1 * star (transportPath hs a 1) = 1 from
      (Unitary.mem_iff.1 (transport_mem_unitary (T := 1) hs _ _)).2, one_mul]

omit hinj in
/-- The adjoint map of an element of the group, on the Lie algebra. -/
theorem exists_adEquiv (hs : 1 / 2 < s) (a : Vec 𝔤 (s - 1)) :
    ∃ R : 𝔤 ≃ₗ[ℝ] 𝔤, (∀ X, (R X : A) = transportPath hs a 1 * X * star (transportPath hs a 1)) ∧
      ∀ X, (R.symm X : A) = star (transportPath hs a 1) * X * transportPath hs a 1 := by
  obtain ⟨g, hg⟩ := transport_subtype_mem (T := 1) hι hu h𝔤 hs a 1
  have hg' : transportPath hs a 1 = ι g := hg
  have hm : ∀ (k : G) (X : 𝔤), ι k * (X : A) * star (ι k) ∈ 𝔤 := fun k X => conj_mem hu h𝔤 k X.2
  let L : G → 𝔤 →ₗ[ℝ] 𝔤 := fun k =>
    { toFun := fun X => ⟨_, hm k X⟩
      map_add' := fun X Y => Subtype.ext (by simp [mul_add, add_mul])
      map_smul' := fun c X => Subtype.ext (by simp) }
  have hcomp : ∀ k X, L k (L k⁻¹ X) = X := fun k X => Subtype.ext (by
    show ι k * (ι k⁻¹ * (X : A) * star (ι k⁻¹)) * star (ι k) = X
    simp only [← star_apply_eq_inv hu, star_star, ← mul_assoc, (Unitary.mem_iff.1 (hu k)).2,
      one_mul]
    rw [mul_assoc, (Unitary.mem_iff.1 (hu k)).2, mul_one])
  refine ⟨LinearEquiv.ofLinearMap (L g) (L g⁻¹) (LinearMap.ext fun X => hcomp g X)
    (LinearMap.ext fun X => by simpa using hcomp g⁻¹ X), fun X => ?_, fun X => ?_⟩
  · rw [hg']
    rfl
  · rw [hg', star_apply_eq_inv hu]
    show ι g⁻¹ * (X : A) * star (ι g⁻¹) = _
    rw [star_apply_eq_inv hu, inv_inv]

variable {B : A →L[ℝ] A →L[ℝ] ℝ} (hBs : ∀ c d, B c d = B d c)
  (hBinf : ∀ X ∈ 𝔤, ∀ c d, B (commutatorMap A X c) d + B c (commutatorMap A X d) = 0)
  (hBinv : ∀ g c d, B (ι g * c * star (ι g)) (ι g * d * star (ι g)) = B c d)
include hBs hBinf hBinv

/-- **The contraction** with a gauge direction, by the differential and the adjoint map. -/
theorem connForm_gaugeDirection (hs : 1 / 2 < s) (a : Vec 𝔤 (s - 1)) {R : 𝔤 ≃ₗ[ℝ] 𝔤}
    (hR : ∀ X, (R X : A) = transportPath hs a 1 * X * star (transportPath hs a 1))
    (ξ : Vec 𝔤 s) (α : Vec 𝔤 (s - 1)) :
    connForm B hs a (gaugeDirection hs a ξ) α = -connPairing B hs α ξ +
      2⁻¹ * B (evalZero hs ξ : A) ((holDeriv hs a α : A) + (R (holDeriv hs a α) : A)) := by
  have h := connForm_infAct hι hinj hu h𝔤 hBs hBinf hBinv hs a α ξ
  rw [connPairing_apply, hR, mul_holDeriv hι hinj hu h𝔤, coe_holDeriv hι hinj hu h𝔤]
  refine h.trans ?_
  rw [add_comm (fderiv ℝ (transportPath hs) a α 1 * star (transportPath hs a 1))]
  rfl

end LoopGauge
