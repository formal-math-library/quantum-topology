/-
Automorphisms which are conjugations by sections on the manifold over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Monodromy
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Between
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Conjugation
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Dense
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ExistsBundleMap
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Group
import Canon.Lemmas.FurtherProofs.Orbifold.TurnedEnds.Conjugations

/-!
# Conjugations by sections on the manifold over an orbifold

Let unit quaternions be a smooth section of a bundle on the manifold over an orbifold, which at the
regular points over one point is unique up to its sign.  The conjugations by them are an
automorphism of the bundle over the orbifold.  If the section is parallel between two connections,
then the automorphism carries them to each other.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.exists_mem_automorphisms_of_cover`: the automorphism.
* `FurtherProofs.Orbifold.QuaternionBundle.IsTurn.carry_eq_of_isParallelAt`: the connections.
-/

open scoped Manifold Quaternion Topology
open Set Filter

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {F : QuaternionBundle T}
  {σ : Cover I X → ℍ[ℝ]} (h1 : ∀ y, ‖σ y‖ = 1)
include h1

/-- **The automorphism.** -/
theorem exists_mem_automorphisms_of_cover (hσ : F.cover.IsSmooth σ)
    (hs : ∀ y ∈ regular, σ (lift (proj y)) = σ y ∨ σ (lift (proj y)) = -σ y) :
    ∃ U ∈ F.automorphisms, ∀ y ∈ insert (lift (proj y)) regular, ∀ q,
      U (proj y) q = σ y * q * (σ y)⁻¹ := by
  choose W hW using fun y => exists_forall_eq_mul_mul_inv (h1 y)
  have h0 (y : Cover I X) : σ y ≠ 0 := norm_ne_zero_iff.1 (by simp [h1])
  have h2 (y : Cover I X) (hy : y ∈ insert (lift (proj y)) regular) : W y = W (lift (proj y)) := by
    obtain hy | hy := hy
    · rw [← hy]
    · refine LinearIsometryEquiv.ext fun q => ?_
      obtain h3 | h3 := hs y hy <;> simp [hW, h3]
  refine ⟨fun x => W (lift x), exists_isBundleMap_one (fun x p q => ?_) fun x => ⟨_,
    isOpen_univ.preimage continuous_proj, W, { isLift_ofSet isOpen_univ (mem_univ x) with
      proj_mem_source := fun _ => trivial
      isCovered := InstantonKnot.MetricBundle.isCovered_of_forall fun φ y hy hφ => ?_
      apply_eq := fun {y} _ hy => h2 y ?_ }⟩, fun y hy q =>
        (congrArg (fun U : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] => U q) (h2 y hy).symm).trans (hW y q)⟩
  · simp [hW, mul_assoc, h0]
  · have h3 : F.onCover.IsSmoothAt σ y := hσ.isSmoothAt y
    have h4 := InstantonKnot.QuaternionBundle.isSmoothAt_mul
      (InstantonKnot.QuaternionBundle.isSmoothAt_mul
        (InstantonKnot.QuaternionBundle.isSmoothAt_inv h3 (h0 y)) hφ) h3
    refine h4.congr_of_eventuallyEq (.of_forall fun z => (W z).injective ?_)
    rw [LinearIsometryEquiv.apply_symm_apply, hW]
    simp [mul_assoc, h0]
  · refine hy.imp (fun h3 => ?_) id
    rw [h3, proj_lift]

/-- **The connections** correspond if the section is parallel between them. -/
theorem IsTurn.carry_eq_of_isParallelAt [T2Space X] {U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {b A B : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hU : F.IsTurn F U b) {hA : F.IsConnection A}
    {hB : F.IsConnection B} (hσ : ∀ y, (F.between hA hB).cover.IsParallelAt σ y)
    (hUσ : ∀ y ∈ regular, ∀ q, U (proj y) q = σ y * q * (σ y)⁻¹) : hU.carry A = B := by
  refine (isOpenQuotientMap_proj I X).surjective.injective_comp_right
    (InstantonKnot.MetricBundle.IsSmooth.eq_of_dense (F := F.forms.cover)
      (hU.isConnection_carry.2 hA).1 hB.1 dense_regular fun y hy => ?_)
  obtain ⟨u, hu, huσ⟩ := MetricBundle.exists_comp_proj_eventuallyEq (F := F.between hA hB) hy
    (InstantonKnot.MetricBundle.isSmooth_iff.2 fun y => (hσ y).1)
  have h2 : ∀ᶠ z in 𝓝 (proj y), F.IsSmoothAt u z ∧ ‖u z‖ = 1 ∧ ∀ q, U z q = u z * q * (u z)⁻¹ := by
    rw [← map_proj_nhds, eventually_map]
    filter_upwards [huσ, isOpen_regular.mem_nhds hy] with z hz hzr
    have h3 : u (proj z) = σ z := hz
    exact ⟨MetricBundle.IsSmooth.isSmoothAt hu _, h3 ▸ h1 z, fun q => h3 ▸ hUσ z hzr q⟩
  have h3 : F.defect A B u (proj y) = 0 := (congrFun (gradient_between hA hB u) _).symm.trans
    ((congrFun hu.gradient_comp_proj y).trans ((hσ y).congr_of_eventuallyEq huσ).2)
  refine (hU.carry_eq_gaugeTransform h2).trans (PiLp.ext fun i => sub_eq_zero.1 ?_)
  show F.gaugeTransform u A (proj y) i - B (proj y) i = 0
  rw [gaugeTransform_sub_apply (norm_ne_zero_iff.1 (by simp [h2.self_of_nhds.2.1])), h3]
  exact mul_zero _

end FurtherProofs.Orbifold.QuaternionBundle
