/-
The based loops as a submanifold of the loop group.
-/
import Canon.Lemmas.FurtherTheory.BanachLoopGroup.GroupStructure
import Canon.Lemmas.FurtherTheory.BanachLoopGroup.UnitChart
import Canon.Lemmas.Analysis.SobolevCircle.Shift
import Canon.Lemmas.Geometry.Manifold.LoopGroup.IntrinsicAction

/-!
# Based loops

The loops with value `1` at `0` are a normal subgroup of the loop group and a submanifold, whose
model space is isomorphic to that of the loop group.  So they are a Banach Lie group, and all loops
are one in another way, in which the based loops are open.

## Main results

* `FurtherTheory.LoopGroup.nonempty_sliceAt_basedSubgroup`: the submanifold.
* `FurtherTheory.LoopGroup.exists_lieGroup_basedSubgroup`: the Banach Lie group of based loops.
* `FurtherTheory.LoopGroup.exists_lieGroup_isOpen_basedSubgroup`: a finer structure on all loops.
-/

open SobolevCircle LieGroup Function Set Topology Module
open SobolevLoop (basedSubgroup)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.LoopGroup

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [CompactSpace G] [T2Space G] {s : ℝ} [hs : Fact (1 / 2 < s)]

variable (E s) in
/-- The value at `0` of a function of class `H^s`. -/
def valZero : LoopAlgebra E s →L[ℝ] E :=
  (ContinuousMap.evalCLM ℝ (0 : AddCircle (1 : ℝ))).comp (Vec.vals hs.out)

/-- The functions that vanish at `0` are a space isomorphic to that of all functions. -/
theorem nonempty_ker_valZero_equiv :
    Nonempty (LoopAlgebra E s ≃L[ℝ] LinearMap.ker (valZero E s).toLinearMap) := by
  have hev : Surjective (valZero E s) := fun v =>
    ⟨Vec.const (1 : ℝ) v, Vec.vals_const (1 : ℝ) hs.out v 0⟩
  rcases Nat.eq_zero_or_pos (finrank ℝ E) with h0 | h0
  · have : Subsingleton E := finrank_zero_iff.1 h0
    have hk : LinearMap.ker (valZero E s).toLinearMap = ⊤ :=
      eq_top_iff.2 fun ξ _ => Subsingleton.elim (α := E) _ _
    exact ⟨((LinearEquiv.ofTop _ hk).toContinuousLinearEquivOfContinuous
      continuous_subtype_val).symm⟩
  · obtain ⟨J⟩ := Vec.nonempty_prod_equiv h0 s E
    obtain ⟨k⟩ := ((valZero E s).comp (J : E × Vec E s →L[ℝ] Vec E s)).nonempty_ker_equiv
      (hev.comp J.surjective)
    exact ⟨k.symm.trans ((ContinuousLinearEquiv.ofEq _ _ (LinearMap.ker_comp _ _)).trans
      (J.ofSubmodule' (LinearMap.ker (valZero E s).toLinearMap)))⟩

/-- **The based loops are a submanifold** at the unit. -/
theorem nonempty_sliceAt_basedSubgroup :
    Nonempty (Manifold.SliceAt 𝓘(ℝ, LoopAlgebra E s) (LoopAlgebra E s)
      (basedSubgroup E G s : Set (SobolevLoop E G s)) 1) := by
  obtain ⟨p, hp, q, D, hq, hD, hDq, hD0, hDp, hpD⟩ := exists_unitChart (E := E) (G := G) (s := s)
  obtain ⟨J⟩ := nonempty_ker_valZero_equiv (E := E) (s := s)
  obtain ⟨A, hA, hAo, h1A⟩ := eventually_nhds_iff.1 hDp
  obtain ⟨B, hB, hBo, h0B⟩ := eventually_nhds_iff.1 hpD
  have hq0 : q 0 = 1 := by simpa [hDq] using congrArg (fun γ : SobolevLoop E G s => γ 0) hD0
  have hp1 : (1 : SobolevLoop E G s).comp p hp = 0 := hD0 ▸ hpD.self_of_nhds
  have hp1' : p 1 = 0 := by
    have h := SobolevLoop.vals_comp hs.out (1 : SobolevLoop E G s) p hp (0 : AddCircle (1 : ℝ))
    rw [hp1, map_zero (Vec.vals hs.out)] at h
    exact h.symm
  have hcs := SobolevLoop.contMDiff_comp (s := s) hp
  let j : LoopAlgebra E s →L[ℝ] LoopAlgebra E s :=
    (LinearMap.ker (valZero E s).toLinearMap).subtypeL.comp J.toContinuousLinearMap
  have hj : ∀ v, Vec.vals hs.out (j v) (0 : AddCircle (1 : ℝ)) = 0 := fun v => (J v).2
  -- a function minus its value at `0`
  let π : LoopAlgebra E s →L[ℝ] LinearMap.ker (valZero E s).toLinearMap :=
    (ContinuousLinearMap.id ℝ _ - (Vec.const (1 : ℝ)).comp (valZero E s)).codRestrict _ fun ξ => by
      simp [valZero]
  have hπ : ∀ ξ, valZero E s ξ = 0 → (π ξ : LoopAlgebra E s) = ξ := fun ξ hξ => by
    show ξ - Vec.const (1 : ℝ) (valZero E s ξ) = ξ
    rw [hξ, map_zero, sub_zero]
  refine ⟨{
    U := A ∩ (fun γ => γ.comp p hp) ⁻¹' B
    V := j ⁻¹' (B ∩ D ⁻¹' A)
    proj := fun γ => J.symm (π (γ.comp p hp))
    param := fun v => D (j v)
    isOpen_U := hAo.inter (hBo.preimage hcs.continuous)
    isOpen_V := (hBo.inter (hAo.preimage hD.continuous)).preimage j.continuous
    mem_U := ⟨h1A, by rw [mem_preimage, hp1]; exact h0B⟩
    contMDiffOn_proj := ((J.symm.contDiff.comp π.contDiff).contMDiff.comp hcs).contMDiffOn
    contMDiffOn_param := (hD.comp j.contDiff.contMDiff).contMDiffOn
    proj_param := fun v hv => ⟨⟨?_, hv.2, ?_⟩, ?_⟩
    param_proj := fun γ hγ => ?_ }⟩
  · exact (hDq _ _).trans ((congrArg q (hj v)).trans hq0)
  · rw [mem_preimage, hB _ hv.1]
    exact hv.1
  · rw [hB _ hv.1]
    exact J.symm_apply_eq.2 (Subtype.ext (hπ _ (hj v)))
  · have h0 : valZero E s (γ.comp p hp) = 0 :=
      (SobolevLoop.vals_comp hs.out γ p hp 0).trans ((congrArg p hγ.1).trans hp1')
    have h1 : j (J.symm (π (γ.comp p hp))) = γ.comp p hp :=
      (congrArg Subtype.val (J.apply_symm_apply _)).trans (hπ _ h0)
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [h1]
      exact hγ.2.2
    · rw [h1, mem_preimage, hA _ hγ.2.1]
      exact hγ.2.1
    · rw [h1, hA _ hγ.2.1]

/-- The based loops are a Banach Lie group with the model space of the loop group. -/
theorem exists_lieGroup_basedSubgroup :
    ∃ _ : ChartedSpace (LoopAlgebra E s) (basedSubgroup E G s),
      LieGroup 𝓘(ℝ, LoopAlgebra E s) ∞ (basedSubgroup E G s) :=
  exists_lieGroup_subgroup _ nonempty_sliceAt_basedSubgroup.some

/-- **A finer structure**: the loops have the structure of a Banach Lie group with the same model
space in which the based loops are open. -/
theorem exists_lieGroup_isOpen_basedSubgroup :
    ∃ (t : TopologicalSpace (SobolevLoop E G s))
      (C : @ChartedSpace (LoopAlgebra E s) _ (SobolevLoop E G s) t),
      @LieGroup ℝ _ (LoopAlgebra E s) _ (LoopAlgebra E s) _ _ 𝓘(ℝ, LoopAlgebra E s) ∞
        (SobolevLoop E G s) _ t C ∧ IsOpen[t] (basedSubgroup E G s : Set (SobolevLoop E G s)) :=
  have : (basedSubgroup E G s).Normal := MonoidHom.normal_ker _
  exists_lieGroup_isOpen _ nonempty_sliceAt_basedSubgroup.some

/-- The based loops are not open in the loop group of a group of positive dimension. -/
theorem not_isOpen_basedSubgroup [Nontrivial E] :
    ¬ IsOpen (basedSubgroup E G s : Set (SobolevLoop E G s)) := fun h => by
  obtain ⟨c, hc, hcv⟩ := SobolevLoop.exists_constLoop (E := E) (G := G) (s := s)
  have h1 : IsOpen ({1} : Set G) := by
    refine (congrArg IsOpen (Set.ext fun g => ?_)).mp (h.preimage hc.continuous)
    exact (congrArg (· = 1) (hcv g 0)).to_iff
  have h2 := (chartAt E (1 : G)).isOpen_image_of_subset_source h1
    (singleton_subset_iff.2 (mem_chart_source E 1))
  rw [image_singleton] at h2
  have := Module.punctured_nhds_neBot ℝ E (chartAt E (1 : G) 1)
  exact not_isOpen_singleton _ h2

/-- The loop group is the semidirect product of the based loops and the group. -/
theorem exists_semidirectProduct_equiv :
    ∃ (φ : G →* MulAut (basedSubgroup E G s)) (e : basedSubgroup E G s ⋊[φ] G ≃* SobolevLoop E G s),
      ∀ γ g x, e ⟨γ, g⟩ x = γ.1 x * g := by
  obtain ⟨c, -, hc⟩ := SobolevLoop.exists_constLoop (E := E) (G := G) (s := s)
  have : (basedSubgroup E G s).Normal := MonoidHom.normal_ker _
  have hmem : ∀ γ : SobolevLoop E G s, γ * (c (γ 0))⁻¹ ∈ basedSubgroup E G s := fun γ => by
    show (γ * (c (γ 0))⁻¹) 0 = 1
    rw [SobolevLoop.mul_apply, SobolevLoop.inv_apply, hc, mul_inv_cancel]
  have h0 : ∀ p : basedSubgroup E G s × G, (p.1.1 * c p.2) 0 = p.2 := fun p => by
    rw [SobolevLoop.mul_apply, hc, show p.1.1 0 = 1 from p.1.2, one_mul]
  refine ⟨(MulAut.conjNormal (H := basedSubgroup E G s)).comp c,
    { toFun := fun p => p.1.1 * c p.2
      invFun := fun γ => ⟨⟨γ * (c (γ 0))⁻¹, hmem γ⟩, γ 0⟩
      left_inv := fun p => SemidirectProduct.ext (Subtype.ext ?_) (h0 (p.1, p.2))
      right_inv := fun γ => inv_mul_cancel_right _ _
      map_mul' := fun p p' => ?_ }, fun γ g x => ?_⟩
  · show p.1.1 * c p.2 * (c ((p.1.1 * c p.2) 0))⁻¹ = p.1.1
    rw [h0 (p.1, p.2), mul_inv_cancel_right]
  · show p.1.1 * (c p.2 * p'.1.1 * (c p.2)⁻¹) * c (p.2 * p'.2) = p.1.1 * c p.2 * (p'.1.1 * c p'.2)
    rw [map_mul]
    group
  · exact (SobolevLoop.mul_apply _ _ x).trans (congrArg _ (hc g x))

end FurtherTheory.LoopGroup
