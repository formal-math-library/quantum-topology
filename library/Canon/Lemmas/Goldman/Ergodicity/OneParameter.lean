/-
One-parameter subgroups of compact Lie groups in the chart at the identity.
-/
import Canon.Lemmas.Goldman.LieGroup.Velocity
import Canon.Lemmas.Lie.FaithfulRepresentation
import Canon.Lemmas.Lie.RepresentationDifferential
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# One-parameter subgroups of compact Lie groups

Through a faithful representation every vector of the Lie algebra of a compact Lie group is the
generator of a one-parameter subgroup.  An element commutes with the subgroup exactly when its
adjoint action fixes the generator, and along the subgroup the adjoint action solves the linear
equation of the bracket with the generator.  For a connected group the kernel of the adjoint
action is the centre.

## Main results

* `LieGroup.repDeriv_structureForm`: the structure form is minus the commutator.
* `LieGroup.exists_oneParameter`: the one-parameter subgroup of a vector.
* `LieGroup.mem_center_iff_chartAd_eq_id`: the kernel of the adjoint action.
-/

open Filter Function NormedSpace Set
open scoped Manifold ContDiff Topology Matrix.Norms.L2Operator

noncomputable section

namespace LieGroup

open ChartCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [FiniteDimensional ℝ E] [CompactSpace G] [T2Space G]

section Algebra

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] {φ : G →* A}
  (hφ : Continuous φ)

include hφ in
/-- The differential of a representation turns the structure form into minus the commutator. -/
theorem repDeriv_structureForm (v w : E) :
    repDeriv φ (structureForm 𝓘(ℝ, E) G v w) =
      repDeriv φ w * repDeriv φ v - repDeriv φ v * repDeriv φ w := by
  let p := param 𝓘(ℝ, E) G
  let o := origin 𝓘(ℝ, E) G
  have hs := mem_extChartAt_target (I := 𝓘(ℝ, E)) (1 : G)
  have hp : ∀ᶠ q in 𝓝 o, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun a => (p a)⁻¹) q :=
    Eventually.mono ((isOpen_extChartAt_target (I := 𝓘(ℝ, E)) (1 : G)).mem_nhds hs) fun q hq =>
      (contMDiffAt_param _ hq).inv
  have hp0 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ p o := contMDiffAt_param _ hs
  have hlog : logDeriv 𝓘(ℝ, E) (fun a => (p a)⁻¹) o = -ContinuousLinearMap.id ℝ E := by
    rw [logDeriv_inv _ hp0, show logDeriv 𝓘(ℝ, E) p o = ContinuousLinearMap.id ℝ E from
      chartLogDeriv_origin 𝓘(ℝ, E) (G := G)]
    simp [p, o]
  have hA : HasFDerivAt (fun a => chartAd 𝓘(ℝ, E) (p a))
      (fderiv ℝ (fun a => chartAd 𝓘(ℝ, E) (p a)) o) o :=
    ((contDiffAt_chartAd 𝓘(ℝ, E) hp0).differentiableAt (by simp)).hasFDerivAt
  have hK : fderiv ℝ (fun a => chartAd 𝓘(ℝ, E) (p a)) o v w =
      -structureForm 𝓘(ℝ, E) G v w := by
    have h := fderiv_chartAd_inv 𝓘(ℝ, E) hp v w
    simpa [hlog, p, o] using h
  have h1 : HasFDerivAt (fun a => repDeriv φ (chartAd 𝓘(ℝ, E) (p a) w))
      (repDeriv φ ∘L (fderiv ℝ (fun a => chartAd 𝓘(ℝ, E) (p a)) o).flip w) o := by
    refine ((repDeriv (E := E) φ).hasFDerivAt.comp o
      (hA.clm_apply (hasFDerivAt_const w o))).congr_fderiv ?_
    ext u
    simp
  have h2 : HasFDerivAt (fun a => φ (p a) * repDeriv φ w * φ (p a)⁻¹) _ o :=
    ((hasFDerivAt_rep_comp hφ hp0).mul_const' (repDeriv φ w)).mul'
      (hasFDerivAt_rep_comp hφ hp0.inv)
  have h3 := h1.unique (h2.congr_of_eventuallyEq
    (Eventually.of_forall fun a => repDeriv_chartAd hφ (p a) w))
  have h4 := DFunLike.congr_fun h3 v
  simp [hlog, hK, p, o,
    show logDeriv 𝓘(ℝ, E) (param 𝓘(ℝ, E) G) (origin 𝓘(ℝ, E) G) = ContinuousLinearMap.id ℝ E from
      chartLogDeriv_origin 𝓘(ℝ, E) (G := G)] at h4
  rw [← neg_inj, h4]
  abel

variable (hinj : Injective φ)

include hφ hinj in
/-- **One-parameter subgroups.** The curve that a faithful representation sends to the exponential
of a vector of the Lie algebra is a continuous one-parameter subgroup; the elements that commute
with it are those whose adjoint action fixes the vector, and the adjoint action along it has as
derivative the bracket with the vector. -/
theorem exists_oneParameter_of_injective (v : E) :
    ∃ γ : ℝ → G, (∀ t, φ (γ t) = exp (t • repDeriv φ v)) ∧
      Continuous γ ∧ γ 0 = 1 ∧ (∀ s t, γ (s + t) = γ s * γ t) ∧
      (∀ k, chartAd 𝓘(ℝ, E) k v = v ↔ ∀ t, Commute k (γ t)) ∧
      ∀ w t, HasDerivAt (fun s => chartAd 𝓘(ℝ, E) (γ s) w)
        (-structureForm 𝓘(ℝ, E) G v (chartAd 𝓘(ℝ, E) (γ t) w)) t := by
  have : CompleteSpace A := FiniteDimensional.complete ℝ A
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  set X := repDeriv (E := E) φ v
  have hmem : ∀ t : ℝ, ∃ g : G, φ g = exp (t • X) := fun t =>
    (show X ∈ Gauge.lieAlgebra (MonoidHom.mrange φ) from
      range_repDeriv (E := E) hφ hinj ▸ mem_range_self v) t
  choose γ hγ using hmem
  have hsm : ∀ s t : ℝ, Commute (s • X) (t • X) := fun s t =>
    ((Commute.refl X).smul_left s).smul_right t
  have hadd : ∀ s t, γ (s + t) = γ s * γ t := fun s t => hinj <| by
    rw [map_mul, hγ, hγ, hγ, add_smul, exp_add_of_commute (hsm s t)]
  have h0 : γ 0 = 1 := hinj (by rw [hγ, zero_smul, exp_zero, map_one])
  have hinv : ∀ t, φ (γ t)⁻¹ = exp ((-t) • X) := fun t => by
    rw [← hγ, show γ (-t) = (γ t)⁻¹ from eq_inv_of_mul_eq_one_left (by
      rw [← hadd, neg_add_cancel, h0])]
  refine ⟨γ, hγ, ?_, h0, hadd, fun k => ⟨fun hk t => hinj ?_, fun hk => ?_⟩, fun w t => ?_⟩
  · rw [(hφ.isClosedEmbedding hinj).isEmbedding.isInducing.continuous_iff,
      show φ ∘ γ = fun t => exp (t • X) from funext hγ]
    exact exp_continuous.comp (continuous_id.smul continuous_const)
  · have hc : Commute (φ k) X := by
      have h := congrArg (repDeriv φ) hk
      rw [repDeriv_chartAd hφ] at h
      calc φ k * X = φ k * X * (φ k⁻¹ * φ k) := by
            rw [← map_mul, inv_mul_cancel, map_one, mul_one]
        _ = X * φ k := by rw [← mul_assoc, h]
    rw [map_mul, map_mul, hγ]
    exact (hc.smul_right t).exp_right
  · refine repDeriv_injective hφ hinj ?_
    rw [repDeriv_chartAd hφ]
    have hd : HasDerivAt (fun t : ℝ => exp (t • X)) X 0 := by
      simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) X (0 : ℝ)
    refine ((hd.const_mul (φ k)).mul_const (φ k⁻¹)).unique
      (hd.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_))
    simp only
    rw [← hγ, ← map_mul, ← map_mul, (hk t).eq, mul_inv_cancel_right]
  · obtain ⟨L, hL⟩ := (repDeriv (E := E) φ).toLinearMap.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 (repDeriv_injective hφ hinj))
    let Lc : A →L[ℝ] E := LinearMap.toContinuousLinearMap L
    have hLv : ∀ u, Lc (repDeriv φ u) = u := fun u => LinearMap.congr_fun hL u
    have hform : ∀ u s, chartAd 𝓘(ℝ, E) (γ s) u =
        Lc (exp (s • X) * repDeriv φ u * exp ((-s) • X)) := fun u s => by
      rw [← hγ, ← hinv, ← repDeriv_chartAd hφ, hLv]
    have hbase : ∀ u, HasDerivAt (fun s => chartAd 𝓘(ℝ, E) (γ s) u)
        (-structureForm 𝓘(ℝ, E) G v u) 0 := fun u => by
      have hd : HasDerivAt (fun t : ℝ => exp (t • X)) X 0 := by
        simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) X (0 : ℝ)
      have hd' : HasDerivAt (fun t : ℝ => exp ((-t) • X)) (-X) 0 := by
        simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) (-X) (0 : ℝ)
      refine ((Lc.hasFDerivAt.comp_hasDerivAt 0 ((hd.mul_const (repDeriv φ u)).mul hd')).congr_deriv
        ?_).congr_of_eventuallyEq (Eventually.of_forall (hform u))
      rw [show exp ((0 : ℝ) • X) = 1 by simp, show exp ((-(0 : ℝ)) • X) = 1 by simp,
        ← hLv (-structureForm 𝓘(ℝ, E) G v u), map_neg, repDeriv_structureForm hφ]
      congr 1
      simp only [X, one_mul, mul_one, mul_neg, neg_sub]
      abel
    have hsub : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id t).sub_const t
    refine ((HasDerivAt.scomp_of_eq t (hbase (chartAd 𝓘(ℝ, E) (γ t) w)) hsub
      (sub_self t).symm).congr_deriv (one_smul _ _)).congr_of_eventuallyEq
        (Eventually.of_forall fun s => ?_)
    simp only [Function.comp_apply]
    rw [← ContinuousLinearMap.comp_apply, ← chartAd_mul, ← hadd, sub_add_cancel]

end Algebra

/-- One-parameter subgroups, without a representation. -/
theorem exists_oneParameter (v : E) :
    ∃ γ : ℝ → G, Continuous γ ∧ γ 0 = 1 ∧ (∀ s t, γ (s + t) = γ s * γ t) ∧
      (∀ k, chartAd 𝓘(ℝ, E) k v = v ↔ ∀ t, Commute k (γ t)) ∧
      ∀ w t, HasDerivAt (fun s => chartAd 𝓘(ℝ, E) (γ s) w)
        (-structureForm 𝓘(ℝ, E) G v (chartAd 𝓘(ℝ, E) (γ t) w)) t := by
  obtain ⟨n, ι, hι, hinj, -⟩ := exists_injective_unitary_representation E G
  obtain ⟨γ, -, h⟩ := exists_oneParameter_of_injective hι hinj v
  exact ⟨γ, h⟩

omit [LieGroup 𝓘(ℝ, E) ∞ G] [FiniteDimensional ℝ E] [CompactSpace G] [T2Space G] in
/-- The one-parameter subgroup of a central vector acts trivially, and conversely. -/
theorem chartAd_oneParameter_eq_id_iff {v : E} {γ : ℝ → G} (h0 : γ 0 = 1)
    (hγ : ∀ w t, HasDerivAt (fun s => chartAd 𝓘(ℝ, E) (γ s) w)
      (-structureForm 𝓘(ℝ, E) G v (chartAd 𝓘(ℝ, E) (γ t) w)) t) :
    (∀ t, chartAd 𝓘(ℝ, E) (γ t) = ContinuousLinearMap.id ℝ E) ↔
      v ∈ Goldman.centerSubmodule 𝓘(ℝ, E) G := by
  rw [Goldman.mem_centerSubmodule]
  refine ⟨fun h a => ?_, fun h t => ?_⟩
  · have hd := hγ a 0
    have hconst : HasDerivAt (fun s => chartAd 𝓘(ℝ, E) (γ s) a) 0 0 :=
      (hasDerivAt_const (0 : ℝ) a).congr_of_eventuallyEq (Eventually.of_forall fun s => by simp [h s])
    rw [structureForm_swap]
    simpa [h0] using (hconst.unique hd).symm
  · ext w
    have hz : ∀ s, HasDerivAt (fun s => chartAd 𝓘(ℝ, E) (γ s) w) 0 s := fun s => by
      refine (hγ w s).congr_deriv ?_
      rw [← structureForm_swap, h]
    have he := is_const_of_deriv_eq_zero (fun s => (hz s).differentiableAt)
      (fun s => (hz s).deriv) t 0
    simpa [h0] using he

/-- **The kernel of the adjoint action** of a connected compact Lie group is the centre. -/
theorem mem_center_iff_chartAd_eq_id [ConnectedSpace G] (k : G) :
    k ∈ Subgroup.center G ↔ chartAd 𝓘(ℝ, E) k = ContinuousLinearMap.id ℝ E := by
  refine ⟨fun hk => ContinuousLinearMap.ext fun v => ?_, fun hk => Subgroup.mem_center_iff.2 ?_⟩
  · obtain ⟨γ, -, -, -, hfix, -⟩ := exists_oneParameter (G := G) v
    exact (hfix k).2 fun t => (Subgroup.mem_center_iff.1 hk (γ t)).symm
  obtain ⟨n, ι, hι, hinj, -⟩ := exists_injective_unitary_representation E G
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  let +nondep : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℂ) := .restrictScalars ℚ ℝ _
  have hcl : IsClosed (MonoidHom.mrange ι : Set (Matrix (Fin n) (Fin n) ℂ)) :=
    (isCompact_range hι).isClosed
  have hmi : ∀ y ∈ MonoidHom.mrange ι, ∃ z ∈ MonoidHom.mrange ι, y * z = 1 := by
    rintro _ ⟨g, rfl⟩
    exact ⟨ι g⁻¹, ⟨g⁻¹, rfl⟩, by rw [← map_mul, mul_inv_cancel, map_one]⟩
  obtain ⟨𝔤, h𝔤⟩ := Gauge.exists_submodule_lieAlgebra hcl
  obtain ⟨log, hmem, -, -, hexp, -⟩ := Gauge.exists_log hcl hmi 𝔤 h𝔤
  let C : Subgroup G := Subgroup.centralizer {k}
  have hC : (C : Set G) ∈ 𝓝 (1 : G) := by
    filter_upwards [(map_one ι ▸ hι.tendsto 1).eventually hexp] with g hg
    obtain ⟨v, hv⟩ : log (ι g) ∈ range (repDeriv (E := E) ι) := by
      rw [range_repDeriv hι hinj]
      exact (h𝔤 _).1 (hmem _)
    have hc : Commute (ι k) (repDeriv (E := E) ι v) := by
      have h := repDeriv_chartAd hι k v
      rw [hk, ContinuousLinearMap.id_apply] at h
      calc ι k * repDeriv (E := E) ι v
          = ι k * repDeriv (E := E) ι v * (ι k⁻¹ * ι k) := by
            rw [← map_mul, inv_mul_cancel, map_one, mul_one]
        _ = repDeriv (E := E) ι v * ι k := by rw [← mul_assoc, ← h]
    refine Subgroup.mem_centralizer_iff.2 fun y hy => ?_
    rw [mem_singleton_iff.1 hy]
    refine hinj ?_
    rw [map_mul, map_mul, ← hg ⟨g, rfl⟩, ← hv]
    exact hc.exp_right.eq
  have htop := IsClopen.eq_univ ⟨Subgroup.isClosed_of_isOpen C (Subgroup.isOpen_of_mem_nhds C hC),
    Subgroup.isOpen_of_mem_nhds C hC⟩ ⟨1, C.one_mem⟩
  intro y
  exact (Subgroup.mem_centralizer_iff.1 (htop ▸ mem_univ y : y ∈ (C : Set G)) k rfl).symm

end LieGroup
