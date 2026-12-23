/-
Faithful representations of compact Lie groups.
-/
import Canon.Lemmas.Goldman.LieGroup.LogDerivative
import Canon.Lemmas.Topology.CompactGroupSeparation
import Canon.Lemmas.WittenVolume.Semisimple

/-!
# Compact Lie groups are groups of unitary matrices

A Lie group has no small subgroups: in the chart at the identity squaring is close to doubling,
so the powers `h ^ (2 ^ n)` of an element other than `1` leave a fixed neighbourhood.  With the
separation of points by finite dimensional translation invariant spaces of functions this gives a
faithful unitary representation of a compact Lie group.

## Main results

* `LieGroup.exists_nhds_one_forall_subgroup_eq_bot`: no small subgroups.
* `LieGroup.exists_injective_unitary_representation`: a faithful unitary representation.
-/

open Filter Function Matrix
open scoped Manifold ContDiff Topology

noncomputable section

namespace LieGroup

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
  (G : Type*) [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]

/-- In the chart at the identity squaring has twice the identity as derivative. -/
theorem hasFDerivAt_chart_sq :
    HasFDerivAt (fun a => ChartCalculus.chart 𝓘(ℝ, E) G
        (ChartCalculus.param 𝓘(ℝ, E) G a * ChartCalculus.param 𝓘(ℝ, E) G a))
      ((2 : ℝ) • ContinuousLinearMap.id ℝ E) (ChartCalculus.origin 𝓘(ℝ, E) G) := by
  let o := ChartCalculus.origin 𝓘(ℝ, E) G
  let p := ChartCalculus.param 𝓘(ℝ, E) G
  let F : E × E → E := fun z => ChartCalculus.chart 𝓘(ℝ, E) G (p z.1 * p z.2)
  have hp := ChartCalculus.contMDiffAt_param 𝓘(ℝ, E) (G := G) (mem_extChartAt_target 1)
  have hF : DifferentiableAt ℝ F (o, o) :=
    (ChartCalculus.contDiffAt_chart_comp_of_eq_one 𝓘(ℝ, E)
      (ChartCalculus.contMDiffAt_mul_uncurry 𝓘(ℝ, E) hp hp)
      (show p o * p o = 1 by simp only [p, o, ChartCalculus.param_origin, one_mul])).differentiableAt
        (by simp)
  have h1 := hF.hasFDerivAt.comp (f := fun b => (b, o)) o
    ((hasFDerivAt_id o).prodMk (hasFDerivAt_const o o))
  have h2 := hF.hasFDerivAt.comp (f := fun b => (o, b)) o
    ((hasFDerivAt_const o o).prodMk (hasFDerivAt_id o))
  have e1 : F ∘ (fun b => (b, o)) = fun b => ChartCalculus.chart 𝓘(ℝ, E) G (p b) := by
    funext b
    simp [F, p, o]
  have e2 : F ∘ (fun b => (o, b)) = fun b => ChartCalculus.chart 𝓘(ℝ, E) G (p b) := by
    funext b
    simp [F, p, o]
  rw [e1] at h1
  rw [e2] at h2
  have hid : HasFDerivAt (fun b => ChartCalculus.chart 𝓘(ℝ, E) G (p b))
      (ContinuousLinearMap.id ℝ E) o :=
    (hasFDerivAt_id o).congr_of_eventuallyEq (ChartCalculus.chart_param_eventuallyEq 𝓘(ℝ, E))
  have h := hF.hasFDerivAt.comp (f := fun b => (b, b)) o
    ((hasFDerivAt_id o).prodMk (hasFDerivAt_id o))
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  have hl := DFunLike.congr_fun (h1.unique hid) v
  have hr := DFunLike.congr_fun (h2.unique hid) v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, _root_.zero_apply] at hl hr ⊢
  rw [show ((v, v) : E × E) = (v, 0) + (0, v) by simp, map_add, hl, hr, _root_.smul_apply,
    ContinuousLinearMap.id_apply, two_smul]

include E in
/-- **No small subgroups.** Some neighbourhood of the identity of a Lie group contains no subgroup
other than the trivial one. -/
theorem exists_nhds_one_forall_subgroup_eq_bot :
    ∃ U ∈ 𝓝 (1 : G), ∀ H : Subgroup G, (H : Set G) ⊆ U → H = ⊥ := by
  let o := ChartCalculus.origin 𝓘(ℝ, E) G
  let p := ChartCalculus.param 𝓘(ℝ, E) G
  let c := ChartCalculus.chart 𝓘(ℝ, E) G
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1
    ((hasFDerivAt_chart_sq E G).isLittleO.def (by norm_num : (0 : ℝ) < 1 / 2))
  refine ⟨(extChartAt 𝓘(ℝ, E) (1 : G)).source ∩ c ⁻¹' Metric.ball o r,
    inter_mem (extChartAt_source_mem_nhds 1)
      ((continuousAt_extChartAt (I := 𝓘(ℝ, E)) (1 : G)).preimage_mem_nhds
        (Metric.ball_mem_nhds o hr)),
    fun H hH => (Subgroup.eq_bot_iff_forall H).2 fun h hh => ?_⟩
  let a : ℕ → E := fun k => c (h ^ 2 ^ k)
  have hmem : ∀ k, h ^ 2 ^ k ∈ (extChartAt 𝓘(ℝ, E) (1 : G)).source ∧ dist (a k) o < r := fun k =>
    hH (H.pow_mem hh _)
  have hp : ∀ k, p (a k) = h ^ 2 ^ k := fun k =>
    (extChartAt 𝓘(ℝ, E) (1 : G)).left_inv (hmem k).1
  have hstep : ∀ k, 3 / 2 * ‖a k - o‖ ≤ ‖a (k + 1) - o‖ := fun k => by
    have h0 := hball (hmem k).2
    have e1 : c (p (a k) * p (a k)) = a (k + 1) := by
      rw [hp, ← pow_add, ← mul_two, ← pow_succ]
    have e2 : c (p o * p o) = o := by simp [c, p, o]
    simp only [_root_.smul_apply, ContinuousLinearMap.id_apply] at h0
    rw [show ChartCalculus.chart 𝓘(ℝ, E) G _ = a (k + 1) from e1,
      show ChartCalculus.chart 𝓘(ℝ, E) G _ = o from e2] at h0
    have h1 := norm_le_norm_add_norm_sub (a (k + 1) - o) ((2 : ℝ) • (a k - o))
    rw [norm_sub_rev, norm_smul, Real.norm_two] at h1
    have h0' : ‖a (k + 1) - o - (2 : ℝ) • (a k - o)‖ ≤ 1 / 2 * ‖a k - o‖ := h0
    linarith [norm_sub_rev o (a (k + 1))]
  have hgrow : ∀ k, (3 / 2 : ℝ) ^ k * ‖a 0 - o‖ ≤ ‖a k - o‖ := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      linarith [hstep k]
  have h0 : a 0 = o := by
    by_contra hne
    have hpos : 0 < ‖a 0 - o‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (r / ‖a 0 - o‖) (by norm_num : (1 : ℝ) < 3 / 2)
    rw [div_lt_iff₀ hpos] at hk
    have := (hmem k).2
    rw [dist_eq_norm] at this
    linarith [hgrow k]
  have := hp 0
  rw [h0] at this
  simpa [p, o] using this.symm

include E in
/-- **A compact Lie group is a group of unitary matrices**: it has a faithful continuous unitary
representation of finite degree. -/
theorem exists_injective_unitary_representation [CompactSpace G] [T2Space G] :
    ∃ (n : ℕ) (ι : G →* Matrix (Fin n) (Fin n) ℂ), Continuous ι ∧ Injective ι ∧
      ∀ g, ι g ∈ unitaryGroup (Fin n) ℂ := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  obtain ⟨U, hU, hsub⟩ := exists_nhds_one_forall_subgroup_eq_bot E G
  obtain ⟨U', hU', hU'o, h1⟩ := mem_nhds_iff.1 hU
  have hV : ∀ g : (U'ᶜ : Set G), ∃ V : Submodule ℝ C(G, ℝ), FiniteDimensional ℝ V ∧
      (∀ a, ∀ f ∈ V, CompactGroup.translate a f ∈ V) ∧
        ∃ f ∈ V, CompactGroup.translate (g : G) f ≠ f := fun g =>
    CompactGroup.exists_submodule_translate_ne fun h => g.2 (h ▸ h1)
  choose V hVfin hVinv f hf hmove using hV
  obtain ⟨t, ht⟩ := hU'o.isClosed_compl.isCompact.elim_finite_subcover
    (fun g : (U'ᶜ : Set G) => {x | CompactGroup.translate x (f g) ≠ f g})
    (fun g => isOpen_ne_fun (CompactGroup.continuous_translate (f g)) continuous_const)
    fun x hx => Set.mem_iUnion.2 ⟨⟨x, hx⟩, hmove _⟩
  let W : Submodule ℝ C(G, ℝ) := ⨆ g : t, V g
  have : FiniteDimensional ℝ W := Submodule.finiteDimensional_iSup _
  have hW : ∀ a, ∀ φ ∈ W, CompactGroup.translate a φ ∈ W := fun a φ hφ => by
    induction hφ using Submodule.iSup_induction' with
    | mem g φ hφ => exact Submodule.mem_iSup_of_mem g (hVinv g a φ hφ)
    | zero => simp
    | add φ ψ _ _ h h' => rw [map_add]; exact W.add_mem h h'
  let ρ : G →* Module.End ℝ W :=
    { toFun := fun a => (CompactGroup.translate a).toLinearMap.restrict (hW a)
      map_one' := LinearMap.ext fun φ => Subtype.ext (CompactGroup.translate_one _)
      map_mul' := fun a b => LinearMap.ext fun φ => Subtype.ext
        (CompactGroup.translate_mul a b _) }
  let b := Module.finBasis ℝ W
  let π : G →* Matrix (Fin (Module.finrank ℝ W)) (Fin (Module.finrank ℝ W)) ℂ :=
    ((algebraMap ℝ ℂ).mapMatrix.toMonoidHom.comp
      (LinearMap.toMatrixAlgEquiv b).toAlgHom.toMonoidHom).comp ρ
  have hπ : Continuous π := continuous_matrix fun i j => by
    have hc : Continuous fun a => (⟨CompactGroup.translate a (b j : C(G, ℝ)),
        hW a _ (b j).2⟩ : W) := (CompactGroup.continuous_translate _).subtype_mk _
    refine Complex.continuous_ofReal.comp ?_
    refine ((b.coord i).continuous_of_finiteDimensional.comp hc).congr fun a => ?_
    simp only [Function.comp_apply, Module.Basis.coord_apply]
    exact (LinearMap.toMatrixAlgEquiv_apply b (ρ a) i j).symm
  have hinj : Injective π := by
    refine (MonoidHom.ker_eq_bot_iff π).1 (hsub _ fun x hx => hU' ?_)
    by_contra hxU
    obtain ⟨g, hgt, hg⟩ := Set.mem_iUnion₂.1 (ht hxU)
    have hρ : ρ x = 1 := (LinearMap.toMatrixAlgEquiv b).injective (Matrix.map_injective
      (algebraMap ℝ ℂ).injective (hx.trans (by simp [Matrix.map_one])))
    have h' := congrArg Subtype.val (DFunLike.congr_fun hρ
      ⟨f g, Submodule.mem_iSup_of_mem (⟨g, hgt⟩ : t) (hf g)⟩)
    exact hg h'
  obtain ⟨P, Q, ι, hPQ, hQP, hι, hu, hιP⟩ := WittenVolume.exists_conj_unitary hπ
  refine ⟨_, ι, hι, fun x y hxy => hinj ?_, hu⟩
  rw [hιP, hιP] at hxy
  simpa [← Matrix.mul_assoc, hQP, Matrix.mul_assoc _ Q P] using
    congrArg (fun M => Q * M * P) hxy

end LieGroup
