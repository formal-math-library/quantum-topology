/-
Compact groups of matrices are Lie groups.
-/
import Canon.Lemmas.Geometry.Manifold.Slice.Basic
import Canon.Lemmas.Lie.FaithfulRepresentation
import Canon.Lemmas.Manifold.HomeomorphPullbackDiffeomorph
import Canon.Lemmas.WittenVolume.SmoothLog

/-!
# Compact Lie groups and compact groups of matrices

A compact topological group is a Lie group exactly if it has a faithful continuous representation by
complex matrices: the closed subgroup theorem and the theorem of Peter and Weyl.

## Main results

* `LieGroup.exists_lieGroup_of_injective`: a compact group in a finite-dimensional algebra is a Lie
  group.
* `LieGroup.exists_lieGroup_iff_exists_injective`: the compact Lie groups.
-/

open Function Set Topology NormedSpace Module
open scoped Manifold ContDiff

noncomputable section

namespace LieGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] {𝔸 : Type*} [NormedRing 𝔸]
  [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] {ι : G →* 𝔸}

/-- The exponential of the Lie algebra parametrises a compact group near the unit. -/
private theorem exists_slice_one (hι : Continuous ι) (hinj : Injective ι) :
    ∃ n : ℕ, Nonempty (Manifold.SliceAt 𝓘(ℝ, 𝔸) (EuclideanSpace ℝ (Fin n)) (range ι) 1) := by
  obtain ⟨𝔤, h𝔤⟩ := Gauge.exists_submodule_lieAlgebra (G := MonoidHom.mrange ι)
    (isCompact_range hι).isClosed
  have hexp (w) : ∃ g, ι g = exp (WittenVolume.ofCoordCLM (finBasis ℝ 𝔤) w) := by
    have h := (h𝔤 _).1 ((finBasis ℝ 𝔤).equivFun.symm w).2 1
    rwa [one_smul] at h
  choose ec hec using hexp
  obtain ⟨O, U, lg, hO, h1, hU, -, hlg, h2, h3⟩ :=
    WittenVolume.exists_smoothLog hι hinj h𝔤 (finBasis ℝ 𝔤) hec
  let L := EuclideanSpace.equiv (Fin (finrank ℝ 𝔤)) ℝ
  refine ⟨finrank ℝ 𝔤, ⟨{
    U := O
    V := L ⁻¹' U
    proj := fun a => L.symm (lg a)
    param := fun v => exp (WittenVolume.ofCoordCLM (finBasis ℝ 𝔤) (L v))
    isOpen_U := hO
    isOpen_V := hU.preimage L.continuous
    mem_U := h1
    contMDiffOn_proj := (L.symm.contDiff.comp_contDiffOn hlg).contMDiffOn
    contMDiffOn_param :=
      ((WittenVolume.contDiff_exp_ofCoord _).comp L.contDiff).contMDiff.contMDiffOn
    proj_param := fun v hv => ⟨⟨⟨_, hec _⟩, (h2 _ hv).1⟩, by rw [(h2 _ hv).2, L.symm_apply_apply]⟩
    param_proj := ?_ }⟩⟩
  rintro _ ⟨⟨g, rfl⟩, hg⟩
  obtain ⟨h4, h5⟩ := h3 g hg
  refine ⟨by rwa [mem_preimage, L.apply_symm_apply], ?_⟩
  rw [L.apply_symm_apply, ← hec, h5]

/-- A translate of a parametrisation near the unit. -/
private def sliceAt {n : ℕ}
    (d : Manifold.SliceAt 𝓘(ℝ, 𝔸) (EuclideanSpace ℝ (Fin n)) (range ι) 1) (g : G) :
    Manifold.SliceAt 𝓘(ℝ, 𝔸) (EuclideanSpace ℝ (Fin n)) (range ι) (ι g) where
  U := (fun a => ι g⁻¹ * a) ⁻¹' d.U
  V := d.V
  proj a := d.proj (ι g⁻¹ * a)
  param v := ι g * d.param v
  isOpen_U := d.isOpen_U.preimage (continuous_const_mul _)
  isOpen_V := d.isOpen_V
  mem_U := by
    rw [mem_preimage, ← map_mul, inv_mul_cancel, map_one]
    exact d.mem_U
  contMDiffOn_proj := d.contMDiffOn_proj.comp
    (contDiff_const.mul contDiff_id).contMDiff.contMDiffOn fun _ ha => ha
  contMDiffOn_param := (contDiff_const.mul contDiff_id).contMDiff.comp_contMDiffOn
    d.contMDiffOn_param
  proj_param v hv := by
    obtain ⟨⟨⟨a, ha⟩, h2⟩, h3⟩ := d.proj_param v hv
    have h : ι g⁻¹ * (ι g * d.param v) = d.param v := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
    exact ⟨⟨⟨g * a, by rw [map_mul, ha]⟩, by rwa [mem_preimage, h]⟩, by rwa [h]⟩
  param_proj := by
    rintro _ ⟨⟨a, rfl⟩, ha⟩
    obtain ⟨h1, h2⟩ := d.param_proj _ ⟨⟨g⁻¹ * a, map_mul _ _ _⟩, ha⟩
    exact ⟨h1, by rw [h2, ← map_mul, ← map_mul, mul_inv_cancel_left]⟩

/-- **The closed subgroup theorem**: a compact group in a finite-dimensional algebra is a Lie
group. -/
theorem exists_lieGroup_of_injective (hι : Continuous ι) (hinj : Injective ι) :
    ∃ (n : ℕ) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) G), LieGroup (𝓡 n) ∞ G := by
  have : CompleteSpace 𝔸 := FiniteDimensional.complete ℝ 𝔸
  obtain ⟨n, ⟨d⟩⟩ := exists_slice_one hι hinj
  let d' (p : range ι) : Manifold.SliceAt 𝓘(ℝ, 𝔸) (EuclideanSpace ℝ (Fin n)) (range ι) p :=
    p.2.choose_spec ▸ sliceAt d p.2.choose
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) (range ι) := Manifold.sliceChartedSpace d'
  have : IsManifold (𝓡 n) ∞ (range ι) := Manifold.isManifold_slice d'
  let e : G ≃ₜ range ι := (hι.isClosedEmbedding hinj).isEmbedding.toHomeomorph
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) G := e.chartedSpacePullback
  have hval : ContMDiff (𝓡 n) 𝓘(ℝ, 𝔸) ∞ ι :=
    (Manifold.contMDiff_slice_val d').comp (e.contMDiff_pullback (𝓡 n) ∞)
  have hinto {E H M : Type _} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
      [TopologicalSpace M] [ChartedSpace H M] {J : ModelWithCorners ℝ E H} {f : M → G}
      (hf : ContMDiff J 𝓘(ℝ, 𝔸) ∞ (ι ∘ f)) : ContMDiff J (𝓡 n) ∞ f :=
    ((e.contMDiff_pullback_symm (𝓡 n) ∞).comp (Manifold.contMDiff_slice_of_comp_val d'
      (f := e ∘ f) hf)).congr fun x => (e.symm_apply_apply _).symm
  have hM : IsManifold (𝓡 n) ∞ G := e.isManifold_pullback (𝓡 n) ∞
  refine ⟨n, inferInstance, { toIsManifold := hM, contMDiff_mul := ?_, contMDiff_inv := ?_ }⟩
  · refine hinto ?_
    have h : ContDiff ℝ ∞ fun p : 𝔸 × 𝔸 => p.1 * p.2 := contDiff_fst.mul contDiff_snd
    exact (h.contMDiff.comp ((hval.comp contMDiff_fst).prodMk_space
      (hval.comp contMDiff_snd))).congr fun p => map_mul ι p.1 p.2
  · refine hinto fun g => ?_
    have h := (contDiffAt_ringInverse ℝ (n := ∞) (ι.toHomUnits g)).contMDiffAt.comp g (hval g)
    refine h.congr_of_eventuallyEq (.of_forall fun a => ?_)
    exact (Ring.inverse_unit (ι.toHomUnits a)).symm

open scoped Matrix.Norms.L2Operator in
/-- **The compact Lie groups** are the compact groups with a faithful continuous representation by
complex matrices. -/
theorem exists_lieGroup_iff_exists_injective :
    (∃ (n : ℕ) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) G), LieGroup (𝓡 n) ∞ G) ↔
      ∃ (N : ℕ) (f : G →* GL (Fin N) ℂ), Continuous f ∧ Injective f := by
  constructor
  · rintro ⟨n, hC, hG⟩
    have : IsTopologicalGroup G := topologicalGroup_of_lieGroup (𝓡 n) ∞
    have : T1Space G := ChartedSpace.t1Space (EuclideanSpace ℝ (Fin n)) G
    obtain ⟨N, f, hf, hinj, -⟩ :=
      exists_injective_unitary_representation (EuclideanSpace ℝ (Fin n)) G
    exact ⟨N, f.toHomUnits, Units.continuous_iff.2 ⟨hf, hf.comp continuous_inv⟩,
      fun a b h => hinj (congrArg Units.val h)⟩
  · rintro ⟨N, f, hf, hinj⟩
    exact exists_lieGroup_of_injective (ι := (Units.coeHom (Matrix (Fin N) (Fin N) ℂ)).comp f)
      (Units.continuous_val.comp hf) (Units.val_injective.comp hinj)

end LieGroup
