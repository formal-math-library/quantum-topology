/-
Subsets of codimension two of a manifold with a surface of cone angle `π`.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Thin.Image
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.ConeManifold
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Basic

/-!
# Thin subsets of manifolds with a surface of cone angle `π`

A submanifold of codimension two along which a manifold has the cone angle `π` is thin in the
orbifold, together with closed sets which have codimension two off it.

## Main result

* `FurtherProofs.Orbifold.ConeManifold.isThin`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Module Manifold

noncomputable section

namespace FurtherProofs.Orbifold.ConeManifold

open OrbifoldSpace
open InstantonKnot (IsThin isThin_of_countable isThin_of_image)

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  [J.Boundaryless] {M : Type} [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M] [T2Space M]
  [SigmaCompactSpace M] {D : ConeStructure J M} {n : ℕ} {G : Type*} [NormedAddCommGroup G]
  [NormedSpace ℝ G] [FiniteDimensional ℝ G]

/-- The zeros of the equations are thin. -/
private theorem isThin_zeros (T : MetricFrame 𝓘(ℝ, F) (ConeManifold D) n)
    (hG : finrank ℝ F = finrank ℝ G + 2) :
    IsThin T.cover ((proj : _ → ConeManifold D) ⁻¹' D.zeros) := by
  have hc := isClosed_singularSet (I := 𝓘(ℝ, F)) (X := ConeManifold D)
  rw [singularSet_eq] at hc
  refine isThin_of_image G hG.ge (IsClosed.preimage continuous_proj hc) fun y hy => ?_
  obtain ⟨k, w, hk, h⟩ := isCoverAt y
  have h0 := (D.isEquationSystem.eq_zero_iff hk).2 hy
  obtain ⟨t, ht, ht0⟩ := exists_coordinates hG (D.surjective_mfderiv hk h0)
  obtain ⟨Φ, hΦ, hΦe⟩ := h.isLocalDiffeomorphAt hG
    ((D.eventually_contMDiffAt hk).self_of_nhds.mdifferentiableAt (by simp)) ht ht0
  let p : Cover 𝓘(ℝ, F) (ConeManifold D) → M := proj
  have hp : Continuous p := (continuous_proj : Continuous (proj : _ → ConeManifold D))
  have h1 : ∀ᶠ u in 𝓝 y, p u ∈ D.source k :=
    hp.continuousAt.eventually ((D.isEquationSystem.isOpen k).mem_nhds hk)
  refine ⟨_, inter_mem (Φ.open_source.mem_nhds hΦ) (h1.and h.eventually_sq),
    fun v => Φ.toOpenPartialHomeomorph.symm (0, v), Prod.mk 0 ⁻¹' Φ.target,
    Φ.open_target.preimage (Continuous.prodMk_right 0),
    (Φ.contMDiffOn_invFun.of_le (by simp)).comp
      (contMDiff_const.prodMk contMDiff_id).contMDiffOn fun _ hv => hv, ?_⟩
  rintro u ⟨hu, huΦ, huk, hus⟩
  have h2 : w u = 0 := (pow_eq_zero_iff two_ne_zero).1
    (hus.trans ((D.isEquationSystem.eq_zero_iff huk).2 hu))
  have h3 : Φ u = (0, t (p u)) := (hΦe huΦ).symm.trans (congrArg (·, t (p u)) h2)
  exact ⟨t (p u), (congrArg (· ∈ Φ.target) h3).mp (Φ.map_source huΦ),
    (congrArg Φ.toOpenPartialHomeomorph.symm h3).symm.trans (Φ.left_inv huΦ)⟩

/-- **Codimension two**: the zeros of the equations are thin, together with a closed set which has
codimension two off them. -/
theorem isThin (T : MetricFrame 𝓘(ℝ, F) (ConeManifold D) n) (hG : finrank ℝ F = finrank ℝ G + 2)
    {P : Set M} (hP : IsClosed P) (h : ∀ x ∈ P, x ∉ D.zeros → ∃ U ∈ 𝓝 x, ∃ (φ : G → M) (O : Set G),
      IsOpen O ∧ ContMDiffOn 𝓘(ℝ, G) J 1 φ O ∧ P ∩ U ⊆ φ '' O) :
    IsThin T.cover ((proj : _ → ConeManifold D) ⁻¹' (D.zeros ∪ P)) := by
  let p : Cover 𝓘(ℝ, F) (ConeManifold D) → M := proj
  have hp : Continuous p := (continuous_proj : Continuous (proj : _ → ConeManifold D))
  have hZ := isThin_zeros T hG
  have := metrizableSpace 𝓘(ℝ, F) (Cover 𝓘(ℝ, F) (ConeManifold D))
  let _ := TopologicalSpace.metrizableSpaceMetric (Cover 𝓘(ℝ, F) (ConeManifold D))
  obtain ⟨A, hA, hAZ, hAu, -⟩ := hZ.isClosed.isOpen_compl.exists_iUnion_isClosed
  have hPA (m : ℕ) : IsThin T.cover (p ⁻¹' P ∩ A m) := by
    refine isThin_of_image G hG.ge ((hP.preimage hp).inter (hA m)) fun y hy => ?_
    have hy0 : p y ∉ D.zeros := hAZ m hy.2
    obtain ⟨U, hU, φ, O, hO, hφ, hPU⟩ := h (p y) hy.1 hy0
    obtain ⟨k, w, hk, h1⟩ := isCoverAt y
    obtain ⟨Ψ, hΨ, hΨe⟩ := h1.isLocalDiffeomorphAt_proj rfl
      ((D.eventually_contMDiffAt hk).self_of_nhds.mdifferentiableAt (by simp))
      (mt (D.isEquationSystem.eq_zero_iff hk).1 hy0)
    refine ⟨_, inter_mem (Ψ.open_source.mem_nhds hΨ) (hp.continuousAt hU),
      fun v => Ψ.toOpenPartialHomeomorph.symm (φ v), _,
      hφ.continuousOn.isOpen_inter_preimage hO Ψ.open_target,
      (Ψ.contMDiffOn_invFun.of_le (by simp)).comp (hφ.mono inter_subset_left) fun _ hv => hv.2, ?_⟩
    rintro u ⟨⟨huP, -⟩, huΨ, huU⟩
    obtain ⟨v, hv, hvu⟩ := hPU ⟨huP, huU⟩
    have h2 : φ v = Ψ u := hvu.trans (hΨe huΨ)
    exact ⟨v, ⟨hv, (congrArg (· ∈ Ψ.target) h2).mpr (Ψ.map_source huΨ)⟩,
      (congrArg Ψ.toOpenPartialHomeomorph.symm h2).trans (Ψ.left_inv huΨ)⟩
  refine isThin_of_countable
    (A := fun o : Option ℕ => o.elim (p ⁻¹' D.zeros) fun m => p ⁻¹' P ∩ A m)
    (Option.rec hZ hPA) (hZ.isClosed.union (hP.preimage hp)) fun u hu => ?_
  by_cases h0 : p u ∈ D.zeros
  · exact mem_iUnion.2 ⟨none, h0⟩
  · obtain ⟨m, hm⟩ := mem_iUnion.1 (hAu.ge h0)
    exact mem_iUnion.2 ⟨some m, hu.resolve_left h0, hm⟩

end FurtherProofs.Orbifold.ConeManifold
