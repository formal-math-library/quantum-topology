/-
A small tetrahedron in a hyperbolic manifold, joined to four points at infinity.
-/
import Canon.Hyperbolic.IdealVertex
import Canon.Hyperbolic.Manifold
import Canon.TuraevViro.GluedTetrahedra
import Canon.Lemmas.Hyperbolic.CuspModel
import Canon.Lemmas.Hyperbolic.IdealVertex
import Canon.Lemmas.Hyperbolic.OrientationCharacter
import Canon.Lemmas.Knot.BorromeanComplement
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# A small tetrahedron joined to four points at infinity

A projection from hyperbolic space is injective near every point, so a small tetrahedron of the
upper half-space goes injectively into the quotient, and each of its points is joined by a path to
any point at infinity.  This is the raw material of examples of developed shapes.

## Main results

* `Hyperbolic.exists_path_idealNhds`: a path from a point to a point at infinity.
* `Hyperbolic.exists_injective_truncatedTetrahedron`: a lifted truncated tetrahedron of a
  structure of finite volume on the complement of the Borromean rings, with a group that preserves
  orientation, that maps injectively.
-/

noncomputable section

open Filter Set
open scoped Manifold Topology OnePoint

namespace Hyperbolic

/-- A path of the upper half-space runs from any point to any point at infinity. -/
theorem exists_path_idealNhds (p : UpperHalfSpace) (w : OnePoint ℂ) :
    ∃ γ : C(↥(Ioc (0 : ℝ) 1), UpperHalfSpace), γ ⟨1, right_mem_Ioc.2 one_pos⟩ = p ∧
      Tendsto γ (comap Subtype.val (𝓝 0)) (idealNhds w) := by
  induction w using OnePoint.rec with
  | infty =>
    refine ⟨⟨fun r => UpperHalfSpace.mk p.z (p.t / r) (div_pos p.t_pos r.2.1),
      continuous_induced_rng.2 (continuous_const.prodMk
        (continuous_const.div continuous_subtype_val fun r => r.2.1.ne'))⟩, ?_, ?_⟩
    · exact UpperHalfSpace.ext rfl (div_one _)
    · rw [tendsto_idealNhds_infty_iff, ← Metric.cobounded_eq_cocompact,
        ← tendsto_norm_atTop_iff_cobounded]
      refine tendsto_atTop_mono (fun r => norm_snd_le (p.z, p.t / (r : ℝ))) ?_
      refine tendsto_abs_atTop_atTop.comp ?_
      have h0 : Tendsto (fun r : ↥(Ioc (0 : ℝ) 1) => (r : ℝ))
          (comap Subtype.val (𝓝 0)) (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_comap
          (Eventually.of_forall fun r => r.2.1)
      simpa [div_eq_mul_inv] using
        Tendsto.const_mul_atTop p.t_pos (tendsto_inv_nhdsGT_zero.comp h0)
  | coe b =>
    refine ⟨⟨fun r => UpperHalfSpace.mk (b + ((r : ℝ) : ℂ) * (p.z - b))
      ((r : ℝ) * p.t) (mul_pos r.2.1 p.t_pos),
      continuous_induced_rng.2 (by fun_prop)⟩, ?_, ?_⟩
    · exact UpperHalfSpace.ext (show b + ((1 : ℝ) : ℂ) * (p.z - b) = p.z by simp) (one_mul _)
    · rw [tendsto_idealNhds_coe_iff]
      have h : Continuous fun r : ℝ => ((b + (r : ℂ) * (p.z - b), r * p.t) : ℂ × ℝ) := by
        fun_prop
      have h' := (h.tendsto 0).comp
        (tendsto_comap (f := (Subtype.val : ↥(Ioc (0 : ℝ) 1) → ℝ)) (x := 𝓝 0))
      simp only [Complex.ofReal_zero, zero_mul, add_zero] at h'
      exact h'

open TuraevViro in
/-- A truncated tetrahedron is lifted to hyperbolic space so that it maps injectively to the
complement of the Borromean rings, with a structure of finite volume whose group preserves
orientation. -/
theorem exists_injective_truncatedTetrahedron :
    ∃ (S : CompleteStructure ↥Knot.borromeanRings.complement)
      (l : C(↥(truncatedTetrahedron fun _ => True), UpperHalfSpace)),
      S.volume < ⊤ ∧ S.Γ ≤ orientationPreserving ∧ Function.Injective fun x => S.proj (l x) := by
  obtain ⟨S, -, hS⟩ := Knot.exists_completeStructure_complement_borromeanRings
  have hΓ : S.Γ ≤ orientationPreserving := by
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    let st := stereographic' 3 (Knot.borromeanRings 0 0)
    have hsub : (Knot.borromeanRings.complement :
        Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ⊆ st.source := fun x hx => by
      rw [show st.source = {Knot.borromeanRings 0 0}ᶜ from stereographic'_source _]
      exact fun h => (Knot.borromeanRings.mem_complement x).1 hx 0 0
        (Set.mem_singleton_iff.1 h).symm
    let c : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℂ × ℝ :=
      ContinuousLinearEquiv.ofFinrankEq (by simp [Complex.finrank_real_complex])
    exact S.Γ_le_orientationPreserving_of_isOpenEmbedding (c.toHomeomorph.isOpenEmbedding.comp
      (st.isOpenEmbedding_restrict.comp (Topology.IsOpenEmbedding.inclusion hsub
        (Knot.borromeanRings.complement.2.preimage continuous_subtype_val))))
  let p : UpperHalfSpace := UpperHalfSpace.mk 0 1 one_pos
  obtain ⟨U, hUo, hpU, hinj⟩ := S.proj_isCoveringMap.isLocalHomeomorph.isLocallyInjective p
  have hUn : U ∈ comap (fun q : UpperHalfSpace => (q.z, q.t)) (𝓝 ((0 : ℂ), (1 : ℝ))) := by
    rw [show ((0 : ℂ), (1 : ℝ)) = (p.z, p.t) from rfl,
      ← nhds_induced (fun q : UpperHalfSpace => (q.z, q.t)) p]
    exact hUo.mem_nhds hpU
  obtain ⟨V, hV, hVU⟩ := mem_comap.1 hUn
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hV
  let ε : ℝ := min δ 1 / 4
  have hε : 0 < ε ∧ 3 * ε < δ ∧ 3 * ε < 1 := by
    have := min_le_left δ 1
    have := min_le_right δ 1
    have := lt_min hδ one_pos
    refine ⟨?_, ?_, ?_⟩ <;> simp only [ε] <;> linarith
  have hpos : ∀ x : ↥(truncatedTetrahedron fun _ => True), 0 < 1 + ε * (x : Fin 4 → ℝ) 2 :=
    fun x => add_pos_of_pos_of_nonneg one_pos (mul_nonneg hε.1.le (x.2.1.1 2))
  let f : ↥(truncatedTetrahedron fun _ => True) → UpperHalfSpace := fun x =>
    UpperHalfSpace.mk ((ε * (x : Fin 4 → ℝ) 0 : ℝ) + (ε * (x : Fin 4 → ℝ) 1 : ℝ) * Complex.I)
      (1 + ε * (x : Fin 4 → ℝ) 2) (hpos x)
  have hf : Continuous f := by
    refine continuous_induced_rng.2 ?_
    show Continuous fun x : ↥(truncatedTetrahedron fun _ => True) =>
      ((((ε * (x : Fin 4 → ℝ) 0 : ℝ) : ℂ) + (ε * (x : Fin 4 → ℝ) 1 : ℝ) * Complex.I,
        1 + ε * (x : Fin 4 → ℝ) 2) : ℂ × ℝ)
    have hi : ∀ i, Continuous fun x : ↥(truncatedTetrahedron fun _ => True) =>
        ε * (x : Fin 4 → ℝ) i := fun i =>
      continuous_const.mul ((continuous_apply i).comp continuous_subtype_val)
    exact (((Complex.continuous_ofReal.comp (hi 0)).add
      ((Complex.continuous_ofReal.comp (hi 1)).mul continuous_const))).prodMk
        (continuous_const.add (hi 2))
  have hmem : ∀ x, f x ∈ U := fun x => by
    refine hVU (hball ?_)
    have h : ∀ i, 0 ≤ (x : Fin 4 → ℝ) i ∧ (x : Fin 4 → ℝ) i ≤ 1 := fun i =>
      ⟨x.2.1.1 i, (x.2.2 i trivial).trans (by norm_num)⟩
    have hb : ∀ i, ‖ε * (x : Fin 4 → ℝ) i‖ ≤ ε := fun i => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hε.1.le (h i).1)]
      exact mul_le_of_le_one_right hε.1.le (h i).2
    rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def, max_lt_iff]
    refine ⟨lt_of_le_of_lt (b := ε + ε) ?_ (by linarith), ?_⟩
    · simp only [Prod.fst_sub, sub_zero, f, UpperHalfSpace.mk_z]
      refine (norm_add_le ((ε * (x : Fin 4 → ℝ) 0 : ℝ) : ℂ)
        ((ε * (x : Fin 4 → ℝ) 1 : ℝ) * Complex.I)).trans (add_le_add ?_ ?_)
      · rw [Complex.norm_real]; exact hb 0
      · rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real]; exact hb 1
    · simpa [f] using lt_of_le_of_lt (hb 2) (by linarith)
  refine ⟨S, ⟨f, hf⟩, hS, hΓ, fun x y hxy => Subtype.ext ?_⟩
  have e := hinj (hmem x) (hmem y) hxy
  have e0 : (x : Fin 4 → ℝ) 0 = (y : Fin 4 → ℝ) 0 := by
    simpa [f, hε.1.ne'] using congrArg (fun q : UpperHalfSpace => q.z.re) e
  have e1 : (x : Fin 4 → ℝ) 1 = (y : Fin 4 → ℝ) 1 := by
    simpa [f, hε.1.ne'] using congrArg (fun q : UpperHalfSpace => q.z.im) e
  have e2 : (x : Fin 4 → ℝ) 2 = (y : Fin 4 → ℝ) 2 := by
    simpa [f, hε.1.ne'] using congrArg (fun q : UpperHalfSpace => q.t) e
  have sx := x.2.1.2
  have sy := y.2.1.2
  rw [Fin.sum_univ_four] at sx sy
  funext i
  fin_cases i
  exacts [e0, e1, e2, by show (x : Fin 4 → ℝ) 3 = (y : Fin 4 → ℝ) 3; linarith]

end Hyperbolic
