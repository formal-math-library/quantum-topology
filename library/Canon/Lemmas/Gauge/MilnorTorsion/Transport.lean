/-
The parallel transport of a flat connection of a compact group of unitary matrices.
-/
import Canon.Lemmas.FurtherTheory.BoundaryValues.ProductIntegral
import Canon.Lemmas.Gauge.CheegerChernSimons.Transport
import Canon.Lemmas.Gauge.ReidemeisterTorsion.Compact
import Canon.Lemmas.Manifold.Divergence.ChartField

/-!
# The transport of a flat connection of a compact group

A flat connection of a compact group `G` of unitary matrices on a manifold without boundary has near
every point a primitive with values in `G`, and on a compact manifold a transport along paths with
values in `G`.

## Main results

* `Gauge.exists_isUnitPrimitiveOn_units`: primitives with values in the group.
* `Gauge.exists_isUnitTransport_units`: the transport.
-/

open scoped Manifold ContDiff Topology Matrix.Norms.L2Operator
open Set Metric Filter

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

section Chart

variable [BoundarylessManifold I M] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
  {G : Submonoid 𝔸}

/-- A flat connection read in a chart is a smooth form `a` on the target of the chart with values in
the Lie algebra that satisfies `da + a ∧ a = 0`. -/
theorem exists_chartForm (A : Connection I M G) (hA : A.IsFlat) (x₀ : M) :
    ∃ a : E → E →L[ℝ] 𝔸, ContDiffOn ℝ ∞ a (extChartAt I x₀).target ∧
      ∀ z ∈ (extChartAt I x₀).target,
        (∀ v, a z v = Manifold.formInChartB I x₀ A.toFun z ![v]) ∧
        (∀ v, a z v ∈ lieAlgebra G) ∧
        ∀ u v, fderiv ℝ a z u v - fderiv ℝ a z v u + (a z u * a z v - a z v * a z u) = 0 := by
  set L := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := 𝔸)
    (0 : Fin 1)).toContinuousLinearEquiv
  have hL : ∀ (l : E →L[ℝ] 𝔸) v, L l ![v] = l v := fun l v => rfl
  have hval : ∀ z v, L.symm (Manifold.formInChartB I x₀ A.toFun z) v =
      Manifold.formInChartB I x₀ A.toFun z ![v] := fun z v => by
    rw [← hL, L.apply_symm_apply]
  have hs : ContDiffOn ℝ ∞ (fun z => L.symm (Manifold.formInChartB I x₀ A.toFun z))
      (extChartAt I x₀).target := L.symm.contDiff.comp_contDiffOn (A.smooth' x₀)
  refine ⟨_, hs, fun z hz => ⟨hval z, fun v => ?_, fun u v => ?_⟩⟩
  · rw [hval, Manifold.formInChart_apply]
    exact A.mem_lieAlgebra' _ _
  have hz' : (extChartAt I x₀).target ∈ 𝓝 z :=
    (Manifold.isOpen_extChartAt_target_of_boundaryless x₀).mem_nhds hz
  have hd : DifferentiableAt ℝ (Manifold.formInChartB I x₀ A.toFun) z :=
    ((A.smooth' x₀).contDiffAt hz').differentiableAt (by simp)
  have hda := (hs.contDiffAt hz').differentiableAt (by simp)
  have h0 : Manifold.formInChartB I x₀ A.curvature z = 0 := by
    ext w
    rw [Manifold.formInChart_apply, hA]
    rfl
  unfold Connection.curvature at h0
  have hE : extDerivWithin (Manifold.formInChartB I x₀ A.toFun) (range I) z =
      _root_.extDeriv (Manifold.formInChartB I x₀ A.toFun) z := by
    rw [extDerivWithin, fderivWithin_of_mem_nhds
      (mem_of_superset hz' (extChartAt_target_subset_range x₀)), _root_.extDeriv]
  rw [Manifold.formInChart_add, Pi.add_apply, Manifold.formInChart_extDeriv A.smooth' x₀ hz, hE]
    at h0
  have h1 := congrArg (fun α : E [⋀^Fin 2]→L[ℝ] 𝔸 => α ![u, v]) h0
  refine Eq.trans ?_ (h1.trans rfl)
  have e : ∀ w : E, fderiv ℝ (fun y => Manifold.formInChartB I x₀ A.toFun y ![w]) z =
      (ContinuousLinearMap.apply ℝ 𝔸 w).comp
        (fderiv ℝ (fun z => L.symm (Manifold.formInChartB I x₀ A.toFun z)) z) := fun w => by
    simp only [← hval]
    exact ((ContinuousLinearMap.apply ℝ 𝔸 w).hasFDerivAt.comp z hda.hasFDerivAt).fderiv
  congr 1
  · rw [← congrFun (Manifold.extDeriv_self (Manifold.formInChartB I x₀ A.toFun)) z]
    refine ((Manifold.extDeriv_oneForm_apply hd u v).trans ?_).symm
    rw [e v, e u]
    rfl
  · have k : ∀ w : E, Manifold.formInChartB I x₀ A.toFun z ![w] =
        A.toFun ((extChartAt I x₀).symm z)
          ![tangentCoordChange I x₀ ((extChartAt I x₀).symm z) ((extChartAt I x₀).symm z) w] := by
      intro w
      rw [Manifold.formInChart_apply]
      congr 1
      funext i
      fin_cases i
      rfl
    rw [hval, hval, k, k]
    refine (Manifold.wedgeOne_apply_one (I := I) (ContinuousLinearMap.mul ℝ 𝔸) A.toFun A.toFun
      ((extChartAt I x₀).symm z) _ _).symm.trans ?_
    refine congrArg _ ?_
    funext i
    fin_cases i <;> rfl

end Chart

variable {n : ℕ} {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}

/-- An element of a compact group of unitary matrices, as an element of the group of its units. -/
def unitsOfMem (hG : G ≤ Matrix.unitaryGroup (Fin n) ℂ)
    (hc : IsCompact (G : Set (Matrix (Fin n) (Fin n) ℂ))) (a : Matrix (Fin n) (Fin n) ℂ)
    (ha : a ∈ G) : G.units :=
  ⟨⟨a, star a, Matrix.mem_unitaryGroup_iff.1 (hG ha), Matrix.mem_unitaryGroup_iff'.1 (hG ha)⟩,
    Submonoid.mem_units_iff _ _ |>.2 ⟨ha, conjTranspose_mem_of_isCompact hG hc ha⟩⟩

/-- **Primitives with values in the group.**  A flat connection of a compact group of unitary
matrices on a manifold without boundary has near every point a primitive with values in the
group. -/
theorem exists_isUnitPrimitiveOn_units [FiniteDimensional ℝ E] [BoundarylessManifold I M]
    (hG : G ≤ Matrix.unitaryGroup (Fin n) ℂ)
    (hc : IsCompact (G : Set (Matrix (Fin n) (Fin n) ℂ))) (A : Connection I M G) (hA : A.IsFlat)
    (x₀ : M) : ∃ (U : Set M) (h : M → G.units), IsOpen U ∧ x₀ ∈ U ∧
      IsUnitPrimitiveOn A U fun y => (h y : (Matrix (Fin n) (Fin n) ℂ)ˣ) := by
  classical
  obtain ⟨a, hs, hz⟩ := exists_chartForm A hA x₀
  set φ := extChartAt I x₀
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1
    (Manifold.isOpen_extChartAt_target_of_boundaryless (I := I) x₀) _ (mem_extChartAt_target x₀)
  obtain ⟨g, hg, hg1, hgd⟩ := FlatPrimitive.exists_primitive (half_lt_self hR) (hs.mono hball)
    fun z h => (hz z (hball h)).2.2
  set c := φ x₀
  have hsub : ball c (R / 2) ⊆ φ.target := (ball_subset_ball (by linarith)).trans hball
  have hcB : c ∈ ball c (R / 2) := mem_ball_self (half_pos hR)
  have hmem : ∀ z ∈ ball c (R / 2), g z ∈ G := fun z hzB => by
    have hline : ∀ t ∈ Icc (0 : ℝ) 1, c + t • (z - c) ∈ ball c (R / 2) := fun t ht =>
      (convex_ball c (R / 2)).add_smul_sub_mem hcB hzB ht
    have hcont : ContinuousOn (fun t : ℝ => a (c + t • (z - c)) (z - c)) (Icc 0 1) :=
      ((hs.continuousOn.mono hsub).comp (by fun_prop) hline).clm_apply continuousOn_const
    have h1 := FurtherTheory.BoundaryValues.mem_of_hasDerivWithinAt_mul hc.isClosed
      (k := fun t => g (c + t • (z - c))) hcont (fun t ht => (hz _ (hsub (hline t ht))).2.1 _)
      (by simp [hg1]) fun t ht => ?_
    · simpa using h1
    · have h2 : HasDerivAt (fun u : ℝ => c + u • (z - c)) (z - c) t := by
        simpa using ((hasDerivAt_id t).smul_const (z - c)).const_add c
      exact ((hgd _ (hline t ht)).comp_hasDerivAt t h2).hasDerivWithinAt
  set U := φ.source ∩ φ ⁻¹' ball c (R / 2)
  have hUo : IsOpen U := (continuousOn_extChartAt x₀).isOpen_inter_preimage
    (isOpen_extChartAt_source x₀) isOpen_ball
  have hmemU : ∀ x ∈ U, g (φ x) ∈ G := fun x hx => hmem _ hx.2
  refine ⟨U, fun x => if hx : x ∈ U then unitsOfMem hG hc _ (hmemU _ hx) else 1, hUo,
    ⟨mem_extChartAt_source x₀, hcB⟩, ?_⟩
  have hev : ∀ x ∈ U, (fun y => (((if hx : y ∈ U then unitsOfMem hG hc _ (hmemU _ hx) else 1 :
      G.units) : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ)) =ᶠ[𝓝 x]
      fun y => g (φ y) := fun x hx => by
    filter_upwards [hUo.mem_nhds hx] with y hy
    rw [dif_pos hy]
    rfl
  refine ⟨fun x hx => ?_, fun x hx v => ?_⟩
  · have hxc : x ∈ (chartAt H x₀).source := by rw [← extChartAt_source (I := I)]; exact hx.1
    exact (hg.contMDiff.contMDiffAt.comp x
      (contMDiffAt_extChartAt' (I := I) hxc)).congr_of_eventuallyEq (hev x hx)
  · have hxc : x ∈ (chartAt H x₀).source := by rw [← extChartAt_source (I := I)]; exact hx.1
    have hm : HasMFDerivAt I 𝓘(ℝ, E) φ x (mfderiv I 𝓘(ℝ, E) φ x) :=
      (mdifferentiableAt_extChartAt hxc).hasMFDerivAt
    have hmd := ((hgd (φ x) hx.2).hasMFDerivAt.comp x hm).mfderiv
    have hval : a (φ x) (tangentCoordChange I x x₀ x v) = A x ![v] := by
      rw [(hz _ (hsub hx.2)).1, Manifold.formInChart_apply, φ.left_inv hx.1]
      congr 1
      funext k
      fin_cases k
      show tangentCoordChange I x₀ x x (tangentCoordChange I x x₀ x v) = v
      exact (tangentCoordChange_comp ⟨⟨mem_extChartAt_source x, hx.1⟩,
        mem_extChartAt_source x⟩).trans (tangentCoordChange_self (mem_extChartAt_source x))
    rw [(hev x hx).mfderiv_eq]
    beta_reduce
    rw [dif_pos hx]
    refine (congrArg (fun L : TangentSpace I x →L[ℝ] Matrix (Fin n) (Fin n) ℂ => L v) hmd).trans ?_
    rw [← hval, Manifold.mfderiv_extChartAt_eq_tangentCoordChange hxc]
    rfl

/-- **The transport.**  A flat connection of a compact group of unitary matrices on a compact
manifold without boundary has a transport with values in the group. -/
theorem exists_isUnitTransport_units [FiniteDimensional ℝ E] [BoundarylessManifold I M]
    [CompactSpace M] (hG : G ≤ Matrix.unitaryGroup (Fin n) ℂ)
    (hc : IsCompact (G : Set (Matrix (Fin n) (Fin n) ℂ))) (A : Connection I M G) (hA : A.IsFlat) :
    ∃ τ : PathTransport M G.units, IsUnitTransport A (τ.map G.units.subtype) := by
  choose U h hUo hxU hh using exists_isUnitPrimitiveOn_units hG hc A hA
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hUo fun x _ => mem_iUnion.2 ⟨x, hxU x⟩
  obtain ⟨Ψ, hΨ, hΨi⟩ := VanKampen.exists_isCocycleOn_iUnion (fun i : t => hUo i)
    (fun i : t => h i) fun i j x hx => by
      filter_upwards [((hh i).mono inter_subset_left).eventually_mul_inv_eq
        ((hUo i).inter (hUo j)) ((hh j).mono inter_subset_right) hx] with y hy
      exact Subtype.ext hy
  have hall : ∀ x, x ∈ ⋃ i : t, U i := fun x => by
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (ht (mem_univ x))
    exact mem_iUnion.2 ⟨⟨i, hi⟩, hxi⟩
  let ι : C(M, (⋃ i : t, U i : Set M)) := ⟨fun x => ⟨x, hall x⟩, continuous_id.subtype_mk _⟩
  let τ : PathTransport M G.units :=
    { toFun := fun γ => Ψ _ _ γ
      map_trans := fun γ γ' => hΨ.1 γ γ' (fun t => hall _) fun t => hall _
      map_homotopic := fun {x y γ γ'} hγ => hΨ.2 γ γ' (fun t => hall _) (fun t => hall _)
        (Path.Homotopic.of_forall_eq (p' := γ.map ι.continuous) (q' := γ'.map ι.continuous)
          (fun t => rfl) (fun t => rfl) (hγ.map ι)) }
  refine ⟨τ, IsUnitTransport.of_forall_exists fun x => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hall x)
  exact ⟨U i, fun y => h i y, hUo i, hi, hh i, fun a b γ hγ =>
    congrArg G.units.subtype (hΨi i γ hγ)⟩

end Gauge
