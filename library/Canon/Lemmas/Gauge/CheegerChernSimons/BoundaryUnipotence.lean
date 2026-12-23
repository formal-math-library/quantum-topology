/-
The holonomy of a connection which is unipotent on the boundary, along the boundary.
-/
import Canon.Gauge.CheegerChernSimons
import Canon.Lemmas.Gauge.CheegerChernSimons.Basic
import Canon.Lemmas.Covering.GaugeClassesFinite
import Canon.Lemmas.Gauge.CheegerChernSimons.BoundaryReduction
import Canon.Lemmas.Gauge.CheegerChernSimons.FlagFrame
import Canon.Lemmas.Gauge.CheegerChernSimons.Transport
import Canon.Lemmas.Manifold.HalfSpaceBoundaryPaths
import Canon.Lemmas.Manifold.SmoothLoopRepresentative
import Canon.Ptolemy.BoundaryUnipotent

/-!
# Holonomy along the boundary

A flat connection on a compact three-manifold whose trivialisation reduces it over the boundary
to the group `N` of upper unitriangular matrices has transports in `N` along every path in the
boundary, so its holonomy maps every peripheral subgroup into a conjugate of `N`.

## Main results

* `Gauge.IsUnitTransport.unitriangular_of_range_subset_boundary`: transports along the boundary.
* `Gauge.Connection.IsUnipotentOnBoundary.isUnipotentOn_of_hasHolonomy`: representations conjugate
  to the holonomy are boundary-unipotent.
-/

open scoped Manifold ContDiff Real Topology Matrix.Norms.L2Operator
open Set Filter Matrix

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

variable {n : ℕ}

/-- The units whose matrix is upper unitriangular. -/
def unitriangularUnits (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℂ)ˣ :=
  {X | ∀ i j, j ≤ i → (X : Matrix (Fin n) (Fin n) ℂ) i j = (1 : Matrix (Fin n) (Fin n) ℂ) i j}

/-- A product of upper unitriangular units is one. -/
theorem mul_mem_unitriangularUnits {X Y : (Matrix (Fin n) (Fin n) ℂ)ˣ}
    (hX : X ∈ unitriangularUnits n) (hY : Y ∈ unitriangularUnits n) :
    X * Y ∈ unitriangularUnits n := by
  intro i j hij
  rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single i]
  · rw [hX i i le_rfl, hY i j hij, Matrix.one_apply_eq, one_mul]
  · intro l _ hl
    rcases lt_or_gt_of_ne hl with h | h
    · rw [hX i l h.le, Matrix.one_apply_ne h.ne', zero_mul]
    · rw [hY l j (hij.trans h.le), Matrix.one_apply_ne (hij.trans_lt h).ne', mul_zero]
  · simp

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {A : Connection (𝓡∂ 3) M (specialLinearMker n)}
  {U : Set M} {h : M → (Matrix (Fin n) (Fin n) ℂ)ˣ}

/-- Along a segment of the boundary in a chart the increments of a primitive are unitriangular. -/
theorem IsUnitPrimitiveOn.inv_mul_mem_unitriangularUnits (hu : A.IsUnipotentOnBoundary)
    (hh : IsUnitPrimitiveOn A U h) (c : M) {z₀ v : EuclideanSpace ℝ (Fin 3)} (hv : v 0 = 0)
    (hz : z₀ 0 = 0)
    (hS : ∀ s ∈ Icc (0 : ℝ) 1, z₀ + s • v ∈ (extChartAt (𝓡∂ 3) c).target)
    (hU : ∀ s ∈ Icc (0 : ℝ) 1, (extChartAt (𝓡∂ 3) c).symm (z₀ + s • v) ∈ U) :
    (h ((extChartAt (𝓡∂ 3) c).symm (z₀ + (1 : ℝ) • v)))⁻¹ *
      h ((extChartAt (𝓡∂ 3) c).symm (z₀ + (0 : ℝ) • v)) ∈ unitriangularUnits n := by
  classical
  set e := extChartAt (𝓡∂ 3) c
  set f := fun y => ((h y)⁻¹).1
  set γ : ℝ → M := fun s => e.symm (z₀ + s • v)
  have key : ∀ t, ∃ X : Matrix (Fin n) (Fin n) ℂ, (∀ i j, j ≤ i → X i j = 0) ∧
      (t ∈ Icc (0 : ℝ) 1 → HasDerivWithinAt (fun s => f (γ s)) (X * f (γ t)) (Icc 0 1) t) := by
    intro t
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    swap
    · exact ⟨0, by simp, fun h => absurd h ht⟩
    set p := γ t with hp
    have hps : p ∈ e.source := e.map_target (hS t ht)
    have hep : e p = z₀ + t • v := e.right_inv (hS t ht)
    have hpb : (𝓡∂ 3).IsBoundaryPoint p := by
      rw [Manifold.isBoundaryPoint_iff_extChartAt_apply_zero hps, hep]
      simp [hz, hv]
    have hs : p ∈ (chartAt (EuclideanHalfSpace 3) c).source := by
      rwa [← extChartAt_source (𝓡∂ 3) c]
    have h1 :=
      (mdifferentiableWithinAt_extChartAt_symm (I := 𝓡∂ 3) (hS t ht)).hasMFDerivWithinAt
    have h2 := Manifold.mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := 𝓡∂ 3) hs
    rw [hep] at h2
    rw [h2] at h1
    have hinv := hh.inv_spec (hU t ht)
    have h3 := (hinv.1.mdifferentiableAt (by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt
      (z₀ + t • v) h1
    have h4 : HasFDerivWithinAt (f ∘ e.symm) _ (range (𝓡∂ 3)) (z₀ + t • v) :=
      hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 h3
    have hline : HasDerivWithinAt (fun s : ℝ => z₀ + s • v) v (Icc 0 1) t := by
      simpa using (((hasDerivAt_id t).smul_const v).const_add z₀).hasDerivWithinAt
    have hd := h4.comp_hasDerivWithinAt t hline fun s hs' =>
      extChartAt_target_subset_range c (hS s hs')
    have hw := Circle.tangentCoordChange_symm_apply_zero hps hpb hv
    refine ⟨-(A p ![tangentCoordChange (𝓡∂ 3) c p p v]), fun i j hij => ?_, fun _ => ?_⟩
    · rw [Matrix.neg_apply, neg_eq_zero]
      exact hu p hpb _ hw i j hij
    · refine hd.congr_deriv ?_
      refine (hinv.2 _).trans ?_
      rw [neg_mul]
      rfl
  choose X hX hd using key
  set a := h (γ 0)
  intro i j hij
  exact apply_eq_one_apply_of_strictUpper (c := X) (h := fun s => f (γ s) * a.1)
    (fun t _ => hX t) (by simp [f, a]) (fun t ht => by
      have := (hd t ht).mul_const a.1
      rwa [mul_assoc] at this) (right_mem_Icc.2 zero_le_one) hij

/-- The increments of a primitive between a boundary point and the boundary points near it are
unitriangular in both directions. -/
theorem IsUnitPrimitiveOn.eventually_mem_unitriangularUnits (hu : A.IsUnipotentOnBoundary)
    (hU : IsOpen U) (hh : IsUnitPrimitiveOn A U h) {x : M} (hx : x ∈ U)
    (hxb : x ∈ (𝓡∂ 3).boundary M) :
    ∀ᶠ y in 𝓝[(𝓡∂ 3).boundary M] x,
      (h y)⁻¹ * h x ∈ unitriangularUnits n ∧ (h x)⁻¹ * h y ∈ unitriangularUnits n := by
  set e := extChartAt (𝓡∂ 3) x
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.1
    (inter_mem (extChartAt_target_mem_nhdsWithin (I := 𝓡∂ 3) x)
      (show e.symm ⁻¹' U ∈ 𝓝[range (𝓡∂ 3)] (e x) from mem_map.1
        ((map_extChartAt_symm_nhdsWithin_range (I := 𝓡∂ 3) x).symm ▸ hU.mem_nhds hx)))
  have hnear : ∀ᶠ y in 𝓝 x, y ∈ e.source ∧ e y ∈ Metric.ball (e x) r :=
    Filter.Eventually.and ((isOpen_extChartAt_source x).mem_nhds (mem_extChartAt_source x))
      ((continuousAt_extChartAt x).preimage_mem_nhds (Metric.ball_mem_nhds _ hr))
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hnear] with y hy hy'
  have hx0 : e x 0 = 0 :=
    (Manifold.isBoundaryPoint_iff_extChartAt_apply_zero (mem_extChartAt_source x)).1 hxb
  have hy0 : e y 0 = 0 := (Manifold.isBoundaryPoint_iff_extChartAt_apply_zero hy'.1).1 hy
  have seg : ∀ {p q : EuclideanSpace ℝ (Fin 3)}, p ∈ Metric.ball (e x) r →
      q ∈ Metric.ball (e x) r → p 0 = 0 → q 0 = 0 →
      (h (e.symm q))⁻¹ * h (e.symm p) ∈ unitriangularUnits n := by
    intro p q hp hq hp0 hq0
    have hr' : ∀ {u : EuclideanSpace ℝ (Fin 3)}, u 0 = 0 → u ∈ range (𝓡∂ 3) := fun hu0 => by
      rw [range_modelWithCornersEuclideanHalfSpace]
      exact hu0.ge
    have hv0 : (q - p) 0 = 0 := by simp [hp0, hq0]
    have hseg : ∀ s ∈ Icc (0 : ℝ) 1, p + s • (q - p) ∈ e.target ∩ e.symm ⁻¹' U :=
      fun s hs => hball ⟨(convex_ball (e x) r).add_smul_sub_mem hp hq hs, hr' (by simp [hp0, hq0])⟩
    have := hh.inv_mul_mem_unitriangularUnits hu x hv0 hp0 (fun s hs => (hseg s hs).1)
      fun s hs => (hseg s hs).2
    simp only [one_smul, zero_smul, add_zero, add_sub_cancel] at this
    exact this
  have h1 := seg (Metric.mem_ball_self hr) hy'.2 hx0 hy0
  have h2 := seg hy'.2 (Metric.mem_ball_self hr) hy0 hx0
  rw [e.left_inv (mem_extChartAt_source x), e.left_inv hy'.1] at h1 h2
  exact ⟨h1, h2⟩

/-- **Transports along the boundary are unitriangular.** -/
theorem IsUnitTransport.unitriangular_of_range_subset_boundary
    {τ : PathTransport M (Matrix (Fin n) (Fin n) ℂ)ˣ} (hA : A.IsFlat)
    (hu : A.IsUnipotentOnBoundary) (hτ : IsUnitTransport A τ) {a b : M} (α : Path a b)
    (hα : ∀ t, α t ∈ (𝓡∂ 3).boundary M) : (τ.toFun α)⁻¹ ∈ unitriangularUnits n := by
  set F := fun t : unitInterval => (τ.toFun (α.subpath 0 t))⁻¹
  have hloc : IsLocallyConstant fun t => F t ∈ unitriangularUnits n := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun t₀ => ?_
    obtain ⟨U, h, hU, hxU, hh⟩ := exists_isUnitPrimitiveOn A hA (α t₀)
    have hev : ∀ᶠ t in 𝓝 t₀, ((h (α t))⁻¹ * h (α t₀) ∈ unitriangularUnits n ∧
        (h (α t₀))⁻¹ * h (α t) ∈ unitriangularUnits n) ∧
        ∀ s ∈ uIcc t₀ t, α s ∈ U := by
      refine Filter.Eventually.and ?_ ?_
      · exact (tendsto_nhdsWithin_iff.2 ⟨α.continuous.continuousAt.tendsto,
          Eventually.of_forall hα⟩).eventually
            (hh.eventually_mem_unitriangularUnits hu hU hxU (hα t₀))
      · obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
          (α.continuous.continuousAt.preimage_mem_nhds (hU.mem_nhds hxU))
        filter_upwards [Metric.ball_mem_nhds t₀ hε] with t ht s hs
        refine hball ?_
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at ht ⊢
        have hs' : (s : ℝ) ∈ uIcc (t₀ : ℝ) (t : ℝ) := by
          simp only [mem_uIcc] at hs ⊢
          exact_mod_cast hs
        exact lt_of_le_of_lt (abs_sub_left_of_mem_uIcc hs') ht
    filter_upwards [hev] with t ⟨⟨h1, h2⟩, hsub⟩
    have hmem : ∀ r, α.subpath t₀ t r ∈ U := fun r => by
      obtain ⟨w, hw, hw'⟩ : α.subpath t₀ t r ∈ α '' uIcc t₀ t :=
        α.range_subpath t₀ t ▸ mem_range_self r
      exact hw' ▸ hsub w hw
    have hF : F t = (h (α t))⁻¹ * h (α t₀) * F t₀ := by
      simp only [F]
      rw [← τ.map_homotopic ⟨Path.Homotopy.subpathTransSubpath α 0 t₀ t⟩, τ.map_trans,
        hτ hU hh _ hmem]
      group
    refine propext ⟨fun ht => ?_, fun ht0 => hF ▸ mul_mem_unitriangularUnits h1 ht0⟩
    have hF' : F t₀ = (h (α t₀))⁻¹ * h (α t) * F t := by rw [hF]; group
    exact hF' ▸ mul_mem_unitriangularUnits h2 ht
  have h01 := hloc.apply_eq_of_preconnectedSpace 1 0
  have h0 : F 0 ∈ unitriangularUnits n := by
    simp only [F, Path.subpath_self, τ.map_refl, inv_one]
    exact fun i j _ => rfl
  have h1 : F 1 ∈ unitriangularUnits n := h01 ▸ h0
  simp only [F, Path.subpath_zero_one, τ.map_cast] at h1
  exact h1

variable [T2Space M] [CompactSpace M]

/-- **The holonomy of a connection unipotent on the boundary is boundary-unipotent:** a
representation conjugate to the holonomy representation of such a flat connection maps every
peripheral subgroup into a conjugate of `N`. -/
theorem Connection.IsUnipotentOnBoundary.isUnipotentOn_of_hasHolonomy
    {A : Connection (𝓡∂ 3) M (specialLinearMker n)} (hu : A.IsUnipotentOnBoundary) (hA : A.IsFlat)
    {x₀ : M} {σ : FundamentalGroup M x₀ →* specialLinearMker n} (hσ : A.HasHolonomy x₀ σ)
    {ρ : FundamentalGroup M x₀ →* SpecialLinearGroup (Fin n) ℂ} (P₀ : SpecialLinearGroup (Fin n) ℂ)
    (hP : ∀ p, (σ p : Matrix (Fin n) (Fin n) ℂ) = ↑(P₀ * ρ p * P₀⁻¹)) :
    FundamentalGroup.IsUnipotentOn ((𝓡∂ 3).boundary M) ρ := by
  obtain ⟨τ, hτ⟩ := exists_isUnitTransport A hA
  intro a γ
  let C : SpecialLinearGroup (Fin n) ℂ := ⟨(τ.toFun γ).1, hτ.map_det_eq_one hA γ⟩
  refine ⟨(C * P₀)⁻¹, fun z hz => ?_⟩
  obtain ⟨_, ⟨w, rfl⟩, rfl⟩ := hz
  induction w using Path.Homotopic.Quotient.ind with | mk α => ?_
  set α' := α.map continuous_subtype_val
  set δ := γ.symm.trans (α'.trans γ)
  have hz : (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).toMonoidHom
      (FundamentalGroup.map ⟨((↑) : (𝓡∂ 3).boundary M → M), continuous_subtype_val⟩ a
        (Path.Homotopic.Quotient.mk α)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ) := rfl
  rw [hz]
  obtain ⟨δ', hδ', hhom⟩ := Manifold.exists_contMDiffOn_loop_homotopic (I := 𝓡∂ 3)
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ))
  have hval : (σ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ)) :
      Matrix (Fin n) (Fin n) ℂ) = ((τ.toFun δ)⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ).1 := by
    rw [← τ.holonomyHom_mk δ, ← hhom, τ.holonomyHom_mk]
    exact hτ.coe_eq_of_hasHolonomy (exists_isUnitPrimitiveOn A hA) hσ δ' hδ'
  rw [hP, τ.map_trans, τ.map_trans, τ.toFun_symm] at hval
  set z := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ)
  have hN : ∀ i j, j ≤ i → ((τ.toFun α')⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ).1 i j =
      (1 : Matrix (Fin n) (Fin n) ℂ) i j :=
    hτ.unitriangular_of_range_subset_boundary hA hu α' fun t => (α t).2
  set c := τ.toFun γ
  have hC : ((C⁻¹ : SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = (c⁻¹).1 :=
    left_inv_eq_right_inv (a := (c : Matrix (Fin n) (Fin n) ℂ))
      (congrArg Subtype.val (inv_mul_cancel C)) c.mul_inv
  have key : (((C * P₀)⁻¹⁻¹ * ρ z * (C * P₀)⁻¹ : SpecialLinearGroup (Fin n) ℂ) :
      Matrix (Fin n) (Fin n) ℂ) = ((τ.toFun α')⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ).1 := by
    have e : (C * P₀)⁻¹⁻¹ * ρ z * (C * P₀)⁻¹ = C * (P₀ * ρ z * P₀⁻¹) * C⁻¹ := by group
    refine (congrArg Subtype.val e).trans ?_
    change (C : Matrix (Fin n) (Fin n) ℂ) * ((P₀ * ρ z * P₀⁻¹ : SpecialLinearGroup (Fin n) ℂ) :
      Matrix (Fin n) (Fin n) ℂ) * ((C⁻¹ : SpecialLinearGroup (Fin n) ℂ) :
      Matrix (Fin n) (Fin n) ℂ) = _
    rw [hval, hC]
    change c.1 * _ * (c⁻¹).1 = _
    rw [← Units.val_mul, ← Units.val_mul]
    congr 1
    group
  refine mem_unipotentSubgroup_iff_entries.2 fun i j hij => ?_
  rw [← Matrix.one_apply, ← hN i j hij]
  exact congrFun (congrFun key i) j

end Gauge

end
