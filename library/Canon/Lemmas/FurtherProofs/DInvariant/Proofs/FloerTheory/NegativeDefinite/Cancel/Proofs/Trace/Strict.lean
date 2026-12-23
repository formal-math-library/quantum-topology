import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Dictionary.Value
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Square.Nonpos
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Third.TraceBetti

/-!
# Definite traces

A rational class of the trace of a two-handle between rational homology spheres with square zero
is zero: the number `Λ` of its cocycle is zero, and `Λ` is the value on a circle of the class of
the overlap which Mayer-Vietoris connects to it.  So a trace of positive framing is negative
definite.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.Trace.eq_zero_of_isCupSquare_zero`: the
  class is zero.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.Trace.isNegativeDefinite_of_framing_pos`:
  the trace is definite. -/

open Set Metric Topology AlgebraicTopology FurtherProofs.DInvariant.AlgebraicTopology
  SingularSimplex

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.Trace

open FurtherProofs.DInvariant

open TraceSquare _root_.FloerTheory.NegativeDefinite.TraceSquare

variable {M N : BordismB.ClosedOrientedManifold 3} {W : BordismB M N}
  {S : Manifold.FramedSphere.Embedding M.orientation 1 2}
  {c : M.carrier × unitInterval → W.carrier} {h : Plane × Plane → W.carrier}

/-- The point of the plane after `t` turns. -/
theorem planeOfComplex_exp (t : ℝ) :
    planeOfComplex ((Circle.exp (2 * Real.pi * t) : Circle) : ℂ) = (circlePoint t : Plane) := by
  rw [coe_circlePoint, Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]
  refine PiLp.ext fun i => ?_
  fin_cases i <;>
    simp [planeOfComplex, -Complex.ofReal_mul, Complex.cos_ofReal_re, Complex.sin_ofReal_re]

/-- The value of the class of the circle on a loop. -/
theorem map_circle_eq_zero_of_seg_eq_zero {X : Type} [TopologicalSpace X] (f : C(Circle, X))
    (φ : singularCocyclesB ℚ X ℚ 1) (L : C(ℝ, X))
    (hL : ∀ t, L t = f (Circle.exp (2 * Real.pi * t)))
    (h0 : (φ : singularCochain X ℚ 1) (seg L 0 1) = 0) :
    singularCohomologyB.map ℚ ℚ 1 f (Submodule.Quotient.mk φ) = 0 := by
  refine (singularCohomologyOneCircle ℚ ℚ).injective ?_
  rw [map_zero, singularCohomologyB.map_mk, singularCohomologyOneCircle_mk, coe_singularCocycleMap,
    singularCochainMap_apply]
  rw [toSSet_map_ofPath f (Circle.loop 0 1),
    ← seg_eq_ofPath L 0 1 ((Circle.loop 0 1).map f.continuous) fun t => by
      simp [hL, Circle.loop, mul_comm]]
  exact h0

/-- **A class with square zero is zero.** -/
theorem eq_zero_of_isCupSquare_zero
    (hS : S.IsTraceWith N.orientation W.orientation (Sum.elim W.inEnd W.outEnd) c h)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (hN : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier) {a : ℚ}
    (ha : ∀ g : singularCochain ↥(sphereExterior S) ℚ 1,
      singularCoboundary ℚ ↥(sphereExterior S) ℚ 1 g = 0 →
        g (seg (longitudeLoop S) 0 1) = a * g (seg (meridianLoop S) 0 1))
    {x : relativeCohomology ℚ W.carrier ℚ (∅ : Set W.carrier) 2}
    (hx : FloerAnalysis.IsCupSquare W.orientation x 0) : x = 0 := by
  obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have hψ := mem_singularCocycles_iff.1 ψ.2.2
  obtain ⟨ζM, hζM⟩ := SpinC.exists_primitive_of_isRationalHomologySphere hM M.orientation
    (φ := singularCochainMap ℚ ℚ 2 W.inEnd ψ.1)
    (by rw [← singularCochainMap_singularCoboundary ℚ ℚ 2 W.inEnd, hψ, map_zero])
  obtain ⟨ζN, hζN⟩ := SpinC.exists_primitive_of_isRationalHomologySphere hN N.orientation
    (φ := singularCochainMap ℚ ℚ 2 W.outEnd ψ.1)
    (by rw [← singularCochainMap_singularCoboundary ℚ ℚ 2 W.outEnd, hψ, map_zero])
  obtain ⟨γ, hγ⟩ := exists_outLoop hS
  obtain ⟨A, hA, hAb⟩ := exists_cylinderChain hS γ fun t _ => hγ t
  have hΛ := mul_cupSquare_eq_neg_sq hS hM hN ha ψ hζM hζN γ (fun t _ => hγ t) hA hAb hx
  rw [mul_zero, eq_comm, neg_eq_zero, sq_eq_zero_iff] at hΛ
  -- primitives on the two open sets
  set U := range (handleMap hS)
  set V := cocoreCompl h
  have hU : IsOpen U := (isOpenEmbedding_handle hS).isOpen_range
  have hV : IsOpen V := isOpen_cocoreCompl hS
  have hUV : U ∪ V = univ := union_cocoreCompl hS
  let φ : singularCocyclesB ℚ W.carrier ℚ (1 + 1) := ⟨ψ.1, ψ.2.2⟩
  obtain ⟨ρU, hρU⟩ : ∃ b, singularCoboundary ℚ U ℚ 1 b =
      singularCochainMap ℚ ℚ (1 + 1) (subsetInclusion U) φ.1 := by
    have := contractibleSpace_handle hS
    have := subsingleton_singularCohomology_of_contractibleSpace (R := ℚ) (A := ℚ) (X := ↥U)
      (show (1 + 1) ≠ 0 by norm_num)
    have h0 := Subsingleton.elim (singularCohomologyB.map ℚ ℚ (1 + 1) (subsetInclusion U)
      (Submodule.Quotient.mk φ)) 0
    rw [singularCohomologyB.map_mk, singularCohomologyB.mk_eq_zero_iff,
      mem_singularCoboundaries_succ_iff] at h0
    exact h0
  obtain ⟨b, hb⟩ : ∃ b, singularCoboundary ℚ V ℚ 1 b =
      singularCochainMap ℚ ℚ (1 + 1) (subsetInclusion V) φ.1 := by
    obtain ⟨r, i, hri⟩ := exists_homotopic_top hS
    have := hM.subsingleton_singularCohomologyB_two M.orientation
    have h0 : singularCohomologyB.map ℚ ℚ (1 + 1) (subsetInclusion V)
        (Submodule.Quotient.mk φ) = 0 := by
      generalize singularCohomologyB.map ℚ ℚ (1 + 1) (subsetInclusion V)
        (Submodule.Quotient.mk φ) = β
      rw [← LinearMap.id_apply (R := ℚ) β, ← singularCohomologyB.map_id ℚ ℚ (1 + 1),
        ← singularCohomologyB.map_eq_of_homotopic ℚ ℚ (1 + 1) hri,
        ← singularCohomologyB.map_map, Subsingleton.elim (singularCohomologyB.map ℚ ℚ (1 + 1) i _) 0,
        map_zero]
    rw [singularCohomologyB.map_mk, singularCohomologyB.mk_eq_zero_iff,
      mem_singularCoboundaries_succ_iff] at h0
    exact h0
  let cc : singularCocyclesB ℚ ↥(U ∩ V) ℚ 1 :=
    ⟨singularCochainMap ℚ ℚ 1 (inclusionMap inter_subset_left) ρU -
      singularCochainMap ℚ ℚ 1 (inclusionMap inter_subset_right) b, by
      rw [mem_singularCocycles_iff, map_sub, ← singularCochainMap_singularCoboundary,
        ← singularCochainMap_singularCoboundary, hρU, hb,
        singularCochainMap_inclusionMap_subsetInclusion,
        singularCochainMap_inclusionMap_subsetInclusion, sub_self]⟩
  have hlift : IsMayerVietorisLift U V
      (Submodule.Quotient.mk φ : singularCohomologyB ℚ W.carrier ℚ (1 + 1))
      (Submodule.Quotient.mk cc) :=
    ⟨φ, ρU, b, cc, rfl, rfl, hρU, hb, rfl⟩
  -- points of the handle with outer second coordinate
  have hv1 : unitVector ∈ sphere (0 : Plane) 1 := mem_sphere_zero_iff_norm.2 norm_unitVector
  have hout : ∀ u : ↥(closedBall (0 : Plane) 1), ∃ y, W.outEnd y = h ((u : Plane), unitVector) :=
    fun u => handle_mem_range_outEnd hS u.2 hv1
  choose lift hlift' using hout
  have hcont : Continuous fun u : ↥(closedBall (0 : Plane) 1) => h ((u : Plane), unitVector) :=
    hS.2.1.comp_continuous (continuous_subtype_val.prodMk continuous_const)
      fun u => ⟨u.2, circlePoint_mem_closedBall 0⟩
  have hliftc : Continuous lift :=
    W.isClosedEmbedding_outCollar_zero.isInducing.continuous_iff.2
      (hcont.congr fun u => (hlift' u).symm)
  let D : C(↥(closedBall (0 : Plane) 1), N.carrier) := ⟨lift, hliftc⟩
  have hoff : ∀ u : Plane, u ∈ closedBall (0 : Plane) 1 → u ≠ 0 →
      h (u, unitVector) ∈ V := fun u hu h0 =>
    handle_mem_middleCompl hS (q := (u, unitVector)) ⟨hu, circlePoint_mem_closedBall 0⟩ h0
  have hhalf : ∀ u : ↥(closedBall (0 : Plane) 1),
      (1 / 2 : ℝ) • (u : Plane) ∈ ball (0 : Plane) 1 := fun u => mem_ball_zero_iff.2 (by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith [mem_closedBall_zero_iff.1 u.2, norm_nonneg (u : Plane)])
  have hopen : ∀ u : Plane, u ∈ ball (0 : Plane) 1 →
      ∀ v ∈ closedBall (0 : Plane) 1, h (u, v) ∈ U := fun u hu v hv => ⟨⟨(u, v), hu, hv⟩, rfl⟩
  -- the small disc
  let shrink : C(↥(closedBall (0 : Plane) 1), ↥(closedBall (0 : Plane) 1)) :=
    ⟨fun u => ⟨(1 / 2 : ℝ) • (u : Plane), ball_subset_closedBall (hhalf u)⟩,
      (continuous_subtype_val.const_smul (1 / 2 : ℝ)).subtype_mk _⟩
  let DU : C(↥(closedBall (0 : Plane) 1), U) :=
    ⟨fun u => ⟨h ((shrink u : Plane), unitVector),
        hopen _ (hhalf u) _ (circlePoint_mem_closedBall 0)⟩,
      (hcont.comp shrink.continuous).subtype_mk _⟩
  let rim : C(ℝ, ↥(closedBall (0 : Plane) 1)) :=
    ⟨fun t => ⟨circlePoint t, circlePoint_mem_closedBall t⟩,
      (continuous_subtype_val.comp continuous_circlePoint).subtype_mk _⟩
  have hrim : rim 0 = rim 1 := Subtype.ext (congrArg
    (Subtype.val : sphere (0 : Plane) 1 → Plane)
    (show circlePoint 0 = circlePoint 1 by rw [← circlePoint_add_one 0, zero_add]))
  have hdisc : ρU (seg (DU.comp rim) 0 1) = ζN (seg ((D.comp shrink).comp rim) 0 1) := by
    have hclosed : singularCoboundary ℚ ↥(closedBall (0 : Plane) 1) ℚ 1
        (singularCochainMap ℚ ℚ 1 DU ρU - singularCochainMap ℚ ℚ 1 (D.comp shrink) ζN) = 0 := by
      rw [map_sub, ← singularCochainMap_singularCoboundary ℚ ℚ 1 DU,
        ← singularCochainMap_singularCoboundary ℚ ℚ 1 (D.comp shrink), hρU, hζN, sub_eq_zero]
      funext σ
      simp only [singularCochainMap_apply]
      exact congrArg ψ.1 (ext_toMap fun s => (hlift' (shrink (toMap σ s))).symm)
    have h0 := apply_circle_eq_zero hclosed rim hrim
    rw [Pi.sub_apply, singularCochainMap_apply, singularCochainMap_apply, map_seg_apply,
      map_seg_apply, sub_eq_zero] at h0
    exact h0
  -- the annulus in the outgoing end
  let P : Set N.carrier := W.outEnd ⁻¹' V
  let ann : C(ℝ × ℝ, ↥(closedBall (0 : Plane) 1)) :=
    ⟨fun p => ⟨((1 + (SingularCochain.clampI p.1 : ℝ)) / 2) • (circlePoint p.2 : Plane),
        mem_closedBall_zero_iff.2 (by
          rw [norm_smul, norm_eq_of_mem_sphere, mul_one,
            Real.norm_of_nonneg (by linarith [(SingularCochain.clampI p.1).2.1])]
          linarith [(SingularCochain.clampI p.1).2.2])⟩,
      (((continuous_const.add (continuous_subtype_val.comp
        (SingularCochain.clampI.continuous.comp continuous_fst))).div_const 2).smul
        (continuous_subtype_val.comp (continuous_circlePoint.comp continuous_snd))).subtype_mk _⟩
  have hann : ∀ p, (ann p : Plane) ≠ 0 := fun p =>
    smul_ne_zero (by linarith [(SingularCochain.clampI p.1).2.1] :
      (1 + (SingularCochain.clampI p.1 : ℝ)) / 2 ≠ 0) (ne_zero_of_mem_unit_sphere _)
  let K : C(ℝ × ℝ, ↥P) := ⟨fun p => ⟨D (ann p),
    show W.outEnd (lift (ann p)) ∈ V by rw [hlift']; exact hoff _ (ann p).2 (hann p)⟩,
    (D.continuous.comp ann.continuous).subtype_mk _⟩
  let jV : C(↥P, ↥V) :=
    ⟨fun y => ⟨W.outEnd y, y.2⟩, (W.outEnd.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let jN : C(↥P, N.carrier) := ⟨Subtype.val, continuous_subtype_val⟩
  set LV : C(ℝ, ↥V) := jV.comp (K.comp ⟨fun t => (0, t), Continuous.prodMk_right (0 : ℝ)⟩)
  set γV : C(ℝ, ↥V) := jV.comp (K.comp ⟨fun t => (1, t), Continuous.prodMk_right (1 : ℝ)⟩)
  have hK1 : ∀ t, D (ann (1, t)) = γ t := fun t => by
    refine W.isClosedEmbedding_outCollar_zero.injective ?_
    show W.outEnd (lift (ann (1, t))) = W.outEnd (γ t)
    rw [hlift', hγ, show ((ann (1, t)) : Plane) = (circlePoint t : Plane) by
      simp [ann, SingularCochain.clampI_one]]
    exact apply_attach hS (circlePoint t) ⟨unitVector, circlePoint_mem_closedBall 0⟩
  have hann0 : ∀ t, ann (0, t) = shrink (rim t) := fun t =>
    Subtype.ext (by simp [ann, shrink, rim, SingularCochain.clampI_zero])
  have hhom : b (seg γV 0 1) - ζN (seg γ 0 1) =
      b (seg LV 0 1) - ζN (seg ((D.comp shrink).comp rim) 0 1) := by
    have hclosed : singularCoboundary ℚ ↥P ℚ 1
        (singularCochainMap ℚ ℚ 1 jV b - singularCochainMap ℚ ℚ 1 jN ζN) = 0 := by
      rw [map_sub, ← singularCochainMap_singularCoboundary ℚ ℚ 1 jV,
        ← singularCochainMap_singularCoboundary ℚ ℚ 1 jN, hb, hζN, sub_eq_zero]
      funext σ
      simp only [singularCochainMap_apply]
      rfl
    have hmem : (singularCochainMap ℚ ℚ 1 jV b - singularCochainMap ℚ ℚ 1 jN ζN :
        singularCochain ↥P ℚ 1) ∈ SingularCochain.oneCocycles ↥P ℚ := by
      have h1 : (singularCochainMap ℚ ℚ 1 jV b - singularCochainMap ℚ ℚ 1 jN ζN :
          singularCochain ↥P ℚ 1) ∈ singularCocyclesB ℚ ↥P ℚ 1 :=
        mem_singularCocycles_iff.2 hclosed
      rwa [singularCocycles_one_eq] at h1
    have h0 := map_seg_eq_of_homotopy hmem K fun s _ => Subtype.ext (congrArg D (Subtype.ext (by
      simp [ann, show circlePoint 1 = circlePoint 0 by rw [← circlePoint_add_one 0, zero_add]])))
    simp only [Pi.sub_apply, singularCochainMap_apply, map_seg_apply] at h0
    have e0 : seg (jV.comp K) ((0 : ℝ), (0 : ℝ)) (0, 1) = seg LV 0 1 :=
      seg_congr fun s _ => by simp [LV]
    have e1 : seg (jV.comp K) ((1 : ℝ), (0 : ℝ)) (1, 1) = seg γV 0 1 :=
      seg_congr fun s _ => by simp [γV]
    have f0 : seg (jN.comp K) ((0 : ℝ), (0 : ℝ)) (0, 1) = seg ((D.comp shrink).comp rim) 0 1 :=
      seg_congr fun s _ => by simp [jN, K, hann0]
    have f1 : seg (jN.comp K) ((1 : ℝ), (0 : ℝ)) (1, 1) = seg γ 0 1 :=
      seg_congr fun s _ => by simp [jN, K, hK1]
    rw [e0, e1, f0, f1] at h0
    exact h0.symm
  -- the number through the primitive of the complement
  set B := extendByZero V b
  have hvan : IsVanishingOn (ψ.1 - singularCoboundary ℚ W.carrier ℚ 1 B) V := by
    rw [isVanishingOn_iff_restriction_eq_zero (R := ℚ), map_sub,
      singularCochainMap_singularCoboundary, singularCochainMap_subsetInclusion_extendByZero, hb,
      sub_self]
  have hψA := (hvan.mono (range_subset_middleCompl hS)).linearCombination_eq_zero hA
  rw [linearCombination_sub_cochain, sub_eq_zero,
    linearCombination_coboundary_of_boundary hAb] at hψA
  have hBV : ∀ L : C(ℝ, ↥V), B (seg ((subsetInclusion V).comp L) 0 1) = b (seg L 0 1) := fun L => by
    rw [← congrFun (singularCochainMap_subsetInclusion_extendByZero (R := ℚ) b) (seg L 0 1),
      singularCochainMap_apply, map_seg_apply]
  have hBo : B (seg (W.outEnd.comp γ) 0 1) = b (seg γV 0 1) := by
    rw [← hBV]
    exact congrArg B (seg_congr fun s _ => by
      simp only [ContinuousMap.comp_apply, smul_eq_mul, mul_zero, mul_one, zero_add]
      exact (congrArg W.outEnd (hK1 s)).symm)
  have hBi : B (seg (W.inEnd.comp ((exteriorIncl S).comp (longitudeLoop S))) 0 1) =
      ζM (seg ((exteriorIncl S).comp (longitudeLoop S)) 0 1) := by
    let jM : C(M.carrier, ↥V) := ⟨fun y => ⟨W.inEnd y, inEnd_mem_middleCompl hS y⟩,
      W.inEnd.continuous.subtype_mk _⟩
    have hclosed : singularCoboundary ℚ M.carrier ℚ 1
        (singularCochainMap ℚ ℚ 1 jM b - ζM) = 0 := by
      rw [map_sub, ← singularCochainMap_singularCoboundary ℚ ℚ 1 jM, hb, hζM, sub_eq_zero]
      funext σ
      simp only [singularCochainMap_apply]
      rfl
    have h0 := SpinC.apply_seg_eq_zero hM hclosed ((exteriorIncl S).comp (longitudeLoop S))
      (by simp [longitudeLoop, show circlePoint 1 = circlePoint 0 by
        rw [← circlePoint_add_one 0, zero_add]])
    rw [Pi.sub_apply, singularCochainMap_apply, map_seg_apply, sub_eq_zero] at h0
    rw [← h0, ← hBV]
    rfl
  rw [hψA, hBo, hBi] at hΛ
  -- the class of the overlap is zero
  have hring : ∀ u : Circle, (1 / 2 : ℝ) • planeOfComplex (u : ℂ) ≠ 0 ∧
      (1 / 2 : ℝ) • planeOfComplex (u : ℂ) ∈ ball (0 : Plane) 1 := fun u => by
    have h1 := norm_smul_planeOfComplex (by norm_num : (0 : ℝ) ≤ 1 / 2) u
    exact ⟨fun h0 => by rw [h0, norm_zero] at h1; norm_num at h1,
      mem_ball_zero_iff.2 (by rw [h1]; norm_num)⟩
  let G : C(unitInterval × Circle, ↥(U ∩ V)) :=
    ⟨fun p => ⟨h ((1 / 2 : ℝ) • planeOfComplex (p.2 : ℂ), (p.1 : ℝ) • unitVector),
        hopen _ (hring p.2).2 _ (mem_closedBall_zero_iff.2 (by
          rw [norm_smul, norm_unitVector, mul_one, Real.norm_of_nonneg p.1.2.1]; exact p.1.2.2)),
        handle_mem_middleCompl hS (q := ((1 / 2 : ℝ) • planeOfComplex (p.2 : ℂ),
          (p.1 : ℝ) • unitVector)) ⟨ball_subset_closedBall (hring p.2).2,
            mem_closedBall_zero_iff.2 (by
              rw [norm_smul, norm_unitVector, mul_one, Real.norm_of_nonneg p.1.2.1]
              exact p.1.2.2)⟩ (hring p.2).1⟩,
      (hS.2.1.comp_continuous
        (((continuous_planeOfComplex.comp continuous_snd).const_smul (1 / 2 : ℝ)).prodMk
          ((continuous_subtype_val.comp continuous_fst).smul continuous_const))
        fun p => ⟨ball_subset_closedBall (hring p.2).2, mem_closedBall_zero_iff.2 (by
          show ‖(p.1 : ℝ) • unitVector‖ ≤ 1
          rw [norm_smul, norm_unitVector, mul_one]
          exact (Real.norm_of_nonneg p.1.2.1).le.trans p.1.2.2)⟩).subtype_mk _⟩
  let M₁ : C(Circle, ↥(U ∩ V)) := G.comp ⟨fun u => (1, u), Continuous.prodMk_right (1 : unitInterval)⟩
  have hM₁ : singularCohomologyB.map ℚ ℚ 1 M₁ (Submodule.Quotient.mk cc) = 0 := by
    let L : C(ℝ, ↥(U ∩ V)) := M₁.comp
      ⟨fun t => Circle.exp (2 * Real.pi * t),
        Circle.exp.continuous.comp (continuous_const.mul continuous_id)⟩
    refine map_circle_eq_zero_of_seg_eq_zero M₁ cc L (fun _ => rfl) ?_
    have hpt : ∀ t, (L t : W.carrier) = h ((shrink (rim t) : Plane), unitVector) := fun t => by
      show h ((1 / 2 : ℝ) • planeOfComplex ((Circle.exp (2 * Real.pi * t) : Circle) : ℂ),
        ((1 : unitInterval) : ℝ) • unitVector) = _
      rw [planeOfComplex_exp, Set.Icc.coe_one, one_smul]
      rfl
    show (singularCochainMap ℚ ℚ 1 (inclusionMap inter_subset_left) ρU -
      singularCochainMap ℚ ℚ 1 (inclusionMap inter_subset_right) b :
        singularCochain ↥(U ∩ V) ℚ 1) (seg L 0 1) = 0
    rw [Pi.sub_apply, singularCochainMap_apply, singularCochainMap_apply, map_seg_apply,
      map_seg_apply]
    have e1 : seg ((inclusionMap inter_subset_left).comp L) 0 1 = seg (DU.comp rim) 0 1 :=
      seg_congr fun s _ => Subtype.ext (hpt _)
    have e2 : seg ((inclusionMap inter_subset_right).comp L) 0 1 = seg LV 0 1 :=
      seg_congr fun s _ => Subtype.ext ((hpt _).trans (by simp [LV, jV, K, D, hann0, hlift']))
    rw [e1, e2, hdisc]
    linarith
  obtain ⟨ρ, l, hρl, hl⟩ := exists_angle hS
  have hl₁ : l.Homotopic M₁ := ⟨⟨G, fun u => Subtype.ext (by simp [G, hl]), fun u => rfl⟩⟩
  obtain ⟨g₀, hg₀⟩ := exists_forall_smul_eq_overlap hS
  obtain ⟨r, hr⟩ := hg₀ (Submodule.Quotient.mk cc)
  obtain ⟨s, hs⟩ := hg₀ (singularCohomologyB.map ℚ ℚ 1 ρ ((singularCohomologyOneCircle ℚ ℚ).symm 1))
  have hl0 : singularCohomologyB.map ℚ ℚ 1 l g₀ ≠ 0 := fun h0 => by
    have h1 := congrArg (singularCohomologyB.map ℚ ℚ 1 l) hs
    rw [singularCohomologyB.map_map, hρl, singularCohomologyB.map_id, LinearMap.id_apply, map_smul,
      h0, smul_zero, LinearEquiv.map_eq_zero_iff] at h1
    exact one_ne_zero h1
  have hr0 : r = 0 := by
    rw [← singularCohomologyB.map_eq_of_homotopic ℚ ℚ 1 hl₁, hr, map_smul] at hM₁
    exact (smul_eq_zero.1 hM₁).resolve_right hl0
  rw [hr, hr0, zero_smul] at hlift
  have hφ0 : (Submodule.Quotient.mk φ : singularCohomologyB ℚ W.carrier ℚ (1 + 1)) = 0 :=
    IsMayerVietorisLift.eq_zero hU hV hUV 0 0 (by rwa [map_zero, map_zero, add_zero])
  exact (relativeCohomology.forget_empty_bijective ℚ ℚ rfl 2).1
    (hφ0.trans (map_zero _).symm)

/-- **A trace of positive framing is negative definite.** -/
theorem isNegativeDefinite_of_framing_pos
    (hS : S.IsTraceWith N.orientation W.orientation (Sum.elim W.inEnd W.outEnd) c h)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (hN : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier) {a : ℚ} (hpos : 0 < a)
    (ha : ∀ g : singularCochain ↥(sphereExterior S) ℚ 1,
      singularCoboundary ℚ ↥(sphereExterior S) ℚ 1 g = 0 →
        g (seg (longitudeLoop S) 0 1) = a * g (seg (meridianLoop S) 0 1)) :
    FloerAnalysis.IsNegativeDefinite W.orientation := by
  refine ⟨W.exists_isFundamentalCycle, fun x hx q hq => lt_of_le_of_ne
    (nonpos_of_mul_nonpos_right (mul_cupSquare_nonpos hS hM hN ha _ hq) hpos) fun h0 => hx ?_⟩
  subst h0
  refine (FloerAnalysis.isRelativeRestrictionBijective_bordism W hM hN).1 ?_
  rw [map_zero, ← relativeCohomology.forget_map_id ℚ ℚ 2 (mapsTo_empty _ _) x,
    eq_zero_of_isCupSquare_zero hS hM hN ha hq, map_zero]

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.Trace

end
