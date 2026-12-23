/-
A closed curve that shrinks to a point has class zero.
-/
import Canon.EulerStructure.Charge
import Canon.Lemmas.CGP.SurgeryClass
import Canon.Lemmas.Export.CGP.SphereGluing.Change
import Canon.Lemmas.FurtherTheory.ChargeChern.ReversedLoop
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.Knot.TubeBoundary
import Canon.Lemmas.Knot.TubeSnoc
import Canon.Lemmas.Manifold3.SlamDunk.Squash
import Canon.Lemmas.SingularHomology.ChainHom
import Canon.Lemmas.SingularHomology.LoopChain
import Canon.Lemmas.SingularHomology.LoopHomotopy
import Canon.Lemmas.FurtherTheory.ChargeChern.MeridianSum.Core

/-!
# Classes of knots in a surgery

In the first homology of the manifold obtained by surgery on a framed link, a knot of the exterior
of the link is the combination of the meridians with its linking numbers, and the cores of the new
solid tori are the meridians.

## Main results

* `FurtherTheory.ChargeChern.cycleClass_eq_sum_meridians`: a knot off the link.
* `FurtherTheory.ChargeChern.cycleClass_core_eq_meridian`: the cores of the new solid tori.
-/

open scoped Manifold ContDiff Topology
open Set Metric Function AlgebraicTopology FundamentalGroup Manifold3.IsChargeStructure

noncomputable section

namespace FurtherTheory.ChargeChern

/-- A closed curve that shrinks to a point has class zero. -/
theorem cycleClass_eq_zero_of_homotopy {X : Type} [TopologicalSpace X] {g : unitInterval × ℝ → X}
    (hg : Continuous g) (hper : ∀ r, Periodic (fun t => g (r, t)) (2 * Real.pi))
    {γ : C(stdSimplex ℝ (Fin 2), X)} (h0 : ∀ x, γ x = g (0, 2 * Real.pi * (x : Fin 2 → ℝ) 1))
    {x₀ : X} (h1 : ∀ t, g (1, t) = x₀) :
    cycleClass ℤ (singularChainComplexB ℤ X) 1 (singularChainComplexB.ofSimplex ℤ 1 γ) = 0 := by
  have hr : RepresentsLoop (1 : FundamentalGroup X x₀) (ContinuousMap.const Circle x₀) :=
    representsLoop_fromPath (Path.refl x₀) _ fun _ => rfl
  rw [cycleClass_eq_of_homotopy hg hper h0
    (γ₁ := (ContinuousMap.const Circle x₀).comp Circle.loopSimplex) fun x => (h1 _).symm,
    ← symm_loopChain, cycleClass_loopChain hr, ofMul_one, map_zero]
  rfl

variable {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {T : Knot.Tube L} {M : Type} [TopologicalSpace M]
  {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}

/-- **The class of a knot is the combination of the meridians with its linking numbers**, in the
first homology of any space to which the complement of the link is mapped. -/
theorem cycleClass_eq_sum_meridians (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (hφ : ContinuousOn φ L.complement)
    {l : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hl : ∀ t, l 0 t ∈ interior T.exterior) {k : Fin n → ℤ} (hk : HasLinkingVector L l k)
    {γ : C(stdSimplex ℝ (Fin 2), M)} {μ : Fin n → C(stdSimplex ℝ (Fin 2), M)}
    (hγ : ∀ x, γ x = φ (l 0 (2 * Real.pi * (x : Fin 2 → ℝ) 1)))
    (hμ : ∀ j x, μ j x = φ (T j (0, Circle.exp (2 * Real.pi * (x : Fin 2 → ℝ) 1)))) :
    cycleClass ℤ (singularChainComplexB ℤ M) 1 (singularChainComplexB.ofSimplex ℤ 1 γ) =
      ∑ j, k j • cycleClass ℤ (singularChainComplexB ℤ M) 1
        (singularChainComplexB.ofSimplex ℤ 1 (μ j)) := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  -- a thin tube of the link with the knot appended
  obtain ⟨V, -, hV, hVs⟩ := Knot.Tube.exists_isZeroFramed_preservesOrientation_sphere l
    (isOpen_interior (s := T.exterior)) (iUnion_subset fun i => range_subset_iff.2 fun t => by
      rw [Subsingleton.elim i 0]
      exact hl t)
  have hlt : ∀ w, ‖Knot.radialShrink 1 w‖ < 1 := Knot.norm_radialShrink_lt one_pos (by simp)
  have hVm : ∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → V 0 (t, w) ∈ (L.complement : Set _) := fun t w hw =>
    T.exterior_subset_coe_complement (interior_subset (hVs (V.apply_mem_closedTube_iff.2 hw)))
  obtain ⟨L', T', h0, h1, hL0, hL1⟩ := Knot.Tube.exists_snoc
    (T.squeeze (fun _ => 1) fun _ => zero_le_one) (V.squeeze (fun _ => 1) fun _ => zero_le_one)
    (by
      rintro i ⟨t, w⟩ ⟨t', w'⟩ e
      rw [Knot.Tube.squeeze_apply, Knot.Tube.squeeze_apply] at e
      exact interior_subset (hVs (V.apply_mem_closedTube_iff.2 (hlt w').le))
        (e ▸ T.apply_mem_openTube_iff.2 (hlt w)))
  have hT' : T'.PreservesOrientation (Manifold.sphereOrientation 3) := by
    refine Fin.lastCases ?_ fun i => ?_
    · rw [show T' (Fin.last n) = _ from funext h1]
      exact Export.SphereGluing.preservesOrientation_squeeze hV _ (fun _ => zero_le_one) 0
    · rw [show T' i.castSucc = _ from funext (h0 i)]
      exact Export.SphereGluing.preservesOrientation_squeeze hT _ (fun _ => zero_le_one) i
  have := (isPathConnected_iff_pathConnectedSpace.1
    (Manifold3.isPathConnected_complement_of_tube T') : PathConnectedSpace L'.complement)
  have hsub : ∀ y : L'.complement, (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ L.complement :=
    fun y => (L.mem_complement _).2 fun i t e =>
      (L'.mem_complement _).1 y.2 i.castSucc t ((hL0 i t).trans e)
  let f : C(L'.complement, M) := ⟨fun y => φ y, hφ.comp_continuous continuous_subtype_val hsub⟩
  let y₀ : L'.complement := T'.basePoint (Fin.last n)
  let P : ∀ i, Path (T'.basePoint i) y₀ := fun i => PathConnectedSpace.somePath _ _
  obtain ⟨ξ, hξm, hξp⟩ := T'.exists_monoidHom_linkingMatrix hT' P
    (Fin.snoc (fun j => cycleClass ℤ (singularChainComplexB ℤ M) 1
      (singularChainComplexB.ofSimplex ℤ 1 (μ j))) 0)
  let ζ : FundamentalGroup L'.complement y₀ →*
      Multiplicative ((singularChainComplexB ℤ M).homology 1) :=
    (AddMonoidHom.toMultiplicativeRight (Hurewicz.loopClass (coeffEquiv.{0} ℤ) (f y₀))).comp
      (FundamentalGroup.map f y₀)
  -- its values on the loops of the boundary tori
  have hζ : ∀ (i : Fin (n + 1)) (a b : ℤ), ∃ σ : C(stdSimplex ℝ (Fin 2), M),
      (∀ x, σ x = φ (T' i (b * (2 * Real.pi * (x : Fin 2 → ℝ) 1),
        Complex.exp (a * (2 * Real.pi * (x : Fin 2 → ℝ) 1) * Complex.I)))) ∧
      ζ (fundamentalGroupMulEquivOfPath (P i)
        (fromPath (Path.Homotopic.Quotient.mk (T'.torusLoop i a b)))) =
          Multiplicative.ofAdd (cycleClass ℤ (singularChainComplexB ℤ M) 1
            (singularChainComplexB.ofSimplex ℤ 1 σ)) := by
    intro i a b
    obtain ⟨c, hc⟩ := exists_circleMap (T'.torusLoop i a b)
    refine ⟨(f.comp c).comp Circle.loopSimplex, fun x => ?_, ?_⟩
    · exact congrArg (fun y : L'.complement => φ y) (hc (stdSimplexHomeomorphUnitInterval x))
    · rw [← symm_loopChain]
      exact congrArg Multiplicative.ofAdd (cycleClass_loopChain
        (((representsLoop_mulEquivOfPath_iff (P i)).2 (representsLoop_fromPath _ c hc)).map f)).symm
  set ρ : ℝ := (√2)⁻¹
  have hρ : ρ ∈ Ioo (0 : ℝ) 1 := ⟨inv_pos.2 (Real.sqrt_pos.2 two_pos),
    inv_lt_one_of_one_lt₀ (by rw [Real.lt_sqrt zero_le_one]; norm_num)⟩
  have hrim : ∀ z : Circle, Knot.radialShrink 1 z = ((ρ : ℝ) : ℂ) * z := fun z => by
    rw [Knot.radialShrink, Complex.normSq_eq_norm_sq, Circle.norm_coe, Complex.real_smul]
    norm_num [ρ]
  have hle : ∀ (r : unitInterval) (z : Circle), ‖(((1 - (r : ℝ)) * ρ : ℝ) : ℂ) * z‖ ≤ 1 := by
    intro r z
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (sub_nonneg.2 r.2.2) hρ.1.le)]
    exact mul_le_one₀ (by linarith [r.2.1]) hρ.1.le hρ.2.le
  have hVc : Continuous (V 0) := V.continuous 0
  have hmer : ∀ i, (ζ / ξ) (fundamentalGroupMulEquivOfPath (P i)
      (fromPath (Path.Homotopic.Quotient.mk (T'.torusLoop i 1 0)))) = 1 := by
    refine Fin.lastCases ?_ fun j => ?_
    · obtain ⟨σ, hσ, hσζ⟩ := hζ (Fin.last n) 1 0
      rw [MonoidHom.div_apply, div_eq_one, hσζ, hξm, Fin.snoc_last]
      refine congrArg Multiplicative.ofAdd (cycleClass_eq_zero_of_homotopy
        (g := fun p => φ (V 0 (0, (((1 - (p.1 : ℝ)) * ρ : ℝ) : ℂ) * Circle.exp p.2)))
        (hφ.comp_continuous (hVc.comp (by fun_prop)) fun p => hVm _ _ (hle _ _))
        (fun r t => ?_) (fun x => ?_) (x₀ := φ (V 0 (0, 0))) fun t => ?_)
      · simp only [Circle.exp_add, Circle.exp_two_pi, mul_one]
      · rw [hσ, h1, Knot.Tube.squeeze_apply]
        have := hrim (Circle.exp (2 * Real.pi * (x : Fin 2 → ℝ) 1))
        rw [Circle.coe_exp] at this
        push_cast at this
        simp [this]
      · simp
    · obtain ⟨σ, hσ, hσζ⟩ := hζ j.castSucc 1 0
      rw [MonoidHom.div_apply, div_eq_one, hσζ, hξm, Fin.snoc_castSucc]
      refine congrArg Multiplicative.ofAdd (cycleClass_eq_of_homotopy
        (g := fun p => φ (T j (0, (((1 - (p.1 : ℝ)) * ρ + p.1 : ℝ) : ℂ) * Circle.exp p.2)))
        (hφ.comp_continuous ((T.continuous j).comp (by fun_prop)) fun p => T.mem_complement j _ ?_)
        (fun r t => ?_) (fun x => ?_) fun x => ?_)
      · refine mul_ne_zero (Complex.ofReal_ne_zero.2 (ne_of_gt ?_)) (Circle.coe_ne_zero _)
        nlinarith [p.1.2.1, p.1.2.2, hρ.1, hρ.2]
      · simp only [Circle.exp_add, Circle.exp_two_pi, mul_one]
      · rw [hσ, h0, Knot.Tube.squeeze_apply]
        have := hrim (Circle.exp (2 * Real.pi * (x : Fin 2 → ℝ) 1))
        rw [Circle.coe_exp] at this
        push_cast at this
        simp [this]
      · rw [hμ]
        simp
  have hall : ζ = ξ := MonoidHom.ext fun g => by
    have h := T'.eq_one_of_forall_torusLoop (ζ / ξ) P hmer g
    rwa [MonoidHom.div_apply, div_eq_one] at h
  obtain ⟨σ, hσ, hσζ⟩ := hζ (Fin.last n) 0 1
  have hsum := Multiplicative.ofAdd.injective
    ((hξp (Fin.last n)).symm.trans ((DFunLike.congr_fun hall _).symm.trans hσζ))
  rw [Fin.sum_univ_castSucc] at hsum
  refine (cycleClass_eq_of_homotopy
    (g := fun p => φ (V 0 (p.2, (((1 - (p.1 : ℝ)) * ρ : ℝ) : ℂ))))
    (hφ.comp_continuous (hVc.comp (by fun_prop)) fun p => hVm _ _ ?_)
    (fun r t => ?_) (fun x => ?_) fun x => ?_).symm.trans
      (hsum.symm.trans ((congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ?_) (by
        rw [Fin.snoc_last]
        exact zsmul_zero _)).trans (add_zero _)))
  · simpa using hle p.1 1
  · simp only [V.periodic]
  · rw [hσ, h1, Knot.Tube.squeeze_apply]
    have := hrim 1
    simp only [Circle.coe_one, mul_one] at this
    simp [this]
  · rw [hγ]
    simp [V.core]
  · rw [Fin.snoc_castSucc]
    congr 1
    obtain ⟨Q, hQ0, hQ1, hQ⟩ := hk j
    have hne : Fin.last n ≠ j.castSucc := (Fin.castSucc_lt_last j).ne'
    let e : Fin 2 ↪ Fin (n + 1) := ⟨![Fin.last n, j.castSucc], by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all⟩
    have hQe : L'.sublink e = Q := Knot.Link.ext (Fin.forall_fin_two.2
      ⟨fun t => (hL1 t).trans (hQ0 t).symm, fun t => (hL0 j t).trans (hQ1 t).symm⟩)
    rw [← hQ, ← hQe, Knot.Link.sphereLinkingNumber_sublink, Knot.Link.linkingMatrix,
      Matrix.of_apply, if_neg hne]
    rfl

/-- **The core of a solid torus glued in by the surgery has the class of the meridian** of its
component. -/
theorem cycleClass_core_eq_meridian [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {K : Knot.Link (𝓡 3) M n} {T' : Knot.Tube K} (h : IsDirectedTube T φ T') {j : Fin n}
    {μ κ : C(stdSimplex ℝ (Fin 2), M)}
    (hμ : ∀ x, μ x = φ (T j (0, Circle.exp (2 * Real.pi * (x : Fin 2 → ℝ) 1))))
    (hκ : ∀ x, κ x = K j (2 * Real.pi * (x : Fin 2 → ℝ) 1)) :
    cycleClass ℤ (singularChainComplexB ℤ M) 1 (singularChainComplexB.ofSimplex ℤ 1 μ) =
      cycleClass ℤ (singularChainComplexB ℤ M) 1 (singularChainComplexB.ofSimplex ℤ 1 κ) := by
  obtain ⟨s, hs⟩ := h
  refine cycleClass_eq_of_homotopy (g := fun p => T' j (p.2, ((1 - (p.1 : ℝ) : ℝ) : ℂ) *
      Complex.exp (((-(s j : ℝ) * p.2 : ℝ) : ℂ) * Complex.I)))
    ((T'.contMDiff j).continuous.comp (continuous_snd.prodMk (by fun_prop))) (fun r t => ?_)
    (fun x => ?_) fun x => ?_
  · show T' j (t + 2 * Real.pi, _) = T' j (t, _)
    rw [T'.periodic, show ((-(s j : ℝ) * (t + 2 * Real.pi) : ℝ) : ℂ) * Complex.I =
        ((-(s j : ℝ) * t : ℝ) : ℂ) * Complex.I + ((-(s j) : ℤ) : ℂ) * (2 * Real.pi * Complex.I)
      by push_cast; ring, Complex.exp_periodic.int_mul (-(s j)) _]
  · have h' := hs j (2 * Real.pi * (x : Fin 2 → ℝ) 1) 0
      (-(s j : ℝ) * (2 * Real.pi * (x : Fin 2 → ℝ) 1))
    rw [hμ, Circle.coe_exp]
    simpa using h'.symm
  · rw [hκ, ← T'.core]
    simp

end FurtherTheory.ChargeChern
