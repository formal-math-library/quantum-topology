/-
The values on the triangle and the longitude of an oriented tube.
-/
import Canon.Bridge.Proofs.Manifold.LinkingForm.Complement
import Canon.Lemmas.FurtherProofs.RationalSurgery.Bridge.Proofs.Manifold.LinkingForm.Cochain
import Canon.Lemmas.FurtherProofs.RationalSurgery.Bridge.Proofs.Manifold.LinkingForm.TubePrism

/-!
# The triangle and the longitude of an oriented tube

A rational one-cochain that is a cocycle off the core of a tube takes on the boundary of the
triangle of the tube its period on the meridian, and the longitude through a TubeChain.corner of the
triangle is a loop in the class of the core.

## Main results

* `Canon.IsOrientedTube.singularCoboundary_disc`: the coboundary on the triangle.
* `Canon.IsOrientedTube.exists_cycles_longitudeSimplex`: the cycle of the longitude.
-/

noncomputable section

open Set Module AlgebraicTopology FurtherProofs.RationalSurgery.AlgebraicTopology CategoryTheory
  Simplicial Opposite
open scoped Manifold ContDiff Topology

namespace FurtherProofs.RationalSurgery.Canon

open _root_.Canon
open FurtherProofs.RationalSurgery
open AbelianizedFundamentalGroup

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {K : Set M}
  {τ : Circle × ℂ → M}

namespace IsOrientedTube

open _root_.Canon.IsOrientedTube

variable (hτ : IsOrientedTube o.toOther K τ)

/-- The fibre of the tube over the angle zero without its centre, in logarithmic coordinates. -/
def expFibre : C(ℂ, ↥Kᶜ) :=
  ⟨fun w => ⟨τ (1, Complex.exp w), hτ.notMem (Complex.exp_ne_zero w)⟩,
    (hτ.isOpenEmbedding.continuous.comp (by fun_prop)).subtype_mk _⟩

/-- The coordinates of the tube on a segment of the fibre over the angle `θ`. -/
theorem coordMap_combination (θ θ' s : ℝ) (a b : ℂ) :
    hτ.coordMap ((1 - s) • tubePoint θ a + s • tubePoint θ' b) =
      τ (Circle.exp ((1 - s) * θ + s * θ'), (1 - (s : ℂ)) * a + (s : ℂ) * b) := by
  refine congrArg τ (Prod.ext (congrArg Circle.exp ?_) (Complex.ext ?_ ?_)) <;>
    simp [solidTorusCoord]

/-- The boundary of the triangle makes one turn round the core: on it the coboundary of a cochain
which is a cocycle off the core is the period of that cocycle on the meridian. -/
theorem singularCoboundary_disc (g : singularCocyclesB ℤ ↥Kᶜ ℚ 1) (Γ : singularCochain M ℚ 1)
    (hΓ : singularCochainMap ℤ ℚ 1 ((ContinuousMap.id M).restrict Kᶜ) Γ = g) :
    singularCoboundary ℤ M ℚ 1 Γ hτ.disc =
      singularCohomologyB.kronecker ℤ ↥Kᶜ ℚ 1 (Submodule.Quotient.mk g)
        (curveLoopClass hτ.meridian) := by
  -- a potential in logarithmic coordinates
  have : SimplyConnectedSpace ℂ := SimplyConnectedSpace.ofContractible ℂ
  have hsub : Subsingleton (singularCohomologyB ℤ ℂ ℚ 1) :=
    subsingleton_singularCohomology_one ℤ ℂ ℚ
  obtain ⟨ψ, hψ⟩ := mem_singularCoboundaries_succ_iff.1 (singularCohomologyB.mk_eq_zero_iff.1
    (@Subsingleton.elim _ hsub (Submodule.Quotient.mk (singularCocycleMap ℤ ℚ 1 hτ.expFibre g))
      0))
  let V : ℂ → ℚ := fun w => ψ (SingularSimplex.vertexAt w)
  have hpoint : ∀ (G : C(ℝ, ℂ)) (P : ℝ),
      SingularSimplex.point G P = SingularSimplex.vertexAt (G P) := fun G P => by
    refine SingularSimplex.ext_toMap fun z => ?_
    simp [SingularSimplex.point, SingularSimplex.affineSimplex, SingularSimplex.vertexAt,
      SingularSimplex.affine_apply]
  have hgV : ∀ G : C(ℝ, ℂ),
      (g : singularCochain ↥Kᶜ ℚ 1) (SingularSimplex.seg (hτ.expFibre.comp G) 0 1) =
        V (G 1) - V (G 0) := fun G => by
    have h := congrFun hψ (SingularSimplex.seg G (0 : ℝ) 1)
    rw [singularCoboundary_zero_apply, SingularSimplex.δ_zero_seg, SingularSimplex.δ_one_seg,
      hpoint, hpoint] at h
    exact h.symm
  -- the potential grows by one period in each turn
  let turn : ℂ := 2 * Real.pi * Complex.I
  have hturn : ∀ w, hτ.expFibre (w + turn) = hτ.expFibre w := fun w =>
    Subtype.ext (congrArg (fun z => τ (1, z)) (Complex.exp_periodic w))
  have hshift : ∀ w, V (w + turn) - V w = V turn - V 0 := fun w => by
    let G : C(ℝ, ℂ) := ⟨fun u => (u : ℂ) * w, by fun_prop⟩
    let G' : C(ℝ, ℂ) := ⟨fun u => (u : ℂ) * w + turn, by fun_prop⟩
    have e : hτ.expFibre.comp G' = hτ.expFibre.comp G := ContinuousMap.ext fun u => hturn _
    have h := hgV G'
    rw [e, hgV G] at h
    simp [G, G'] at h
    linarith
  -- the meridian
  let path : Path (hτ.meridian 1) (hτ.meridian 1) := circlePath.map hτ.meridian.continuous
  have hper : singularCohomologyB.kronecker ℤ ↥Kᶜ ℚ 1 (Submodule.Quotient.mk g)
      (curveLoopClass hτ.meridian) = V turn - V 0 := by
    let G : C(ℝ, ℂ) := ⟨fun u => (u : ℂ) * turn, by fun_prop⟩
    have hseg : SingularSimplex.seg (hτ.expFibre.comp G) (0 : ℝ) 1 =
        SingularSimplex.ofPath path := by
      refine SingularSimplex.seg_eq_ofPath _ _ _ _ fun t => Subtype.ext ?_
      change τ (1, Complex.exp ((((1 - (t : ℝ)) • (0 : ℝ) + (t : ℝ) • (1 : ℝ) : ℝ) : ℂ) * turn)) =
        τ (1, (Circle.exp (2 * Real.pi * t) : ℂ))
      rw [Circle.coe_exp]
      simp only [turn, smul_eq_mul, mul_zero, mul_one, zero_add, Complex.ofReal_mul,
        Complex.ofReal_ofNat]
      ring_nf
    rw [curveLoopClass, curveClass_eq_fromPath, kronecker_mk_loopClass, ← hseg, hgV G]
    simp [G]
  -- the three edges in logarithmic coordinates
  have hedge : ∀ (j k : Fin 3) (l r : ℂ), r.im ≠ 0 → Complex.exp l = RationalSurgery.corner j →
      RationalSurgery.corner j * r = RationalSurgery.corner k →
      Γ (SingularSimplex.seg hτ.coordMap (tubePoint 0 (RationalSurgery.corner j))
        (tubePoint 0 (RationalSurgery.corner k))) =
        V (l + Complex.log r) - V l := by
    intro j k l r hr hl hjk
    have hmem : ∀ u : ℝ, (1 - (u : ℂ)) + (u : ℂ) * r ∈ Complex.slitPlane := fun u => by
      rcases eq_or_ne u 0 with h | h
      · left; simp [h]
      · right; simp [h, hr]
    let G : C(ℝ, ℂ) := ⟨fun u => l + Complex.log ((1 - (u : ℂ)) + (u : ℂ) * r),
      continuous_const.add (Continuous.clog (by fun_prop) hmem)⟩
    have hG0 : G 0 = l := by simp [G]
    have hG1 : G 1 = l + Complex.log r := by simp [G]
    have hseg : SingularSimplex.seg hτ.coordMap (tubePoint 0 (RationalSurgery.corner j))
        (tubePoint 0 (RationalSurgery.corner k)) =
        (TopCat.toSSet.map (TopCat.ofHom ((ContinuousMap.id M).restrict Kᶜ))).app (op ⦋1⦌)
          (SingularSimplex.seg (hτ.expFibre.comp G) (0 : ℝ) 1) := by
      refine SingularSimplex.ext_toMap fun s => ?_
      change _ = (SingularSimplex.toMap (SingularSimplex.seg (hτ.expFibre.comp G) (0 : ℝ) 1) s : M)
      simp only [SingularSimplex.seg, SingularSimplex.affineSimplex, SingularSimplex.toMap_ofMap,
        ContinuousMap.comp_apply, SingularSimplex.affine_pair]
      rw [hτ.coordMap_combination]
      change _ = τ (1, Complex.exp (G ((1 - s 1) • (0 : ℝ) + s 1 • (1 : ℝ))))
      simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Circle.exp_zero]
      refine congrArg (fun z => τ (1, z)) ?_
      change _ = Complex.exp (l + Complex.log _)
      rw [Complex.exp_add, hl, Complex.exp_log (Complex.slitPlane_ne_zero (hmem _)), ← hjk]
      ring
    rw [hseg]
    refine Eq.trans ?_ (((congrFun hΓ _).trans (hgV G)).trans (by rw [hG0, hG1]))
    rw [singularCochainMap_apply]
  set l₀ := Complex.log Complex.I
  set l₁ := Complex.log (-1 + Complex.I)
  set l₂ := Complex.log ((-1 + Complex.I) / 2)
  set l₃ := Complex.log (-Complex.I)
  have hI : Complex.exp l₀ = RationalSurgery.corner 0 := Complex.exp_log Complex.I_ne_zero
  have hI₁ : Complex.exp (l₀ + l₁) = RationalSurgery.corner 1 := by
    rw [Complex.exp_add, hI, Complex.exp_log fun h => by simpa using congrArg Complex.im h]
    apply Complex.ext <;> simp [RationalSurgery.corner]
  have h01 := hedge 0 1 l₀ (-1 + Complex.I) (by simp) hI (by
    apply Complex.ext <;> simp [RationalSurgery.corner])
  have h12 := hedge 1 2 (l₀ + l₁) ((-1 + Complex.I) / 2) (by simp) hI₁ (by
    apply Complex.ext <;> simp [RationalSurgery.corner] <;> norm_num)
  have h02 := hedge 0 2 l₀ (-Complex.I) (by simp) hI (by
    apply Complex.ext <;> simp [RationalSurgery.corner])
  have hdisc : hτ.disc = SingularSimplex.tri hτ.coordMap (tubePoint 0 (RationalSurgery.corner 0))
      (tubePoint 0 (RationalSurgery.corner 1)) (tubePoint 0 (RationalSurgery.corner 2)) :=
    congrArg (SingularSimplex.affineSimplex hτ.coordMap) (by funext k; fin_cases k <;> rfl)
  have hlog : l₀ + l₁ + l₂ = l₀ + l₃ + turn := by linear_combination log_corners
  rw [hdisc, singularCoboundary_apply_eq_sum, hper]
  simp only [Nat.reduceAdd, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero,
    pow_one, one_smul, neg_smul, show ((-1 : ℤ)) ^ 2 = 1 by norm_num,
    SingularSimplex.δ_zero_tri, SingularSimplex.δ_one_tri, SingularSimplex.δ_two_tri, h01, h12,
    h02]
  change V (l₀ + l₁ + l₂) - V (l₀ + l₁) + -(V (l₀ + l₃) - V l₀) + (V (l₀ + l₁) - V l₀) = _
  rw [hlog]
  linarith [hshift (l₀ + l₃)]

/-- The loop once round the longitude through the first TubeChain.corner of the triangle. -/
def longitudeCurve : C(Circle, M) :=
  ⟨fun z => τ (z, RationalSurgery.corner 0), hτ.isOpenEmbedding.continuous.comp (by fun_prop)⟩

/-- The simplex of the longitude is that of its loop. -/
theorem longitudeSimplex_eq_ofPath :
    hτ.longitudeSimplex =
      SingularSimplex.ofPath (circlePath.map hτ.longitudeCurve.continuous) := by
  refine SingularSimplex.seg_eq_ofPath _ _ _ _ fun t => ?_
  rw [hτ.coordMap_combination]
  refine congrArg τ (Prod.ext (congrArg Circle.exp (by ring)) ?_)
  ring

/-- The longitude through the first TubeChain.corner carries a cycle in the class of the core. -/
theorem exists_cycles_longitudeSimplex [PathConnectedSpace M] :
    ∃ z : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)).cycles 1,
      ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)).iCycles 1).hom z =
          singularSimplexChain ℤ hτ.longitudeSimplex ∧
      ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)).homologyπ 1).hom z =
        curveLoopClass hτ.core := by
  rw [hτ.longitudeSimplex_eq_ofPath]
  obtain ⟨z, hz, hz'⟩ := exists_cycles_ofPath (circlePath.map hτ.longitudeCurve.continuous)
  refine ⟨z, hz, hz'.trans ?_⟩
  -- the two curves are homotopic through the tube
  let q : Path (hτ.longitudeCurve 1) (hτ.core 1) :=
    { toFun := fun u => τ (1, (1 - (u : ℂ)) * RationalSurgery.corner 0)
      continuous_toFun := hτ.isOpenEmbedding.continuous.comp (by fun_prop)
      source' := by simp [longitudeCurve]
      target' := by simp [core] }
  let line : ∀ (θ θ' : ℝ) (a b : ℂ), Path (tubePoint θ a) (tubePoint θ' b) :=
    fun θ θ' a b => Path.segment _ _
  let P₁ := ((line 0 (2 * Real.pi) (RationalSurgery.corner 0) (RationalSurgery.corner 0)).trans
    (line (2 * Real.pi) (2 * Real.pi) (RationalSurgery.corner 0) 0))
  let P₂ := ((line 0 0 (RationalSurgery.corner 0) 0).trans (line 0 (2 * Real.pi) 0 0))
  have hH : ∀ θ θ' a b (t : unitInterval), hτ.coordMap (line θ θ' a b t) =
      τ (Circle.exp ((1 - (t : ℝ)) * θ + t * θ'), (1 - ((t : ℝ) : ℂ)) * a + ((t : ℝ) : ℂ) * b) :=
    fun θ θ' a b t => by
      rw [← hτ.coordMap_combination]
      simp [line, Path.segment, AffineMap.lineMap_apply_module]
  have hq : ∀ u : unitInterval, q u = τ (1, (1 - ((u : ℝ) : ℂ)) * RationalSurgery.corner 0) :=
    fun _ => rfl
  have hloop : ((circlePath.map hτ.longitudeCurve.continuous).trans q).Homotopic
      (q.trans (circlePath.map hτ.core.continuous)) := by
    have e0 : hτ.longitudeCurve 1 = hτ.coordMap (tubePoint 0 (RationalSurgery.corner 0)) := by
      change τ _ = τ (solidTorusCoord _)
      rw [solidTorusCoord_tubePoint, Circle.exp_zero]
    have e1 : hτ.core 1 = hτ.coordMap (tubePoint (2 * Real.pi) 0) := by
      change τ _ = τ (solidTorusCoord _)
      rw [solidTorusCoord_tubePoint, Circle.exp_two_pi]
    have h₁ : (P₁.map hτ.coordMap.continuous).cast e0 e1 =
        (circlePath.map hτ.longitudeCurve.continuous).trans q := by
      refine Path.ext (funext fun t => ?_)
      simp only [P₁, Path.cast_coe, Path.map_trans, Path.trans_apply, Path.map_coe,
        Function.comp_apply]
      split_ifs <;> rw [hH]
      · simp [longitudeCurve, circlePath, mul_comm (2 * Real.pi), sub_mul]
      · simp only [sub_mul, one_mul, sub_add_cancel, Circle.exp_two_pi, Complex.ofReal_sub,
          Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_one, Fin.isValue, mul_zero,
          add_zero, longitudeCurve, ContinuousMap.coe_mk]
        refine Eq.trans ?_ (hq _).symm
        push_cast
        ring_nf
    have h₂ : (P₂.map hτ.coordMap.continuous).cast e0 e1 =
        q.trans (circlePath.map hτ.core.continuous) := by
      refine Path.ext (funext fun t => ?_)
      simp only [P₂, Path.cast_coe, Path.map_trans, Path.trans_apply, Path.map_coe,
        Function.comp_apply]
      split_ifs <;> rw [hH]
      · simp only [mul_zero, add_zero, Circle.exp_zero, Complex.ofReal_mul, Complex.ofReal_ofNat,
          Fin.isValue, core, ContinuousMap.coe_mk]
        refine Eq.trans ?_ (hq _).symm
        push_cast
        ring_nf
      · simp [core, circlePath, mul_comm (2 * Real.pi)]
    rw [← h₁, ← h₂]
    exact ((SimplyConnectedSpace.paths_homotopic P₁ P₂).map hτ.coordMap).pathCast e0 e1
  have hc := congrArg (abelianizedHomologyEquiv (hτ.core 1))
    (conj_homologyClass_of_homotopic q hloop)
  rw [abelianizedHomologyEquiv_conj, abelianizedHomologyEquiv_abelianizedClass,
    abelianizedHomologyEquiv_abelianizedClass] at hc
  exact hc

end IsOrientedTube

end FurtherProofs.RationalSurgery.Canon
