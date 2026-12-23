/-
The unreduced complex of the empty link for a ball whose Hopf link is the great Hopf link, and
the reduced complex of the unknot.
-/
import Canon.InstantonFloer.Natural
import Canon.Lemmas.GaugeAnalysis.HopfFlat.Generator
import Canon.Lemmas.GaugeAnalysis.HopfHessian.Injective
import Canon.Lemmas.GaugeAnalysis.NaturalExamples.HopfChart
import Canon.Lemmas.InstantonFloer.HopfField
import Canon.Lemmas.InstantonFloer.TangentField

/-!
# The unreduced complex of the empty link

For the ball `hopfChartBall` of the empty link, `∅♯` is the Hopf link of two great circles with
its quarter circle, up to the parameters of the three curves.  So it has the flat model, a
tangent field, and for the cone metric and no perturbation one class of critical points, all
non-degenerate: the chain group is infinite cyclic on each oriented critical point, and the
unreduced group is infinite cyclic when the differential vanishes.  For the disk of the unknot the
reduced group is the same.

## Main results

* `GaugeAnalysis.NaturalExamples.isSingularModel_hopfChartBall`: the flat model is a model of `∅♯`.
* `GaugeAnalysis.NaturalExamples.exists_tangentField_hopfChartBall`: a field tangent to `∅♯`.
* `GaugeAnalysis.NaturalExamples.criticalSet_hopfChartBall`: one non-degenerate class.
* `GaugeAnalysis.NaturalExamples.exists_floerChain_hopfChartBall_equiv_int`: the chain group of `∅♯`.
* `GaugeAnalysis.NaturalExamples.nonempty_unreducedHomology_empty_equiv_int`: the group `I♯(∅)`.
-/

open scoped Quaternion ContDiff Manifold
open Metric Set SingularInstanton GaugeAnalysis.InstantonChain

noncomputable section

namespace GaugeAnalysis.NaturalExamples

/-- A vector orthogonal to a point of a great circle, in its plane, is a multiple of the
velocity there. -/
theorem exists_eq_smul_deriv_greatCircle {i : Fin 2} {γ : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hγ : Differentiable ℝ γ) (hmem : ∀ r, γ r ∈ range (greatCircle i)) {t u : ℝ}
    (h : γ t = greatCircle i u) : ∃ c : ℝ, deriv γ t = c • deriv (greatCircle i) u := by
  have hd := (Knot.hasDerivAt_euclidean_iff).1 (hγ t).hasDerivAt
  have hz : ∀ k, (∀ r, γ r k = 0) → deriv γ t k = 0 := fun k hk =>
    (hd k).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (.of_forall hk))
  have hsum : ∀ r, γ r 0 ^ 2 + γ r 1 ^ 2 + γ r 2 ^ 2 + γ r 3 ^ 2 = 1 := fun r => by
    obtain ⟨w, hw⟩ := hmem r
    rw [← Knot.norm_sq_eq_sum_four, ← hw, norm_greatCircle, one_pow]
  have hperp : γ t 0 * deriv γ t 0 + γ t 1 * deriv γ t 1 + γ t 2 * deriv γ t 2 +
      γ t 3 * deriv γ t 3 = 0 := by
    have h1 := ((((hd 0).pow 2).add ((hd 1).pow 2)).add ((hd 2).pow 2)).add ((hd 3).pow 2)
    have h2 := h1.unique ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq
      (.of_forall fun r => hsum r))
    push_cast at h2
    linarith
  have hsc := Real.sin_sq_add_cos_sq u
  fin_cases i
  · have h2 := hz 2 fun r => by obtain ⟨w, hw⟩ := hmem r; rw [← hw]; rfl
    have h3 := hz 3 fun r => by obtain ⟨w, hw⟩ := hmem r; rw [← hw]; rfl
    refine ⟨-Real.sin u * deriv γ t 0 + Real.cos u * deriv γ t 1, ?_⟩
    rw [h] at hperp
    simp [greatCircle, h2, h3] at hperp
    rw [show deriv (greatCircle ((fun i => i) ⟨0, _⟩)) u = _ from
      (hasDerivAt_greatCircle_zero u).deriv]
    ext k
    fin_cases k <;> simp [h2, h3]
    · linear_combination Real.cos u * hperp - deriv γ t 0 * hsc
    · linear_combination Real.sin u * hperp - deriv γ t 1 * hsc
  · have h0 := hz 0 fun r => by obtain ⟨w, hw⟩ := hmem r; rw [← hw]; rfl
    have h1 := hz 1 fun r => by obtain ⟨w, hw⟩ := hmem r; rw [← hw]; rfl
    refine ⟨-Real.sin u * deriv γ t 2 + Real.cos u * deriv γ t 3, ?_⟩
    rw [h] at hperp
    simp [greatCircle, h0, h1] at hperp
    rw [show deriv (greatCircle ((fun i => i) ⟨1, _⟩)) u = _ from
      (hasDerivAt_greatCircle_one u).deriv]
    ext k
    fin_cases k <;> simp [h0, h1]
    · linear_combination Real.cos u * hperp - deriv γ t 2 * hsc
    · linear_combination Real.sin u * hperp - deriv γ t 3 * hsc

/-- At a point of a great circle the velocity of the ball's circle there is a multiple of the
velocity of the great circle. -/
theorem exists_velocity_hopfChartBall (i : Fin 2) (t : ℝ) :
    ∃ u c : ℝ, (hopfChartBall.arcLink.link i t : EuclideanSpace ℝ (Fin 4)) = greatCircle i u ∧
      deriv (fun r => (hopfChartBall.arcLink.link i r : EuclideanSpace ℝ (Fin 4))) t =
        c • deriv (greatCircle i) u := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hmem : ∀ r, (hopfChartBall.arcLink.link i r : EuclideanSpace ℝ (Fin 4)) ∈
      range (greatCircle i) := fun r => (carrier_hopfChartBall i).subset ⟨r, rfl⟩
  obtain ⟨u, hu⟩ := hmem t
  obtain ⟨c, hc⟩ := exists_eq_smul_deriv_greatCircle
    ((Knot.Link.contDiff_coe_sphere hopfChartBall.arcLink.link i).differentiable (by simp)) hmem
    hu.symm
  exact ⟨u, c, hu.symm, hc⟩

/-- At an interior point of the arc its velocity is a multiple of that of the quarter circle. -/
theorem exists_velocity_radius {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    ∃ u ∈ Ioo (0 : ℝ) 1, ∃ c : ℝ, hopfChartBall.arcLink.arcCoe s = greatHopf.arcCoe u ∧
      deriv hopfChartBall.arcLink.arcCoe s = c • deriv greatHopf.arcCoe u := by
  obtain ⟨u, hu, h⟩ := image_chartUnit_radius.subset ⟨s, Ioo_subset_Icc_self hs, rfl⟩
  have h' : hopfChartBall.arcLink.arcCoe s = greatHopf.arcCoe u := h.symm
  have hne : ∀ i t, hopfChartBall.arcLink.arcCoe s ≠
      (hopfChartBall.arcLink.link i t : EuclideanSpace ℝ (Fin 4)) := fun i t e =>
    hopfChartBall.arcLink.arc_ne_link s hs i t (Subtype.ext e)
  have hu' : u ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨lt_of_le_of_ne hu.1 ?_, lt_of_le_of_ne hu.2 ?_⟩
    · rintro rfl
      obtain ⟨t, ht⟩ := (carrier_hopfChartBall 0).symm.subset ⟨0, rfl⟩
      exact hne 0 t (h'.trans ((greatHopf_arcCoe 0).trans (greatArc_zero.trans ht.symm)))
    · rintro rfl
      obtain ⟨t, ht⟩ := (carrier_hopfChartBall 1).symm.subset ⟨0, rfl⟩
      exact hne 1 t (h'.trans ((greatHopf_arcCoe 1).trans (greatArc_one.trans ht.symm)))
  have hd := (Knot.hasDerivAt_euclidean_iff).1
    ((hopfChartBall.arcLink.contDiff_arcCoe.differentiable (by simp)) s).hasDerivAt
  have hco : ∀ r, hopfChartBall.arcLink.arcCoe r = chartUnit (ballDisk (r : ℂ)) := fun r => rfl
  have hz : ∀ k, (∀ r, hopfChartBall.arcLink.arcCoe r k = 0) →
      deriv hopfChartBall.arcLink.arcCoe s k = 0 := fun k hk =>
    (hd k).unique ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq (.of_forall hk))
  have h1 := hz 1 fun r => by simp [hco, chartUnit, chartVector_radius]
  have h3 := hz 3 fun r => by simp [hco, chartUnit, chartVector_radius]
  have hperp := ((((hd 0).pow 2).add ((hd 1).pow 2)).add ((hd 2).pow 2)).add ((hd 3).pow 2)
    |>.unique ((hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq (.of_forall fun r =>
      ((Knot.norm_sq_eq_sum_four _).symm.trans (by
        rw [mem_sphere_zero_iff_norm.1 (hopfChartBall.arcLink.arcCoe_mem_sphere r), one_pow]))))
  rw [h', greatHopf_arcCoe] at hperp
  simp [greatArc, h1, h3] at hperp
  refine ⟨u, hu', (-Real.sin (Real.pi / 2 * u) * deriv hopfChartBall.arcLink.arcCoe s 0 +
    Real.cos (Real.pi / 2 * u) * deriv hopfChartBall.arcLink.arcCoe s 2) * (2 / Real.pi), h', ?_⟩
  rw [show greatHopf.arcCoe = greatArc from funext greatHopf_arcCoe,
    (hasDerivAt_greatArc u).deriv]
  have hsc := Real.sin_sq_add_cos_sq (Real.pi / 2 * u)
  have hpi := Real.pi_ne_zero
  generalize Real.pi / 2 * u = w at hperp hsc ⊢
  ext k
  fin_cases k <;> simp [h1, h3]
  · field_simp
    linear_combination Real.cos w / 2 * hperp -
      deriv hopfChartBall.arcLink.arcCoe s 0 * hsc
  · field_simp
    linear_combination Real.sin w / 2 * hperp -
      deriv hopfChartBall.arcLink.arcCoe s 2 * hsc

/-- The linear independence with a multiple of a vector gives it with the vector. -/
theorem linearIndependent_of_smul_last {u v w : ℍ[ℝ]} {c : ℝ}
    (h : LinearIndependent ℝ ![u, v, c • w]) : LinearIndependent ℝ ![u, v, w] := by
  have hc : c ≠ 0 := by
    rintro rfl
    exact h.ne_zero 2 (by simp)
  have h5 := linearIndependent_smul_last (inv_ne_zero hc) h
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h5

/-- The quaternion of a multiple of a vector of `ℝ⁴`. -/
theorem toQuaternion_smul (c : ℝ) (v : EuclideanSpace ℝ (Fin 4)) :
    toQuaternion (c • v) = c • toQuaternion v := by
  rw [toQuaternion_eq_symm, toQuaternion_eq_symm]
  exact map_smul _ _ _

/-- The flat model of the Hopf link is a model connection of `∅♯`: it records `w₂` dual to the
arc. -/
theorem isSingularModel_hopfChartBall {A : Form} (h : IsSingularModel greatHopf A) :
    IsSingularModel hopfChartBall.arcLink A := by
  obtain ⟨h1, h2, ε, hε, h3, h4⟩ := h
  rw [IsSingularModel, complement_hopfChartBall, singularSet_hopfChartBall]
  refine ⟨h1, h2, ε, hε, h3, fun δ hδ hb => ⟨fun i t h0 hind => ?_, fun s hs h0 hind => ?_⟩⟩
  · obtain ⟨u, c, e, ed⟩ := exists_velocity_hopfChartBall i t
    rw [ed, toQuaternion_smul] at hind
    exact (h4 δ hδ hb).1 i u (h0.trans (congrArg _ e)) (linearIndependent_of_smul_last hind)
  · obtain ⟨u, hu, c, e, ed⟩ := exists_velocity_radius hs
    rw [ed, toQuaternion_smul] at hind
    exact (h4 δ hδ hb).2 u hu (h0.trans (congrArg _ e)) (linearIndependent_of_smul_last hind)

/-- A defining function of the great Hopf link is one of the link `∅♯` of the ball. -/
theorem isDefiningFunction_hopfChartBall {ζ : ℍ[ℝ] → ℂ} (h : IsDefiningFunction greatHopf ζ) :
    IsDefiningFunction hopfChartBall.arcLink ζ := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, fun x hx => (h2 x hx).trans exists_eq_hopfChartBall_link_iff.symm, fun i t => ?_⟩
  obtain ⟨j, u, e⟩ := exists_eq_hopfChartBall_link_iff.1 ⟨i, t, rfl⟩
  rw [e]
  exact h3 j u

/-- An orbifold metric of the great Hopf link is one of the link `∅♯` of the ball. -/
theorem isOrbifoldMetric_hopfChartBall {G : Gram} (h : IsOrbifoldMetric greatHopf G) :
    IsOrbifoldMetric hopfChartBall.arcLink G := by
  obtain ⟨ζ, hζ, h⟩ := h
  exact ⟨ζ, isDefiningFunction_hopfChartBall hζ, h⟩

/-- A field tangent to `∅♯`: the left-invariant field of `i`. -/
theorem exists_tangentField_hopfChartBall :
    ∃ J : TangentField hopfChartBall.arcLink.link,
      ∀ a x, ‖x‖ = 1 → J.toFun a x = sphereField 0 a x := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  refine ⟨TangentField.ofComponents _ (smoothOn_sphereField 0)
    (fun q hq => ⟨0, by simp [sphereField, frameField, hq]⟩) (fun i t => ?_),
    fun a x hx => TangentField.toFun_ofComponents _ _ _ _ a hx⟩
  obtain ⟨u, c, e, ed⟩ := exists_velocity_hopfChartBall i t
  have hc : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at ed
    have hm : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (hopfChartBall.arcLink.link i) t :=
      (hopfChartBall.arcLink.link.contMDiff i).mdifferentiableAt (by simp)
    refine hopfChartBall.arcLink.link.mfderiv_ne_zero i t (ContinuousLinearMap.ext_ring
      (Manifold.injective_mfderiv_coe_sphere _ ?_))
    have h1 := DFunLike.congr_fun (Manifold.mfderiv_coe_sphere_comp hm) (1 : ℝ)
    rw [fderiv_apply_one_eq_deriv, ed] at h1
    exact h1.symm.trans (map_zero _).symm
  rw [sum_sphereField 0 (norm_toQuaternion_link _ i t), ed, toQuaternion_smul, e]
  fin_cases i
  · exact ⟨c⁻¹, by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]; exact greatCircle_zero_mul_imUnit u⟩
  · exact ⟨-c⁻¹, by
      rw [smul_smul, neg_mul, inv_mul_cancel₀ hc]; exact greatCircle_one_mul_imUnit u⟩

/-- For the cone metric and no perturbation the complex of `∅♯` has one class of critical points:
the model is one, any two are gauge equivalent, and all are non-degenerate. -/
theorem criticalSet_hopfChartBall :
    hopfModel ∈ criticalSet hopfChartBall.arcLink.complement (coneMetric hopfFn) hopfModel
        (fun _ => 0) ∧
      ∀ β ∈ criticalSet hopfChartBall.arcLink.complement (coneMetric hopfFn) hopfModel
        (fun _ => 0),
        GaugeRel hopfChartBall.arcLink.complement hopfModel β ∧
          IsIrreducible hopfChartBall.arcLink.complement β ∧
          HasInjectiveHessian hopfChartBall.arcLink.complement (coneMetric hopfFn) hopfModel
            (fun _ => 0) β := by
  rw [complement_hopfChartBall]
  exact ⟨HopfFlat.hopfModel_mem_criticalSet, fun β hβ =>
    ⟨HopfFlat.gaugeRel_of_mem_criticalSet HopfFlat.hopfModel_mem_criticalSet hβ,
      isIrreducible_of_mem_configurationSpace_hopfModel hβ.1,
      HopfHessian.hasInjectiveHessian_hopf hβ⟩⟩

/-- The relative signs of the framings that orient the connections of auxiliary data do not depend
on the small weight. -/
def HasSteadySigns {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {A₀ : Form}
    (a : AuxData Γ A₀) (J : TangentField Γ.link) : Prop :=
  ∀ β ∈ configurationSpace Γ.complement a.metric A₀,
    (cylinderData Γ.complement a.metric).HasSteadySigns
      (endOperator Γ.complement a.metric a.perturbation (unitField a.metric J.toFun) β)

/-- The chain group of `∅♯` for the cone metric and no perturbation is infinite cyclic on each
oriented critical point, when the relative signs do not depend on the small weight. -/
theorem exists_floerChain_hopfChartBall_equiv_int (a : AuxData hopfChartBall.arcLink hopfModel)
    (J : TangentField hopfChartBall.arcLink.link) (hG : a.tame.metric = coneMetric hopfFn)
    (hf : a.tame.perturbation = fun _ => 0) (hs : HasSteadySigns a.tame J)
    (p : Generator hopfChartBall.arcLink.complement a.tame.metric hopfModel a.tame.perturbation
      (unitField a.tame.metric J.toFun) a.tame.basepoint) :
    ∃ e : FloerChain a J ≃+ ℤ, e (QuotientAddGroup.mk (Finsupp.single p 1)) = 1 := by
  have hirr : ∀ β ∈ criticalSet hopfChartBall.arcLink.complement a.tame.metric hopfModel a.tame.perturbation,
      IsIrreducible hopfChartBall.arcLink.complement β :=
    fun β hβ => (a.tame.isAdmissible.1 β hβ).2
  refine HopfFlat.exists_chain_equiv_int
    hopfChartBall.arcLink.isClosed_singularSet.isOpen_compl
    hopfChartBall.arcLink.complement_eq_inter (smoothOn_metric a.tame) (fun _ => posDef_metric a.tame)
    a.tame.isAdmissible.2.2.2.1 (smoothOn_unitField a.tame J)
    (a.tame.isClosable_endOperator J hf a.tame.isAdmissible.2.2.2.2.2.2)
    (fun β hβ => a.tame.isClosable_endOperator J hf hβ.1) hirr (hs _ a.tame.isAdmissible.2.2.2.2.2.2)
    (fun β hβ => hs β hβ.1) ?_ p
  rw [hG, hf]
  intro β hβ γ hγ
  rw [complement_hopfChartBall] at hβ hγ ⊢
  exact HopfFlat.gaugeRel_of_mem_criticalSet hβ hγ

/-- The homology of the zero endomorphism is the whole group. -/
theorem nonempty_homologyOfBoundary_equiv_of_eq_zero {C : Type} [AddCommGroup C] {D : C →+ C}
    (h : D = 0) : Nonempty (homologyOfBoundary D ≃+ C) := by
  subst h
  have hk : (0 : C →+ C).ker = ⊤ := AddMonoidHom.ker_zero
  have hr : ((0 : C →+ C).range.addSubgroupOf (0 : C →+ C).ker) = ⊥ := by
    rw [AddMonoidHom.range_zero, AddSubgroup.bot_addSubgroupOf]
  exact ⟨((QuotientAddGroup.quotientAddEquivOfEq hr).trans QuotientAddGroup.quotientBot).trans
    ((AddEquiv.addSubgroupCongr hk).trans AddSubgroup.topEquiv)⟩

/-- `I♯(∅)` for the ball, the cone metric and no perturbation: with an oriented critical point and
no non-zero differential it is infinite cyclic. -/
theorem nonempty_unreducedHomology_empty_equiv_int (a : AuxData hopfChartBall.arcLink hopfModel)
    (J : TangentField hopfChartBall.arcLink.link) (hG : a.tame.metric = coneMetric hopfFn)
    (hf : a.tame.perturbation = fun _ => 0) (hs : HasSteadySigns a.tame J)
    (p : Generator hopfChartBall.arcLink.complement a.tame.metric hopfModel a.tame.perturbation
      (unitField a.tame.metric J.toFun) a.tame.basepoint)
    (h0 : floerDifferential a J = 0) :
    Nonempty (unreducedHomology hopfChartBall a J ≃+ ℤ) := by
  obtain ⟨e, -⟩ := exists_floerChain_hopfChartBall_equiv_int a J hG hf hs p
  obtain ⟨e'⟩ := nonempty_homologyOfBoundary_equiv_of_eq_zero h0
  exact ⟨e'.trans e⟩

/-- `I♮` of the unknot for the hemisphere, the cone metric and no perturbation: with an oriented
critical point and no non-zero differential it is infinite cyclic. -/
theorem nonempty_reducedHomology_unknot_equiv_int (a : AuxData greatDisk.arcLink hopfModel)
    (J : TangentField greatDisk.arcLink.link) (hG : a.tame.metric = coneMetric hopfFn)
    (hf : a.tame.perturbation = fun _ => 0) (hs : HasSteadySigns a.tame J)
    (p : Generator greatDisk.arcLink.complement a.tame.metric hopfModel a.tame.perturbation
      (unitField a.tame.metric J.toFun) a.tame.basepoint)
    (h0 : floerDifferential a J = 0) :
    Nonempty (reducedHomology greatDisk a J ≃+ ℤ) := by
  have hirr : ∀ β ∈ criticalSet greatDisk.arcLink.complement a.tame.metric hopfModel a.tame.perturbation,
      IsIrreducible greatDisk.arcLink.complement β := fun β hβ => (a.tame.isAdmissible.1 β hβ).2
  obtain ⟨e, -⟩ := HopfFlat.exists_chain_equiv_int
    greatDisk.arcLink.isClosed_singularSet.isOpen_compl
    greatDisk.arcLink.complement_eq_inter (smoothOn_metric a.tame) (fun _ => posDef_metric a.tame)
    a.tame.isAdmissible.2.2.2.1 (smoothOn_unitField a.tame J)
    (a.tame.isClosable_endOperator J hf a.tame.isAdmissible.2.2.2.2.2.2)
    (fun β hβ => a.tame.isClosable_endOperator J hf hβ.1) hirr (hs _ a.tame.isAdmissible.2.2.2.2.2.2)
    (fun β hβ => hs β hβ.1) (by rw [hG, hf]; exact HopfFlat.gaugeRel_greatDisk.2) p
  obtain ⟨e'⟩ := nonempty_homologyOfBoundary_equiv_of_eq_zero h0
  exact ⟨e'.trans e⟩

end GaugeAnalysis.NaturalExamples
