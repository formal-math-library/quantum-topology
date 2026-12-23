/-
Lengths of the curves of a setting of the gluing map.
-/
import Canon.Lemmas.Kleinian.Gluing.SetupCurves

/-!
# Lengths of curves on a setting

The stabilisers in the charts of the deformed discs form a valid curve model once loxodromic
elements are seen as dilations and the surfaces have bounded area.  The map between two points at
distance less than `d` is `tanh d`-quasiconformal on the deformed discs, so the lengths of the
curves change at most by the factor `exp (2 d)`, and hence by `exp` of twice the distance.

## Main results

* `Kleinian.Gluing.Setup.IsNormalisation.isValid_curveModel`: the model is valid.
* `Kleinian.Gluing.Setup.IsNormalisation.length_le_exp_mul`: lengths at two points.
-/

noncomputable section

open Complex Filter Function Hyperbolic MeasureTheory Set Topology
open scoped MatrixGroups OnePoint UpperHalfPlane ENNReal
open MeasurableRiemann Kleinian.Deformation Kleinian.Teichmueller Kleinian.Skinning

namespace Kleinian.Gluing.Setup.IsNormalisation

variable {I J : Type*} {S : Setup I J} {ℋ : GluingData I J} {n : I → SL(2, ℂ)}
  {Φ : J → OnePoint ℂ ≃ₜ OnePoint ℂ} {K : I → Subgroup SL(2, ℂ)} (hS : S.IsValid)
  (hN : S.IsNormalisation ℋ n Φ) (hop : ∀ i, ℋ.G i ≤ orientationPreserving)
  (hQ : ∀ j, Nonempty (QuasidiscChart (S.disc j))) (hK : S.IsLiftFamily K)

include hK in
/-- The elements that lift have finite index. -/
theorem finiteIndex_liftable (y : J) : (liftable hS hN hop K y).FiniteIndex := by
  refine ⟨?_⟩
  rw [liftable, Subgroup.comap_comap, Subgroup.index_comap]
  refine fun h => hK.relIndex_ne_zero (S.piece y) (Subgroup.relIndex_eq_zero_of_le_right ?_ h)
  rintro _ ⟨g, rfl⟩
  exact discStab_le hS y (stabHom hS hN hop y g).2

/-- The lift of an element is injective. -/
theorem liftHom_injective (y : J) : Injective (liftHom hS hN hop hK y) := fun g h e => by
  have key : ∀ a : liftable hS hN hop K y,
      ((liftHom hS hN hop hK y a : SL(2, ℂ)) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) =
        stabHom hS hN hop y a := fun a => by
    rw [liftHom, MonoidHom.comp_apply, hK.coe_coeInv]
    rfl
  refine Subtype.ext (stabHom_injective hS hN hop y (Subtype.ext ?_))
  rw [← key g, ← key h, e]

/-- The chart homomorphism of the lifted elements. -/
theorem chartLift_spec {y : J} (z : Deformation (S.frame (S.piece y))) :
    Injective (chartLift hS hN hop hQ hK z) ∧
      (∀ (g : liftable hS hN hop K y) (w : ℍ),
        (discChart hS hQ y z).toFun ↑(chartLift hS hN hop hQ hK z g • w) =
          moebiusMap (deformedHom hS hN hop hK z g) ((discChart hS hQ y z).toFun w)) ∧
      (DiscreteTopology (K (S.piece y)) → DiscreteTopology (chartLift hS hN hop hQ hK z).range) := by
  obtain ⟨hinj, hval, hd⟩ := (exists_chartHom (discChart hS hQ y z).differentiableOn_toFun
    (discChart hS hQ y z).injOn_toFun (discChart hS hQ y z).image_eq
    (deformedHom_mem hS hN hop hK z)).choose_spec
  obtain ⟨hr, -, -, hrd⟩ := hK.deformedLift_spec (S.piece y) z
  refine ⟨hinj.comp fun g h e => ?_, fun g w => ?_, fun hKd => ?_⟩
  · exact liftHom_injective hS hN hop hK y (hr (congrArg Subtype.val e))
  · exact hval _ w
  · have hG : DiscreteTopology (deformedHom hS hN hop hK z).range := by
      refine DiscreteTopology.of_subset (hrd hKd) ?_
      rintro _ ⟨g, rfl⟩
      exact ⟨liftHom hS hN hop hK y g, rfl⟩
    refine DiscreteTopology.of_subset (hd hG) ?_
    rintro _ ⟨g, rfl⟩
    exact ⟨_, rfl⟩

/-- The lifted elements act as the elements. -/
theorem chartLift_smul {y : J} (z : Deformation (S.frame (S.piece y)))
    (g : liftable hS hN hop K y) (w : ℍ) :
    chartLift hS hN hop hQ hK z g • w = discAct hS hQ z (stabHom hS hN hop y g) w := by
  set c := discChart hS hQ y z
  have hb := conjugates_deformedHom hS hN hop hK z g
  refine UpperHalfPlane.ext (c.injOn_toFun (UpperHalfPlane.im_pos _) (UpperHalfPlane.im_pos _) ?_)
  rw [(chartLift_spec hS hN hop hQ hK z).2.1, toFun_discAct hS hQ _ hb]
  refine OnePoint.coe_injective ?_
  rw [(planeMap_mem (map_discGroup_mapsTo hS) (mem_map_discGroup hS (stabHom hS hN hop y g).2 hb)
    (c.mapsTo w.im_pos)).2.2, sphereMoebius_mk, moebiusAtInfinity_coe_of_ne
    (deformedHom_mem hS hN hop hK z _ ⟨g, rfl⟩ _ (c.mapsTo w.im_pos)).1]

/-- **The model is valid**, if loxodromic elements are seen as dilations about an axis and the
surfaces have bounded area. -/
theorem isValid_curveModel (hdisc : ∀ i, DiscreteTopology (S.frame i).group) {A : ℝ≥0∞}
    (hdil : ∀ x y (g : ℋ.stab y),
      IsLoxodromic (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) →
        ∃ (P : SL(2, ℝ)) (a : {r : ℝ // 0 < r}), (a : ℝ) ≠ 1 ∧
          ∀ w, (curveModel hS hN hop hQ hK).act x y g w = P • a • P⁻¹ • w)
    (harea : ∀ x y, ∃ F, IsFundamentalDomain ((curveModel hS hN hop hQ hK).lift x y).range F
      (volume : Measure ℍ) ∧ volume F ≤ A) :
    (curveModel hS hN hop hQ hK).IsValid A where
  isometry x y g := isometry_discAct hS hQ _
  act_one x y w := by
    simp only [curveModel, map_one]
    exact discAct_one hS hQ w
  act_mul x y g h w := by
    simp only [curveModel, map_mul]
    exact discAct_mul hS hQ _ _ w
  exists_dilation := hdil
  exists_matrix x y g _ := exists_discAct_eq_smul hS hQ _
  finiteIndex := finiteIndex_liftable hS hN hop hK
  good y g hg := by
    refine ⟨hop _ g.2.1, fun hfin => ?_⟩
    obtain ⟨m, hm, hgm⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
    have h1 : (⟨g, hg⟩ : liftable hS hN hop K y) ^ m = 1 := Subtype.ext hgm
    have h2 : liftHom hS hN hop hK y ⟨g, hg⟩ = 1 := by
      refine Subtype.ext (hK.torsionFree _ _ (liftHom hS hN hop hK y ⟨g, hg⟩).2 m hm ?_)
      rw [← Subgroup.coe_pow, ← map_pow, h1, map_one, Subgroup.coe_one]
    exact congrArg Subtype.val (liftHom_injective hS hN hop hK y (h2.trans (map_one _).symm))
  lift_smul x y g w := chartLift_smul hS hN hop hQ hK _ g w
  lift_injective x y := (chartLift_spec hS hN hop hQ hK _).1
  discrete x y := (chartLift_spec hS hN hop hQ hK _).2.2 (hK.discrete hdisc _)
  area := harea

variable [Fintype I] {A : ℝ≥0∞}

/-- The length of an element at two points. -/
theorem elementLength_le_exp_mul (hv : (curveModel hS hN hop hQ hK).IsValid A)
    {x x' : ∀ i, Space (S.frame i)} {d : ℝ} (hd : dist x x' < d) (p : ℋ.CurveElement) :
    (curveModel hS hN hop hQ hK).elementLength x' p ≤
      Real.exp (2 * d) * (curveModel hS hN hop hQ hK).elementLength x p := by
  obtain ⟨⟨j, g⟩, hg, hgs⟩ := p
  obtain ⟨P, a, ha, hP⟩ := hv.exists_dilation x j ⟨g, hgs⟩ hg
  obtain ⟨Q, b, -, hb⟩ := hv.exists_dilation x' j ⟨g, hgs⟩ hg
  simp only [CurveModel.elementLength]
  rw [infDisplacement_of_dilation hP, infDisplacement_of_dilation hb]
  obtain ⟨u, hu, hq⟩ := Space.exists_mk_of_dist_lt (x := (x (S.piece j)).rep)
    (v := x' (S.piece j)) (d := d)
    (by rw [Space.mk_rep]; exact (dist_le_pi_dist x x' _).trans_lt hd)
  exact abs_log_le_exp_mul hS hQ (dist_nonneg.trans hd.le)
    (Space.mk_eq_mk.1 (hu.trans (Space.mk_rep _).symm)) hq _ ha hP hb

/-- **Lengths of curves at two points** differ at most by the exponential of twice their
distance. -/
theorem length_le_exp_mul (hv : (curveModel hS hN hop hQ hK).IsValid A)
    (x x' : ∀ i, Space (S.frame i)) (c : ℋ.Curve) :
    (curveModel hS hN hop hQ hK).length x' c ≤
      Real.exp (2 * dist x x') * (curveModel hS hN hop hQ hK).length x c := by
  refine ge_of_tendsto (x := 𝓝[>] dist x x')
    (f := fun d => Real.exp (2 * d) * (curveModel hS hN hop hQ hK).length x c) ?_ ?_
  · exact (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      continuous_const).tendsto _).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with d hd
    exact CurveModel.length_le _ (Real.exp_pos _)
      (elementLength_le_exp_mul hS hN hop hQ hK hv hd) c

end Kleinian.Gluing.Setup.IsNormalisation
