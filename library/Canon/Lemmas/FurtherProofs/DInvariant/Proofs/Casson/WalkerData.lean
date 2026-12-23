import Canon.Knot.PeripheralPair
import Canon.Lemmas.Duality.OrientationOfManifold
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Lemmas.Manifold3.SurgeryGroup
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.CassonGordon.ZeroSurgery.LiftedKnot
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Duality.OrientationPullback
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Duality.Oriented.EndHalfDimension
import Canon.Lemmas.SingularCohomology.One
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Manifold3.RationalHomologySphere
import Canon.Surface.Torus

/-!
# The data of Walker's surgery formula

Let `K` be a knot with a tube in a closed connected oriented 3-manifold `M` whose first homology
is finite, of order `n`.  The homology of the complement of `K` is then infinite, by half lives,
and `n` times it lies in the multiples of the meridian.  So the meridian has infinite order, a
primitive class of the boundary torus has finite order, which gives the rational longitude, and
the complement has a homomorphism onto `ℤ`, whose Alexander module has an order.

## Main results

* `FurtherProofs.DInvariant.Knot.Tube.exists_addMonoidHom_rat_ne_zero`: the complement of a knot
  in a compact oriented 3-manifold has a non-zero rational character.
* `FurtherProofs.DInvariant.Manifold3.IsRationalHomologySphere.finite_abelianization`: the
  abelianised fundamental group of a rational homology sphere is finite. -/

open scoped Manifold ContDiff

open Topology Set

noncomputable section

namespace FurtherProofs.DInvariant.Knot.Tube

open _root_.Knot _root_.Knot.Tube

open FurtherProofs.DInvariant

section Group

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {K : Link (𝓡 3) M 1}

/-- The complement of a knot in a path connected manifold is path connected. -/
theorem pathConnectedSpace_complement_of_pathConnectedSpace [PathConnectedSpace M] (T : Tube K) :
    PathConnectedSpace K.complement := by
  have h : IsPathConnected (K.complement : Set M) := by
    rw [coe_complement_eq_compl_range K]
    exact T.isPathConnected_compl_range 0
  exact isPathConnected_iff_pathConnectedSpace.1 h

end Group

section HalfLives

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {K : Link (𝓡 3) M 1}

/-- The polar coordinates of the punctured tube. -/
private def puncturedCoord : ℝ × (Circle × Circle) ≃ₜ {q : Circle × ℂ | q.2 ≠ 0} where
  toFun p := ⟨(p.2.1, (Real.exp p.1 : ℂ) * p.2.2),
    mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_ne_zero _)) p.2.2.coe_ne_zero⟩
  invFun q := (Real.log ‖q.1.2‖, q.1.1, ⟨q.1.2 / (‖q.1.2‖ : ℂ), by
    rw [Submonoid.unitSphere, ← SetLike.mem_coe]
    simp [norm_ne_zero_iff.2 q.2]⟩)
  left_inv p := by
    obtain ⟨s, a, u⟩ := p
    have h : ‖((Real.exp s : ℂ) * (u : ℂ))‖ = Real.exp s := by
      simp [u.norm_coe]
    ext
    · simp only [h, Real.log_exp]
    · rfl
    · simp only [h]
      rw [mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (Real.exp_ne_zero s))]
  right_inv q := by
    obtain ⟨⟨a, w⟩, hw⟩ := q
    have h : ((‖w‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw)
    refine Subtype.ext (Prod.ext rfl ?_)
    change ((Real.exp (Real.log ‖w‖) : ℝ) : ℂ) * (w / (‖w‖ : ℂ)) = w
    rw [Real.exp_log (norm_pos_iff.2 hw), mul_div_cancel₀ _ h]
  continuous_toFun := by fun_prop
  continuous_invFun := by
    have h1 : Continuous fun q : {q : Circle × ℂ | q.2 ≠ 0} => (‖q.1.2‖ : ℝ) := by fun_prop
    refine (h1.log fun q => norm_ne_zero_iff.2 q.2).prodMk
      ((continuous_fst.comp continuous_subtype_val).prodMk (Continuous.subtype_mk ?_ _))
    exact (continuous_snd.comp continuous_subtype_val).div (Complex.continuous_ofReal.comp h1)
      fun q => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 q.2)

/-- The collar of the end of the complement at the knot: the point of height `s` over a point
of the torus is the point of the tube at distance `e ^ s` from the knot. -/
private def endMap (T : Tube K) : C(ℝ × (Circle × Circle), K.complement) :=
  ⟨fun p => ⟨T.circleTubeMap (puncturedCoord p).1,
      (T.circleTubeMap_notMem_carrier_iff _).2 (puncturedCoord p).2⟩,
    (T.circleTubeMap.continuous.comp
      (continuous_subtype_val.comp puncturedCoord.continuous)).subtype_mk _⟩

omit [IsManifold (𝓡 3) ∞ M] in
private theorem isOpenEmbedding_endMap (T : Tube K) : IsOpenEmbedding (endMap T) := by
  refine IsOpenEmbedding.of_comp _ K.complement.2.isOpenEmbedding_subtypeVal ?_
  exact T.isOpenEmbedding_circleTubeMap.comp
    (((isOpen_ne_fun continuous_snd continuous_const).isOpenEmbedding_subtypeVal).comp
      puncturedCoord.isOpenEmbedding)

omit [IsManifold (𝓡 3) ∞ M] in
private theorem isClosed_image_endMap (T : Tube K) (a : ℝ) :
    IsClosed (endMap T '' (Iic a ×ˢ univ)) := by
  have h : endMap T '' (Iic a ×ˢ univ) = (Subtype.val : K.complement → M) ⁻¹'
      (T.circleTubeMap '' (univ ×ˢ Metric.closedBall (0 : ℂ) (Real.exp a))) := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨(puncturedCoord p).1, ⟨mem_univ _, mem_closedBall_zero_iff.2 ?_⟩, rfl⟩
      change ‖((Real.exp p.1 : ℂ) * (p.2.2 : ℂ))‖ ≤ _
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.2 hp.1
    · rintro ⟨q, hq, hx⟩
      have hne : q.2 ≠ 0 := (T.circleTubeMap_notMem_carrier_iff q).1 (hx ▸ x.2)
      refine ⟨puncturedCoord.symm ⟨q, hne⟩, ⟨?_, mem_univ _⟩, Subtype.ext ?_⟩
      · change Real.log ‖q.2‖ ≤ a
        exact (Real.log_le_iff_le_exp (norm_pos_iff.2 hne)).2 (mem_closedBall_zero_iff.1 hq.2)
      · change T.circleTubeMap (puncturedCoord (puncturedCoord.symm ⟨q, hne⟩)).1 = x
        rw [puncturedCoord.apply_symm_apply]
        exact hx
  rw [h]
  exact ((isCompact_univ.prod (isCompact_closedBall _ _)).image
    T.circleTubeMap.continuous).isClosed.preimage continuous_subtype_val

omit [IsManifold (𝓡 3) ∞ M] in
private theorem isCompact_compl_band_endMap [CompactSpace M] (T : Tube K) :
    IsCompact (AlgebraicTopology.End.band (endMap T))ᶜ := by
  rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
  have h : (Subtype.val : K.complement → M) '' (AlgebraicTopology.End.band (endMap T))ᶜ =
      (T.circleTubeMap '' (univ ×ˢ Metric.ball (0 : ℂ) 1))ᶜ := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩ ⟨q, hq, hx⟩
      have hne : q.2 ≠ 0 := (T.circleTubeMap_notMem_carrier_iff q).1 (hx ▸ y.2)
      refine hy ⟨puncturedCoord.symm ⟨q, hne⟩, ⟨?_, mem_univ _⟩, Subtype.ext ?_⟩
      · change Real.log ‖q.2‖ < 0
        exact Real.log_neg (norm_pos_iff.2 hne) (mem_ball_zero_iff.1 hq.2)
      · change T.circleTubeMap (puncturedCoord (puncturedCoord.symm ⟨q, hne⟩)).1 = y
        rw [puncturedCoord.apply_symm_apply]
        exact hx
    · intro hx
      have hxc : x ∈ K.complement := fun hK => by
        obtain ⟨q, rfl⟩ := T.carrier_subset_range_circleTubeMap hK
        refine hx ⟨q, ⟨mem_univ _, mem_ball_zero_iff.2 ?_⟩, rfl⟩
        rw [not_ne_iff.1 fun h => (T.circleTubeMap_notMem_carrier_iff q).2 h hK]
        simp
      refine ⟨⟨x, hxc⟩, ?_, rfl⟩
      rintro ⟨p, hp, hpx⟩
      refine hx ⟨(puncturedCoord p).1, ⟨mem_univ _, mem_ball_zero_iff.2 ?_⟩,
        congrArg Subtype.val hpx⟩
      change ‖((Real.exp p.1 : ℂ) * (p.2.2 : ℂ))‖ < _
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
      exact hp.1
  rw [h]
  exact (T.isOpenEmbedding_circleTubeMap.isOpenMap _
    (isOpen_univ.prod Metric.isOpen_ball)).isClosed_compl.isCompact

/-- **Half lives for a knot.**  The group of a knot in a compact oriented 3-manifold has a
non-zero character with values in the rational numbers. -/
theorem exists_addMonoidHom_rat_ne_zero [CompactSpace M] [PathConnectedSpace M]
    (o : Manifold.Orientation (𝓡 3) M) (T : Tube K) :
    ∃ f : Additive (FundamentalGroup K.complement (T.basePoint 0)) →+ ℚ, f ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have := T.pathConnectedSpace_complement_of_pathConnectedSpace
  have : IsManifold (𝓡 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hO := (Manifold.isOrientation_isLocalCycleAt o finrank_euclideanSpace_fin
    (by norm_num : (2 + 1) ≠ 0) fun _ => BoundarylessManifold.isInteriorPoint).pullback
    (p := (⟨Subtype.val, continuous_subtype_val⟩ : C(K.complement, M)))
    K.complement.2.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  have hV := Manifold.isOrientation_isLocalCycleAt
    Surface.torusOrientation (n := 2) (by simp) two_ne_zero
    fun _ => BoundarylessManifold.isInteriorPoint
  have h := AlgebraicTopology.End.finrank_le_two_mul_finrank_restrictionClasses (k := 1)
    (isOpenEmbedding_endMap T) hV hO two_ne_zero rfl (isClosed_image_endMap T)
    (isCompact_compl_band_endMap T)
  have h0 : AlgebraicTopology.End.restrictionClasses (endMap T) 1 = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 ?_
    rintro _ ⟨c, rfl⟩
    have hc : c = 0 :=
      (AlgebraicTopology.singularCohomologyOneEquivHom ℚ K.complement ℚ (T.basePoint 0)).injective
        ((hcon _).trans (map_zero _).symm)
    rw [hc, map_zero]
  rw [h0, finrank_bot, mul_zero,
    (AlgebraicTopology.singularCohomologyOneTorusEquiv ℚ ℚ).finrank_eq] at h
  simp at h

end HalfLives

end FurtherProofs.DInvariant.Knot.Tube

namespace FurtherProofs.DInvariant.Manifold3

open _root_.Manifold3

/-- The first homology of a rational homology sphere, read on the fundamental group, is
finite. -/
theorem IsRationalHomologySphere.finite_abelianization {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (hM : IsRationalHomologySphere (𝓡 3) M) (x : M) :
    Finite (Abelianization (FundamentalGroup M x)) := by
  obtain ⟨-, -, -, -, hconn, hfin⟩ := hM
  have := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) M
  have : Finite (Additive (Abelianization (FundamentalGroup M x))) :=
    Finite.of_equiv _ (Hurewicz.hurewiczAddEquiv (B₀ := ModuleCat.of ℤ (ULift.{0} ℤ))
      ULift.moduleEquiv x).toEquiv.symm
  exact Finite.of_equiv _ Additive.toMul

end FurtherProofs.DInvariant.Manifold3
