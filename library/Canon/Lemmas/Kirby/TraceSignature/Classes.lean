/-
Relative classes of a 2-handlebody with given values on the discs across its tube.
-/
import Canon.Lemmas.BordismPresentation.Generation.Handle.LocalSign
import Canon.Lemmas.FloerTheory.CobordismDegree.Handles.Realise
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.Products.Linking

/-!
# Relative classes of a 2-handlebody

A closed cochain of the exterior of a tube in the 3-sphere is the primitive, on the 0-handle, of a
class of the 2-handlebody relative to the boundary.  As the first cohomology of a link complement
takes arbitrary values on the meridians, the relative classes of degree two take arbitrary values on
the discs across the tube.

## Main results

* `Knot.Tube.exists_class_meridian`: classes of a link complement with given values.
* `Kirby.IsTwoHandlebodyData.isTwoHandles`: a 2-handlebody is a ball with two-handles.
* `Kirby.IsTwoHandlebodyData.exists_relativeCocycle`: relative classes with given values.
-/

open Set Metric AlgebraicTopology Topology
open FloerTheory.NegativeDefinite
open scoped Manifold ContDiff

noncomputable section

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L}

open FundamentalGroup in
/-- **Classes of a link complement** with given values on the meridians. -/
theorem Knot.Tube.exists_class_meridian
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) {G : Type*} [AddCommGroup G]
    (a : Fin m → G) :
    ∃ c : singularCohomologyB ℤ L.complement G 1, ∀ i (μ : C(Circle, L.complement)),
      (∀ z : Circle, (μ z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = T i (0, (z : ℂ))) →
        singularCohomologyB.evalLoop ℤ G (FundamentalGroup.circleLoop μ) c = a i := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have : PathConnectedSpace L.complement :=
    isPathConnected_iff_pathConnectedSpace.1 (Manifold3.isPathConnected_complement_of_tube T)
  let y₀ : L.complement := Classical.arbitrary _
  let P : ∀ i, Path (T.basePoint i) y₀ := fun i => PathConnectedSpace.somePath _ _
  obtain ⟨ξ, hξ, -⟩ := T.exists_monoidHom_linkingMatrix hT P a
  refine ⟨(singularCohomologyOneEquivHom ℤ L.complement G y₀).symm (MonoidHom.toAdditiveLeft ξ),
    fun i μ hμ => ?_⟩
  obtain ⟨ℓ, hℓ, hℓ'⟩ := T.exists_meridianCurve i
  obtain rfl : μ = ℓ := ContinuousMap.ext fun z => Subtype.ext ((hμ z).trans (hℓ z).symm)
  rw [Manifold3.evalLoop_circleLoop_eq_of_representsLoop _
    ((representsLoop_mulEquivOfPath_iff (P i)).2 (representsLoop_fromPath _ _ hℓ')),
    LinearEquiv.apply_symm_apply]
  exact congrArg Multiplicative.toAdd (hξ i)

namespace Kirby.IsTwoHandlebodyData

open FloerTheory.CobordismDegree TraceSquare
open FurtherNotions FurtherNotions.QuadraticCorrection

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {oW : Manifold.Orientation (𝓡∂ 4) W} {φ : Trace (attachingMap T) ≃ₜ W}
  {b : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W}

/-- **A 2-handlebody is a ball with two-handles.**  For a tube which preserves orientation the
handles are positively oriented by the opposite orientation. -/
theorem isTwoHandles (hW : IsTwoHandlebodyData oW T φ b η)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) :
    IsTwoHandles (-oW) (b '' closedBall 0 1) fun i q => η i (toR4.symm (planes.symm q)) := by
  have h := SpinSurface.isHandleMaps hW
  have := h.t2Space
  have hb : ∀ p : EuclideanSpace ℝ (Fin 4), planes p ∈ ball (0 : Plane) 1 ×ˢ ball (0 : Plane) 1 →
      toR4.symm p ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1 := fun p hp => by
    have hn := norm_toR4_symm ⟨planes p,
      prod_mono ball_subset_closedBall ball_subset_closedBall hp⟩
    rw [planes.symm_apply_apply] at hn
    exact ⟨by rw [mem_ball_zero_iff, hn.1]; exact mem_ball_zero_iff.1 hp.1,
      by rw [mem_ball_zero_iff, hn.2]; exact mem_ball_zero_iff.1 hp.2⟩
  refine ⟨((isCompact_closedBall 0 1).image_of_continuousOn h.continuousOn_ball).isClosed,
    fun i => (h.continuousOn_handle i).comp
      (toR4.symm.continuous.comp planes.symm.continuous).continuousOn
      fun q hq => toR4_symm_mem ⟨q, hq⟩, fun i j p hp q hq e => ?_, Set.ext fun x => ?_,
    fun i q hq hq1 => handle_mem_boundary h i
      (mem_closedBall_zero_iff.1 (toR4_symm_mem ⟨q, hq⟩).1)
      ((norm_toR4_symm ⟨q, hq⟩).2.trans hq1), fun i q hq => ?_, fun i x hx => ?_⟩
  · obtain ⟨hij, e⟩ := (h.handle_eq_handle_iff (toR4_symm_mem ⟨p, hp⟩)
      (toR4_symm_mem ⟨q, hq⟩)).1 e
    exact ⟨hij, planes.symm.injective (toR4.symm.injective e)⟩
  · rw [mem_iUnion]
    constructor
    · intro hx
      obtain ⟨p, hp, rfl⟩ | ⟨i, q, hq, rfl⟩ := SpinSurface.exists_ball_or_handle hW x
      · exact (hx ⟨p, hp, rfl⟩).elim
      · have h1 : ‖q.1‖ ≠ 1 := fun h1 => hx ⟨T i (Complex.arg q.1, q.2),
          sphere_subset_closedBall (T i _).2, (h.ball_eq_handle_iff
            (norm_eq_of_mem_sphere (T i (Complex.arg q.1, q.2))).le hq).2 ⟨h1, rfl⟩⟩
        let p : Plane × Plane :=
          (Complex.orthonormalBasisOneI.repr q.1, Complex.orthonormalBasisOneI.repr q.2)
        have hp : p ∈ openHandle := by
          refine ⟨?_, ?_⟩
          · rw [mem_ball_zero_iff, LinearIsometryEquiv.norm_map]
            exact lt_of_le_of_ne (mem_closedBall_zero_iff.1 hq.1) h1
          · rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
            exact mem_closedBall_zero_iff.1 hq.2
        refine ⟨i, p, hp, congrArg (η i) ?_⟩
        rw [← coe_toBidisc ⟨p, openHandle_subset hp⟩]
        exact Prod.ext (LinearIsometryEquiv.symm_apply_apply _ _)
          (LinearIsometryEquiv.symm_apply_apply _ _)
    · rintro ⟨i, q, hq, rfl⟩ ⟨p, hp, e⟩
      refine h.ball_ne_handle (mem_closedBall_zero_iff.1 hp)
        (toR4_symm_mem ⟨q, openHandle_subset hq⟩) ?_ e
      rw [(norm_toR4_symm ⟨q, openHandle_subset hq⟩).1]
      exact mem_ball_zero_iff.1 hq.1
  · have hq' := prod_mono ball_subset_closedBall ball_subset_closedBall hq
    refine h.isInteriorPoint_handle i (mem_closedBall_zero_iff.1 (toR4_symm_mem ⟨q, hq'⟩).1) ?_
    rw [(norm_toR4_symm ⟨q, hq'⟩).2]
    exact mem_ball_zero_iff.1 hq.2
  · simp only [ContinuousLinearEquiv.symm_apply_apply]
    simpa using (hasLocalSign_handle hT hW i (hb x hx)).neg

/-- The boundary points of the 0-handle are those of the exterior of the tube. -/
theorem exists_exterior_of_mem_boundary (hW : IsTwoHandlebodyData oW T φ b η)
    {p : EuclideanSpace ℝ (Fin 4)} (hp : p ∈ closedBall 0 1) (hb : b p ∈ (𝓡∂ 4).boundary W) :
    ∃ y ∈ T.exterior, (y : EuclideanSpace ℝ (Fin 4)) = p := by
  have h := SpinSurface.isHandleMaps hW
  have hi : ¬(𝓡∂ 4).IsInteriorPoint (b p) := fun hi =>
    (𝓡∂ 4).disjoint_interior_boundary.le_bot ⟨hi, hb⟩
  have hp1 : ‖p‖ = 1 := (mem_closedBall_zero_iff.1 hp).antisymm <| not_lt.1 fun hlt => hi <| by
    have hl := h.isLocalDiffeomorphAt_ball hlt
    refine (hl.contMDiffAt.mdifferentiableAt (by simp)).isInteriorPoint_of_surjective_mfderiv ?_
      BoundarylessManifold.isInteriorPoint
    rw [← hl.mfderivToContinuousLinearEquiv_coe (by simp)]
    exact (hl.mfderivToContinuousLinearEquiv (by simp)).surjective
  refine ⟨⟨p, mem_sphere_zero_iff_norm.2 hp1⟩, fun hn => hi ?_, rfl⟩
  obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, e⟩ := mem_iUnion.1 hn
  have := h.isInteriorPoint_seam i t (mem_ball_zero_iff.1 hw)
  rwa [e] at this

/-- **Relative classes of a 2-handlebody** with given values on the discs across the tube. -/
theorem exists_relativeCocycle (hW : IsTwoHandlebodyData oW T φ b η)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) {R : Type} [CommRing R]
    (a : Fin m → R) :
    ∃ x : relativeCocycles R W R ((𝓡∂ 4).boundary W) 2, crossValue φ x.1 = a := by
  have h := SpinSurface.isHandleMaps hW
  have := h.t2Space
  have : CompactSpace T.exterior := isCompact_iff_compactSpace.1 T.isCompact_exterior
  obtain ⟨c, hc⟩ := Knot.Tube.exists_class_meridian hT a
  obtain ⟨κ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  have hκ : singularCoboundary R L.complement R 1 κ.1 = 0 := mem_singularCocycles_iff.1 κ.2
  -- the exterior in the 0-handle
  let β : C(closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, ↥(b '' closedBall 0 1)) :=
    ⟨fun p => ⟨ballMap φ p, p, p.2, (ballMap_apply hW p).symm⟩,
      (ballMap φ).continuous.subtype_mk _⟩
  let ι : C(T.exterior, ↥(b '' closedBall 0 1)) := β.comp
    ⟨fun y => ⟨(y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), sphere_subset_closedBall y.1.2⟩,
      by fun_prop⟩
  have hι : IsEmbedding ι := (ι.continuous.isClosedEmbedding fun y y' e =>
    Subtype.ext (Subtype.ext (h.injOn_ball (sphere_subset_closedBall y.1.2)
      (sphere_subset_closedBall y'.1.2) ((ballMap_apply hW _).symm.trans
        ((congrArg Subtype.val e).trans (ballMap_apply hW _)))))).isEmbedding
  set K := singularCochainExtend R R 1 ι (singularCochainMap R R 1 T.exteriorInclusion κ.1)
  have hKι : singularCochainMap R R 1 ι K = singularCochainMap R R 1 T.exteriorInclusion κ.1 :=
    singularCochainMap_singularCochainExtend 1 ι hι.injective _
  have hK : IsVanishingOn (singularCoboundary R ↥(b '' closedBall 0 1) R 1 K)
      {p | (p : W) ∈ (𝓡∂ 4).boundary W} := fun σ hσ => by
    obtain ⟨τ, rfl⟩ := exists_simplex_map_eq hι (σ := σ) fun t => by
      obtain ⟨p, hp, e⟩ := (SingularSimplex.toMap σ t).2
      obtain ⟨y, hy, rfl⟩ := hW.exists_exterior_of_mem_boundary hp (e ▸ hσ t)
      exact ⟨⟨y, hy⟩, Subtype.ext ((ballMap_apply hW _).trans e)⟩
    show singularCochainMap R R 2 ι (singularCoboundary R _ R 1 K) τ = 0
    rw [singularCochainMap_singularCoboundary, hKι, ← singularCochainMap_singularCoboundary, hκ,
      map_zero]
    rfl
  obtain ⟨x, hx⟩ := (hW.isTwoHandles hT).exists_relativeCocycle hK
  refine ⟨x, funext fun i => ?_⟩
  obtain ⟨μ, hμ, -⟩ := T.exists_meridianCurve i
  let γ : C(Circle, T.exterior) := ⟨fun z => ⟨μ z, by
    rw [hμ]
    exact T.apply_mem_exterior_iff.2 z.norm_coe.ge⟩, by fun_prop⟩
  rw [← discValue_crossDisc R hW (mem_relativeCocycles_iff.1 x.2).2
      (mem_relativeCochains_iff_isVanishingOn.1 (mem_relativeCocycles_iff.1 x.2).1) i le_rfl,
    show (ballMap φ).comp (crossDisc T i 1) = ((ContinuousMap.id W).restrict _).comp
      (β.comp (crossDisc T i 1)) from rfl, ← discValue_map R, hx, discValue_coboundary R,
    show (β.comp (crossDisc T i 1)).comp discRim = ι.comp γ from ContinuousMap.ext fun z => ?_]
  · rw [← loopValue_map (R := R), hKι, loopValue_map, ← hc i μ hμ, evalLoop_circleLoop_mk]
    rfl
  · refine congrArg β (Subtype.ext ?_)
    show (T i (0, ((1 : ℝ) : ℂ) * z) : EuclideanSpace ℝ (Fin 4)) =
      (μ z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    rw [hμ, Complex.ofReal_one, one_mul]

end Kirby.IsTwoHandlebodyData

end
