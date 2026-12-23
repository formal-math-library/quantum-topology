/-
The cup product on a closed surface in the periods of the classes.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.CyclePairing
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.SystemLagrangian
import Canon.Lemmas.FundamentalGroup.FreeLoopBased
import Canon.Lemmas.HeegaardFloer.TripleManifold.Proofs.SurfaceForm
import Canon.Lemmas.Manifold.CompactCohomologyOneFinite

/-!
# The cup product on a closed surface in periods

A class of degree one on a closed surface is determined by its values on the closed curves.  If
these are the intersection numbers with a combination of the circles of an attaching system, the
class is dual to the combination.  So the cup product of two such classes is the intersection number
of the two combinations.

## Main results

* `FloerAnalysis.TripleManifold.evalLoop_mapClass`: the values of the class of a map to the circle.
* `FloerAnalysis.TripleManifold.cupOn_eq_of_periods`: the cup product in periods.
-/

open Set Function Module Bruschlinsky HeegaardFloer HeegaardFloer.CurveFamily
open AlgebraicTopology Manifold FundamentalGroup AlgebraicTopology.TorusCup
open BordismPresentation.SignatureLayer renaming circleClass → mapClass
open BordismPresentation.SignatureLayer hiding circleClass
open FloerTheory.AbsoluteGrading
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.TripleManifold

/-- The class of the identity of the circle takes the value one on it. -/
theorem evalLoop_mapClass_id :
    singularCohomologyB.evalLoop ℝ ℝ (circleLoop (ContinuousMap.id Circle))
      (mapClass (unitMapEquiv.symm (.ofMul (ContinuousMap.id Circle)))) = 1 := by
  have h0 : cover ((0 : ℝ), (0 : ℝ)) = base := cover_zero
  have h1 : cover ((1 : ℝ), (0 : ℝ)) = base := cover_one_zero
  rw [mapClass, windClassOne, singularCohomologyB.map_mk,
    singularCohomologyB.evalLoop_mk, coe_singularCocycleMap, singularCochainMap_apply,
    SingularSimplex.toSSet_map_ofPath]
  refine Eq.trans (congrArg (fun σ => ((windCochainOne σ : ℤ) : ℝ)) ?_)
    (congrArg (Int.cast : ℤ → ℝ) (windCochainOne_seg (0, 0) (1, 0) h0 h1 1 (by simp)) |>.trans
      Int.cast_one)
  rw [seg_cover_eq _ _ h0 h1]
  refine SingularSimplex.ext_toMap fun z => ?_
  rw [SingularSimplex.toMap_ofPath, SingularSimplex.toMap_ofPath]
  simp only [Path.map_coe, Function.comp_apply]
  refine Prod.ext ?_ ?_
  · refine ((AddCircle.homeomorphCircle one_ne_zero).symm_apply_eq.2 ?_).trans
      (show ((z 1 : ℝ) : UnitAddCircle) = _ by simp [segLoop, TorusCup.cover])
    rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, div_one]
    rfl
  · simp [segLoop, TorusCup.cover]

/-- **The value of the class of a map to the circle** on a closed curve is the degree. -/
theorem evalLoop_mapClass {S : Type} [TopologicalSpace S] (γ : C(Circle, S))
    (u : C(S, UnitAddCircle)) :
    singularCohomologyB.evalLoop ℝ ℝ (circleLoop γ) (mapClass u) =
      degree γ (cls (unitMap u)) := by
  have h1 : cls (unitMap (u.comp γ)) =
      degree γ (cls (unitMap u)) • cls (ContinuousMap.id Circle) := degree_id_injective (by
    rw [map_zsmul, degree_cls (ContinuousMap.id Circle) (ContinuousMap.id Circle),
      ContinuousMap.id_comp, Circle.degree_id, smul_eq_mul, mul_one]
    rfl)
  have h2 := singularCohomologyB.evalLoop_map (R := ℝ) γ
    (circleLoop (ContinuousMap.id Circle)) (mapClass u)
  rw [← circleClass_comp, ← realClass_cls_unitMap, h1, map_zsmul, map_zsmul] at h2
  exact h2.symm.trans ((congrArg _ evalLoop_mapClass_id).trans (zsmul_one _))

/-- Classes with the same values on all closed curves are equal. -/
theorem eq_of_forall_evalLoop {X : Type} [TopologicalSpace X] {u v : singularCohomologyB ℝ X ℝ 1}
    (h : ∀ γ : C(Circle, X), singularCohomologyB.evalLoop ℝ ℝ (circleLoop γ) u =
      singularCohomologyB.evalLoop ℝ ℝ (circleLoop γ) v) : u = v := by
  refine sub_eq_zero.1 (singularCohomologyB.eq_zero_of_forall_evalLoop_eq_zero ℝ X ℝ _
    fun x p => ?_)
  obtain ⟨γ, hγ⟩ := exists_circleMap p
  have h1 : ∀ w : singularCohomologyB ℝ X ℝ 1, singularCohomologyB.evalLoop ℝ ℝ p w =
      singularCohomologyB.evalLoop ℝ ℝ (circleLoop γ) w := fun w => by
    obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq w
    refine congrArg φ.1 (SingularSimplex.ext_toMap fun t => ?_)
    rw [SingularSimplex.toMap_ofPath, SingularSimplex.toMap_ofPath]
    exact (hγ _).symm
  rw [map_sub, h1, h1, h, sub_self]

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {d : ℕ} {a b : Fin d → Circle → S} {z : S} {Q : LinearMap.BilinForm ℚ (H1 S →ₗ[ℤ] ℚ)}

/-- The intersection number with an embedded circle is minus the value on a dual class. -/
theorem apply_circleClass_eq_neg (hQ : IsIntersectionForm ℚ Q)
    [FiniteDimensional ℚ (H1 S →ₗ[ℤ] ℚ)] (hdim : finrank ℚ (H1 S →ₗ[ℤ] ℚ) = 2 * d)
    (ha : IsAttachingFamily a z) {δ : Circle → S}
    (hδ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ δ) {s : H1 S} (hs : IsDualClass δ s)
    (φ : H1 S →ₗ[ℤ] ℚ) :
    Q φ (circleClass ℚ (circleMap hδ)) = -φ s := by
  obtain ⟨e, he, u, -, hu, h⟩ := exists_dual_basis ℚ ha
  have hli : LinearIndependent ℚ fun k =>
      circleClass ℚ (circleMap (he k)) :=
    Fintype.linearIndependent_iff.2 fun r hr k => congrFun (h r fun k => by
      simpa [LinearMap.sum_apply] using LinearMap.congr_fun hr (u k)) k
  refine LinearMap.congr_fun (f := Q.flip (circleClass ℚ (circleMap hδ)))
    (g := -LinearMap.applyₗ' ℚ s) (LinearMap.ext_on_range
      (hli.span_eq_top_of_card_eq_finrank' (by simp [hdim, two_mul])) fun k => ?_) φ
  show Q _ _ = -circleClass ℚ (circleMap (he k)) s
  rw [hQ _ _ (he k) hδ _ (hu k), circleClass_apply,
    (hu k).degree_eq_neg hs (he k) hδ, Int.cast_neg]

/-- A class with rational periods that are the intersection numbers with a combination of the
circles of a system is minus the combination of the classes of their dual maps. -/
theorem eq_neg_sum_of_periods (hQ : IsIntersectionForm ℚ Q)
    [FiniteDimensional ℚ (H1 S →ₗ[ℤ] ℚ)] (hdim : finrank ℚ (H1 S →ₗ[ℤ] ℚ) = 2 * d)
    (ha : IsAttachingFamily a z) {U : Fin d → C(S, UnitAddCircle)} (hU : ∀ i, IsDualMap (a i) (U i))
    {r : Fin d → ℚ} {x : singularCohomologyB ℝ S ℝ 1}
    (hx : ∀ γ : C(Circle, S), singularCohomologyB.evalLoop ℝ ℝ (circleLoop γ) x =
      (Q (circleClass ℚ γ)
        (∑ i, r i • circleClass ℚ (circleMap (ha.1 i))) : ℚ)) :
    x = -∑ i, (r i : ℝ) • mapClass (U i) :=
  eq_of_forall_evalLoop fun γ => by
    rw [hx, map_neg, map_sum, map_sum, Rat.cast_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, evalLoop_mapClass, smul_eq_mul, smul_eq_mul,
      apply_circleClass_eq_neg hQ hdim ha (ha.1 i) ((hU i).isDualClass (ha.1 i)),
      circleClass_apply]
    push_cast
    ring

/-- **The cup product in periods.**  Let the periods of two classes be the intersection numbers with
combinations of the circles of two systems.  The cup product of the classes is the intersection
number of the combinations. -/
theorem cupOn_eq_of_periods {oS : Manifold.Orientation 𝓘(ℝ, ℂ) S} {w : singularChain S (1 + 1)}
    (hQ : IsIntersectionForm ℚ Q) [FiniteDimensional ℚ (H1 S →ₗ[ℤ] ℚ)]
    (hdim : finrank ℚ (H1 S →ₗ[ℤ] ℚ) = 2 * d) (ha : IsAttachingFamily a z)
    (hb : IsAttachingFamily b z) (hoS : ∀ p, oS.toFun p = PlanarDomain.complexOrientation)
    (hw : Manifold.IsFundamentalCycle oS w) (hw0 : singularChainBoundary S (1 + 1) w = 0)
    {A B : H1 S →ₗ[ℤ] ℚ} (hA : A ∈ systemSpan ℚ ha) (hB : B ∈ systemSpan ℚ hb)
    {x y : singularCohomologyB ℝ S ℝ 1}
    (hx : ∀ γ : C(Circle, S), singularCohomologyB.evalLoop ℝ ℝ (circleLoop γ) x =
      (Q (circleClass ℚ γ) A : ℚ))
    (hy : ∀ γ : C(Circle, S), singularCohomologyB.evalLoop ℝ ℝ (circleLoop γ) y =
      (Q (circleClass ℚ γ) B : ℚ)) :
    cupOn hw0 x y = (Q A B : ℚ) := by
  obtain ⟨r, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hA
  obtain ⟨s, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hB
  choose U hU using fun i => exists_isDualMap (ha.1 i)
  choose V hV using fun i => exists_isDualMap (hb.1 i)
  rw [eq_neg_sum_of_periods hQ hdim ha hU hx, eq_neg_sum_of_periods hQ hdim hb hV hy]
  have h1 : ∀ i j, cupOn hw0 (mapClass (U i)) (mapClass (V j)) =
      (Q (circleClass ℚ (circleMap (ha.1 i)))
        (circleClass ℚ (circleMap (hb.1 j))) : ℚ) := fun i j => by
    rw [← realClass_cls_unitMap (V j), cupOn_realClass_of_isAttachingFamily ha hU hoS hw hw0,
      apply_circleClass_eq_neg hQ hdim hb (hb.1 j) ((hV j).isDualClass (hb.1 j)),
      circleClass_apply, Rat.cast_neg, Rat.cast_intCast]
  simp only [map_neg, LinearMap.neg_apply, neg_neg, map_sum, LinearMap.sum_apply, map_smul,
    LinearMap.smul_apply, smul_eq_mul, Rat.cast_sum, Rat.cast_mul, h1, mul_neg,
    Finset.sum_neg_distrib]

end FloerAnalysis.TripleManifold
