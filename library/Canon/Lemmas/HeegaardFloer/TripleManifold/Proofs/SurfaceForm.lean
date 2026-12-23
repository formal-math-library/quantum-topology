/-
The signature of a Heegaard triple in the first cohomology of its surface.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.TripleRelations
import Canon.Lemmas.FloerTheory.CobordismDegree.HandlebodyClass
import Canon.Lemmas.FloerTheory.CobordismDegree.MeridianClass
import Canon.Lemmas.HeegaardFloer.TripleManifold.Basic
import Canon.Lemmas.HeegaardFloer.TripleManifold.DualCup
import Canon.Lemmas.Manifold3.HandlebodyHomology
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.BookValue.SurfaceRank

/-!
# The signature of a triple on its surface

The dual maps of a system of attaching circles span a Lagrangian in the real first cohomology of the
surface, the classes that extend over the handlebody of the system.  The relations among the dual
maps of three systems are given by the triply periodic domains.  So the signature of the triple is
minus the Maslov index of the classes that extend over the three handlebodies.

## Main results

* `FloerAnalysis.TripleManifold.IsHandlebodyOf.range_map_eq_span`: the classes that extend.
* `FloerAnalysis.TripleManifold.isTripleSignature_iff_eq_neg_maslovIndexB_range`: the signature.
-/

open Set Function Module Bruschlinsky HeegaardFloer HeegaardFloer.CurveFamily
open AlgebraicTopology BordismPresentation.SignatureLayer Manifold
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.TripleManifold

open FloerTheory.AbsoluteGrading hiding circleClass circleClass_apply

variable {S : Type} [TopologicalSpace S]

/-- In a space with twice as many dimensions as the vectors `x`, which are isotropic and have dual
vectors `y`, everything orthogonal to them is in their span. -/
theorem mem_span_of_dual {d : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {B : LinearMap.BilinForm ℝ V} {x y : Fin d → V} (hV : finrank ℝ V ≤ 2 * d)
    (hxx : ∀ i j, B (x i) (x j) = 0) (hxy : ∀ i j, i ≠ j → B (x i) (y j) = 0)
    (hne : ∀ i, B (x i) (y i) ≠ 0) {s : V} (hs : ∀ i, B (x i) s = 0) :
    s ∈ Submodule.span ℝ (range x) := by
  let Φ : V →ₗ[ℝ] Fin d → ℝ := LinearMap.pi fun i => B (x i)
  have hΦ : Function.Surjective Φ := fun r => ⟨∑ j, (r j / B (x j) (y j)) • y j, funext fun i => by
    show B (x i) _ = r i
    rw [map_sum, Finset.sum_eq_single i (fun j _ h => by rw [map_smul, hxy i j h.symm, smul_zero])
      (by simp), map_smul, smul_eq_mul, div_mul_cancel₀ _ (hne i)]⟩
  have hli : LinearIndependent ℝ x := Fintype.linearIndependent_iff.2 fun r hr k => by
    have h := congrArg (fun v => B v (y k)) hr
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, map_zero,
      LinearMap.zero_apply] at h
    rw [Finset.sum_eq_single k (fun j _ h => by rw [hxy j k h, smul_zero]) (by simp)] at h
    exact (mul_eq_zero.1 h).resolve_right (hne k)
  have hker : Submodule.span ℝ (range x) = LinearMap.ker Φ := by
    refine Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨j, rfl⟩
      exact funext fun i => hxx i j
    · have h := Φ.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.2 hΦ, finrank_top, finrank_fin_fun] at h
      rw [finrank_span_eq_card hli, Fintype.card_fin]
      omega
  exact hker ▸ funext hs

/-- The class of a map takes the value zero on a circle along which the map has a logarithm. -/
theorem evalLoop_circleClass_eq_zero {u : C(S, UnitAddCircle)} {γ : C(Circle, S)}
    (h : IsNull ((unitMap u).comp γ)) :
    singularCohomologyB.evalLoop ℝ ℝ (FundamentalGroup.circleLoop γ) (circleClass u) = 0 := by
  have h1 := singularCohomologyB.evalLoop_map (R := ℝ) γ
    (FundamentalGroup.circleLoop (ContinuousMap.id Circle)) (circleClass u)
  rw [← circleClass_comp, circleClass_eq_zero_of_isNull (u := u.comp γ) h, map_zero] at h1
  exact h1.symm

variable [ChartedSpace ℂ S] {w : singularChain S (1 + 1)} {γ δ : Circle → S}
  {u v : C(S, UnitAddCircle)}

/-- Dual maps of disjoint circles have the cup product zero. -/
theorem IsDualMap.cupOn_eq_zero (hu : IsDualMap γ u) (hv : IsDualMap δ v)
    (hw0 : singularChainBoundary S (1 + 1) w = 0) (h : Disjoint (range γ) (range δ)) :
    cupOn hw0 (circleClass u) (circleClass v) = 0 :=
  cupOn_circleClass_eq_zero hw0 fun x hx hx' =>
    disjoint_left.1 h ((hu.eq_half_iff x).1 hx) ((hv.eq_half_iff x).1 hx')

variable [RiemannSurface S] {oS : Manifold.Orientation 𝓘(ℝ, ℂ) S} {d : ℕ}
  {a b c : Fin d → Circle → S} {z : S} {U V W : Fin d → C(S, UnitAddCircle)}

/-- The dual maps of the circles of a system have the cup products zero. -/
theorem cupOn_dualMaps (ha : IsAttachingFamily a z) (hU : ∀ i, IsDualMap (a i) (U i))
    (hw0 : singularChainBoundary S (1 + 1) w = 0) (i j : Fin d) :
    cupOn hw0 (circleClass (U i)) (circleClass (U j)) = 0 := by
  rcases eq_or_ne i j with rfl | h
  · exact FurtherNotions.PantsBundle.cupOn_isAlt _
  · exact (hU i).cupOn_eq_zero (hU j) hw0 (ha.2.1 h)

/-- **The classes of the dual maps of a system span a Lagrangian.** -/
theorem mem_span_of_cupOn_eq_zero [CompactSpace S] (hS : Surface.IsOfType S d 0 0)
    (ha : IsAttachingFamily a z) (hU : ∀ i, IsDualMap (a i) (U i))
    (hoS : ∀ p, oS.toFun p = PlanarDomain.complexOrientation)
    (hw : Manifold.IsFundamentalCycle oS w) (hw0 : singularChainBoundary S (1 + 1) w = 0)
    {s : singularCohomologyB ℝ S ℝ 1} (hs : ∀ i, cupOn hw0 (circleClass (U i)) s = 0) :
    s ∈ Submodule.span ℝ (range fun i => circleClass (U i)) := by
  obtain ⟨hfin, hrk⟩ := FurtherProofs.BookValue.finrank_le_of_isOfType hS
  choose c hc hone hdis htr using exists_circle_crossing_once ha
  choose p hp using hone
  choose v hv using fun i => exists_isDualMap (hc i)
  refine mem_span_of_dual (B := cupOn hw0) (y := fun i => circleClass (v i)) hrk
    (cupOn_dualMaps ha hU hw0) (fun i j h => (hU i).cupOn_eq_zero (hv j) hw0 (hdis j i h))
    (fun i => ?_) hs
  rw [(hU i).cupOn_eq_algebraicIntersection (hv i) hoS hw hw0 (ha.1 i).isEmbedding.injective
    (hc i).isEmbedding.injective (hp i) (htr i i)]
  exact Int.cast_ne_zero.2 (left_ne_zero_of_mul_eq_one (algebraicIntersection_mul_self_of_meet_once
    (ha.1 i).isEmbedding.injective (hc i).isEmbedding.injective (hp i) (htr i i)))

/-- A class of real cohomology of the surface which takes the value zero on the circles of a system
extends over the handlebody. -/
theorem IsHandlebodyOf.mem_range_map {ι : C(S, Manifold3.handlebody d)} (hι : IsHandlebodyOf a ι)
    [CompactSpace S] (hS : Surface.IsOfType S d 0 0) (ha : IsAttachingFamily a z)
    {s : singularCohomologyB ℝ S ℝ 1}
    (hs : ∀ i, singularCohomologyB.evalLoop ℝ ℝ
      (FundamentalGroup.circleLoop (circleMap (ha.1 i))) s = 0) :
    s ∈ LinearMap.range (singularCohomologyB.map ℝ ℝ 1 ι) := by
  have := hS.pathConnectedSpace
  have : PathConnectedSpace (Manifold3.handlebody d) :=
    isPathConnected_iff_pathConnectedSpace.1 (Manifold3.isPathConnected_handlebody d)
  obtain ⟨x₀⟩ : Nonempty S := inferInstance
  obtain ⟨v, hv⟩ := FloerTheory.CobordismDegree.exists_dual_maps ha
  -- the same class over the integers
  obtain ⟨y, hy⟩ := FloerTheory.CobordismDegree.exists_map_eq_of_isEmbedding
    (ι := ⟨fun p => (ι p : ℂ × ℝ), continuous_subtype_val.comp hι.isEmbedding.continuous⟩)
    (Topology.IsEmbedding.subtypeVal.comp hι.isEmbedding) (fun p => (ι p).2) (Homeomorph.refl _)
    (fun x => Iff.trans ⟨fun ⟨p, hp⟩ => ⟨p, Subtype.ext hp⟩, fun ⟨p, hp⟩ =>
      ⟨p, congrArg Subtype.val hp⟩⟩
      (hι.mem_range_iff x)) hS (fun i => circleMap (ha.1 i)) (fun i => by
        obtain ⟨F, hF, -, hb⟩ := hι.bounds i
        exact ⟨fun w => F w, continuous_subtype_val.comp hF.continuous,
          range_subset_iff.2 fun w => (F w).2, fun w u h => congrArg _ (hb w u h)⟩) v hv
    (s := (singularCohomologyOneEquivHom ℤ S ℝ x₀).symm (singularCohomologyOneEquivHom ℝ S ℝ x₀ s))
    fun i => by
      rw [singularCohomologyB.evalLoop_eq_equivHom x₀ _ _ (PathConnectedSpace.somePath _ _),
        LinearEquiv.apply_symm_apply, ← singularCohomologyB.evalLoop_eq_equivHom, hs]
  refine ⟨(singularCohomologyOneEquivHom ℝ _ ℝ (ι x₀)).symm
    (singularCohomologyOneEquivHom ℤ _ ℝ (ι x₀) y),
    (singularCohomologyOneEquivHom ℝ S ℝ x₀).injective ?_⟩
  rw [singularCohomologyOneEquivHom_map]
  have h := congrArg (singularCohomologyOneEquivHom ℤ S ℝ x₀) hy
  rw [singularCohomologyOneEquivHom_map, LinearEquiv.apply_symm_apply] at h
  rw [← h]
  congr 1
  exact LinearEquiv.apply_symm_apply _ _

/-- **The classes that extend over the handlebody** of a system are spanned by the classes of the
dual maps of its circles. -/
theorem IsHandlebodyOf.range_map_eq_span {ι : C(S, Manifold3.handlebody d)}
    (hι : IsHandlebodyOf a ι) [CompactSpace S] (hS : Surface.IsOfType S d 0 0)
    (ha : IsAttachingFamily a z) (hU : ∀ i, IsDualMap (a i) (U i))
    (hoS : ∀ p, oS.toFun p = PlanarDomain.complexOrientation)
    (hw : Manifold.IsFundamentalCycle oS w) (hw0 : singularChainBoundary S (1 + 1) w = 0) :
    LinearMap.range (singularCohomologyB.map ℝ ℝ 1 ι) =
      Submodule.span ℝ (range fun i => circleClass (U i)) := by
  have hle : ∀ i, circleClass (U i) ∈ LinearMap.range (singularCohomologyB.map ℝ ℝ 1 ι) := fun i =>
    hι.mem_range_map hS ha fun k => evalLoop_circleClass_eq_zero
      (isNull_iff_degree_eq_zero.2 (by
        rw [← degree_cls]
        rcases eq_or_ne i k with rfl | h
        · exact ((hU i).isDualClass (ha.1 i)).degree_self (ha.1 i)
        · have hd := ha.2.1 h
          exact ((hU i).isDualClass (ha.1 i) _ (ha.1 k) fun s t e =>
            absurd ⟨t, e.symm⟩ (disjoint_left.1 hd ⟨s, rfl⟩)).trans
              (algebraicIntersection_eq_zero_of_disjoint hd)))
  refine le_antisymm ?_ (Submodule.span_le.2 (range_subset_iff.2 hle))
  rintro _ ⟨x, rfl⟩
  refine mem_span_of_cupOn_eq_zero hS ha hU hoS hw hw0 fun i => ?_
  obtain ⟨y, hy⟩ := hle i
  rw [← hy]
  refine cupOn_map_eq_zero hw0 _ ?_ y x
  exact exists_boundary_eq_of_subsingleton_homology 1
    (Manifold3.subsingleton_homology_of_homeomorph_handlebody le_rfl (Homeomorph.refl _))
    (by rw [singularChainBoundary_singularChainPush, hw0, map_zero])

/-- The cup product with the dual map of a circle of a system is minus the degree along the
circle. -/
theorem cupOn_realClass_of_isAttachingFamily [CompactSpace S] (ha : IsAttachingFamily a z)
    (hU : ∀ i, IsDualMap (a i) (U i)) (hoS : ∀ p, oS.toFun p = PlanarDomain.complexOrientation)
    (hw : Manifold.IsFundamentalCycle oS w) (hw0 : singularChainBoundary S (1 + 1) w = 0)
    (i : Fin d) (x : H1 S) :
    cupOn hw0 (circleClass (U i)) (realClass x) = -(degree (circleMap (ha.1 i)) x : ℝ) := by
  obtain ⟨c, hc, ⟨p, hp⟩, -, htr⟩ := exists_circle_crossing_once ha i
  exact (hU i).cupOn_realClass hoS hw hw0 (ha.1 i) hc hp (htr i) x

/-- The boundaries of the periodic domains give the relations among the classes of the dual
maps. -/
theorem haveBoundaryRelations_dualMaps (hT : IsPointedTriple a b c z)
    (hU : ∀ i, IsDualMap (a i) (U i)) (hV : ∀ i, IsDualMap (b i) (V i))
    (hW : ∀ i, IsDualMap (c i) (W i)) (hoS : ∀ p, oS.toFun p = PlanarDomain.complexOrientation)
    (hw : Manifold.IsFundamentalCycle oS w) (hw0 : singularChainBoundary S (1 + 1) w = 0) :
    HaveBoundaryRelations a b c z (fun i => circleClass (U i)) (fun i => circleClass (V i))
      fun i => circleClass (W i) := by
  have := hT.1.compactSpace
  have hrel := haveBoundaryRelations_of_isPointedTriple hT
  obtain ⟨hS, ha, hb, hc, -⟩ := id hT
  refine ⟨fun P ja jb jc hP => ?_, fun r s t h => hrel.2 r s t (LinearMap.ext fun x => ?_)⟩
  · have h0 : ∑ i, ja i • cls (unitMap (U i)) + ∑ i, jb i • cls (unitMap (V i)) +
        ∑ i, jc i • cls (unitMap (W i)) = 0 := by
      refine eq_zero_of_forall_degree hS ha fun δ hδ => ?_
      obtain ⟨v, hv, -⟩ := exists_isDualClass hδ
      have h := LinearMap.congr_fun (sum_smul_degree_eq_zero hT hP) v
      have hd : ∀ {g : Fin d → Circle → S} (hg : IsAttachingFamily g z)
          {G : Fin d → C(S, UnitAddCircle)}, (∀ i, IsDualMap (g i) (G i)) → ∀ i,
            degree (circleMap hδ) (cls (unitMap (G i))) = -degree (circleMap (hg.1 i)) v :=
        fun hg _ hG i => ((hG i).isDualClass (hg.1 i)).degree_eq_neg hv (hg.1 i) hδ
      simp only [circleSum, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
        LinearMap.zero_apply] at h
      simp only [map_add, map_sum, map_smul, hd ha hU, hd hb hV, hd hc hW, smul_neg,
        Finset.sum_neg_distrib]
      linarith
    have h := congrArg realClass h0
    simpa [realClass_cls_unitMap, Int.cast_smul_eq_zsmul] using h
  · have h1 := congrArg (fun y => cupOn hw0 y (realClass x)) h
    simp [LinearMap.sum_apply, cupOn_realClass_of_isAttachingFamily ha hU hoS hw hw0,
      cupOn_realClass_of_isAttachingFamily hb hV hoS hw hw0,
      cupOn_realClass_of_isAttachingFamily hc hW hoS hw hw0] at h1 ⊢
    linarith

/-- **The signature of a pointed triple on the surface.**  It is minus the Maslov index, for the cup
product on the surface, of the classes of first cohomology that extend over the three
handlebodies. -/
theorem isTripleSignature_iff_eq_neg_maslovIndexB_range (hT : IsPointedTriple a b c z)
    {ι : Fin 3 → C(S, Manifold3.handlebody d)} (hι : ∀ i, IsHandlebodyOf (![a, b, c] i) (ι i))
    (hoS : ∀ p, oS.toFun p = PlanarDomain.complexOrientation)
    (hw : Manifold.IsFundamentalCycle oS w) (hw0 : singularChainBoundary S (1 + 1) w = 0) {σ : ℤ} :
    IsTripleSignature a b c z σ ↔
      σ = -LinearMap.BilinForm.maslovIndexB (cupOn hw0)
        (LinearMap.range (singularCohomologyB.map ℝ ℝ 1 (ι 0)))
        (LinearMap.range (singularCohomologyB.map ℝ ℝ 1 (ι 1)))
        (LinearMap.range (singularCohomologyB.map ℝ ℝ 1 (ι 2))) := by
  have := hT.1.compactSpace
  have : Nonempty S := ⟨z⟩
  obtain ⟨hS, ha, hb, hc, -, -, hbc, -⟩ := id hT
  choose U hU using fun i => exists_isDualMap (ha.1 i)
  choose V hV using fun i => exists_isDualMap (hb.1 i)
  choose W hW using fun i => exists_isDualMap (hc.1 i)
  have := (FurtherProofs.BookValue.finrank_le_of_isOfType hS).1
  rw [(hι 0).range_map_eq_span hS ha hU hoS hw hw0, (hι 1).range_map_eq_span hS hb hV hoS hw hw0,
    (hι 2).range_map_eq_span hS hc hW hoS hw hw0]
  refine isTripleSignature_iff_eq_neg_maslovIndexB hT FurtherNotions.PantsBundle.cupOn_isAlt
    (cupOn_dualMaps ha hU hw0) (cupOn_dualMaps hb hV hw0) (cupOn_dualMaps hc hW hw0) (fun i j => ?_)
    (haveBoundaryRelations_dualMaps hT hU hV hW hoS hw hw0)
  rw [← realClass_cls_unitMap (W j), cupOn_realClass_of_isAttachingFamily hb hV hoS hw hw0,
    (hW j).isDualClass (hc.1 j) _ (hb.1 i) fun s t h h0 => hbc i j t s h.symm (by
      rw [Reflection.crossingSign_swap, h0, neg_zero]), algebraicIntersection_swap, Int.cast_neg,
    neg_neg]

end FloerAnalysis.TripleManifold
