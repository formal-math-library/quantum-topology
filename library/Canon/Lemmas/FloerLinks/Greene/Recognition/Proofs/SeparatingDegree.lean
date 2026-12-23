/-
A separating curve of a closed surface has degree zero under every map to the circle.
-/
import Canon.Lemmas.BordismPresentation.Markings.Proofs.CollaredType
import Canon.Lemmas.FloerLinks.Greene.Recognition.CurvePotential
import Canon.Lemmas.Surface.BoundaryCount
import Canon.Lemmas.Surface.FirstCohomologyRank
import Canon.Lemmas.Surface.SideCollar
import Canon.Lemmas.Surface.StandardSmooth
import Canon.Lemmas.Surface.TypeCompact
import Canon.Lemmas.Surface.TorusType
import Canon.Lemmas.Topology.BruschlinskyUnion
import Mathlib.Analysis.Convex.Contractible

/-!
# Degrees along separating curves

A closed side of a separating curve is a surface with one boundary circle.  Its classes of maps to
the circle have the rank of those of the closed surface got by filling in a disc, and the
restriction from there is injective.  So some multiple of every class extends over the disc, and
the degree along the rim vanishes.

## Main results

* `FloerLinks.Greene.degree_eq_zero_of_isOfType`: the rim of a surface with one boundary circle;
* `FloerLinks.Greene.degree_eq_zero_of_not_isPreconnected_compl`: separating curves.
-/

noncomputable section

open Set Metric Topology Bruschlinsky Module Surface

namespace FloerLinks.Greene

/-- Along a curve running in the boundary of a surface with one boundary circle every map to the
circle has degree zero. -/
theorem degree_eq_zero_of_isOfType {Q : Type*} [TopologicalSpace Q] {g : ℕ}
    (hQ : IsOfType Q g 1 0) (c : C(Circle, Q)) (hc : ∀ z, ¬ IsPlanarAt (c z))
    (u : C(Q, Circle)) : Circle.degree (u.comp c) = 0 := by
  obtain ⟨hQfin, hQrank, -⟩ := hQ.finrank_H1
  have hXT : IsOfType (standard g) g 0 0 := isOfType_of_homeomorph_standard (Homeomorph.refl _)
  obtain ⟨hXfin, -, hXrank⟩ := hXT.finrank_H1
  obtain ⟨D, P, hD, -, -, hP, ⟨e⟩⟩ := hQ
  obtain rfl := Finset.card_eq_zero.1 hP
  have hM : ∀ x : standard g, IsPlanarAt x := fun x => StandardModel.exists_chart g x
  set K : Set (standard g) :=
    ((⋃ j, D j '' ball 0 1) ∪ ((∅ : Finset (standard g)) : Set (standard g)))ᶜ
  set B : Set (standard g) := D 0 '' closedBall 0 1
  have hBc : IsCompact B := (isCompact_closedBall _ _).image (hD 0).continuous
  have hKc : IsClosed K := by
    refine IsOpen.isClosed_compl (IsOpen.union (isOpen_iUnion fun j =>
      (hD j).isOpenMap _ isOpen_ball) ?_)
    simp
  have hKeq : K = (D 0 '' ball 0 1)ᶜ := by
    have h : (⋃ j, D j '' ball 0 1) = D 0 '' ball 0 1 := by
      ext x
      simp [Fin.exists_fin_one]
    simp [K, h]
  have huniv : K ∪ B = univ := eq_univ_of_forall fun x => or_iff_not_imp_left.2 fun hx => by
    rw [hKeq, mem_compl_iff, not_not] at hx
    exact image_mono ball_subset_closedBall hx
  have hinter : K ∩ B = D 0 '' sphere 0 1 := by
    rw [hKeq, inter_comm, ← Set.sdiff_eq, ← image_sdiff (hD 0).injective,
      closedBall_sdiff_ball]
  have hpre : IsPreconnected (K ∩ B) := by
    rw [hinter]
    exact (isPreconnected_sphere (by rw [← finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num)
      0 1).image _ (hD 0).continuous.continuousOn
  have : ContractibleSpace ↥(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  let eB : ↥(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ≃ₜ B :=
    (hD 0).isEmbedding.homeomorphImage _
  have : ContractibleSpace B := eB.symm.contractibleSpace
  let iK : C(K, standard g) := ⟨Subtype.val, continuous_subtype_val⟩
  let iB : C(B, standard g) := ⟨Subtype.val, continuous_subtype_val⟩
  have hB0 : ∀ α : H1 (standard g), pullback iB α = 0 := fun α => by
    obtain ⟨v, rfl⟩ := cls_surjective α
    exact cls_eq_zero_iff.2 (isNull_of_contractibleSpace _)
  have hinj : Function.Injective (pullback iK) := by
    rw [injective_iff_map_eq_zero]
    intro α hα
    let eU : ↥(K ∪ B) ≃ₜ standard g :=
      (Homeomorph.setCongr huniv).trans (Homeomorph.Set.univ _)
    have hu := injective_pullback_inclusion_union hKc hBc.isClosed hpre
      (a₁ := pullbackEquiv eU α) (a₂ := 0) (by
        simp only [map_zero, pullbackEquiv_apply, ← pullback_comp]
        exact Prod.ext hα (hB0 α))
    exact (pullbackEquiv eU).map_eq_zero_iff.1 hu
  -- the curve runs in the rim
  have hrim : ∀ z, ((e (c z)) : standard g) ∈ D 0 '' sphere 0 1 := fun z => by
    have hnp : ¬ IsPlanarAt (e (c z)) := fun h => hc z ((isPlanarAt_homeomorph_iff e).1 h)
    have h := (not_isPlanarAt_compl_discs_iff D _ hM
      (fun j => (hD j).continuous) (Finset.finite_toSet _) _).1 hnp
    obtain ⟨j, hj⟩ := mem_iUnion.1 h
    rwa [Subsingleton.elim j 0] at hj
  have hdisc : ∀ α : H1 (standard g),
      degree ((e : C(Q, K)).comp c) (pullback iK α) = 0 := fun α => by
    let c' : C(Circle, B) :=
      ⟨fun z => ⟨e (c z), image_mono sphere_subset_closedBall (hrim z)⟩, by fun_prop⟩
    rw [degree_pullback, show iK.comp ((e : C(Q, K)).comp c) = iB.comp c' from rfl,
      ← degree_pullback, hB0, map_zero]
  -- the restriction from the closed surface has finite index
  have : Module.Finite ℤ (H1 K) := Module.Finite.equiv (pullbackEquiv e).symm
  have hrK : finrank ℤ (H1 K) = 2 * g := by
    rw [← (pullbackEquiv e).symm.finrank_eq]
    have := hQrank one_pos
    omega
  have hR : finrank ℤ (LinearMap.range (pullback iK)) = 2 * g :=
    (LinearMap.finrank_range_of_inj hinj).trans (hXrank rfl)
  have hq : finrank ℤ (H1 K ⧸ LinearMap.range (pullback iK)) = 0 := by
    have := (LinearMap.range (pullback iK)).finrank_quotient_add_finrank
    omega
  set v := (pullbackEquiv e).symm (cls u) with hv
  obtain ⟨m, hm, hmem⟩ := finrank_eq_zero_iff.1 hq (Submodule.Quotient.mk v)
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hmem
  obtain ⟨α, hα⟩ := hmem
  have h0 := hdisc α
  rw [hα, map_smul, smul_eq_mul, ← degree_pullback, ← pullbackEquiv_apply, hv,
    LinearEquiv.apply_symm_apply, degree_cls] at h0
  exact (mul_eq_zero.1 h0).resolve_left hm

/-- **Along a separating curve of the standard surface every map to the circle has degree
zero.** -/
theorem degree_eq_zero_of_not_isPreconnected_compl {g : ℕ} {c : C(Circle, standard g)}
    (hc : IsEmbedding c) (hsep : ¬ IsPreconnected (range c)ᶜ) (u : C(standard g, Circle)) :
    Circle.degree (u.comp c) = 0 := by
  have hX : ∀ x : standard g, ∃ e : OpenPartialHomeomorph (standard g) ℂ, x ∈ e.source :=
    fun x => ⟨(chartAt (EuclideanSpace ℝ (Fin 2)) x).transHomeomorph
      Complex.orthonormalBasisOneI.repr.symm.toHomeomorph,
      mem_chart_source (EuclideanSpace ℝ (Fin 2)) x⟩
  have hXT : IsOfType (standard g) g 0 0 := isOfType_of_homeomorph_standard (Homeomorph.refl _)
  have := hXT.connectedSpace
  have : LocallyPathConnectedSpace (standard g) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  have : CompactSpace (standard g) := isCompact_iff_compactSpace.1 (isCompact_standard g)
  set a := range c
  have ha : IsSimpleClosedCurve a := ⟨c, hc, rfl⟩
  have hac : IsClosed a := (isCompact_range c.continuous).isClosed
  obtain ⟨x, hx, y, hy, hxy⟩ : ∃ x ∈ aᶜ, ∃ y ∈ aᶜ, ¬ JoinedIn aᶜ x y := by
    by_contra h
    push Not at h
    obtain ⟨x, hx⟩ : aᶜ.Nonempty := by
      by_contra hne
      exact hsep (not_nonempty_iff_eq_empty.1 hne ▸ isPreconnected_empty)
    exact hsep (IsPathConnected.isConnected ⟨x, hx, fun {z} hz => h x hx z hz⟩).isPreconnected
  set U := pathComponentIn aᶜ x
  have hU : IsOpen U := hac.isOpen_compl.pathComponentIn x
  have hout : ∀ z ∈ aᶜ, z ∉ U → z ∉ closure U := fun z hz hzU hcl => by
    obtain ⟨w, hw, hwU⟩ := mem_closure_iff.1 hcl _ (hac.isOpen_compl.pathComponentIn z)
      (mem_pathComponentIn_self hz)
    exact hzU (JoinedIn.trans hwU (JoinedIn.symm hw))
  have haU : a ⊆ closure U := subset_closure_component hX ha hac hx
  have hfr : frontier U = a := by
    rw [hU.frontier_eq]
    exact Subset.antisymm (fun z hz => by_contra fun hza => hout z hza hz.2 hz.1)
      fun z hz => ⟨haU hz, fun h => pathComponentIn_subset h hz⟩
  have hyU : ∀ z ∈ pathComponentIn aᶜ y, z ∈ (closure U)ᶜ := fun z hz =>
    hout z (pathComponentIn_subset hz) fun h => hxy (JoinedIn.trans h (JoinedIn.symm hz))
  obtain ⟨κ, hκ, hκ0, hκU⟩ := exists_sideCollar hX hU (hfr ▸ ha)
    (hfr.subset.trans ((subset_closure_component hX ha hac hy).trans (closure_mono hyU)))
  rw [hfr] at hκ0
  let κ' : Unit → Circle × ℝ → standard g := fun _ p => κ (p.1, -p.2)
  have hκ' : ∀ i, IsOpenEmbedding (κ' i) := fun i =>
    hκ.comp ((Homeomorph.refl Circle).prodCongr (Homeomorph.neg ℝ)).isOpenEmbedding
  have hmem : ∀ i p, κ' i p ∈ closure U ↔ 0 ≤ p.2 := by
    rintro i ⟨z, t⟩
    show κ (z, -t) ∈ closure U ↔ 0 ≤ t
    constructor
    · intro h
      by_contra ht
      have hzU : κ (z, -t) ∉ U := fun h' => absurd ((hκU z (-t)).1 h') (by linarith)
      obtain ⟨w, hw⟩ : κ (z, -t) ∈ range fun z => κ (z, (0 : ℝ)) :=
        hκ0.symm.subset (hfr.subset (hU.frontier_eq ▸ ⟨h, hzU⟩))
      have h0 : (0 : ℝ) = -t := congrArg Prod.snd (hκ.injective hw)
      exact ht (by linarith)
    · intro ht
      rcases ht.eq_or_lt with rfl | ht
      · rw [neg_zero]
        exact haU (hκ0.subset (mem_range_self z))
      · exact subset_closure ((hκU z (-t)).2 (by linarith))
  have hUc : IsConnected (closure U) := (isPathConnected_pathComponentIn hx).isConnected.closure
  have hmid : ∀ z, z ∈ a ↔ ∃ i w, κ' i (w, 0) = z := fun z => by
    simp [κ', ← hκ0]
  obtain ⟨g', n, hQ, hnp⟩ := BordismPresentation.Markings.exists_isOfType_of_collars hX
    (Canon.isOrientableManifold_of_manifoldOrientation (standardOrientation g).toOther) hκ'
    (fun i j h => absurd rfl h) isClosed_closure.isCompact hUc hmem fun z hz => by
      by_cases hzU : z ∈ U
      · exact Or.inl (interior_maximal subset_closure hU hzU)
      · exact Or.inr ((hmid z).1 (hfr.subset (hU.frontier_eq ▸ ⟨hz, hzU⟩)))
  -- the side has one boundary circle
  have hn : n = 1 := by
    obtain ⟨D, P, hD, hdisj, -, hP, ⟨e⟩⟩ := id hQ
    have hM : ∀ x : standard g', IsPlanarAt x := fun x => StandardModel.exists_chart g' x
    have hrim : ∀ z : closure U, (z : standard g) ∈ a ↔
        ((e z) : standard g') ∈ ⋃ j, D j '' sphere 0 1 := fun z => by
      rw [hmid, ← hnp z, ← not_isPlanarAt_compl_discs_iff D _ hM
        (fun j => (hD j).continuous) (Finset.finite_toSet _) (e z)]
      exact not_congr (isPlanarAt_homeomorph_iff e).symm
    let r : Circle → standard g' := fun z => e ⟨c z, haU (mem_range_self z)⟩
    have hr : Continuous r := by fun_prop
    have hrr : range r ⊆ ⋃ j, D j '' sphere 0 1 := by
      rintro _ ⟨z, rfl⟩
      exact (hrim _).1 (mem_range_self z)
    obtain ⟨j₀, -⟩ := mem_iUnion.1 (hrr (mem_range_self 1))
    by_contra hn
    obtain ⟨j, hj⟩ : ∃ j, j ≠ j₀ := Fintype.exists_ne_of_one_lt_card (by
      rw [Fintype.card_fin]; have := j₀.isLt; omega) j₀
    have hsurj : ∀ i, ∀ p ∈ D i '' sphere 0 1, p ∈ range r := by
      intro i p hp
      obtain ⟨v, hv, rfl⟩ := hp
      have hmem' : D i v ∈ ((⋃ j, D j '' ball 0 1) ∪ (P : Set (standard g')))ᶜ := by
        rw [Finset.card_eq_zero.1 hP]
        simp only [Finset.coe_empty, union_empty, mem_compl_iff, mem_iUnion, not_exists]
        rintro k ⟨w, hw, hwv⟩
        rcases eq_or_ne k i with rfl | hki
        · rw [(hD k).injective hwv, mem_ball_zero_iff,
            mem_sphere_zero_iff_norm.1 hv] at hw
          exact lt_irrefl _ hw
        · exact (disjoint_left.1 (hdisj hki) ⟨w, ball_subset_closedBall hw, hwv⟩)
            ⟨v, sphere_subset_closedBall hv, rfl⟩
      obtain ⟨z, hz⟩ := (hrim (e.symm ⟨_, hmem'⟩)).2 (by
        rw [e.apply_symm_apply]; exact mem_iUnion.2 ⟨i, v, hv, rfl⟩)
      refine ⟨z, ?_⟩
      show (e ⟨c z, _⟩ : standard g') = D i v
      rw [show (⟨c z, haU (mem_range_self z)⟩ : closure U) = e.symm ⟨_, hmem'⟩ from Subtype.ext hz,
        e.apply_symm_apply]
    have hclosed : ∀ i, IsClosed (D i '' sphere 0 1) := fun i =>
      ((isCompact_sphere _ _).image (hD i).continuous).isClosed
    obtain ⟨v₀, hv₀⟩ := NormedSpace.sphere_nonempty (E := EuclideanSpace ℝ (Fin 2)) (x := 0)
      |>.2 zero_le_one
    have hcl : IsClosed (⋃ i ∈ {i | i ≠ j₀}, D i '' sphere 0 1) :=
      Set.Finite.isClosed_biUnion (toFinite _) fun i _ => hclosed i
    obtain ⟨p, hp, hp0, hp1⟩ := isPreconnected_closed_iff.1 (isPreconnected_range hr) _ _
      (hclosed j₀) hcl (fun p hp => by
        obtain ⟨i, hi⟩ := mem_iUnion.1 (hrr hp)
        by_cases h : i = j₀
        · exact Or.inl (h ▸ hi)
        · exact Or.inr (mem_biUnion h hi))
      ⟨D j₀ v₀, hsurj j₀ _ ⟨v₀, hv₀, rfl⟩, v₀, hv₀, rfl⟩
      ⟨D j v₀, hsurj j _ ⟨v₀, hv₀, rfl⟩, mem_biUnion hj ⟨v₀, hv₀, rfl⟩⟩
    obtain ⟨i, hi, hpi⟩ := mem_iUnion₂.1 hp1
    exact (disjoint_left.1 (hdisj (Ne.symm hi)) (image_mono sphere_subset_closedBall hp0))
      (image_mono sphere_subset_closedBall hpi)
  subst hn
  exact degree_eq_zero_of_isOfType hQ
    ⟨fun z => ⟨c z, haU (mem_range_self z)⟩, by fun_prop⟩
    (fun z => (hnp _).2 ((hmid _).1 (mem_range_self z)))
    (u.restrict (closure U))

end FloerLinks.Greene
