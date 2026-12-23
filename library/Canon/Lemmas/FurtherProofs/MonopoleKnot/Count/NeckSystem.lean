/-
The necks of families of Seiberg-Witten equations over given ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.UniqueContinuation.Products
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.EndTerm
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.RegularFamily

/-!
# The necks of a family over given ends

The perturbations of slices in a family over given ends act on disjoint products of intervals and
slices, where the metric is that of the product.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Family.IsOver.isCylindrical`: far out on the ends the
  equations are those of cylinders.
* `FurtherProofs.MonopoleKnot.SpincBundle.Family.IsOver.exists_isNeckSystem`: the products.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T} {κ : Type*}
  {N : κ → SliceDatum} {ε : κ → ℝ} {W : S.Ends N ε} {Λ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ]

/-- An interval in an open set has an open interval around it in the set. -/
private theorem exists_isOpen_ordConnected {A V : Set ℝ} (hA : A.OrdConnected) (hV : IsOpen V)
    (hAV : A ⊆ V) : ∃ J, IsOpen J ∧ J.OrdConnected ∧ A ⊆ J ∧ J ⊆ V := by
  obtain rfl | ⟨a, ha⟩ := A.eq_empty_or_nonempty
  · exact ⟨∅, isOpen_empty, ordConnected_empty, subset_rfl, empty_subset V⟩
  · exact ⟨connectedComponentIn V a, hV.connectedComponentIn,
      isPreconnected_connectedComponentIn.ordConnected,
      hA.isPreconnected.subset_connectedComponentIn ha hAV, connectedComponentIn_subset V a⟩

namespace Neck

variable (Q : S.Neck) {J : Set ℝ} (hJ : J ⊆ Q.times)
include hJ

theorem image_inter_preimage (O : Set ℝ) :
    Q.map '' J ×ˢ univ ∩ (fun x => (Q.map.symm x).1) ⁻¹' O = Q.map '' (J ∩ O) ×ˢ univ := by
  have h1 {p : ℝ × Q.datum.Slice} (hp : p.1 ∈ J) : Q.map.symm (Q.map p) = p :=
    Q.map.left_inv (Q.source_map.superset ⟨hJ hp, mem_univ _⟩)
  ext x
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, hx⟩
    rw [mem_preimage, h1 hp.1] at hx
    exact ⟨p, ⟨⟨hp.1, hx⟩, mem_univ _⟩, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    refine ⟨⟨p, ⟨hp.1.1, mem_univ _⟩, rfl⟩, ?_⟩
    rw [mem_preimage, h1 hp.1.1]
    exact hp.1.2

/-- Parts of a neck are products. -/
theorem isProduct (ho : IsOpen J) (hc : J.OrdConnected) :
    T.IsProduct (fun x => (Q.map.symm x).1) (Q.map '' J ×ˢ univ) J := by
  have h1 : J ×ˢ univ = univ ∩ (Prod.fst : ℝ × Q.datum.Slice → ℝ) ⁻¹' J := by
    rw [univ_inter, prod_univ]
  rw [h1]
  exact (Q.datum.metric.isProduct_cylinder.inter_preimage ho hc (subset_univ J)).image
    Q.isIdentification_plus.toIsIdentification
      (h1.superset.trans ((prod_mono_left hJ).trans Q.source_map.superset))

end Neck

namespace Family.IsOver

variable {P : S.Family Λ} (h : P.IsOver W)
include h

/-- **Far out on the ends the equations are those of cylinders.** -/
theorem isCylindrical : P.IsCylindrical W where
  posDef := h.posDef
  hasEnds := by
    refine ⟨h.isAdapted, fun {v a R} ha m => ?_⟩
    by_cases hm : ∃ k, P.neckTerm m = W.endTerm k
    · obtain ⟨k, hk⟩ := hm
      rw [hk]
      obtain ⟨x, -, hx⟩ := ha k
      have h1 {R' t : ℝ} (ht : t ∈ (W.endTerm k).times) (ht' : R' < |t|) : R' < ε k * t := by
        have h2 : |ε k| = 1 := by
          rcases mul_self_eq_one_iff.1 (W.sign_mul_self k) with h3 | h3 <;> simp [h3]
        have h3 : 0 < ε k * t := ht
        rwa [← abs_of_pos h3, abs_mul, h2, one_mul]
      have h4 {t : ℝ} (ht : t ∈ (W.endTerm k).times) (ht' : max R 2 < |t|) :
          (W.endTerm k).weight t = 1 ∧ (W.endTerm k).slice v t = x :=
        ⟨Real.smoothTransition.one_of_one_le
          (by linarith [h1 ht ((le_max_right _ _).trans_lt ht')]),
          (hx t (h1 ht ((le_max_left _ _).trans_lt ht'))).2⟩
      refine ⟨max R 2, fun s hs t ht hst => ?_⟩
      obtain ⟨h5, h6⟩ : max R 2 < |s| ∧ max R 2 < |t| := hst.elim
        (fun h7 => ⟨h7.1.trans_le (le_abs_self s), h7.2.trans_le (le_abs_self t)⟩)
          fun h7 => ⟨(lt_neg_of_lt_neg h7.1).trans_le (neg_le_abs s),
            (lt_neg_of_lt_neg h7.2).trans_le (neg_le_abs t)⟩
      exact ⟨(h4 hs h5).1.trans (h4 ht h6).1.symm, (h4 hs h5).2.trans (h4 ht h6).2.symm⟩
    · obtain ⟨R', hR'⟩ := (h.isInner m (not_exists.1 hm)).isBounded_times.exists_norm_le
      refine ⟨R', fun s hs t _ hst => absurd (hR' s hs) (not_le.2 ?_)⟩
      exact hst.elim (fun h7 => h7.1.trans_le (le_abs_self s))
        fun h7 => (lt_neg_of_lt_neg h7.1).trans_le (neg_le_abs s)
  isPerturbation_or_disjoint m m' := by
    rcases eq_or_ne m m' with rfl | hm
    exacts [.inl (Neck.isPerturbation_refl _), .inr (h.disjoint hm)]

/-- Each perturbation acts during an interval. -/
private theorem ordConnected (m : P.Index) : (tsupport (P.neckTerm m).weight).OrdConnected := by
  by_cases hm : ∃ k, P.neckTerm m = W.endTerm k
  · obtain ⟨k, hk⟩ := hm
    have h1 : Function.support (W.endTerm k).weight = {t | 1 < ε k * t} := by
      ext t
      refine ⟨fun ht => ?_, fun ht => (Real.smoothTransition.pos_of_pos (sub_pos.2 ht)).ne'⟩
      by_contra h2
      exact ht (Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 (not_lt.1 h2)))
    rw [hk, tsupport, h1]
    exact (convex_halfSpace_gt (IsLinearMap.isLinearMap_smul (ε k)) 1).closure.ordConnected
  · exact (h.isInner m (not_exists.1 hm)).ordConnected

/-- **The perturbations of slices act on disjoint products**, where the metric is that of the
product. -/
theorem exists_isNeckSystem [SigmaCompactSpace M] [T2Space M] (l : Λ) :
    ∃ (t : P.Index → M → ℝ) (N : P.Index → Set M) (J : P.Index → Set ℝ),
      P.IsNeckSystem l {x | ∀ m, P.coefficient m l = 0 ∨ x ∉ (P.neckTerm m).support} t N J := by
  have := I.locallyCompactSpace
  have := ChartedSpace.locallyCompactSpace H M
  have hne {m : P.Index} (hm : P.coefficient m l ≠ 0) {x : M} (hx : x ∈ (P.neckTerm m).support) :
      ∀ᶠ y in 𝓝 x, (P.metric l).toFun y = 1 :=
    (P.isSeparated l x).elim (fun h1 => ((Continuous.prodMk_right l).tendsto x).eventually h1)
      fun h1 => absurd (h1.self_of_nhds m) (by simp [hm, hx])
  obtain ⟨U, hU, hUd⟩ := Pairwise.exists_mem_filter_of_disjoint
    (l := fun m => 𝓝ˢ (P.neckTerm m).support) fun m m' hm =>
      disjoint_nhdsSet_nhdsSet (P.neckTerm m).isClosed_image (P.neckTerm m').isClosed_image
        (h.disjoint hm)
  have hJ (m : P.Index) : ∃ J : Set ℝ, IsOpen J ∧ J.OrdConnected ∧ J ⊆ (P.neckTerm m).times ∧
      (P.coefficient m l = 0 ∨ tsupport (P.neckTerm m).weight ⊆ J) ∧
      ∀ x ∈ (P.neckTerm m).map '' J ×ˢ univ, x ∈ U m ∧ (P.metric l).toFun x = 1 := by
    by_cases hm : P.coefficient m l = 0
    · exact ⟨∅, isOpen_empty, ordConnected_empty, empty_subset _, .inl hm, by simp⟩
    obtain ⟨V, hV, hsV, hVU⟩ := mem_nhdsSet_iff_exists.1
      (Filter.inter_mem (hU m) (mem_nhdsSet_iff_forall.2 fun x hx => hne hm hx))
    set Q := P.neckTerm m
    have h1 : IsOpen (Prod.fst '' (Q.map.source ∩ Q.map ⁻¹' V)ᶜ)ᶜ :=
      (isClosedMap_fst_of_compactSpace _
        (Q.map.isOpen_inter_preimage hV).isClosed_compl).isOpen_compl
    obtain ⟨J, hJ, hJc, hJs, hJV⟩ := exists_isOpen_ordConnected (h.ordConnected m) h1 (by
      rintro t ht ⟨⟨t', y⟩, hp, rfl⟩
      exact hp ⟨Q.source_map.superset ⟨Q.tsupport_weight_subset ht, mem_univ _⟩,
        hsV ⟨_, ⟨ht, mem_univ _⟩, rfl⟩⟩)
    have h2 {p : ℝ × Q.datum.Slice} (hp : p.1 ∈ J) : p ∈ Q.map.source ∩ Q.map ⁻¹' V := by
      by_contra h3
      exact hJV hp ⟨p, h3, rfl⟩
    obtain ⟨y⟩ : Nonempty Q.datum.Slice := inferInstance
    refine ⟨J, hJ, hJc, fun t ht => (Q.source_map.subset (h2 (p := (t, y)) ht).1).1, .inr hJs, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    exact hVU (h2 hp.1).2
  choose J hJo hJc hJt hJs hJU using hJ
  have hsub {m : P.Index} (hm : P.coefficient m l ≠ 0) :
      (P.neckTerm m).support ⊆ (P.neckTerm m).map '' J m ×ˢ univ :=
    image_mono (prod_mono_left ((hJs m).resolve_left hm))
  have hdis {m m' : P.Index} (hm : m ≠ m') {x : M} (hx : x ∈ (P.neckTerm m).map '' J m ×ˢ univ) :
      x ∉ (P.neckTerm m').support := fun hx' =>
    disjoint_left.1 (hUd hm) (hJU m x hx).1 (subset_of_mem_nhdsSet (hU m') hx')
  refine ⟨fun m x => ((P.neckTerm m).map.symm x).1, fun m => (P.neckTerm m).map '' J m ×ˢ univ, J,
    ⟨?_, fun m => (P.neckTerm m).isProduct (hJt m) (hJo m) (hJc m), fun x => ?_,
      fun m m' x hx hx' => ?_, fun m => ?_, fun m O _ hO hOJ => ?_⟩, fun m x hx => (hJU m x hx).2,
    fun m => ?_⟩
  · rw [ofPred_forall]
    refine isOpen_iInter_of_finite fun m => ?_
    by_cases hm : P.coefficient m l = 0
    · simp [hm]
    · simp only [hm, false_or]
      exact (P.neckTerm m).isClosed_image.isOpen_compl
  · refine or_iff_not_imp_left.2 fun hx => ?_
    simp only [mem_ofPred_eq, not_forall, not_or, not_not] at hx
    exact hx.imp fun m hm => hsub hm.1 hm.2
  · by_contra hm
    exact disjoint_left.1 (hUd hm) (hJU m x hx).1 (hJU m' x hx').1
  · by_cases hm : P.coefficient m l = 0
    · refine ⟨univ, isOpen_univ, ?_⟩
      rw [preimage_univ, inter_univ]
      refine inter_eq_left.2 fun x hx m' => ?_
      obtain rfl | hm' := eq_or_ne m m'
      exacts [.inl hm, .inr (hdis hm' hx)]
    · refine ⟨(tsupport (P.neckTerm m).weight)ᶜ, (isClosed_tsupport _).isOpen_compl, ?_⟩
      ext x
      refine and_congr_right fun hx => ?_
      have h1 : x ∈ (P.neckTerm m).support ↔
          ((P.neckTerm m).map.symm x).1 ∈ tsupport (P.neckTerm m).weight := by
        obtain ⟨p, hp, rfl⟩ := hx
        have h2 : p ∈ (P.neckTerm m).map.source :=
          (P.neckTerm m).source_map.superset ⟨hJt m hp.1, hp.2⟩
        refine ⟨?_, fun h3 => ⟨p, ⟨?_, hp.2⟩, rfl⟩⟩
        · rintro ⟨q, hq, hqp⟩
          rw [← hqp, (P.neckTerm m).map.left_inv ((P.neckTerm m).source_map.superset
            ⟨(P.neckTerm m).tsupport_weight_subset hq.1, hq.2⟩)]
          exact hq.1
        · rwa [(P.neckTerm m).map.left_inv h2] at h3
      refine ⟨fun h2 h3 => (h2 m).elim hm fun h4 => h4 (h1.2 h3), fun h2 m' => ?_⟩
      obtain rfl | hm' := eq_or_ne m m'
      exacts [.inr fun h3 => h2 (h1.1 h3), .inr (hdis hm' hx)]
  · rw [(P.neckTerm m).image_inter_preimage (hJt m), inter_eq_right.2 hOJ]
    exact (hO.isPreconnected.prod isPreconnected_univ).image _ ((P.neckTerm m).map.continuousOn.mono
      ((P.neckTerm m).source_map ▸ prod_mono_left (hOJ.trans (hJt m))))
  · refine or_iff_not_imp_left.2 fun hm => ⟨disjoint_left.2 fun x hx => (hx m).resolve_left hm, m,
      hsub hm, ?_, fun _ _ => rfl⟩
    rintro _ ⟨p, hp, rfl⟩
    exact (P.neckTerm m).map.map_source ((P.neckTerm m).source_map.superset ⟨hJt m hp.1, hp.2⟩)

end Family.IsOver

end FurtherProofs.MonopoleKnot.SpincBundle
