/-
A stage on the capped surface whose lower circles are slid.
-/
import Canon.Bridge.Proofs.Sutured.Nice.BandSum.Handleslide
import Canon.Bridge.Proofs.Sutured.Nice.DualSystem
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Glue.Curves
import Canon.Lemmas.FurtherProofs.BorderedNice.Proofs.Based
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.SlidDarts

/-!
# Slides of the lower circles of a stage

A lower circle of a based stage, an α-circle of the diagram or a glued arc, is slid over an
α-circle at a site of the exchanged system.  When α-curves of the diagram have the slid system as
their lower circles, the free circles are a based stage for these curves too, and the regions
without base points are discs again.  The exchanged map of the new stage is the slid map.

## Main definitions

* `FurtherProofs.BorderedNice.alphaSystem`: the system of a stage with other α-curves.

## Main results

* `FurtherProofs.BorderedNice.IsBased.of_alphaCurves`: the free circles with other α-curves.
* `FurtherProofs.BorderedNice.IsBased.exists_slid_alpha_map`: the stage after the slide.
-/

open scoped Manifold ContDiff Topology
open Set Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open BorderedFloer BorderedFloer.Gluing
open Canon.Floer.Heegaard Canon.Floer.Heegaard.CurveSystem
open FloerTheory.BorderedMoves (AlphaCurves BetaCurves)
open FloerTheory.BorderedUniqueness.Glue

noncomputable section

namespace FurtherProofs

namespace BorderedSlides

variable {S : Type} [TopologicalSpace S] {m k : ℕ}

/-- A region of a system is a disc when it is one of the exchanged system. -/
theorem nonempty_homeomorph_of_swap {X Y : CurveSystem S m k} (h : X.swap = Y) {P : Set S}
    (hY : ∀ R : Y.Region, Disjoint (Y.regionSet R) P →
      Nonempty (Y.regionSet R ≃ₜ Metric.ball (0 : ℂ) 1)) (R : X.Region)
    (hR : Disjoint (X.regionSet R) P) :
    Nonempty (X.regionSet R ≃ₜ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  subst h
  obtain ⟨⟨z, hz⟩, hzR⟩ := ConnectedComponents.surjective_coe R
  have hz' : z ∈ X.swap.complement := X.complement_swap.symm.subset hz
  have he : X.swap.regionSet (ConnectedComponents.mk ⟨z, hz'⟩) = X.regionSet R := by
    rw [regionSet_eq_connectedComponentIn (mem_regionSet.2 ⟨hz', rfl⟩),
      regionSet_eq_connectedComponentIn (mem_regionSet.2 ⟨hz, hzR⟩), complement_swap]
  obtain ⟨φ⟩ := hY (ConnectedComponents.mk ⟨z, hz'⟩) (he.symm ▸ hR)
  rw [he] at φ
  exact ⟨φ.trans Sutured.Nice.nonempty_ball_homeomorph_ball.some⟩

variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
  {X : CurveSystem S m k} {o : Canon.ManifoldOrientation (𝓡 2) S}

/-- A slide keeps the crossings on each circle. -/
theorem mem_beta_slidSystem (site : X.SlideSite o) {l : Fin m} {p : S} (hp : p ∈ X.beta l)
    (ha : p ∈ X.alphaUnion) : p ∈ site.slidSystem.beta l := by
  by_cases hl : l = site.src
  · subst hl
    simp only [SlideSite.slidSystem, beta_triple, update_self]
    obtain ⟨x, rfl⟩ := site.range_src.symm ▸ hp
    refine (site.mem_slidCircle_iff_of_forall (.inl one_pos) fun n => ?_).2 (.inl rfl)
    by_contra! hn
    refine (site.alpha_notMem (x - n) (by linarith [site.width_pos])).1 ?_
    rwa [← site.map_add_int _ _ n, sub_add_cancel]
  · simpa only [SlideSite.slidSystem, beta_triple, update_of_ne hl] using hp

/-- Every frame of the exchanged system is the exchanged frame of one. -/
theorem exists_dualFrame_eq (F : X.swap.CurveFrame (-o)) :
    ∃ G : X.CurveFrame o, Sutured.Nice.dualFrame G = F := by
  obtain ⟨hT, e, he, hr, hd⟩ := F
  have hn : - -o = o := neg_neg o
  have hrr : ∀ q, Sutured.Nice.reflectStrip (Sutured.Nice.reflectStrip q) = q := fun q => by
    ext <;> simp [Sutured.Nice.reflectStrip]
  refine ⟨⟨fun p hp => ?_, fun a i => e (!a) i ∘ Sutured.Nice.reflectStrip, fun a i => ?_,
    fun a i => ?_, fun a i j hij => ?_⟩, ?_⟩
  · have := (hT p (X.crossings_swap.symm ▸ hp)).map CurveSystem.CrossingChart.flip
    rwa [hn] at this
  · have := Sutured.Nice.isOrientedBand_reflectStrip (he (!a) i)
    rwa [hn] at this
  · have := hr (!a) i
    rw [Sutured.Nice.circle_swap, Bool.not_not] at this
    rw [← this]
    simp [Sutured.Nice.reflectStrip]
  · have := hd (!a) hij
    simpa only [Function.onFun, Sutured.Nice.circle_swap, Bool.not_not] using this
  · simp only [Sutured.Nice.dualFrame, Bool.not_not]
    congr 1
    funext a i q
    simp [hrr]

end BorderedSlides

namespace BorderedNice

variable {k : ℕ} {Z : PointedMatchedCircle k} {C : AnalyticBorderedDiagram Z.reverse}
  {H : AnalyticBorderedDiagram Z}

/-- On the side of the cap the lower circles are those of the cap, its arcs and the neck. -/
theorem mem_lower_iff_of_mem_capSide {p : Capped C H} (hp : p ∈ capSide C H) :
    p ∈ circleSet (lowerCircle C H) ↔ (∃ i s, left C H (C.alpha i s) = p) ∨
      (∃ i, ∃ x ∈ range (C.arc i) \ C.endChart.symm '' Metric.ball 0 (1 / 2), left C H x = p) ∨
        ∃ q, ∃ r ∈ Ioo (1 / 8 : ℝ) (1 / 2), neckPoint C H q r = p := by
  have hr : ∀ y ∉ H.endChart.symm '' Metric.ball 0 (1 / 2), right C H y ≠ p := fun y hy h =>
    hp (h ▸ right_mem_outer_or_collar C H hy)
  constructor
  · intro h
    obtain ⟨(i | i) | i, hi⟩ := mem_iUnion.1 h
    · exact .inl ⟨i, hi⟩
    · obtain ⟨s, hs⟩ := hi
      exact absurd hs (hr _ (notMem_disc H (alpha_notMem H i s)
        (Metric.ball_subset_ball (by norm_num))))
    · rw [show lowerCircle C H (.inr i) = gluedArcCircle C H i from rfl, range_gluedArcCircle] at hi
      rcases (mem_gluedArc_iff C H i p).1 hi with h | ⟨y, hy, he⟩ | ⟨q, -, hq⟩
      exacts [.inr (.inl ⟨i, h⟩), absurd he (hr y hy.2), .inr (.inr ⟨q, hq⟩)]
  · have harc : ∀ i, p ∈ gluedArc C H i → p ∈ circleSet (lowerCircle C H) := fun i hi =>
      mem_iUnion.2 ⟨.inr i, (range_gluedArcCircle C H i).symm ▸ hi⟩
    rintro (⟨i, hi⟩ | ⟨i, hi⟩ | ⟨q, hq⟩)
    exacts [mem_iUnion.2 ⟨.inl (.inl i), hi⟩, harc i ((mem_gluedArc_iff C H i p).2 (.inl hi)),
      harc _ ((mem_gluedArc_iff C H _ p).2 (.inr (.inr ⟨q, rfl, hq⟩)))]

variable {γ : Fin C.genus → Circle → Capped C H} {b₀ b : Fin H.genus → Circle → Capped C H}
  {ρ : ℝ} {n : ℕ} {w : Fin n → Capped C H} {A : AlphaCurves H 1} {B : BetaCurves H 1}
  (hx : A.Crosses B)

variable (γ b w) in
/-- The system of a stage with other α-curves in the diagram. -/
abbrev alphaSystem : CurveSystem (Capped C H) (curveCount C H) n :=
  stageSystem (H := curvesDiagram A B hx) γ b w

/-- **A based stage with other α-curves in the diagram**, which are transverse to it and keep the
crossings. -/
theorem IsBased.of_alphaCurves (h : IsBased γ w b₀ b ρ)
    {o : Canon.ManifoldOrientation (𝓡 2) (Capped C H)}
    (hT : (alphaSystem γ b w hx).swap.IsTransverse o)
    (hA : ∀ l, ∀ p ∈ range (lowerFamily C H l), p ∈ (⋃ l, range (γ l)) ∪ ⋃ j, range (b j) →
      p ∈ range (lowerFamily C (curvesDiagram A B hx) l)) :
    IsBased (H := curvesDiagram A B hx) γ w b b ρ := by
  set H' := curvesDiagram A B hx
  have hA' : ∀ i, ∀ p ∈ range (lowerCircle C H i), p ∈ (⋃ l, range (γ l)) ∪ ⋃ j, range (b j) →
      p ∈ range (lowerCircle C H' i) := fun i p hp hu => by
    obtain ⟨l, rfl⟩ := (lowerIndex C H).surjective i
    exact hA l p hp hu
  have hcirc : ∀ p ∈ circleSet (lowerCircle C H), p ∈ (⋃ l, range (γ l)) ∪ ⋃ j, range (b j) →
      p ∈ circleSet (lowerCircle C H') := fun p hp hu => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hp
    exact mem_iUnion.2 ⟨i, hA' i p hi hu⟩
  have hfam : ∀ c : Circle → Capped C H, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c →
      IsCurveFamily fun _ : Fin 1 => c := fun c hc =>
    ⟨fun _ => hc.isEmbedding.injective, fun i j hij => absurd (Subsingleton.elim i j) hij,
      fun _ => (hc.comp_circleExp (by simp)).1.of_le (by simp),
      fun _ s => DomainFiniteness.velocity_ne_zero hc s⟩
  have hcross : ∀ i (c : Circle → Capped C H), Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c →
      range c ⊆ (⋃ l, range (γ l)) ∪ ⋃ j, range (b j) → ∀ s t, lowerCircle C H' i s = c t →
      ((starRingEnd ℂ) (velocity (lowerCircle C H' i) s) * velocity c t).im ≠ 0 :=
    fun i c hc hcu => Sutured.Nice.crosses_of_isTransverse (F := cappedFrame C H) hT
      (hfam _ ((lowerCircle_spec C H').1 i)) (hfam c hc)
      (fun _ p hp => (alphaUnion_stageSystem (C := C) (H := H') (γ := γ) (b := b) w).symm.subset
        (mem_iUnion.2 ⟨i, hp⟩))
      (fun _ p hp => (betaUnion_stageSystem (C := C) (H := H') (γ := γ) (b := b) w).symm.subset
        (hcu hp)) 0 0
  have hf := h.isFreeSystem
  have hγ := hf.isCapSystem
  have hsub : ∀ l, range (γ l) ⊆ (⋃ l, range (γ l)) ∪ ⋃ j, range (b j) := fun l =>
    (subset_iUnion (fun l => range (γ l)) l).trans subset_union_left
  have hsub' : ∀ j, range (b j) ⊆ (⋃ l, range (γ l)) ∪ ⋃ j, range (b j) := fun j =>
    (subset_iUnion (fun j => range (b j)) j).trans subset_union_right
  have hcell : ∀ p : Capped C H, p ∈ capCell (H := H') γ ↔ p ∈ capCell γ := fun p =>
    and_congr_right fun hp => not_congr (or_congr_left
      ((mem_lower_iff_of_mem_capSide (H := H') hp).trans
        (mem_lower_iff_of_mem_capSide (H := H) hp).symm))
  refine ⟨⟨⟨hγ.isSmoothEmbedding, hγ.disjoint, hγ.exists_collar,
    fun i l => hcross i _ (hγ.isSmoothEmbedding l) (hsub l), fun l => ?_, fun i => ?_⟩,
    hf.isSmoothEmbedding, hf.disjoint, hf.mem_outer,
    fun i j => hcross i _ (hf.isSmoothEmbedding j) (hsub' j), hf.isPreconnected,
    .refl⟩, ⟨fun i hi => ?_, fun j => ?_⟩, ⟨fun l => (hcell _).2 (h.isCapBase.mem l), ?_⟩,
    h.radius_mem, h.disjoint_segment⟩
  · obtain ⟨t, ht⟩ := hγ.exists_crossing l
    exact ⟨t, hcirc _ ht (hsub l (mem_range_self t))⟩
  · obtain ⟨l, t, ht⟩ := hγ.exists_alpha i
    exact ⟨l, t, hA' _ _ ht (hsub l (mem_range_self t))⟩
  · obtain ⟨p, hp, j, hj⟩ := h.isCrossed.lower i hi
    exact ⟨p, hA i p hp (hsub' j hj), j, hj⟩
  · obtain ⟨p, hp, hl⟩ := h.isCrossed.free j
    exact ⟨p, hp, hcirc p hl (hsub' j hp)⟩
  · have hset : capCell (H := H') γ = capCell γ := Set.ext hcell
    intro z hz
    rw [hset]
    exact h.isCapBase.exists_mem z ((hcell z).1 hz)

open BorderedSlides in
/-- **The map of the stage after a slide of a lower circle.**  When the lower circles for the
α-curves `A` are those of the slid system, the free circles are a based stage for them, and the
regions without base points are discs.  The exchanged map of the new stage is the slid map, with
the old darts at their crossings. -/
theorem IsBased.exists_slid_alpha_map (h : IsBased γ w b₀ b ρ)
    {G : (stageSystem γ b (stageBase C H ρ w)).CurveFrame (cappedFrame C H).orientation}
    {site : (stageSystem γ b (stageBase C H ρ w)).swap.SlideSite (-(cappedFrame C H).orientation)}
    {t e : (stageSystem γ b (stageBase C H ρ w)).swap.Dart}
    (hs : IsBasedSlide site (Sutured.Nice.dualFrame G) t e (range (stageBase C H ρ w)))
    (hA : ∀ l, range (lowerFamily C (curvesDiagram A B hx) l) = site.slidSystem.beta l) :
    IsBased (H := curvesDiagram A B hx) γ w b b ρ ∧
      IsPolygonal (H := curvesDiagram A B hx) γ w b ρ ∧
      ∃ (G' : (alphaSystem γ b (stageBase C H ρ w) hx).CurveFrame (cappedFrame C H).orientation)
        (φ : (slid (M := (Sutured.Nice.dualFrame G).toSquareMap) hs.canSlide_bare).Iso
          (Sutured.Nice.dualFrame G').toSquareMap),
        (∀ x, ((φ.toEquiv (.inl x)).1 : Capped C H) = x.1) ∧
        (∀ X, (Sutured.Nice.dualFrame G').toSquareMap.parity (φ.toEquiv X) =
          (slid (M := (Sutured.Nice.dualFrame G).toSquareMap) hs.canSlide_bare).parity X) ∧
        (∀ X, ((Sutured.Nice.dualFrame G').sideOf true (φ.toEquiv X)).1 =
          ((Sutured.Nice.dualFrame G).sideOf true (X.elim id fun x => x.1.1)).1) ∧
        ∀ X, ((Sutured.Nice.dualFrame G').sideOf false (φ.toEquiv X)).1 =
          X.elim (fun x => ((Sutured.Nice.dualFrame G).sideOf false x).1) fun _ => site.src := by
  have hX : (alphaSystem γ b (stageBase C H ρ w) hx).swap = site.slidSystem :=
    Prod.ext rfl (Prod.ext (funext hA) rfl)
  obtain ⟨F, φ, hφ⟩ : ∃ (F : (alphaSystem γ b (stageBase C H ρ w) hx).swap.CurveFrame
        (-(cappedFrame C H).orientation))
      (φ : (slid (M := (Sutured.Nice.dualFrame G).toSquareMap) hs.canSlide_bare).Iso F.toSquareMap),
        (∀ x, ((φ.toEquiv (.inl x)).1 : Capped C H) = x.1) ∧
        (∀ X, F.toSquareMap.parity (φ.toEquiv X) =
          (slid (M := (Sutured.Nice.dualFrame G).toSquareMap) hs.canSlide_bare).parity X) ∧
        (∀ X, (F.sideOf true (φ.toEquiv X)).1 =
          ((Sutured.Nice.dualFrame G).sideOf true (X.elim id fun x => x.1.1)).1) ∧
        ∀ X, (F.sideOf false (φ.toEquiv X)).1 =
          X.elim (fun x => ((Sutured.Nice.dualFrame G).sideOf false x).1) fun _ => site.src := by
    rw [hX]
    exact ⟨site.slidFrame _, slidFrameIso hs, hs.slidIso_old, slidFrameIso_parity hs,
      slideEquiv_alpha hs.ends hs.canSlide_bare, slideEquiv_beta hs.ends⟩
  obtain ⟨G', rfl⟩ := exists_dualFrame_eq F
  refine ⟨h.of_alphaCurves hx (Sutured.Nice.dualFrame G').isTransverse fun l p hp hu => ?_,
    fun R hR => ?_, G', φ, hφ⟩
  · exact (hA l).symm.subset (mem_beta_slidSystem site hp
      ((betaUnion_stageSystem (stageBase C H ρ w)).symm.subset hu))
  · refine nonempty_homeomorph_of_swap hX (fun _ => hs.disc_slid) R (Set.disjoint_left.2 ?_)
    rintro _ hl ⟨l, rfl⟩
    exact hR l hl

end BorderedNice

end FurtherProofs
