/-
A free circle of a stage on the capped surface slid over another one.
-/
import Canon.Bridge.Proofs.Sutured.Nice.BandSum.Handleslide
import Canon.Lemmas.FurtherProofs.BorderedNice.Proofs.Based
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.SlidDarts

/-!
# Slides of the free circles of a stage

At a site in the working set one free circle of a based stage is slid over another.  The slid
system is that of a based stage again.

## Main results

* `FurtherProofs.BorderedNice.IsBased.exists_slid`: the stage after the slide.
* `FurtherProofs.BorderedNice.IsBased.exists_slid_map`: its map is the slid map.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Topology HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open BorderedFloer BorderedFloer.Gluing FloerTheory.BorderedUniqueness.Nice
open Canon.Floer.Heegaard Canon.Floer.Heegaard.CurveSystem Canon.Floer.Heegaard.Slide

noncomputable section

namespace FurtherProofs.BorderedNice

attribute [local implicit_reducible] cappedFrame

/-- Of finitely many points with one in each component of a set some have exactly one there. -/
theorem exists_existsUnique_mem {S : Type*} [TopologicalSpace S] {B : Set S} {n : ℕ} (p : Fin n → S)
    (h : ∀ z ∈ B, ∃ l, p l ∈ connectedComponentIn B z) :
    ∃ (m : ℕ) (f : Fin m → Fin n), ∀ z ∈ B, ∃! i, p (f i) ∈ connectedComponentIn B z := by
  let K : {l // p l ∈ B} → Set S := fun l => connectedComponentIn B (p l)
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin (range K)
  choose g hg using fun i => (e.symm i).2
  refine ⟨m, fun i => (g i).1, fun z hz => ?_⟩
  obtain ⟨l, hl⟩ := h z hz
  have hlB := connectedComponentIn_subset _ _ hl
  have hlK : K ⟨l, hlB⟩ = connectedComponentIn B z := (connectedComponentIn_eq hl).symm
  refine ⟨e ⟨K ⟨l, hlB⟩, mem_range_self _⟩, ?_, fun i hi => ?_⟩
  · have h1 := hg (e ⟨K ⟨l, hlB⟩, mem_range_self _⟩)
    rw [e.symm_apply_apply] at h1
    exact (h1.trans hlK).subset (mem_connectedComponentIn (g _).2)
  · exact e.symm_apply_eq.1 (Subtype.ext ((hg i).symm.trans
      ((connectedComponentIn_eq hi).symm.trans hlK.symm)))

variable {k : ℕ} {Z : PointedMatchedCircle k} {C : AnalyticBorderedDiagram Z.reverse}
  {H : AnalyticBorderedDiagram Z} {γ : Fin C.genus → Circle → Capped C H} {n : ℕ}
  {w : Fin n → Capped C H} {b₀ b : Fin H.genus → Circle → Capped C H} {ρ : ℝ}

namespace IsBased

variable (h : IsBased γ w b₀ b ρ)
include h

/-- Each part off the upper circles has a base point. -/
theorem exists_base_mem (z : Capped C H)
    (hz : z ∈ ((stageSystem γ b (stageBase C H ρ w)).betaUnion)ᶜ) : ∃ l, stageBase C H ρ w l ∈
      connectedComponentIn ((stageSystem γ b (stageBase C H ρ w)).betaUnion)ᶜ z := by
  have hlc := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) (Capped C H)
  obtain ⟨G⟩ := h.isFreeSystem.exists_frame (stageBase C H ρ w)
  have hdense : closure (stageSystem γ b (stageBase C H ρ w)).complement = univ :=
    closure_complement (fun i => ⟨_, (lowerFamily_isSmoothEmbedding i).isEmbedding, rfl⟩)
      fun i => ⟨_, (h.isFreeSystem.upperFamily_isSmoothEmbedding i).isEmbedding, rfl⟩
  have hopen : IsOpen ((stageSystem γ b (stageBase C H ρ w)).betaUnion)ᶜ :=
    (isClosed_iUnion_of_finite fun i => (G.isCompact_circle false i).isClosed).isOpen_compl
  obtain ⟨y, hy, hyc⟩ := mem_closure_iff.1 (hdense.symm ▸ mem_univ z) _
    hopen.connectedComponentIn (mem_connectedComponentIn hz)
  rw [connectedComponentIn_eq hy]
  have hyR : y ∈ (stageSystem γ b (stageBase C H ρ w)).regionSet
    (ConnectedComponents.mk ⟨y, hyc⟩) := mem_regionSet.2 ⟨hyc, rfl⟩
  by_cases hyo : y ∈ outer C H
  · refine ⟨0, h.isFreeSystem.isPreconnected.subset_connectedComponentIn ⟨hyo, fun hb => ?_⟩ ?_
      ⟨h.segPoint_mem_outer, fun hb => ?_⟩⟩
    · exact ((mem_complement_iff false).1 hyc).1
        ((betaUnion_stageSystem (stageBase C H ρ w)).symm.subset (.inr hb))
    · rintro x ⟨hxo, hxb⟩ hx
      rw [betaUnion_stageSystem] at hx
      exact hx.elim (fun hc => Set.disjoint_left.1 h.isFreeSystem.isCapSystem.disjoint_outer hc hxo)
        hxb
    · exact ((mem_complement_iff false).1 (h.stageBase_mem 0)).1
        ((betaUnion_stageSystem (stageBase C H ρ w)).symm.subset (.inr hb))
  · have hcell := h.isFreeSystem.regionSet_subset_capCell hyR hyo hyR
    obtain ⟨l, hl⟩ := h.isCapBase.exists_mem y hcell
    refine ⟨l.succ, connectedComponentIn_mono _ (fun x hx => ?_) hl⟩
    exact ((mem_complement_iff false).1
      ((h.isFreeSystem.capSide_inter_complement _).symm.subset hx).2).1

/-- **A slide of a free circle.**  At a site in the working set the slid system is that of a based
stage. -/
theorem exists_slid
    (G : (stageSystem γ b (stageBase C H ρ w)).CurveFrame (cappedFrame C H).orientation)
    (site : (stageSystem γ b (stageBase C H ρ w)).SlideSite (cappedFrame C H).orientation)
    (hsub : site.map '' bridgeDomain site.width ⊆ workSet C H ρ) {i : Fin H.genus}
    (hi : upperIndex C H site.src = .inr i) :
    ∃ b', IsBased γ w b' b' ρ ∧ range (b' i) = site.slidCircle ∧ (∀ l, l ≠ i → b' l = b l) ∧
      site.slidSystem = stageSystem γ b' (stageBase C H ρ w) := by
  classical
  have hfree := h.isFreeSystem
  have hcap := hfree.isCapSystem
  have hd : Pairwise (Disjoint on (stageSystem γ b (stageBase C H ρ w)).beta) :=
    hfree.upperFamily_disjoint
  have hwork : workSet C H ρ ⊆ outer C H := sdiff_subset
  -- the new circle
  obtain ⟨(f : Circle → Capped C H), hf, hfγ⟩ :=
    site.slidCurve.exists_isSmoothEmbedding_circle (cappedFrame C H).orientation
  have hfr : range f = site.slidCircle := by
    refine Subset.antisymm ?_ (range_subset_iff.2 fun u => ⟨_, hfγ u⟩)
    rintro _ ⟨z, rfl⟩
    obtain ⟨u, rfl⟩ := Circle.exp_surjective z
    refine ⟨u / (2 * π), (hfγ _).symm.trans ?_⟩
    rw [mul_div_cancel₀ u Real.two_pi_pos.ne']
  set b' : Fin H.genus → Circle → Capped C H := update b i f with hb'
  have hupd : ∀ l, range (upperFamily γ b' l) = site.slidSystem.beta l := fun l => by
    show range (upperFamily γ b' l) = update (fun l => range (upperFamily γ b l)) site.src _ l
    rcases eq_or_ne l site.src with rfl | hl
    · simp [upperFamily, hi, hb', hfr]
    · rw [update_of_ne hl]
      simp only [upperFamily]
      rcases hx : upperIndex C H l with x | j
      · rfl
      · have hj : j ≠ i := fun e => hl ((upperIndex C H).injective (hx.trans (e ▸ hi.symm)))
        simp [hb', update_of_ne hj]
  have e : site.slidSystem = stageSystem γ b' (stageBase C H ρ w) := by
    show (⟨_, site.slidSystem.beta, _⟩ : CurveSystem (Capped C H) (curveCount C H) (n + 1)) = _
    rw [show site.slidSystem.beta = fun l => range (upperFamily γ b' l) from
      funext fun l => (hupd l).symm]
    rfl
  have hemb : ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b' j) := fun j => by
    rcases eq_or_ne j i with rfl | hj
    · rw [hb', update_self]
      exact Sutured.Nice.isSmoothEmbedding_complex (F := cappedFrame C H) hf
    · rw [hb', update_of_ne hj]
      exact hfree.isSmoothEmbedding j
  have hmem : ∀ j t, b' j t ∈ outer C H := fun j t => by
    rcases eq_or_ne j i with rfl | hj
    · rw [hb', update_self]
      exact hwork (hsub (site.slidCircle_subset (hfr.subset (mem_range_self t))))
    · rw [hb', update_of_ne hj]
      exact hfree.mem_outer j t
  have hidx : ∀ {j : Fin H.genus} (x : Fin H.genus → Circle → Capped C H),
      upperFamily γ x ((upperIndex C H).symm (.inr j)) = x j := fun x => by
    simp [upperFamily]
  have hdslid := site.pairwise_disjoint_slidSystem hd
  have hupdisj : Pairwise fun l l' =>
      Disjoint (range (upperFamily γ b' l)) (range (upperFamily γ b' l')) := fun l l' hll => by
    show Disjoint (range (upperFamily γ b' l)) (range (upperFamily γ b' l'))
    rw [hupd, hupd]
    exact hdslid hll
  have hdisj : Pairwise fun j j' => Disjoint (range (b' j)) (range (b' j')) := fun j j' hjj => by
    show Disjoint (range (b' j)) (range (b' j'))
    rw [← hidx b', ← hidx (j := j') b']
    exact hupdisj ((upperIndex C H).symm.injective.ne fun e => hjj (Sum.inr.inj e))
  have hfam : ∀ f : Fin (curveCount C H) → Circle → Capped C H,
      (∀ l, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (f l)) →
      (Pairwise fun l l' => Disjoint (range (f l)) (range (f l'))) → IsCurveFamily f :=
    fun f hs hd => ⟨fun l => (hs l).isEmbedding.injective, hd,
      fun l => ((hs l).comp_circleExp (by simp)).1.of_le (by simp),
      fun l s => BorderedFloer.DomainFiniteness.velocity_ne_zero (hs l) s⟩
  have hcr : ∀ l j s t, lowerCircle C H l s = b' j t →
      ((starRingEnd ℂ) (velocity (lowerCircle C H l) s) * velocity (b' j) t).im ≠ 0 := by
    have hT := site.isTransverse_slidSystem G.isTransverse (G.isCompact_circle true)
      (G.isCompact_circle false) hd
    have := Sutured.Nice.crosses_of_isTransverse (F := cappedFrame C H) hT
      (a := upperFamily γ b') (b := lowerFamily C H)
      (hfam _ (fun l => by
        unfold upperFamily
        rcases upperIndex C H l with x | j
        exacts [hcap.isSmoothEmbedding x, hemb j]) hupdisj)
      (hfam _ lowerFamily_isSmoothEmbedding
        fun l l' hll => (lowerCircle_spec C H).2 ((lowerIndex C H).injective.ne hll))
      (fun l => (hupd l).subset.trans (subset_iUnion _ l))
      fun l => subset_iUnion (fun l => range (lowerFamily C H l)) l
    intro l j s t hst
    have hne := this ((upperIndex C H).symm (.inr j)) ((lowerIndex C H).symm l) t s (by
      simpa [hidx, lowerFamily] using hst.symm)
    simp only [hidx, lowerFamily, Equiv.apply_symm_apply] at hne
    intro him
    refine hne ?_
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at him ⊢
    linarith
  -- the complement on the side of the diagram stays connected
  set B := (stageSystem γ b (stageBase C H ρ w)).betaUnion with hBdef
  obtain ⟨m, g, hg⟩ := exists_existsUnique_mem (stageBase C H ρ w) h.exists_base_mem
  let site' : (stageSystem γ b (stageBase C H ρ w ∘ g)).SlideSite (cappedFrame C H).orientation :=
    { site with base_notMem := fun l => site.base_notMem (g l) }
  obtain ⟨δ, hδ, hδ', L, Φ, -, hLsite, -, himg, -⟩ :=
    Sutured.Nice.exists_parallelPush (F := cappedFrame C H) site G.isTransverse hd
  have hpar : (site'.parallelSystem δ).betaUnion = Φ.map 1 '' B := by
    simp only [hBdef, betaUnion, image_iUnion]
    exact iUnion_congr fun i => (himg i).symm
  have hfix : ∀ l, Φ.map 1 (stageBase C H ρ w l) = stageBase C H ρ w l := fun l =>
    Φ.map_eq_self 1 _ fun hl => site.base_notMem l (hLsite hl)
  have hBc : ∀ l, stageBase C H ρ w l ∉ B := fun l =>
    ((mem_complement_iff false).1 (h.stageBase_mem l)).1
  have huniq := site'.existsUnique_base_slidSystem hd (G.isCompact_circle false) hδ hδ'
    (fun l hl => by
      obtain ⟨y, hy, he⟩ := hpar.subset hl
      exact hBc (g l) ((Φ.map 1).injective (he.trans (hfix (g l)).symm) ▸ hy))
    fun z hz => by
      obtain ⟨z, rfl⟩ := (Φ.map 1).surjective z
      have hz' : z ∈ Bᶜ := fun hzB => hz (hpar.symm.subset (mem_image_of_mem _ hzB))
      have hcc : connectedComponentIn ((site'.parallelSystem δ).betaUnion)ᶜ (Φ.map 1 z) =
          Φ.map 1 '' connectedComponentIn Bᶜ z := by
        rw [hpar, ← Diffeomorph.coe_toHomeomorph, (Φ.map 1).toHomeomorph.image_connectedComponentIn
          hz', Set.image_compl_eq (Φ.map 1).toHomeomorph.bijective]
      refine (existsUnique_congr fun l => ?_).2 (hg z hz')
      refine ⟨fun hl => ?_, fun hl => hcc.symm.subset ⟨_, hl, hfix (g l)⟩⟩
      obtain ⟨y, hy, he⟩ := hcc.subset hl
      exact (Φ.map 1).injective (he.trans (hfix (g l)).symm) ▸ hy
  have hslid : site'.slidSystem.betaUnion =
      (stageSystem γ b' (stageBase C H ρ w)).betaUnion := congrArg CurveSystem.betaUnion e
  rw [hslid] at huniq
  set B' := (stageSystem γ b' (stageBase C H ρ w)).betaUnion with hB'def
  have hB' : B' = (⋃ l, range (γ l)) ∪ ⋃ j, range (b' j) := betaUnion_stageSystem _
  have hconn : IsPreconnected (outer C H \ ⋃ j, range (b' j)) := by
    refine isPreconnected_of_forall (segPoint C H ρ) fun y hy => ?_
    have hyB : y ∈ B'ᶜ := fun hyB => (hB'.subset hyB).elim
      (fun hc => Set.disjoint_left.1 hcap.disjoint_outer hc hy.1) hy.2
    have hyK := mem_connectedComponentIn hyB
    have hsubo : connectedComponentIn B'ᶜ y ⊆ outer C H :=
      isPreconnected_connectedComponentIn.subset_left_of_subset_union (isOpen_outer C H)
        (isOpen_capSide C H) (Set.disjoint_left.2 fun x hx hc => hc (.inl hx))
        (fun x hx => or_iff_not_imp_left.2 fun hxo hx' => hx'.elim hxo fun hcol =>
          connectedComponentIn_subset _ _ hx (hB'.symm.subset
            (.inl (hcap.range_collar_subset hcol)))) ⟨y, hyK, hy.1⟩
    obtain ⟨l, hl, -⟩ := huniq y hyB
    have hl0 : stageBase C H ρ w (g l) = segPoint C H ρ := by
      have ho : stageBase C H ρ w (g l) ∈ outer C H := hsubo hl
      generalize g l = x at ho
      cases x using Fin.cases with
      | zero => rfl
      | succ x => exact absurd (.inl ho) (h.isCapBase.mem x).1
    exact ⟨_, fun x hx => ⟨hsubo hx, fun hu => connectedComponentIn_subset _ _ hx
      (hB'.symm.subset (.inr hu))⟩, hl0 ▸ hl, hyK, isPreconnected_connectedComponentIn⟩
  have hfree' : IsFreeSystem γ b' b' := ⟨hcap, hemb, hdisj, hmem, hcr, hconn, .refl⟩
  -- the old crossings stay
  have hkeep : ∀ {p : Capped C H} {j : Fin H.genus}, p ∈ circleSet (lowerCircle C H) →
      p ∈ range (b j) → p ∈ range (b' j) := by
    intro p j hl hp
    rcases eq_or_ne j i with rfl | hj
    · have hsrc : p ∈ range (upperFamily γ b site.src) := by rwa [upperFamily, hi]
      obtain ⟨l, hl'⟩ := mem_iUnion.1 ((site.crossings_slidSystem p).2
        (.inl ⟨(alphaUnion_stageSystem _).symm ▸ hl, mem_iUnion.2 ⟨site.src, hsrc⟩⟩)).2
      rcases eq_or_ne l site.src with rfl | hne
      · rw [← hupd, upperFamily, hi] at hl'
        exact hl'
      · have : p ∈ update (fun l => range (upperFamily γ b l)) site.src site.slidCircle l := hl'
        rw [update_of_ne hne] at this
        exact absurd hsrc (Set.disjoint_left.1 (hd hne) this)
    · rwa [hb', update_of_ne hj]
  refine ⟨b', ⟨hfree', ⟨fun l hl => ?_, fun j => ?_⟩, h.isCapBase, h.radius_mem, fun j => ?_⟩,
    by rw [hb', update_self, hfr], fun l hl => update_of_ne hl _ _, e⟩
  · obtain ⟨p, hp, j, hj⟩ := h.isCrossed.lower l hl
    exact ⟨p, hp, j, hkeep (mem_iUnion.2 ⟨lowerIndex C H l, hp⟩) hj⟩
  · obtain ⟨p, hp, hl⟩ := h.isCrossed.free j
    exact ⟨p, hkeep hl hp, hl⟩
  · rcases eq_or_ne j i with rfl | hj
    · rw [hb', update_self, hfr]
      exact Set.disjoint_left.2 fun z hz hz' => (hsub (site.slidCircle_subset hz')).2 hz
    · rw [hb', update_of_ne hj]
      exact h.disjoint_segment j

open FurtherProofs.BorderedSlides in
/-- **The map of the stage after a slide.**  A slide over a free circle with a region without base
points on the side of the slide and one with base points beyond the edge that is slid keeps the
regions without base points discs.  The map of the new stage is the slid map, with the old darts at
their crossings. -/
theorem exists_slid_map
    {G : (stageSystem γ b (stageBase C H ρ w)).CurveFrame (cappedFrame C H).orientation}
    {site : (stageSystem γ b (stageBase C H ρ w)).SlideSite (cappedFrame C H).orientation}
    (hsub : site.map '' bridgeDomain site.width ⊆ workSet C H ρ) {i : Fin H.genus}
    (hi : upperIndex C H site.src = .inr i)
    {t e : (stageSystem γ b (stageBase C H ρ w)).Dart}
    (hs : IsBasedSlide site G t e (range (stageBase C H ρ w))) :
    ∃ b', IsBased γ w b' b' ρ ∧ IsPolygonal γ w b' ρ ∧ range (b' i) = site.slidCircle ∧
      (∀ l, l ≠ i → b' l = b l) ∧
      ∃ (G' : (stageSystem γ b' (stageBase C H ρ w)).CurveFrame (cappedFrame C H).orientation)
        (φ : (slid (M := G.toSquareMap) hs.canSlide_bare).Iso G'.toSquareMap),
        (∀ x, ((φ.toEquiv (.inl x)).1 : Capped C H) = x.1) ∧
        (∀ X, G'.toSquareMap.parity (φ.toEquiv X) =
          (slid (M := G.toSquareMap) hs.canSlide_bare).parity X) ∧
        (∀ X, (G'.sideOf true (φ.toEquiv X)).1 = (G.sideOf true (X.elim id fun x => x.1.1)).1) ∧
        ∀ X, (G'.sideOf false (φ.toEquiv X)).1 =
          X.elim (fun x => (G.sideOf false x).1) fun _ => site.src := by
  obtain ⟨b', hb', hr, hne, e'⟩ := h.exists_slid G site hsub hi
  refine ⟨b', hb', ?_, hr, hne, ?_⟩
  · unfold IsPolygonal
    rw [← e']
    refine fun R hR => (hs.disc_slid (Set.disjoint_right.2 ?_)).map fun f => f.trans
      Sutured.Nice.nonempty_ball_homeomorph_ball.some
    rintro _ ⟨l, rfl⟩
    exact hR l
  · rw [← e']
    exact ⟨site.slidFrame G, slidFrameIso hs, hs.slidIso_old, slidFrameIso_parity hs,
      slideEquiv_alpha hs.ends hs.canSlide_bare, slideEquiv_beta hs.ends⟩

end IsBased

end FurtherProofs.BorderedNice
