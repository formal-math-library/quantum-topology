/-
Lemmas only: a thin slide on a based diagram is matched, for small parameters.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.RectangleClasses
import Canon.Lemmas.FloerApplications.Based.Isotopy.ThinTriple
import Canon.Lemmas.FloerApplications.Signs.Marked.UpdatedPair
import Canon.Lemmas.FloerApplications.Signs.Slide.BandWindows
import Canon.Lemmas.FloerApplications.Signs.Slide.Potential
import Canon.Lemmas.FloerApplications.Signs.Slide.Proofs.ThinTriangles
import Canon.Lemmas.FloerApplications.Signs.Slide.RectanglePicture
import Canon.Lemmas.FloerApplications.Signs.Slide.StraightRectangle
import Canon.Lemmas.FloerApplications.Signs.Slide.ThinCensus
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Finger.Proofs.Entries
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Slide.Matched
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Slide.Proofs.RegionUnits

/-!
# A thin slide is matched

When the lower circles of a based diagram miss the arc and the corners of a slide of upper circles
and have a witness in the avoided set, then for small parameters the generators with the thin
family are partners of those before the slide and pairs with straight rectangles, and these make
the slide matched (Ozsváth and Szabó, Section 9.2).

## Main results

* `FloerTheory.BorderedUniqueness.Slide.eventually_isThinMatched`: the slide.
-/

open Set Function Filter Topology HeegaardFloer Manifold3 FloerAnalysis
open FloerAnalysis.Isotopy (IsCircleWitness)
open FarFloer.Based (BasedDiagram)
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles withTriple isDiagramFamily_lower
  isAdmissible_withCircles eventually_isAdmissible_thinTriple)
open FarFloer.Signs (SlideFrame thinFamily thinCorners thinTop IsThinParam IsStraightRectangle
  exists_rectanglePicture exists_thinTriangles exists_bandWindows exists_thinTranslates
  exists_thinPairs crosses_core_thinFamily points_mk_update_pair not_transGen_self_of_band
  windowCount_of_mem_core bandAngle)
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.BorderedUniqueness.Slide

/-- **A thin slide is matched.** -/
theorem eventually_isThinMatched {D : BasedDiagram} {K : Set D.Surface}
    (B : SlideFrame D.Surface D.d K) {Q : Set D.Surface} (hwK : range D.w ⊆ K) (hQK : Q ⊆ K)
    (hcore : IsDiagramFamily D B.coreCurve) (hx : CurveFamily.Crosses D.lower B.coreCurve)
    (hwit : IsCircleWitness (range D.w) Q D.lower B.coreCurve)
    (harc : Disjoint (B.chart '' segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft)
      (circleSet D.lower))
    (hcor : Disjoint (thinCorners B) (circleSet D.lower))
    {U : D.Surface → Set D.Surface}
    (hU : ∀ p ∈ circleSet D.lower ∩ circleSet B.coreCurve, U p ∈ 𝓝 p) :
    ∀ᶠ ν in 𝓝[>] (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ), IsThinParam B ν η ∧
      CurveFamily.Crosses D.lower (thinFamily B ν η) ∧
      ∀ hc : IsDiagramFamily D (thinFamily B ν η),
        IsCircleWitness (range D.w) Q D.lower (thinFamily B ν η) →
        ∃ (hac : CurveFamily.Crosses D.lower (thinFamily B ν η))
          (hbc : CurveFamily.Crosses B.coreCurve (thinFamily B ν η))
          (h3 : circleSet D.lower ∩ circleSet B.coreCurve ∩ circleSet (thinFamily B ν η) = ∅)
          (E : Type) (_ : Fintype E)
          (e : CoreGenerator hcore hx ⊕ (E ⊕ E) ≃ CoreGenerator hc hac),
          IsThinMatched e (SymmetricProductSpace.mk (thinTop B ν η)) hbc h3 U := by
  classical
  have : Nonempty D.Surface := D.nonemptySurface
  have : PreconnectedSpace D.Surface := D.isOfType.connectedSpace.toPreconnectedSpace
  set a := D.lower
  have ha := isDiagramFamily_lower D
  let D₀ := withCircles ha hcore hx
  have haf := D₀.isCurveFamily_lower
  have hbf := D₀.isCurveFamily_upper
  have hwoff : range D.w ⊆ (univ \ (circleSet a ∪ circleSet B.coreCurve)) \
      B.chart '' segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft := by
    rintro _ ⟨m, rfl⟩
    exact ⟨⟨trivial, D₀.w_notMem m⟩, fun h => disjoint_left.1 B.disjoint_avoid
      (image_mono (FarFloer.Signs.segment_subset_window B) h) (hwK (mem_range_self m))⟩
  obtain ⟨lev, N, hN, hinj, ν₀, hν₀, hpicture⟩ :=
    exists_rectanglePicture B haf ha.isSmoothEmbedding hx harc
  obtain ⟨V, hV, htri⟩ := exists_thinTriangles haf ha.isSmoothEmbedding hbf hx harc hcor
  obtain ⟨Qf, Kw, circ, lo, hi, ch, q, O, side, hwQ, hfar, hOo, hσO, haO, hKO, ν₁, hν₁, hband⟩ :=
    exists_bandWindows haf hbf hx harc (finite_range D.w) hwoff
  obtain ⟨ν₂, hν₂, hthin⟩ := exists_thinTranslates haf ha.isSmoothEmbedding hx hOo hσO haO hfar
    hKO (W := fun p => U p ∩ N p ∩ V p) fun p hp =>
      inter_mem (inter_mem (hU p hp) (hN p hp)) (hV p hp)
  filter_upwards [htri, Ioo_mem_nhdsGT (lt_min hν₀ (lt_min hν₁ hν₂))] with ν htri hν
  have hν0 : ν ∈ Ioo 0 ν₀ := ⟨hν.1, hν.2.trans_le (min_le_left _ _)⟩
  have hν1 : ν < ν₁ := hν.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  filter_upwards [htri, hpicture ν hν0,
    hthin ν ⟨hν.1, hν.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩,
    eventually_isAdmissible_thinTriple ha hcore hx hwK hQK hwit hcor hν.1]
    with η ⟨P, htop, htri⟩ ⟨_, φ, β, L, hφ, hwin, hL, hlow, hupp, hends, hlev⟩ ⟨_, T, T', H⟩ hadm
  refine ⟨P, H.crosses, fun hc hwit' => ?_⟩
  have hac : CurveFamily.Crosses a (thinFamily B ν η) := H.crosses
  have hbc := crosses_core_thinFamily P
  obtain ⟨h3, hadm⟩ := hadm P hc hac
  obtain ⟨E, hE, pos, j₀, j₁, e, par, par', hX, hpos, hposx, hpair, hel, her₀, her₁, hpar, hpar',
    hwinc, hinjpos, hκ, hκ'⟩ := exists_thinPairs P haf hbf hx hfar H (fun u v => lev u < lev v)
      fun u hu v hv huv => ⟨fun h => h.asymm,
        fun h => (not_lt.1 h).lt_of_ne fun e => huv (hinj hu hv e)⟩
  have := Fintype.ofFinite E
  obtain ⟨hθ, hside⟩ := hband ν η P hν1 H.isCurveFamily H.disjoint
  have hcross : ∀ i k, pos i k ∈ circleSet a ∩ circleSet B.coreCurve := fun i k =>
    ⟨mem_iUnion.2 ⟨k, (hpos i k).1⟩, (hpos i k).2⟩
  have hT : ∀ i k, T (pos i k) ∈ range (a k) ∩ U (pos i k) := fun i k =>
    ⟨((H.near _ (hcross i k)).2 k).1 (hpos i k).1, (H.near _ (hcross i k)).1.1.1⟩
  have hT' : ∀ i k, pos i k ∈ range (B.coreCurve B.kept) →
      T' (pos i k) ∈ range (a k) ∩ U (pos i k) := fun i k hk =>
    ⟨((H.near' _ ⟨(hcross i k).1, hk⟩).2 k).1 (hpos i k).1,
      (H.near' _ ⟨(hcross i k).1, hk⟩).1.1.1⟩
  set θ := SymmetricProductSpace.mk (thinTop B ν η)
  have htopb : θ ∈ torus (range ∘ B.coreCurve) := ⟨_, fun l => (htop l).1, rfl⟩
  have htopc : θ ∈ torus (range ∘ thinFamily B ν η) := ⟨_, fun l => (htop l).2, rfl⟩
  refine ⟨hac, hbc, h3, E, inferInstance, e, ⟨htopb, htopc⟩, hadm, ?_, ?_, ?_, ?_⟩
  · -- both ends of a match are next to the position
    rintro (x | m)
    · exact ⟨pos (.inl x), pos (.inl x), T ∘ pos (.inl x), fun k => ⟨hpos _ k,
        ⟨(hpos _ k).1, mem_of_mem_nhds (hU _ (hcross _ k))⟩, hT _ k⟩, (hposx x).symm, hel x,
        fun _ _ => rfl⟩
    · obtain ⟨-, h₀, h₁, -⟩ := hpair m
      have hmove : ∀ k j, pos (.inr m) j ∈ range (B.coreCurve B.kept) →
          update (T ∘ pos (.inr m)) j (T' (pos (.inr m) j)) k ∈
            range (a k) ∩ U (pos (.inr m) k) := fun k j hj => by
        rcases eq_or_ne k j with rfl | hne
        · rw [update_self]; exact hT' _ k hj
        · rw [update_of_ne hne]; exact hT _ k
      exact ⟨pos (.inr m), update (T ∘ pos (.inr m)) (j₀ m) (T' (pos (.inr m) (j₀ m))),
        update (T ∘ pos (.inr m)) (j₁ m) (T' (pos (.inr m) (j₁ m))),
        fun k => ⟨hpos _ k, hmove k _ h₀, hmove k _ h₁⟩, her₀ m, her₁ m, by simp⟩
  · -- one small triangle from each generator to its translate
    intro Δ t ht J hJ hJlim K' hK' hK'lim
    let M := withTriple ha hcore hc hx hbc hac h3
    let θg : M.Generator 1 2 := ⟨θ, htopb, htopc⟩
    have := D₀.finite_generator
    refine eventually_all.2 fun x => ?_
    obtain ⟨-, r, hr, hrx⟩ := x.2
    obtain ⟨τ, hτ⟩ :=
      (SymmetricProductSpace.mk_eq_mk_iff _ _).1 (hrx.trans (hposx x).symm)
    obtain ⟨R, Er, Φ, Ψ, χ, hR, hd, hcore', hthin', hvert, hK, hzero⟩ :=
      htri Kw circ lo hi (fun p => U p ∩ N p ∩ V p) T T' H (fun _ _ => inter_subset_right)
        (pos (.inl x)) τ fun k => ⟨(hpos _ k).1, by rw [hτ]; exact hr (τ k)⟩
    have hnK : ∀ k, ∀ y ∈ K, y ∉ R k := fun k y hy h => disjoint_left.1 (hK k) h hy
    refine eventually_ncard_eq_one_of_regions (N := M) Δ (show (0 : Fin 3) ≠ 1 by decide)
      (show (1 : Fin 3) ≠ 2 by decide) (show (0 : Fin 3) ≠ 2 by decide) hadm (x := x) (θ := θg)
      (v := e (.inl x)) τ hR hd hcore' hthin' ?_ ?_ ?_
      (fun m k => hnK k _ (hwK ⟨m, rfl⟩)) (fun φ hφ hpos y hy => ?_) ht hJ (hJlim 1) hK' hK'lim
    · exact (hposx x).symm.trans (congrArg _ (funext fun k => (hvert k).1.symm))
    · simp only [θg, θ, fun k => (hvert k).2.2]
      exact (SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨τ, rfl⟩
    · exact (hel x).trans (congrArg _ (funext fun k => (hvert k).2.1.symm))
    · obtain ⟨m, -⟩ := (ha.component y fun h => hy.2 (mem_iUnion.2 ⟨0, h⟩)).exists
      exact hzero (range D.w) Q ⟨_, mem_range_self m⟩ hwK hQK hwit
        (fun i _ h => M.exists_isCrossingChart i h) h3 M.dense_compl_curves φ hφ
        (fun z hz hzR => hpos z ⟨hzR, hz⟩) y hy.2
  · -- the rectangle of each pair
    intro A
    refine eventually_all.2 fun m => ?_
    obtain ⟨hne, h₀, h₁, hlt⟩ := hpair m
    have hk₀ : pos (.inr m) (j₀ m) ∈ circleSet a ∩ range (B.coreCurve B.kept) :=
      ⟨(hcross _ _).1, h₀⟩
    have hk₁ : pos (.inr m) (j₁ m) ∈ circleSet a ∩ range (B.coreCurve B.kept) :=
      ⟨(hcross _ _).1, h₁⟩
    obtain ⟨hl₀, hT₀⟩ := hlev _ hk₀
    obtain ⟨hl₁, hT₁⟩ := hlev _ hk₁
    obtain ⟨hT₀, hT₀'⟩ := hT₀ _ _ _ _ T T' (H.mono fun _ => fun _ h => h.1.2)
    obtain ⟨hT₁, hT₁'⟩ := hT₁ _ _ _ _ T T' (H.mono fun _ => fun _ h => h.1.2)
    set x₀ := lev (pos (.inr m) (j₀ m))
    set x₁ := lev (pos (.inr m) (j₁ m))
    have hI₀ := hL _ hl₀
    have hI₁ := hL _ hl₁
    have hbox : Icc x₀ x₁ ×ℂ Icc (0 : ℝ) 1 ⊆ Ioo (-β) β ×ℂ Ioo (-1 : ℝ) 2 := fun w hw =>
      ⟨⟨hI₀.1.trans_le hw.1.1, hw.1.2.trans_lt hI₁.2⟩, by linarith [hw.2.1], by linarith [hw.2.2]⟩
    have hIcc : ∀ x ∈ Icc x₀ x₁, x ∈ Ioo (-β) β := fun x hx =>
      ⟨hI₀.1.trans_le hx.1, hx.2.trans_lt hI₁.2⟩
    have S : IsStraightRectangle (withCircles ha hc hac).lower (withCircles ha hc hac).upper φ
        (Ioo (-β) β ×ℂ Ioo (-1 : ℝ) 2) L x₀ x₁ B.kept B.slid :=
      ⟨hφ, hbox, hl₀, hl₁, hlt, hlow, hupp, fun x hx => (hends x (hIcc x hx)).1,
        fun x hx => (hends x (hIcc x hx)).2, B.kept_ne⟩
    set R₀ := ((Finset.univ.erase (j₀ m)).erase (j₁ m)).val.map (T ∘ pos (.inr m))
    have hpy : SymmetricProductSpace.points (e (.inr (.inl m))).1 =
        φ (x₁ : ℂ) ::ₘ φ ((x₀ : ℂ) + Complex.I) ::ₘ R₀ := by
      rw [her₀, points_mk_update_pair _ hne, Multiset.cons_swap, comp_apply, hT₁, hT₀']
    have hpy' : SymmetricProductSpace.points (e (.inr (.inr m))).1 =
        φ (x₀ : ℂ) ::ₘ φ ((x₁ : ℂ) + Complex.I) ::ₘ R₀ := by
      rw [her₁, points_mk_update_pair _ hne.symm, Finset.erase_right_comm, Multiset.cons_swap,
        comp_apply, hT₀, hT₁']
    obtain ⟨⟨ψ, hψ, hμ⟩, hpoly⟩ := FarFloer.Based.exists_rectangleClass_one S hpy hpy'
    have hoff : ∀ p ∈ K, p ∉ φ '' (Ioo x₀ x₁ ×ℂ Ioo (0 : ℝ) 1) := by
      rintro p hp ⟨w, hw, rfl⟩
      exact disjoint_left.1 B.disjoint_avoid
        (hwin (hbox ⟨Ioo_subset_Icc_self hw.1, Ioo_subset_Icc_self hw.2⟩)) hp
    exact Finger.eventually_hatMatrix_eq_one A hwit' hψ
      (fun k => indicator_of_notMem (hoff _ (hwK ⟨k, rfl⟩)) _)
      (fun p hp => indicator_of_notMem (hoff p (hQK hp)) _) hμ
      (FarFloer.Based.hasNoFlatDomainsBelow_rectangle S) (Or.inr hpoly)
  · -- no cycle across the band
    refine not_transGen_self_of_band (θ₁ := -bandAngle B η) (θ₂ := bandAngle B η) haf hbf
      H.isCurveFamily hfar hwQ H.disjoint
      (isAdmissible_withCircles ha hcore hx hwit) hθ hside hpar hpar' hwinc hκ' hinjpos
      (r := SlideArrow (hb := hcore) (hc := hc) (hab := hx) (hac := hac) e θ)
      fun i i' h => ⟨h.1, ?_⟩
    obtain ⟨f, hf, hfw, hnn⟩ := h.2
    rcases hf with ⟨x, rfl, hf⟩ | ⟨m, φ', rfl, hf⟩
    · refine ⟨f, Or.inl ⟨θ, hf, fun t ht => ?_⟩, hfw, hnn⟩
      obtain ⟨p, hp, hpθ⟩ := htopb
      obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 (hpθ.trans ht.symm)
      exact windowCount_of_mem_core P
        (mem_iUnion.2 ⟨σ B.slid, (congrFun hσ B.slid).symm ▸ hp (σ B.slid)⟩)
    · exact ⟨f, Or.inr ⟨⟨φ', hf⟩, fun t ht => hκ m t ht⟩, hfw, hnn⟩

end FloerTheory.BorderedUniqueness.Slide

end
