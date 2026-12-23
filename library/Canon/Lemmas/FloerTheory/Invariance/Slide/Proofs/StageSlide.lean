/-
Slides between admitted pairs from thin slides off a guard.
-/
import Canon.Lemmas.FloerApplications.Signs.Slide.FrameExists
import Canon.Lemmas.FloerApplications.Signs.Slide.SlideFarData
import Canon.Lemmas.FloerApplications.Signs.Slide.Squeeze
import Canon.Lemmas.FloerApplications.Signs.Slide.ThinCore
import Canon.Lemmas.FloerApplications.Signs.Slide.ThinFamily
import Canon.Lemmas.FloerTheory.HFInvariance.Isotopy.Proofs.GuardedMoves
import Canon.Lemmas.FloerTheory.HFInvariance.Isotopy.Proofs.LowerMoves
import Canon.Lemmas.FloerTheory.HFInvariance.Isotopy.Proofs.StageMatched

/-!
# Slides from thin slides

A slide of the second system of an admitted pair has a frame that avoids a neighbourhood of the
basepoint.  The first system, wound in this neighbourhood to have guards with the circles before
and after the slide, moves off the arc and the corners of the thin slide and keeps the guards, so
that every pair with a thin family is admitted.  So a transitive relation of stages holds
of admitted pairs that differ by a slide as soon as it holds across isotopies and across thin slides
off a guard (Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed
three-manifolds*, Theorem 9.5).

## Main definitions

* `FloerTheory.HasSamePants B B'`: frames that differ in the width of their bands.
* `FloerTheory.IsGuardedSlideInvariant o f s A R`: the relation holds across thin slides off a guard.

## Main results

* `FloerTheory.exists_isotopic_off_arc`: the first system off the arc.
* `FloerTheory.rel_of_isSmoothHandleslide`: the slide.
* `FloerTheory.stageMatched_of_isSmoothHandleslide`: the slide for matched stages.
-/

open Set Function Topology Canon HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory

open FloerAnalysis FloerAnalysis.MOV FloerAnalysis.Isotopy
open HeegaardFloer.CurveFamily
open FarFloer.Signs (SlideFrame thinFamily IsThinParam thinCorners)

variable {M : Canon.ClosedOrientedManifold 3} {A : Stage M}
  {o : _root_.Manifold.Orientation (𝓡 3) M.carrier} {f : Flavour}
  {s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier}
  {a b a' b' : Fin A.diagram.d → Circle → A.diagram.Surface} {K : Set A.diagram.Surface}

/-- The frames have the same pants and circles before the slide, as a frame and one with narrower
bands do. -/
structure HasSamePants {d : ℕ} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {K : Set S} (B B' : SlideFrame S d K) : Prop where
  kept : B'.kept = B.kept
  slid : B'.slid = B.slid
  shape : B'.shape = B.shape
  chart : B'.chart = B.chart
  coreCurve : B'.coreCurve = B.coreCurve

/-- `R` holds across thin slides off a guard: for every frame of a slide off the basepoint and a
guard `Q`, and every first system off the arc and the corners of the thin slide, some thin family of
a frame with the same pants makes with it a pair whose stage is related to that of the circles
before the slide. -/
def IsGuardedSlideInvariant (o : _root_.Manifold.Orientation (𝓡 3) M.carrier) (f : Flavour)
    (s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier) (A : Stage M)
    (R : Stage M → Stage M → Prop) : Prop :=
  ∀ (K : Set A.diagram.Surface) (B : SlideFrame A.diagram.Surface A.diagram.d K)
    (a : Fin A.diagram.d → Circle → A.diagram.Surface) (g : A.IsSystemPair a B.coreCurve)
    (Q : Set A.diagram.Surface), range A.diagram.w ⊆ K → Q.Finite → Q ⊆ K →
    Disjoint (B.chart '' segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft)
      (Manifold3.circleSet a) →
    Disjoint (thinCorners B) (Manifold3.circleSet a) →
    IsGuard o f s A a B.coreCurve Q →
    (∀ B', HasSamePants B B' → ∀ ν η, IsThinParam B' ν η →
      SystemsJoined (range A.diagram.w) B.coreCurve (thinFamily B' ν η)) →
    (∀ B', HasSamePants B B' → ∀ ν η, IsThinParam B' ν η →
      IsSystem (range A.diagram.w) (thinFamily B' ν η) ∧
      A.BoundsIn A.sideᶜ (thinFamily B' ν η) ∧ IsGuard o f s A a (thinFamily B' ν η) Q) →
    ∃ (B' : SlideFrame A.diagram.Surface A.diagram.d K) (_ : HasSamePants B B') (ν η : ℝ)
      (_ : IsThinParam B' ν η) (g' : A.IsSystemPair a (thinFamily B' ν η)), R g.stage g'.stage

/-- **A first system off the arc.**  It moves, off the basepoint and finitely many points of the
avoided set, to one that crosses the circles before the slide and misses the arc and the corners
of the thin slide. -/
theorem exists_isotopic_off_arc (B : SlideFrame A.diagram.Surface A.diagram.d K)
    {Q : Set A.diagram.Surface} (hQf : Q.Finite) (hQK : Q ⊆ K) (hwK : range A.diagram.w ⊆ K)
    (ha : IsSystem (range A.diagram.w ∪ Q) a) :
    ∃ a', IsSystem (range A.diagram.w) a' ∧
      IsSmoothCircleIsotopy (range A.diagram.w ∪ Q) a a' ∧ Crosses a' B.coreCurve ∧
      Disjoint (B.chart '' segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft)
        (Manifold3.circleSet a') ∧
      Disjoint (thinCorners B) (Manifold3.circleSet a') := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ A.diagram.Surface :=
    HeegaardFloer.SmoothEmbedding.isManifold_real _
  set Z : Set A.diagram.Surface := range A.diagram.w ∪ Q
  have hZ : IsClosed Z := ((finite_range _).union hQf).isClosed
  obtain ⟨F, hF⟩ := exists_cutFamily_of_circles ha.isSmoothEmbedding ha.disjoint
  have hFu : F.union = Manifold3.circleSet a := iUnion_congr hF
  obtain ⟨V, W, Φ, -, hsegV, hVW, hVc, hWN, hdisV⟩ :=
    FarFloer.Signs.exists_ambientIsotopy_off_segment B.isDisc B.isOpen_window
      (FarFloer.Signs.segment_subset_window B) B.window_subset (hFu ▸ F.isClosed_union)
      (hFu ▸ F.dense_compl_union)
  have hfix : ∀ t, ∀ x ∈ Z, Φ.map t x = x := fun t x hx =>
    Φ.map_eq_self t x fun hxW =>
      disjoint_left.1 B.disjoint_avoid (image_mono hWN hxW) (union_subset hwK hQK hx)
  set a₁ : Fin A.diagram.d → Circle → A.diagram.Surface := fun i u => Φ.map 1 (a i u) with ha₁
  have hdis₁ : ∀ t : ℝ, Pairwise fun i j => Disjoint (range fun u => Φ.map t (a i u))
      (range fun u => Φ.map t (a j u)) := fun t i j hij => by
    simp only [range_comp' (Φ.map t)]
    exact disjoint_image_of_injective (Φ.map t).injective (ha.disjoint hij)
  have hiso₁ : IsSmoothCircleIsotopy Z a a₁ := by
    refine ⟨fun i p => Φ.map p.1 (a i p.2), fun i => Φ.contMDiff_map.comp
      (contMDiff_fst.prodMk ((ha.isSmoothEmbedding i).contMDiff.comp contMDiff_snd)),
      congrArg range (funext fun i => by simp [Φ.map_zero, Function.comp_apply]), rfl,
      fun t _ => ⟨fun i => ⟨(ha.isSmoothEmbedding i).diffeomorph_comp (Φ.map t),
        disjoint_left.2 ?_⟩, hdis₁ t⟩⟩
    rintro _ ⟨u, rfl⟩ hP
    have := (Φ.map t).injective (hfix t _ hP)
    exact disjoint_left.1 (ha.disjoint_avoid i) (mem_range_self u) (this ▸ hP)
  -- general position off the arc
  have hZ' : IsClosed (Z ∪ B.chart '' closure V) := hZ.union (hVc.image_of_continuousOn
    (B.isDisc.contMDiffOn.continuousOn.mono ((hVW.trans hWN).trans B.window_subset))).isClosed
  have himg : Manifold3.circleSet a₁ = Φ.map 1 '' Manifold3.circleSet a := by
    simp only [Manifold3.circleSet, image_iUnion, ha₁, range_comp' (Φ.map 1)]
  have ha₁Z : ∀ i, Disjoint (range (a₁ i)) (Z ∪ B.chart '' closure V) := fun i => by
    refine ((disjoint_union_left.2 ⟨disjoint_of_isotopy hiso₁, ?_⟩).mono_right
      (subset_iUnion (fun i => range (a₁ i)) i)).symm
    rw [himg]
    exact hdisV
  -- the corners are read as constant curves
  have : Finite (thinCorners B) := FarFloer.Signs.finite_thinCorners.to_subtype
  obtain ⟨a₂, -, hemb, hdis, -, hiso₂, hcr, -, -, -, -⟩ := exists_transverse_translate
    (fun i => (ha.isSmoothEmbedding i).diffeomorph_comp (Φ.map 1)) (hdis₁ 1) hZ' ha₁Z
    (b := Sum.elim B.coreCurve fun p : thinCorners B => fun _ => p.1) fun j => by
      rcases j with j | p
      exacts [(B.isSmoothEmbedding_coreCurve j).contMDiff, contMDiff_const]
  have hiso := isSmoothCircleIsotopy_trans hiso₁
    (isSmoothCircleIsotopy_mono hiso₂ subset_union_left)
  refine ⟨a₂, isSystem_of_isotopy hZ subset_union_left (ha.mono subset_union_left) hiso hemb hdis,
    hiso, fun i j => hcr i (.inl j),
    (disjoint_of_isotopy hiso₂).mono_left
      ((image_mono (hsegV.trans subset_closure)).trans subset_union_right),
    disjoint_left.2 fun p hp hpa => ?_⟩
  obtain ⟨i, u, hu⟩ := mem_iUnion.1 hpa
  exact hcr i (.inr ⟨p, hp⟩) u 1 hu (by simp [HeegaardFloer.velocity, deriv_const])

/-- **A relation of stages holds of admitted pairs that differ by a slide of the second system**,
when it is transitive and holds across isotopies and thin slides off a guard. -/
theorem rel_of_isSmoothHandleslide [ConnectedSpace M.carrier] {R : Stage M → Stage M → Prop}
    (htrans : ∀ {A B C : Stage M}, IsSide A.side → IsSide C.side → R A B → R B C → R A C)
    (hiso : ∀ (a b a' b' : Fin A.diagram.d → Circle → A.diagram.Surface)
      (g : A.IsSystemPair a b) (g' : A.IsSystemPair a' b'),
      g.stage.IsAdmissibleFor o f s → g'.stage.IsAdmissibleFor o f s →
      IsSmoothCircleIsotopy (range A.diagram.w) a a' →
      IsSmoothCircleIsotopy (range A.diagram.w) b b' → R g.stage g'.stage)
    (hthin : IsGuardedSlideInvariant o f s A R) (g : A.IsSystemPair a b)
    (g' : A.IsSystemPair a' b') (hg : g.stage.IsAdmissibleFor o f s)
    (hg' : g'.stage.IsAdmissibleFor o f s) (hlow : range (range ∘ a) = range (range ∘ a'))
    (hs : IsSmoothHandleslide (range A.diagram.w) b b') : R g.stage g'.stage := by
  have hside : IsSide A.side := hg.1
  obtain ⟨σ, i, j, hij, hsame, U, P, hUo, hsub, hinj, hP, hd, hPw, hPb, hABC⟩ := id hs
  -- a closed neighbourhood of the basepoint off the slide
  set X : Set A.diagram.Surface := P '' Manifold3.discWithHoles 2 ∪ Manifold3.circleSet b ∪
    Manifold3.circleSet b' with hX
  have hclosed : ∀ {c : Fin A.diagram.d → Circle → A.diagram.Surface},
      IsSystem (range A.diagram.w) c → IsClosed (Manifold3.circleSet c) := fun hc =>
    isClosed_iUnion_of_finite fun k =>
      (isCompact_range (hc.isSmoothEmbedding k).contMDiff.continuous).isClosed
  have hXc : IsClosed X := (((Manifold3.isCompact_discWithHoles 2).image_of_continuousOn
    (hP.continuousOn.mono hsub)).isClosed.union (hclosed g.upper)).union (hclosed g'.upper)
  have hwX : range A.diagram.w ⊆ Xᶜ := by
    rintro x hx ((h | h) | h)
    · exact disjoint_left.1 hPw h hx
    · obtain ⟨k, hk⟩ := mem_iUnion.1 h
      exact disjoint_left.1 (g.upper.disjoint_avoid k) hk hx
    · obtain ⟨k, hk⟩ := mem_iUnion.1 h
      exact disjoint_left.1 (g'.upper.disjoint_avoid k) hk hx
  obtain ⟨O, hO, hwO, hOX⟩ := normal_exists_closure_subset (finite_range _).isClosed
    hXc.isOpen_compl hwX
  set K := closure O
  have hwK : range A.diagram.w ⊆ K := hwO.trans subset_closure
  have hbK : ∀ k, Disjoint (range (b k)) K := fun k => disjoint_left.2 fun x hx hxK =>
    hOX hxK (Or.inl (Or.inr (mem_iUnion.2 ⟨k, hx⟩)))
  obtain ⟨B, π, hB, hslid, hupper⟩ := FarFloer.Signs.exists_slideFrame isClosed_closure
    g.upper.isSmoothEmbedding g.upper.disjoint hbK
    ⟨σ, i, j, hij, hsame, U, P, hUo, hsub, hinj, hP, hd,
      disjoint_left.2 fun x hx hxK => hOX hxK (Or.inl (Or.inl hx)), hPb, hABC⟩
  -- the first system, wound and moved off the arc
  obtain ⟨a₁, Q, ha₁, hia₁, hQf, hQO, hQ⟩ := exists_isGuard_winding_lower hside f o s
    (finite_range A.diagram.w) subset_rfl g.lower g.lower_bounds
    (β := fun k : Bool => if k then b' else b)
    (fun k => by cases k <;> simp [g.upper, g'.upper])
    (fun k => by cases k <;> simp [g.upper_bounds, g'.upper_bounds]) hO hwO
    (fun k => disjoint_left.2 fun x hx hxc => hOX (subset_closure hx) (by
      cases k
      · exact Or.inl (Or.inr (by simpa using hxc))
      · exact Or.inr (by simpa using hxc)))
  have hQb : IsGuard o f s A a₁ b Q := by simpa using (hQ false).2
  have hQb' : IsGuard o f s A a₁ b' Q := by simpa using (hQ true).2
  have hQK : Q ⊆ K := hQO.trans subset_closure
  obtain ⟨a₂, ha₂, hia₂, hcross, harc, hcorners⟩ := exists_isotopic_off_arc B hQf hQK hwK
    (isSystem_union ha₁ (disjoint_union_right.1 hQb.1).1)
  have hia : IsSmoothCircleIsotopy (range A.diagram.w) a a₂ :=
    isSmoothCircleIsotopy_trans hia₁ (isSmoothCircleIsotopy_mono hia₂ subset_union_left)
  have ha₂B : A.BoundsIn (closure A.side) a₂ :=
    g.lower_bounds.of_isotopy (fun x _ => (A.map_mem x).1) hia
  -- the circles before the slide
  have hcr : range (range ∘ B.coreCurve) = range (range ∘ b) := by
    rw [hB, ← comp_assoc, π.surjective.range_comp]
  have hcset : Manifold3.circleSet B.coreCurve = Manifold3.circleSet b := by
    rw [hB]
    exact π.surjective.iUnion_comp fun k => range (b k)
  have hcore : IsSystem (range A.diagram.w) B.coreCurve :=
    ⟨B.isSmoothEmbedding_coreCurve,
      fun k l h => by rw [hB]; exact g.upper.disjoint (π.injective.ne h),
      fun k => by rw [hB]; exact g.upper.disjoint_avoid _, by
        show IsPreconnected (Manifold3.circleSet B.coreCurve)ᶜ
        rw [hcset]; exact g.upper.isPreconnected_compl⟩
  have gcore : A.IsSystemPair a₂ B.coreCurve :=
    ⟨rfl, ha₂, hcore, hcross, ha₂B, fun k => by rw [hB]; exact g.upper_bounds _⟩
  have hQcore : IsGuard o f s A a₂ B.coreCurve Q :=
    (hQb.moveLower hQf g.upper hia₂).congr rfl hcset
  -- the thin families
  have hwQK : range A.diagram.w ∪ Q ⊆ K := union_subset hwK hQK
  have hthinIso : ∀ B', HasSamePants B B' → ∀ ν η, IsThinParam B' ν η →
      IsSmoothCircleIsotopy (range A.diagram.w ∪ Q) b' (thinFamily B' ν η) := fun B' hB' ν η H =>
    isSmoothCircleIsotopy_mono
      (FarFloer.Signs.isSmoothCircleIsotopy_thinFamily H
        (by rw [hB'.slid, hB'.shape, hB'.chart]; exact hslid)
        (fun l hl => by
          rw [hupper l (hB'.slid ▸ hl), ← B.range_coreCurve, ← B'.range_coreCurve,
            hB'.coreCurve])) hwQK
  have hthinFam : ∀ B', HasSamePants B B' → ∀ ν η, IsThinParam B' ν η →
      IsSystem (range A.diagram.w) (thinFamily B' ν η) ∧
      A.BoundsIn A.sideᶜ (thinFamily B' ν η) ∧ IsGuard o f s A a₂ (thinFamily B' ν η) Q :=
    fun B' hB' ν η H =>
      ⟨isSystem_of_isotopy ((finite_range _).union hQf).isClosed subset_union_left g'.upper
        (hthinIso B' hB' ν η H)
        (fun k => ((FarFloer.Signs.thinFamilyAt_spec H (right_mem_Icc.2 zero_le_one)).1 k).1)
        (FarFloer.Signs.thinFamilyAt_spec H (right_mem_Icc.2 zero_le_one)).2,
      g'.upper_bounds.of_isotopy (fun x _ => (A.map_mem x).2) (hthinIso B' hB' ν η H),
      (hQb'.moveLower hQf g'.upper hia₂).move hQf (hthinIso B' hB' ν η H)⟩
  have hjoin : ∀ B', HasSamePants B B' → ∀ ν η, IsThinParam B' ν η →
      SystemsJoined (range A.diagram.w) B.coreCurve (thinFamily B' ν η) := fun B' hB' ν η H =>
    ((Relation.ReflTransGen.single ⟨hcore, g.upper,
      .inl (hcore.isSmoothCircleIsotopy hcr.symm)⟩).tail ⟨g.upper, g'.upper, .inr hs⟩).tail
        ⟨g'.upper, (hthinFam B' hB' ν η H).1,
          .inl (isSmoothCircleIsotopy_mono (hthinIso B' hB' ν η H) subset_union_left)⟩
  obtain ⟨B', hB', ν, η, H, gthin, hmid⟩ :=
    hthin K B a₂ gcore Q hwK hQf hQK harc hcorners hQcore hjoin hthinFam
  have hcore' := hQcore.isAdmissibleFor gcore hside
  have hthin' := (hthinFam B' hB' ν η H).2.2.isAdmissibleFor gthin hside
  -- the three steps
  have h₁ : R g.stage gcore.stage :=
    hiso _ _ _ _ g gcore hg hcore' hia (g.upper.isSmoothCircleIsotopy hcr)
  have h₃ : R gthin.stage g'.stage :=
    hiso _ _ _ _ gthin g' hthin' hg'
      (isSmoothCircleIsotopy_trans (isSmoothCircleIsotopy_symm hia)
        (g.lower.isSmoothCircleIsotopy hlow.symm))
      (isSmoothCircleIsotopy_symm
        (isSmoothCircleIsotopy_mono (hthinIso B' hB' ν η H) subset_union_left))
  exact htrans hside hside h₁ (htrans hside hside hmid h₃)

/-- **Admitted pairs that differ by a slide of the second system are matched**, when isotopies
and thin slides off a guard keep matchings. -/
theorem stageMatched_of_isSmoothHandleslide [ConnectedSpace M.carrier]
    (hiso : ∀ (a b a' b' : Fin A.diagram.d → Circle → A.diagram.Surface)
      (g : A.IsSystemPair a b) (g' : A.IsSystemPair a' b'),
      g.stage.IsAdmissibleFor o f s → g'.stage.IsAdmissibleFor o f s →
      IsSmoothCircleIsotopy (range A.diagram.w) a a' →
      IsSmoothCircleIsotopy (range A.diagram.w) b b' → StageMatched f s g.stage g'.stage)
    (hthin : IsGuardedSlideInvariant o f s A (StageMatched f s)) (g : A.IsSystemPair a b)
    (g' : A.IsSystemPair a' b') (hg : g.stage.IsAdmissibleFor o f s)
    (hg' : g'.stage.IsAdmissibleFor o f s) (hlow : range (range ∘ a) = range (range ∘ a'))
    (hs : IsSmoothHandleslide (range A.diagram.w) b b') : StageMatched f s g.stage g'.stage :=
  rel_of_isSmoothHandleslide StageMatched.trans hiso hthin g g' hg hg' hlow hs

end FloerTheory

end
