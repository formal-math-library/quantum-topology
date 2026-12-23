import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.Invariance.Slide.Proofs.StageSlide

/-!
# Slides of the lower circles from thin slides

As for slides of the upper circles: the second system is wound near the basepoint to have guards
with the circles before and after a slide of the first, moved off the arc and the corners of the
thin slide, and isotopies and thin slides of the first system off a guard then match the stages
(Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
Theorem 9.5).

## Main definitions

* `FloerTheory.IsThinLowerSlideMatched o f s A`: the circles before a thin slide of the first system
  off a guard are matched with one thin family.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.stageMatched_of_isSmoothHandleslide_lower`: the slide.
-/

open Set Function Topology Canon HeegaardFloer

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory

open FurtherProofs.DInvariant

open _root_.FloerAnalysis _root_.FloerAnalysis.MOV _root_.FloerAnalysis.Isotopy

open HeegaardFloer.CurveFamily

open FarFloer.Signs (SlideFrame thinFamily IsThinParam thinCorners)

variable {M : Canon.ClosedOrientedManifold 3} {A : Stage M}
  {o : _root_.Manifold.Orientation (𝓡 3) M.carrier} {f : Flavour}
  {s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier}
  {a b a' b' : Fin A.diagram.d → Circle → A.diagram.Surface}

/-- For every frame of a slide off the basepoint and a guard `Q`, and every second system off the
arc and the corners of the thin slide, some thin family of a frame with the same pants makes with
it, as first system, a pair whose stage is matched with that of the circles before the slide. -/
def IsThinLowerSlideMatched (o : _root_.Manifold.Orientation (𝓡 3) M.carrier) (f : Flavour)
    (s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier) (A : Stage M) : Prop :=
  ∀ (K : Set A.diagram.Surface) (B : SlideFrame A.diagram.Surface A.diagram.d K)
    (b : Fin A.diagram.d → Circle → A.diagram.Surface) (g : A.IsSystemPair B.coreCurve b)
    (Q : Set A.diagram.Surface), range A.diagram.w ⊆ K → Q.Finite → Q ⊆ K →
    Disjoint (B.chart '' segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft)
      (Manifold3.circleSet b) →
    Disjoint (thinCorners B) (Manifold3.circleSet b) →
    IsGuard o f s A B.coreCurve b Q →
    (∀ B', HasSamePants B B' → ∀ ν η, IsThinParam B' ν η →
      IsSystem (range A.diagram.w) (thinFamily B' ν η) ∧
      A.BoundsIn (closure A.side) (thinFamily B' ν η) ∧
      IsGuard o f s A (thinFamily B' ν η) b Q) →
    ∃ (B' : SlideFrame A.diagram.Surface A.diagram.d K) (_ : HasSamePants B B') (ν η : ℝ)
      (_ : IsThinParam B' ν η) (g' : A.IsSystemPair (thinFamily B' ν η) b),
      StageMatched f s g.stage g'.stage

/-- **Admitted pairs that differ by a slide of the first system are matched**, when isotopies and
thin slides of the first system off a guard keep matchings. -/
theorem stageMatched_of_isSmoothHandleslide_lower [ConnectedSpace M.carrier]
    (hiso : ∀ (a b a' b' : Fin A.diagram.d → Circle → A.diagram.Surface)
      (g : A.IsSystemPair a b) (g' : A.IsSystemPair a' b'),
      g.stage.IsAdmissibleFor o f s → g'.stage.IsAdmissibleFor o f s →
      IsSmoothCircleIsotopy (range A.diagram.w) a a' →
      IsSmoothCircleIsotopy (range A.diagram.w) b b' → StageMatched f s g.stage g'.stage)
    (hthin : IsThinLowerSlideMatched o f s A) (g : A.IsSystemPair a b)
    (g' : A.IsSystemPair a' b') (hg : g.stage.IsAdmissibleFor o f s)
    (hg' : g'.stage.IsAdmissibleFor o f s) (hupp : range (range ∘ b) = range (range ∘ b'))
    (hs : IsSmoothHandleslide (range A.diagram.w) a a') :
    StageMatched f s g.stage g'.stage := by
  have hside : IsSide A.side := hg.1
  obtain ⟨σ, i, j, hij, hsame, U, P, hUo, hsub, hinj, hP, hd, hPw, hPb, hABC⟩ := hs
  -- a closed neighbourhood of the basepoint off the slide
  set X : Set A.diagram.Surface := P '' Manifold3.discWithHoles 2 ∪ Manifold3.circleSet a ∪
    Manifold3.circleSet a' with hX
  have hclosed : ∀ {c : Fin A.diagram.d → Circle → A.diagram.Surface},
      IsSystem (range A.diagram.w) c → IsClosed (Manifold3.circleSet c) := fun hc =>
    isClosed_iUnion_of_finite fun k =>
      (isCompact_range (hc.isSmoothEmbedding k).contMDiff.continuous).isClosed
  have hXc : IsClosed X := (((Manifold3.isCompact_discWithHoles 2).image_of_continuousOn
    (hP.continuousOn.mono hsub)).isClosed.union (hclosed g.lower)).union (hclosed g'.lower)
  have hwX : range A.diagram.w ⊆ Xᶜ := by
    rintro x hx ((h | h) | h)
    · exact disjoint_left.1 hPw h hx
    · obtain ⟨k, hk⟩ := mem_iUnion.1 h
      exact disjoint_left.1 (g.lower.disjoint_avoid k) hk hx
    · obtain ⟨k, hk⟩ := mem_iUnion.1 h
      exact disjoint_left.1 (g'.lower.disjoint_avoid k) hk hx
  obtain ⟨O, hO, hwO, hOX⟩ := normal_exists_closure_subset (finite_range _).isClosed
    hXc.isOpen_compl hwX
  set K := closure O
  have hwK : range A.diagram.w ⊆ K := hwO.trans subset_closure
  have haK : ∀ k, Disjoint (range (a k)) K := fun k => disjoint_left.2 fun x hx hxK =>
    hOX hxK (Or.inl (Or.inr (mem_iUnion.2 ⟨k, hx⟩)))
  obtain ⟨B, π, hB, hslid, hslidRange⟩ := FarFloer.Signs.exists_slideFrame isClosed_closure
    g.lower.isSmoothEmbedding g.lower.disjoint haK
    ⟨σ, i, j, hij, hsame, U, P, hUo, hsub, hinj, hP, hd,
      disjoint_left.2 fun x hx hxK => hOX hxK (Or.inl (Or.inl hx)), hPb, hABC⟩
  -- the second system, wound and moved off the arc
  obtain ⟨b₁, Q, hb₁, hib₁, hQf, hQO, hQ⟩ := exists_isGuard_winding hside f o s
    (finite_range A.diagram.w) subset_rfl g.upper g.upper_bounds
    (α := fun k : Bool => if k then a' else a)
    (fun k => by cases k <;> simp [g.lower, g'.lower])
    (fun k => by cases k <;> simp [g.lower_bounds, g'.lower_bounds]) hO hwO
    (fun k => disjoint_left.2 fun x hx hxc => hOX (subset_closure hx) (by
      cases k
      · exact Or.inl (Or.inr (by simpa using hxc))
      · exact Or.inr (by simpa using hxc)))
  have hQa : IsGuard o f s A a b₁ Q := by simpa using (hQ false).2
  have hQa' : IsGuard o f s A a' b₁ Q := by simpa using (hQ true).2
  have hQK : Q ⊆ K := hQO.trans subset_closure
  obtain ⟨b₂, hb₂, hib₂, hcross, harc, hcorners⟩ := exists_isotopic_off_arc B hQf hQK hwK
    (isSystem_union hb₁ (disjoint_union_right.1 hQa.1).2)
  have hib : IsSmoothCircleIsotopy (range A.diagram.w) b b₂ :=
    isSmoothCircleIsotopy_trans hib₁ (isSmoothCircleIsotopy_mono hib₂ subset_union_left)
  have hb₂B : A.BoundsIn A.sideᶜ b₂ :=
    g.upper_bounds.of_isotopy (fun x _ => (A.map_mem x).2) hib
  -- the circles before the slide
  have hcr : range (range ∘ B.coreCurve) = range (range ∘ a) := by
    rw [hB, ← comp_assoc, π.surjective.range_comp]
  have hcset : Manifold3.circleSet B.coreCurve = Manifold3.circleSet a := by
    rw [hB]
    exact π.surjective.iUnion_comp fun k => range (a k)
  have hcore : IsSystem (range A.diagram.w) B.coreCurve :=
    ⟨B.isSmoothEmbedding_coreCurve,
      fun k l h => by rw [hB]; exact g.lower.disjoint (π.injective.ne h),
      fun k => by rw [hB]; exact g.lower.disjoint_avoid _, by
        show IsPreconnected (Manifold3.circleSet B.coreCurve)ᶜ
        rw [hcset]; exact g.lower.isPreconnected_compl⟩
  have gcore : A.IsSystemPair B.coreCurve b₂ :=
    ⟨rfl, hcore, hb₂, crosses_symm hcross, fun k => by rw [hB]; exact g.lower_bounds _, hb₂B⟩
  have hQcore : IsGuard o f s A B.coreCurve b₂ Q := (hQa.move hQf hib₂).congr hcset rfl
  -- the thin families
  have hwQK : range A.diagram.w ∪ Q ⊆ K := union_subset hwK hQK
  have hthinIso : ∀ B', HasSamePants B B' → ∀ ν η, IsThinParam B' ν η →
      IsSmoothCircleIsotopy (range A.diagram.w ∪ Q) a' (thinFamily B' ν η) := fun B' hB' ν η H =>
    isSmoothCircleIsotopy_mono
      (FarFloer.Signs.isSmoothCircleIsotopy_thinFamily H
        (by rw [hB'.slid, hB'.shape, hB'.chart]; exact hslid)
        (fun l hl => by
          rw [hslidRange l (hB'.slid ▸ hl), ← B.range_coreCurve, ← B'.range_coreCurve,
            hB'.coreCurve])) hwQK
  have hthinFam : ∀ B', HasSamePants B B' → ∀ ν η, IsThinParam B' ν η →
      IsSystem (range A.diagram.w) (thinFamily B' ν η) ∧
      A.BoundsIn (closure A.side) (thinFamily B' ν η) ∧
      IsGuard o f s A (thinFamily B' ν η) b₂ Q :=
    fun B' hB' ν η H =>
      ⟨isSystem_of_isotopy ((finite_range _).union hQf).isClosed subset_union_left g'.lower
        (hthinIso B' hB' ν η H)
        (fun k => ((FarFloer.Signs.thinFamilyAt_spec H (right_mem_Icc.2 zero_le_one)).1 k).1)
        (FarFloer.Signs.thinFamilyAt_spec H (right_mem_Icc.2 zero_le_one)).2,
      g'.lower_bounds.of_isotopy (fun x _ => (A.map_mem x).1) (hthinIso B' hB' ν η H),
      (hQa'.move hQf hib₂).moveLower hQf hb₂ (hthinIso B' hB' ν η H)⟩
  obtain ⟨B', hB', ν, η, H, gthin, hmid⟩ :=
    hthin K B b₂ gcore Q hwK hQf hQK harc hcorners hQcore hthinFam
  have hcore' := hQcore.isAdmissibleFor gcore hside
  have hthin' := (hthinFam B' hB' ν η H).2.2.isAdmissibleFor gthin hside
  -- the three steps
  have h₁ : StageMatched f s g.stage gcore.stage :=
    hiso _ _ _ _ g gcore hg hcore' (g.lower.isSmoothCircleIsotopy hcr) hib
  have h₃ : StageMatched f s gthin.stage g'.stage :=
    hiso _ _ _ _ gthin g' hthin' hg'
      (isSmoothCircleIsotopy_symm
        (isSmoothCircleIsotopy_mono (hthinIso B' hB' ν η H) subset_union_left))
      (isSmoothCircleIsotopy_trans (isSmoothCircleIsotopy_symm hib)
        (g.upper.isSmoothCircleIsotopy hupp.symm))
  exact h₁.trans hside hside (hmid.trans hside hside h₃)

end FurtherProofs.DInvariant.FloerTheory

end
