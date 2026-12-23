/-
Isotopies and slides keep a degree on labelled generators.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Invariant.Proofs.Steps
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.PlusHandleslide

/-!
# Graded equivalence on labels along isotopies and slides

A label of the tuples of every two systems on a pointed surface is graded when on each pair of
systems its tuples are a graded set.  Witnessed moves, isotopies, isotopies carried by a
biholomorphism and slides of either system then give graded equivalence on a graded label that
short steps and slide models keep.

## Main definitions

* `FloerTheory.AbsoluteGrading.IsGradedLabel D L`: the label is graded on every pair of systems.

## Main results

* `FloerTheory.AbsoluteGrading.IsGradedLabel.areDegreeKeptEquivalentOn_of_isIsotopic`: isotopies.
* `FloerTheory.AbsoluteGrading.IsGradedLabel.areDegreeKeptEquivalentOn_of_upperSlide`,
  `FloerTheory.AbsoluteGrading.IsGradedLabel.areDegreeKeptEquivalentOn_of_lowerSlide`: slides.
-/

open Set Function Filter Topology Manifold3 HeegaardFloer FloerAnalysis
open FloerAnalysis.FlavourLevels FloerAnalysis.Isotopy
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerTheory.AbsoluteGrading

/-- On every pair of systems the tuples of the label are a graded set. -/
def IsGradedLabel (D : PointedDiagram)
    (L : (Fin D.d → Circle → D.Surface) → (Fin D.d → Circle → D.Surface) →
      Set (SymmetricProductSpace D.Surface D.d)) : Prop :=
  ∀ {a c} (ha : IsDiagramFamily D a) (hc : IsDiagramFamily D c) (hx : CurveFamily.Crosses a c),
    IsGradedSet (withCircles ha hc hx) (Subtype.val ⁻¹' L a c)

variable {δ : PointedDegree}

/-- A graded label serves every diagram on the pointed surface. -/
theorem IsGradedLabel.onSurface {D : PointedDiagram}
    {L : (Fin D.d → Circle → D.Surface) → (Fin D.d → Circle → D.Surface) →
      Set (SymmetricProductSpace D.Surface D.d)}
    (hL : IsGradedLabel D L) {a c : Fin D.d → Circle → D.Surface} (ha : IsDiagramFamily D a)
    (hc : IsDiagramFamily D c) (hx : CurveFamily.Crosses a c) :
    IsGradedLabel (withCircles ha hc hx) L :=
  fun {_ _} hs ht hst => hL ⟨hs.1, hs.2, hs.3, hs.4⟩ ⟨ht.1, ht.2, ht.3, ht.4⟩ hst

/-- A graded label read with the two systems interchanged is one. -/
theorem IsGradedLabel.swap {D : PointedDiagram}
    {L : (Fin D.d → Circle → D.Surface) → (Fin D.d → Circle → D.Surface) →
      Set (SymmetricProductSpace D.Surface D.d)}
    (hL : IsGradedLabel D L) : IsGradedLabel D fun a c => L c a :=
  fun {_ _} ha hc hx => (hL hc ha (crosses_swap hx)).dual

variable (hδ : IsMoveDegree δ)
  (htri : ∀ (M : MultiDiagram 4) (Δ : MultiAnalyticData M) (u : Finset M.Surface),
    M.IsAdmissible → (∀ p ∈ u, p ∉ ⋃ i, ⋃ c, range (M.curve i c)) →
    (∀ φ, M.IsMultiPeriodicDomain φ → ∑ p ∈ u, φ p = 0) →
    Δ.HoldsForGenericPaths fun J =>
      Δ.HoldsForGenericTriangleFamilies J fun K _ => HS.TriangleFacts M u J K)
  (hbands : ∀ (D : PointedDiagram) (z : Finset D.Surface) (Q : Set D.Surface)
    (G : Fin D.d → ℝ × ℝ → D.Surface) (r φ η₀ : ℝ), 0 < r → r < 1 → 0 < η₀ →
    Real.sin φ ≠ 0 → (∀ p ∈ z, p ∉ circleSet D.lower) →
    ∀ h : ∀ η ∈ Ioo 0 η₀, IsBandModel D (z : Set D.Surface) Q G
        ![0, (r, 0), (η * Real.cos φ, -(η * Real.sin φ))],
      ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ hη : η ∈ Ioo 0 η₀, BandComputations (h η hη))
  (hends : HasLevelEnds)

include hδ htri hbands hends in
/-- **One system moves**: graded tuples chosen for each upper system, closed under classes and
respected by short steps, are graded equivalent at the two ends of a witnessed move. -/
theorem areDegreeKeptEquivalentOn_of_witnessedMove {D : PointedDiagram} (hk : D.k = 1)
    {ℓ : (Fin D.d → Circle → D.Surface) → Set (SymmetricProductSpace D.Surface D.d)}
    (hclosed : ∀ s (hs : IsDiagramFamily D s) (hx : CurveFamily.Crosses D.lower s),
      IsClassClosed (withCircles (isDiagramFamily_lower D) hs hx) (Subtype.val ⁻¹' ℓ s))
    (hgr : ∀ s (hs : IsDiagramFamily D s) (hx : CurveFamily.Crosses D.lower s),
      IsGradedSet (withCircles (isDiagramFamily_lower D) hs hx) (Subtype.val ⁻¹' ℓ s))
    (hrange : ∀ s s', range (range ∘ s') = range (range ∘ s) → ℓ s' = ℓ s)
    (hresp : ∀ s s', IsDiagramFamily D s → IsDiagramFamily D s' →
      CurveFamily.Crosses D.lower s → CurveFamily.Crosses D.lower s' →
        RespectsSteps D D.lower s s' (ℓ s) (ℓ s'))
    {c c' : Fin D.d → Circle → D.Surface} (hc : IsDiagramFamily D c) (hc' : IsDiagramFamily D c')
    (hx : CurveFamily.Crosses D.lower c) (hx' : CurveFamily.Crosses D.lower c')
    (h : IsWitnessedMove D (↑(∅ : Finset D.Surface)) D.lower c c') :
    AreDegreeKeptEquivalentOn δ (withCircles (isDiagramFamily_lower D) hc hx) (Subtype.val ⁻¹' ℓ c)
      (withCircles (isDiagramFamily_lower D) hc' hx') (Subtype.val ⁻¹' ℓ c') := by
  refine rel_of_witnessedMove (T := fun c₀ c₁ => ∀ (h₀ : IsDiagramFamily D c₀)
      (x₀ : CurveFamily.Crosses D.lower c₀) (h₁ : IsDiagramFamily D c₁)
      (x₁ : CurveFamily.Crosses D.lower c₁),
      AreDegreeKeptEquivalentOn δ (withCircles (isDiagramFamily_lower D) h₀ x₀)
        (Subtype.val ⁻¹' ℓ c₀) (withCircles (isDiagramFamily_lower D) h₁ x₁)
        (Subtype.val ⁻¹' ℓ c₁))
    (fun c₀ c₁ _ _ _ _ hw _ hr h₀ x₀ h₁ x₁ => ?_)
    (fun c₀ c₁ c₂ hm xm h₀₁ h₁₂ h₀ x₀ h₂ x₂ =>
      (h₀₁ h₀ x₀ hm xm).trans (by simpa using hk.symm ▸ Nat.one_pos) (h₁₂ hm xm h₂ x₂))
    (fun Q c₀ c₁ G _ _ _ _ hQ hw hG e₀ e₁ hoff h₀ x₀ h₁ x₁ =>
      areDegreeKeptEquivalentOn_of_step hδ htri hbands hends hk h₀ h₁ x₀ x₁ hQ hw hG e₀ e₁ hoff
        (hclosed c₀ h₀ x₀) (hclosed c₁ h₁ x₁) (hgr c₀ h₀ x₀) (hgr c₁ h₁ x₁)
        (hresp c₀ c₁ h₀ h₁ x₀ x₁) (hresp c₁ c₀ h₁ h₀ x₁ x₀))
    hc hc' hx hx' h hc hx hc' hx'
  obtain ⟨Q, -, hw⟩ := hw
  have hadm := isAdmissible_withCircles (isDiagramFamily_lower D) h₀ x₀ hw
  have hcl := hclosed c₁ h₁ x₁
  rw [hrange c₀ c₁ hr] at hcl ⊢
  exact (areDegreeKeptEquivalentOn_of_range_eq hδ (isDiagramFamily_lower D)
    (isDiagramFamily_lower D) h₀ h₁ x₀ x₁ rfl hr hk hadm
    (Transport.isAdmissible_map (D := withCircles (isDiagramFamily_lower D) h₀ x₀)
      (D' := withCircles (isDiagramFamily_lower D) h₁ x₁)
      (σ := Diffeomorph.refl 𝓘(ℂ) D.Surface ∞) rfl hr.symm (image_id _) hadm)
    (hclosed c₀ h₀ x₀) hcl (hgr c₀ h₀ x₀)).1

include hδ htri hbands hends in
/-- **Isotopic admissible diagrams on one surface are graded equivalent on a graded label** that
short steps keep. -/
theorem IsGradedLabel.areDegreeKeptEquivalentOn_of_isotopy {D : PointedDiagram} (hk : D.k = 1)
    (hD : D.IsAdmissible)
    {L : (Fin D.d → Circle → D.Surface) → (Fin D.d → Circle → D.Surface) →
      Set (SymmetricProductSpace D.Surface D.d)}
    (hgr : IsGradedLabel D L) (hL : IsStepLabel D L) {a₁ c₁ : Fin D.d → Circle → D.Surface}
    (ha₁ : IsDiagramFamily D a₁) (hc₁ : IsDiagramFamily D c₁) (hx₁ : CurveFamily.Crosses a₁ c₁)
    (hD₁ : (withCircles ha₁ hc₁ hx₁).IsAdmissible)
    (Ha : IsSmoothCircleIsotopy (range D.w) D.lower a₁)
    (Hc : IsSmoothCircleIsotopy (range D.w) D.upper c₁) :
    AreDegreeKeptEquivalentOn δ D (Subtype.val ⁻¹' L D.lower D.upper) (withCircles ha₁ hc₁ hx₁)
      (Subtype.val ⁻¹' L a₁ c₁) := by
  obtain ⟨a', c', ha', hc', hx₁', hx₂, hx₃, M₁, M₂, M₃, M₄⟩ :=
    exists_witnessed_segments hD (↑(∅ : Finset D.Surface) : Set D.Surface).toFinite (by simp)
      ha₁ hc₁ hx₁ hD₁ (by simpa using Ha) (by simpa using Hc)
  have hpos : 0 < D.k := hk ▸ Nat.one_pos
  -- a move of the second system, and one of the first
  have up : ∀ {a s t : Fin D.d → Circle → D.Surface} (ha : IsDiagramFamily D a)
      (hs : IsDiagramFamily D s) (ht : IsDiagramFamily D t) (xs : CurveFamily.Crosses a s)
      (xt : CurveFamily.Crosses a t), IsWitnessedMove D (↑(∅ : Finset D.Surface)) a s t →
      AreDegreeKeptEquivalentOn δ (withCircles ha hs xs) (Subtype.val ⁻¹' L a s)
        (withCircles ha ht xt) (Subtype.val ⁻¹' L a t) := fun {a s t} ha hs ht xs xt hm =>
    areDegreeKeptEquivalentOn_of_witnessedMove hδ htri hbands hends (D := withCircles ha hs xs) hk
      (ℓ := fun r => L a r) (fun r hr hxr => hL.closed ha ⟨hr.1, hr.2, hr.3, hr.4⟩ hxr)
      (fun r hr hxr => hgr ha ⟨hr.1, hr.2, hr.3, hr.4⟩ hxr)
      (fun _ _ hr => hL.of_range_eq rfl hr)
      (fun r r' hr hr' hxr hxr' => hL.upper ha ⟨hr.1, hr.2, hr.3, hr.4⟩
        ⟨hr'.1, hr'.2, hr'.3, hr'.4⟩ hxr hxr')
      ⟨hs.1, hs.2, hs.3, hs.4⟩ ⟨ht.1, ht.2, ht.3, ht.4⟩ xs xt hm
  have down : ∀ {a s t : Fin D.d → Circle → D.Surface} (ha : IsDiagramFamily D a)
      (hs : IsDiagramFamily D s) (ht : IsDiagramFamily D t) (xs : CurveFamily.Crosses s a)
      (xt : CurveFamily.Crosses t a), IsWitnessedMove D (↑(∅ : Finset D.Surface)) a s t →
      AreDegreeKeptEquivalentOn δ (withCircles hs ha xs) (Subtype.val ⁻¹' L s a)
        (withCircles ht ha xt) (Subtype.val ⁻¹' L t a) := fun {a s t} ha hs ht xs xt hm =>
    AreDegreeKeptEquivalentOn.of_dual hδ (D := withCircles hs ha xs) (D' := withCircles ht ha xt)
      hk hk (hgr hs ha xs) (hgr ht ha xt)
      (areDegreeKeptEquivalentOn_of_witnessedMove hδ htri hbands hends
        (D := Duality.dual (withCircles hs ha xs)) hk (ℓ := fun r => L r a)
        (fun r hr hxr => (hL.closed ⟨hr.1, hr.2, hr.3, hr.4⟩ ha (crosses_swap hxr)).dual)
        (fun r hr hxr => (hgr ⟨hr.1, hr.2, hr.3, hr.4⟩ ha (crosses_swap hxr)).dual)
        (fun _ _ hr => hL.of_range_eq hr rfl)
        (fun r r' hr hr' hxr hxr' => hL.lower ha ⟨hr.1, hr.2, hr.3, hr.4⟩
          ⟨hr'.1, hr'.2, hr'.3, hr'.4⟩ hxr hxr')
        ⟨hs.1, hs.2, hs.3, hs.4⟩ ⟨ht.1, ht.2, ht.3, ht.4⟩ (crosses_swap xs) (crosses_swap xt) hm)
  have h₁ := down (isDiagramFamily_upper D) (isDiagramFamily_lower D) ha' D.transverse hx₁' M₁
  have h₂ := up ha' (isDiagramFamily_upper D) hc' hx₁' hx₂ M₂
  have h₃ := down hc' ha' ha₁ hx₂ hx₃ M₃
  have h₄ := up ha₁ hc' hc₁ hx₃ hx₁ M₄
  exact AreDegreeKeptEquivalentOn.trans (D' := withCircles ha₁ hc' hx₃) hpos
    (AreDegreeKeptEquivalentOn.trans (D' := withCircles ha' hc' hx₂) hpos
      (AreDegreeKeptEquivalentOn.trans (D' := withCircles ha' (isDiagramFamily_upper D) hx₁') hpos
        h₁ h₂) h₃) h₄

include hδ htri hbands hends in
/-- **Isotopic pairs of systems on one surface are graded equivalent on a graded label.** -/
theorem IsGradedLabel.areDegreeKeptEquivalentOn_of_familyIsotopy {D : PointedDiagram}
    (hk : D.k = 1)
    {L : (Fin D.d → Circle → D.Surface) → (Fin D.d → Circle → D.Surface) →
      Set (SymmetricProductSpace D.Surface D.d)}
    (hgr : IsGradedLabel D L) (hL : IsStepLabel D L) {a c a₁ c₁ : Fin D.d → Circle → D.Surface}
    (ha : IsDiagramFamily D a) (hc : IsDiagramFamily D c) (hx : CurveFamily.Crosses a c)
    (hD : (Isotopy.withCircles ha hc hx).IsAdmissible)
    (ha₁ : IsDiagramFamily D a₁) (hc₁ : IsDiagramFamily D c₁)
    (hx₁ : CurveFamily.Crosses a₁ c₁) (hD₁ : (Isotopy.withCircles ha₁ hc₁ hx₁).IsAdmissible)
    (Ha : IsSmoothCircleIsotopy (range D.w) a a₁) (Hc : IsSmoothCircleIsotopy (range D.w) c c₁) :
    AreDegreeKeptEquivalentOn δ (Isotopy.withCircles ha hc hx) (Subtype.val ⁻¹' L a c)
      (Isotopy.withCircles ha₁ hc₁ hx₁) (Subtype.val ⁻¹' L a₁ c₁) :=
  IsGradedLabel.areDegreeKeptEquivalentOn_of_isotopy hδ htri hbands hends
    (D := Isotopy.withCircles ha hc hx) hk hD (hgr.onSurface ha hc hx) (hL.onSurface ha hc hx)
    ⟨ha₁.1, ha₁.2, ha₁.3, ha₁.4⟩ ⟨hc₁.1, hc₁.2, hc₁.3, hc₁.4⟩ hx₁ hD₁ Ha Hc

variable {D D' : PointedDiagram} (e : D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ D'.Surface)
  (hw : e '' range D.w = range D'.w) (hd : D.d = D'.d)

include hδ hw in
/-- **A diagram is graded equivalent to the carried one** on corresponding closed sets, graded at
the diagram. -/
theorem areDegreeKeptEquivalentOn_carried (hk : D.k = 1) (hD : D.IsAdmissible)
    {V : Set (SymmetricProductSpace D'.Surface D'.d)}
    (hS : IsClassClosed D (carriedSet e hd V))
    (hS' : IsClassClosed (withCircles (isDiagramFamily_carried e hw hd (isDiagramFamily_lower D))
      (isDiagramFamily_carried e hw hd (isDiagramFamily_upper D)) (crosses_carried e hd))
      (Subtype.val ⁻¹' V))
    (hgr : IsGradedSet D (carriedSet e hd V)) :
    AreDegreeKeptEquivalentOn δ D (carriedSet e hd V)
      (withCircles (isDiagramFamily_carried e hw hd (isDiagramFamily_lower D))
        (isDiagramFamily_carried e hw hd (isDiagramFamily_upper D)) (crosses_carried e hd))
      (Subtype.val ⁻¹' V) := by
  refine areDegreeKeptEquivalentOn_of_isPointedDiffeomorphism hδ hk (Transport.realMap e)
    (isPointedDiffeomorphism_realMap (D' := withCircles
      (isDiagramFamily_carried e hw hd (isDiagramFamily_lower D))
      (isDiagramFamily_carried e hw hd (isDiagramFamily_upper D)) (crosses_carried e hd))
      (range_carried e hd D.lower) (range_carried e hd D.upper) hw) hS hS'
    (hasDomainAntichain_of_isAdmissible hD _)
    (hasDomainAntichain_of_isAdmissible (isAdmissible_carried e hw hd hD) _)
    (fun _ x y q hx hy => ?_) hgr
  refine ⟨fun h => ?_, fun h q' hq' => ?_⟩
  · show y.1 ∈ V
    rw [hy]
    exact h q hx
  · obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 (hq'.symm.trans hx)
    have : (SymmetricProductSpace.mk fun i => e (q' (Fin.cast hd.symm i))) =
        SymmetricProductSpace.mk (S := D'.Surface) (d := D'.d)
          fun i => e (q (Fin.cast hd.symm i)) :=
      (SymmetricProductSpace.mk_eq_mk_iff _ _).2
        ⟨((finCongr hd.symm).trans σ).trans (finCongr hd), funext fun i => by simp [hσ]⟩
    rw [this]
    exact (show y.1 = SymmetricProductSpace.mk (fun i => e (q (Fin.cast hd.symm i))) from hy) ▸ h

include hδ htri hbands hends hw in
/-- **Isotopic admissible diagrams are graded equivalent on a graded label** of the surface of
the second that short steps keep. -/
theorem IsGradedLabel.areDegreeKeptEquivalentOn_of_isIsotopic (hk : D.k = 1) (hD : D.IsAdmissible)
    (hD' : D'.IsAdmissible)
    {L : (Fin D'.d → Circle → D'.Surface) → (Fin D'.d → Circle → D'.Surface) →
      Set (SymmetricProductSpace D'.Surface D'.d)}
    (hgr : IsGradedLabel D' L) (hL : IsStepLabel D' L)
    (hS : IsClassClosed D (carriedSet e hd (L (carried e hd D.lower) (carried e hd D.upper))))
    (hgS : IsGradedSet D (carriedSet e hd (L (carried e hd D.lower) (carried e hd D.upper))))
    (Hl : IsSmoothCircleIsotopy (range D'.w) (fun i => e ∘ D.lower i) D'.lower)
    (Hu : IsSmoothCircleIsotopy (range D'.w) (fun i => e ∘ D.upper i) D'.upper) :
    AreDegreeKeptEquivalentOn δ D
      (carriedSet e hd (L (carried e hd D.lower) (carried e hd D.upper))) D'
      (Subtype.val ⁻¹' L D'.lower D'.upper) := by
  have hk' : D'.k = 1 := (k_eq_of_image_range_eq e.injective hw).trans hk
  refine (areDegreeKeptEquivalentOn_carried hδ e hw hd hk hD hS
    (hL.closed _ _ (crosses_carried e hd)) hgS).trans (hk'.symm ▸ Nat.one_pos) ?_
  exact (hgr.areDegreeKeptEquivalentOn_of_isotopy hδ htri hbands hends hk' hD' hL
    (isDiagramFamily_carried e hw hd (isDiagramFamily_lower D))
    (isDiagramFamily_carried e hw hd (isDiagramFamily_upper D)) (crosses_carried e hd)
    (isAdmissible_carried e hw hd hD) (isSmoothCircleIsotopy_symm_cast Hl hd)
    (isSmoothCircleIsotopy_symm_cast Hu hd)).symm

section Slides

variable
  (hslides : ∀ (D D' : PointedDiagram) (z : Finset D.Surface) (z' : Finset D'.Surface)
    (e : D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ D'.Surface),
    (∀ p ∈ z, ∀ i, p ∉ range (D.lower i) ∪ range (D.upper i)) →
    D.IsAdmissible → D'.IsAdmissible → e '' range D.w = range D'.w →
    e '' (z : Set D.Surface) = (z' : Set D'.Surface) →
    range (fun i => range (e ∘ D.lower i)) = range (range ∘ D'.lower) →
    IsSmoothHandleslide (range D'.w ∪ (z' : Set D'.Surface)) (fun i => e ∘ D.upper i) D'.upper →
    ∃ (B : HS.SlideBase D' (range D'.w ∪ (z' : Set D'.Surface))) (η : ℝ)
      (a : Fin D'.d → Circle → D'.Surface)
      (hc : ∀ i, Isotopy.IsDiagramFamily D' (B.families a η i))
      (hx : ∀ i j, i ≠ j → CurveFamily.Crosses (B.families a η i) (B.families a η j))
      (h3 : ∀ i j l, i ≠ j → j ≠ l → i ≠ l → ∀ m m' m'',
        range (B.families a η i m) ∩ range (B.families a η j m') ∩
          range (B.families a η l m'') = ∅),
      η ∈ Ioc 0 (1 / 16) ∧
      IsSmoothCircleIsotopy (range D'.w ∪ (z' : Set D'.Surface)) (fun i => e ∘ D.lower i) a ∧
      IsSmoothCircleIsotopy (range D'.w ∪ (z' : Set D'.Surface)) (fun i => e ∘ D.upper i)
        B.coreCurve ∧
      IsSmoothCircleIsotopy (range D'.w ∪ (z' : Set D'.Surface)) D'.upper B.slidFamily ∧
      (HS.familiesQuadruple D' (B.families a η) hc hx h3).IsAdmissible ∧
      ∀ Δ : MultiAnalyticData (HS.familiesQuadruple D' (B.families a η) hc hx h3),
        ∃ O θ θ' θ'', HS.QuadrupleModel Δ z' O θ θ' θ'' ∧
          HS.HasPrescribedJumps (HS.familiesQuadruple D' (B.families a η) hc hx h3) θ ∧
          ∃ top, B.IsTopCorners top ∧ θ.1 = SymmetricProductSpace.mk top)

include hδ htri hbands hslides hends in
/-- **A slide of an upper circle gives a graded map** on a graded label that isotopies and slides
keep. -/
theorem hasGradedMap_of_upperSlide {D : PointedDiagram} (hk : D.k = 1)
    {L : (Fin D.d → Circle → D.Surface) → (Fin D.d → Circle → D.Surface) →
      Set (SymmetricProductSpace D.Surface D.d)}
    (hgr : IsGradedLabel D L) (hL : IsStepLabel D L) (hS : RespectsSlides D L)
    {a a' c c' : Fin D.d → Circle → D.Surface} (ha : IsDiagramFamily D a)
    (ha' : IsDiagramFamily D a') (hc : IsDiagramFamily D c) (hc' : IsDiagramFamily D c')
    (hx : CurveFamily.Crosses a c) (hx' : CurveFamily.Crosses a' c')
    (hD : (withCircles ha hc hx).IsAdmissible) (hD' : (withCircles ha' hc' hx').IsAdmissible)
    (hl : range (range ∘ a) = range (range ∘ a')) (hu : IsSmoothHandleslide (range D.w) c c') :
    HasGradedMap δ (withCircles ha hc hx) (Subtype.val ⁻¹' L a c)
      (withCircles ha' hc' hx') (Subtype.val ⁻¹' L a' c') := by
  obtain ⟨B, η, a₀, hcF, hxF, h3, hη, h₀, h₁, h₂, hadm, hmodel⟩ :=
    hslides (withCircles ha hc hx) (withCircles ha' hc' hx') ∅ ∅
      (Diffeomorph.refl 𝓘(ℂ) D.Surface ∞) (by simp) hD hD' (image_id _) (by simp) hl
      (by simpa using hu)
  set F := HS.familiesQuadruple (withCircles ha' hc' hx') (B.families a₀ η) hcF hxF h3 with hF
  obtain ⟨Δ⟩ := F.nonempty_multiAnalyticData
  obtain ⟨O, θ, θ', θ'', hq, hjumps, top, htop, hθ⟩ := hmodel Δ
  simp only [Finset.coe_empty] at h₀ h₁ h₂
  have hiD : (withCircles ha hc hx).IsIsotopic ∅ (F.pair 0 1 (by decide)) ∅ :=
    ⟨Diffeomorph.refl 𝓘(ℂ) D.Surface ∞, image_id _, image_empty _, h₀, h₁⟩
  have hiD' : (withCircles ha' hc' hx').IsIsotopic ∅ (F.pair 0 2 (by decide)) ∅ :=
    ⟨Diffeomorph.refl 𝓘(ℂ) D.Surface ∞, image_id _, image_empty _,
      HS.isSmoothCircleIsotopy_of_range_eq_left h₀ hl.symm ha.disjoint ha'.disjoint, h₂⟩
  simp only [union_empty] at h₀ h₁ h₂
  have hG : ∀ i, IsDiagramFamily D (B.families a₀ η i) := fun i =>
    ⟨(hcF i).1, (hcF i).2, (hcF i).3, (hcF i).4⟩
  have h₀' : IsSmoothCircleIsotopy (range D.w) a' a₀ :=
    HS.isSmoothCircleIsotopy_of_range_eq_left h₀ hl.symm ha.disjoint ha'.disjoint
  have hp₁ : (withCircles (hG 0) (hG 1) (hxF 0 1 (by decide))).IsAdmissible :=
    pair_familiesQuadruple ha' hc' hx' hG hcF hxF h3 0 1 (by decide) ▸ hadm.pair (by decide)
  have hp₂ : (withCircles (hG 0) (hG 2) (hxF 0 2 (by decide))).IsAdmissible :=
    pair_familiesQuadruple ha' hc' hx' hG hcF hxF h3 0 2 (by decide) ▸ hadm.pair (by decide)
  have e := hgr.areDegreeKeptEquivalentOn_of_familyIsotopy hδ htri hbands hends hk hL ha hc hx hD
    (hG 0) (hG 1) (hxF 0 1 (by decide)) hp₁ h₀ h₁
  have e' := hgr.areDegreeKeptEquivalentOn_of_familyIsotopy hδ htri hbands hends hk hL ha' hc' hx'
    hD' (hG 0) (hG 2) (hxF 0 2 (by decide)) hp₂ h₀' h₂
  have hhat := areHatEquivalent_pairs_of_slide htri hbands hslides Δ hiD hiD' hadm hD hD'
    ⟨Diffeomorph.refl 𝓘(ℂ) D.Surface ∞, image_id _, image_empty _,
      Or.inl ⟨hl, by simpa using hu⟩⟩
  have hwit := (⟨c, c', hc, hc', h₁, by simpa using hu, h₂⟩ :
    ∃ c c', IsDiagramFamily D c ∧ IsDiagramFamily D c' ∧
      IsSmoothCircleIsotopy (range D.w) c B.coreCurve ∧ IsSmoothHandleslide (range D.w) c c' ∧
      IsSmoothCircleIsotopy (range D.w) c' B.slidFamily)
  refine hasGradedMap_of_quadrupleModel htri MinusMoves.holdsForGenericPath_hatSquare hends
    (M := F) hk hadm hq hjumps (B.isTopOfDegree_of_isTopCorners hη subset_union_left hcF hxF h3
      htop hθ) hhat (hL.closed (hG 0) (hG 1) (hxF 0 1 (by decide)))
    (hL.closed (hG 0) (hG 2) (hxF 0 2 (by decide)))
    (fun x y hne => hS ha' hc' hx' B η a₀ top subset_union_left hG hxF htop
      (fun i j k => h3 0 1 2 (by decide) (by decide) (by decide) i j k)
      hwit x.1 y.1 x.2 y.2 (hθ ▸ hne)) (fun x y n hxU _ ψ hψ hψn => ?_) e e'
  have key : δ (F.pair 0 2 (by decide)) y - δ (F.pair 0 1 (by decide)) x =
      -((0 - 2 * n : ℤ) : ℚ) :=
    hδ.slide D ha' hc' hx' B η a₀ top hG hxF hk subset_union_left hη htop
      (fun i j k => h3 0 1 2 (by decide) (by decide) (by decide) i j k)
      hwit x y 0 n ((hgr (hG 0) (hG 1) (hxF 0 1 (by decide))).isTorsionAt hxU)
      (hθ ▸ ⟨ψ, hψ, hψn⟩)
  push_cast at key
  linarith

include hδ htri hbands hslides hends in
/-- **A slide of an upper circle keeps the degree**: the reverse of a slide is one too. -/
theorem IsGradedLabel.areDegreeKeptEquivalentOn_of_upperSlide {D : PointedDiagram} (hk : D.k = 1)
    {L : (Fin D.d → Circle → D.Surface) → (Fin D.d → Circle → D.Surface) →
      Set (SymmetricProductSpace D.Surface D.d)}
    (hgr : IsGradedLabel D L) (hL : IsStepLabel D L) (hS : RespectsSlides D L)
    {a a' c c' : Fin D.d → Circle → D.Surface} (ha : IsDiagramFamily D a)
    (ha' : IsDiagramFamily D a') (hc : IsDiagramFamily D c) (hc' : IsDiagramFamily D c')
    (hx : CurveFamily.Crosses a c) (hx' : CurveFamily.Crosses a' c')
    (hD : (withCircles ha hc hx).IsAdmissible) (hD' : (withCircles ha' hc' hx').IsAdmissible)
    (hl : range (range ∘ a) = range (range ∘ a')) (hu : IsSmoothHandleslide (range D.w) c c') :
    AreDegreeKeptEquivalentOn δ (withCircles ha hc hx) (Subtype.val ⁻¹' L a c)
      (withCircles ha' hc' hx') (Subtype.val ⁻¹' L a' c') := by
  refine areDegreeKeptEquivalentOn_of_hasGradedMap
    (hasGradedMap_of_upperSlide hδ htri hbands hends hslides hk hgr hL hS ha ha' hc hc' hx hx' hD
      hD' hl hu)
    (hasGradedMap_of_upperSlide hδ htri hbands hends hslides hk hgr hL hS ha' ha hc' hc hx' hx hD'
      hD hl.symm ?_)
  have := MOV.isSmoothHandleslide_pullback rfl
    (MOV.realDiffeomorph (Diffeomorph.refl 𝓘(ℂ) D.Surface ∞))
    (show IsSmoothHandleslide (range D.w)
      (fun i => MOV.realDiffeomorph (Diffeomorph.refl 𝓘(ℂ) D.Surface ∞) ∘ c i) c' from hu)
  rwa [show ⇑(MOV.realDiffeomorph (Diffeomorph.refl 𝓘(ℂ) D.Surface ∞)).symm = id from rfl,
    image_id] at this

include hδ htri hbands hslides hends in
/-- **A slide of a lower circle keeps the degree**: it is one of an upper circle of the
interchanged diagrams. -/
theorem IsGradedLabel.areDegreeKeptEquivalentOn_of_lowerSlide {D : PointedDiagram} (hk : D.k = 1)
    {L : (Fin D.d → Circle → D.Surface) → (Fin D.d → Circle → D.Surface) →
      Set (SymmetricProductSpace D.Surface D.d)}
    (hgr : IsGradedLabel D L) (hL : IsStepLabel D L) (hS : RespectsSlides D fun a c => L c a)
    {a a' c c' : Fin D.d → Circle → D.Surface} (ha : IsDiagramFamily D a)
    (ha' : IsDiagramFamily D a') (hc : IsDiagramFamily D c) (hc' : IsDiagramFamily D c')
    (hx : CurveFamily.Crosses a c) (hx' : CurveFamily.Crosses a' c')
    (hD : (withCircles ha hc hx).IsAdmissible) (hD' : (withCircles ha' hc' hx').IsAdmissible)
    (hl : IsSmoothHandleslide (range D.w) a a') (hu : range (range ∘ c) = range (range ∘ c')) :
    AreDegreeKeptEquivalentOn δ (withCircles ha hc hx) (Subtype.val ⁻¹' L a c)
      (withCircles ha' hc' hx') (Subtype.val ⁻¹' L a' c') :=
  AreDegreeKeptEquivalentOn.of_dual hδ (D := withCircles ha hc hx)
    (D' := withCircles ha' hc' hx') hk hk (hgr ha hc hx) (hgr ha' hc' hx')
    (IsGradedLabel.areDegreeKeptEquivalentOn_of_upperSlide hδ htri hbands hends hslides hk
      (IsGradedLabel.swap @hgr) hL.swap hS
      hc hc' ha ha' (crosses_swap hx) (crosses_swap hx') (Duality.isAdmissible_dual _ hD)
      (Duality.isAdmissible_dual _ hD') hu hl)

end Slides

end FloerTheory.AbsoluteGrading

end
