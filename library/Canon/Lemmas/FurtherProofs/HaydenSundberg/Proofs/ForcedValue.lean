/-
The formal value of a surface without births between the winding colours of its ends.
-/
import Canon.Bridge.Proofs.BarNatan.SaddleBandCircles
import Canon.Bridge.Proofs.Knot.Movie.Exist.NoLocalMax
import Canon.Knot.BallSurface.Proofs.Khovanov.FormalSteps
import Canon.Lemmas.Knot.Cobordism.TimeCritical

/-!
# Surfaces without births have a value between the winding colours

Every step of a movie but a birth carries a canonical colouring to at most one, and the winding
colour to the winding colour, with a unit as value.  So the formal value of a surface without births
sends the winding colour of its first diagram to that of its last, with a value other than zero.

## Main results

* `FurtherProofs.HaydenSundberg.exists_colourPairing_ne_zero`.
-/

noncomputable section

open CategoryTheory Set
open scoped Manifold
open Canon Canon.LinkHomology
open Canon.BarNatan (toKobUpToSign colourPairing)
open Canon.LinkCobordism (drawnBracket colouringCycles)
open Knot Knot.LinkCobordism

namespace FurtherProofs.HaydenSundberg

/-- The step is no birth. -/
def IsNoBirth : ∀ {D D' : LinkDiagram}, Canon.LinkHomology.MovieStep D D' → Prop
  | _, _, .birth _ => False
  | _, _, _ => True

/-- **A step other than a birth carries a canonical colouring to at most one.** -/
theorem eq_of_keepsColours {D D' : LinkDiagram} {s : Canon.LinkHomology.MovieStep D D'}
    (hs : IsNoBirth s) (hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar)
    {B : Finset (Fin D.numCrossings)} {C C' : Finset (Fin D'.numCrossings)}
    {k : PointColouring D} {l l' : PointColouring D'} (hk : IsCanonicalColour D B k)
    (hl : IsCanonicalColour D' C l) (hl' : IsCanonicalColour D' C' l')
    (h : s.KeepsColours k l) (h' : s.KeepsColours k l') : l = l' := by
  cases s with
  | relabel M =>
    funext q
    obtain ⟨p, rfl⟩ := M.exists_point_eq q
    exact (h p).trans (h' p).symm
  | move m =>
    cases m with
    | one M => exact M.colour_unique hD' hl hl' fun p => (h p).trans (h' p).symm
    | two M => exact ReidemeisterTwoData.AgreesOffBigon.eq_right h h' hk.toIsColoured hl hl'
    | three M => exact ReidemeisterThreeData.AgreesOffTriangle.eq_right h h' hk hl hl'
    | mirrorThree M =>
      exact (mirrorPoint_surjective D').injective_comp_right
        (ReidemeisterThreeData.AgreesOffTriangle.eq_right h h'
          (isCanonicalColour_mirror_iff.2 hk) (isCanonicalColour_mirror_iff.2 hl)
          (isCanonicalColour_mirror_iff.2 hl'))
  | unmove m =>
    cases m with
    | one M => exact funext fun p => (h p).symm.trans (h' p)
    | two M =>
      exact ReidemeisterTwoData.AgreesOffBigon.eq_left h h' hl.toIsColoured hl'.toIsColoured
    | three M => exact ReidemeisterThreeData.AgreesOffTriangle.eq_left h h' hl hl' hk
    | mirrorThree M =>
      exact (mirrorPoint_surjective D').injective_comp_right
        (ReidemeisterThreeData.AgreesOffTriangle.eq_left h h'
          (isCanonicalColour_mirror_iff.2 hl) (isCanonicalColour_mirror_iff.2 hl')
          (isCanonicalColour_mirror_iff.2 hk))
  | birth => exact hs.elim
  | death => exact funext fun p => (h p).symm.trans (h' p)
  | saddle _ b =>
    have hkept : ∀ p, l (b.point p) = l' (b.point p) := fun p =>
      (h p _ (.inl rfl)).trans (h' p _ (.inl rfl)).symm
    have hside : l b.newEnds.1 = l' b.newEnds.1 ∧ l b.newEnds.2 = l' b.newEnds.2 :=
      ⟨(h _ _ (.inr ⟨.inl rfl, .inl rfl⟩)).trans (h' _ _ (.inr ⟨.inl rfl, .inl rfl⟩)).symm,
        (h _ _ (.inr ⟨.inl rfl, .inr rfl⟩)).trans (h' _ _ (.inr ⟨.inl rfl, .inr rfl⟩)).symm⟩
    funext q
    rcases q with y | j
    · have e : b.point (.inl y) = .inl y := by cases b <;> rfl
      exact e ▸ hkept (.inl y)
    · rcases b.exists_point_or_newEnds j with ⟨i, -, e⟩ | e | e
      exacts [e ▸ hkept (.inr i), e ▸ hside.1, e ▸ hside.2]

/-- The map sends the winding colour of its source to that of its target alone, with a value other
than zero. -/
def IsForced (Z W : DrawnDiagram) (φ : drawnBracket Z ⟶ drawnBracket W) : Prop :=
  IsTargetForced (windingColour Z) (windingColour W) φ ∧
    colourPairing (colouringCycles isCanonicalColour_windingColour Z)
      (colouringCycles isCanonicalColour_windingColour W) φ ≠ 0

/-- Such maps compose. -/
theorem IsForced.comp {Z W U : DrawnDiagram} {φ : drawnBracket Z ⟶ drawnBracket W}
    {ψ : drawnBracket W ⟶ drawnBracket U} (h : IsForced Z W φ) (h' : IsForced W U ψ) :
    IsForced Z U (φ ≫ ψ) :=
  ⟨h.1.comp h'.1, (h.1.colourPairing_comp (ψ := ψ) (isCanonicalColour_windingColour Z)
    (isCanonicalColour_windingColour W) (isCanonicalColour_windingColour U)).symm ▸
      mul_ne_zero h.2 h'.2⟩

/-- **Each map of a step of a movie other than a birth is such a map.** -/
theorem isForced_of_isSweptOut {L₀ L₁ L L' : Canon.Link} {T : Canon.LinkCobordism L₀ L₁} {a b : ℝ}
    {D D' : LinkDiagram} {V : D.Drawing L} {V' : D'.Drawing L'}
    {s : Canon.LinkHomology.MovieStep D D'} (hs : IsNoBirth s) (h : s.IsSweptOut T a b V V')
    (hab : a < b) (hsub : Icc a b ⊆ Icc 0 1) (hL : T.IsSliceAt a L) (hL' : T.IsSliceAt b L')
    {φ : drawnBracket ⟨L, D, V⟩ ⟶ drawnBracket ⟨L', D', V'⟩}
    (hφ : s.IsFormalStepMap ℤ V.isPlanar_ofLinkDiagram V'.isPlanar_ofLinkDiagram φ) :
    IsForced ⟨L, D, V⟩ ⟨L', D', V'⟩ φ :=
  ⟨fun _ _ _ hk hl hne => eq_of_keepsColours hs V'.isPlanar_ofLinkDiagram hk hl
      (isCanonicalColour_windingColour ⟨L', D', V'⟩) (hφ.keepsColours hk hl hne)
      (h.keepsColours_windingColour hab hsub hL hL'),
    (h.isUnit_colourPairing hab hsub hL hL' hφ).ne_zero⟩

variable {X Y Z : Σ P : Diagram.PD, P.Orientation} {F : Frame X} {G : Frame Y} {H : Frame Z}

/-- The surface has such a map as formal value. -/
def HasForcedValue (F : Frame X) (G : Frame Y) (S : Knot.LinkCobordism F.link G.link) : Prop :=
  ∃ φ : drawnBracket F.drawnDiagram ⟶ drawnBracket G.drawnDiagram,
    S.toSlab.IsFormalValue F.toDrawing G.toDrawing ((toKobUpToSign ℤ).map φ) ∧
      IsForced F.drawnDiagram G.drawnDiagram φ

/-- Isotopic surfaces have such values together. -/
theorem HasForcedValue.of_isotopicB {S S' : Knot.LinkCobordism F.link G.link} (hS : S.IsotopicB S')
    (h : HasForcedValue F G S) : HasForcedValue F G S' :=
  let ⟨φ, hv, hφ⟩ := h
  ⟨φ, hv.of_isotopic (isIsotopicRelBoundary_toSlab hS.symm), hφ⟩

/-- Stacks have such values. -/
theorem HasForcedValue.stack {S : Knot.LinkCobordism F.link G.link}
    {S' : Knot.LinkCobordism G.link H.link} (h : HasForcedValue F G S)
    (h' : HasForcedValue G H S') : HasForcedValue F H (S.stack S') :=
  let ⟨φ, hv, hφ⟩ := h
  let ⟨ψ, hw, hψ⟩ := h'
  ⟨φ ≫ ψ, TopologicalFour.BallSurfaces.isFormalValue_stack_map hv hw, hφ.comp hψ⟩

variable {E : Knot.LinkCobordism F.link G.link} {s : Knot.MovieStep X Y}

/-- An isotopy of the plane has such a value. -/
theorem hasForcedValue_of_isotopyStep (h : IsIsotopyStep F G E s) : HasForcedValue F G E := by
  obtain ⟨M, hw, -⟩ := h.exists_relabelling
  obtain ⟨ρ, hρ⟩ := Canon.LinkHomology.MovieStep.exists_isFormalStepMap (k := ℤ)
    F.toDrawing.isPlanar_ofLinkDiagram G.toDrawing.isPlanar_ofLinkDiagram (.relabel M)
  exact ⟨ρ, Canon.LinkCobordism.IsFormalValue.of_step (.refl E.toSlab) (.relabel M) hw hρ,
    isForced_of_isSweptOut (s := .relabel M) trivial hw zero_lt_one subset_rfl
      E.toSlab.slice_zero E.toSlab.slice_one hρ⟩

/-- The relabelling between matched drawings of a link has such a map. -/
theorem isForced_of_isMatched {n : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    {D D' : LinkDiagram} {V : D.Drawing L.toPeriodOne} {V' : D'.Drawing L.toPeriodOne}
    {M : D.Relabelling D'} (hM : V.IsMatched V' M.crossing M.circle)
    {ρ : drawnBracket ⟨_, D, V⟩ ⟶ drawnBracket ⟨_, D', V'⟩}
    (hρ : (Canon.LinkHomology.MovieStep.relabel M).IsFormalStepMap ℤ V.isPlanar_ofLinkDiagram
      V'.isPlanar_ofLinkDiagram ρ) : IsForced ⟨_, D, V⟩ ⟨_, D', V'⟩ ρ := by
  set T := (cylinder L).toSlab with hT
  have hslice : ∀ τ ∈ Icc (0 : ℝ) 1, T.IsSliceAt τ L.toPeriodOne := fun τ hτ => by
    rw [hT, (isCylinder_toSlab L).eq_product]
    exact Canon.LinkCobordism.isSliceAt_product _ hτ
  exact isForced_of_isSweptOut (s := .relabel M) (T := T) trivial
    (Canon.LinkCobordism.isPlanarIsotopyPiece_of_forall_isSliceAt zero_le_one hslice
      (fun c => by simp only [LinkDiagram.Drawing.crossingPoint, hM.1 c true]) hM.2)
    zero_lt_one subset_rfl T.slice_zero T.slice_one hρ

/-- A Reidemeister move has such a value. -/
theorem hasForcedValue_of_reidemeisterStep (h : IsReidemeisterStep F G E s) :
    HasForcedValue F G E := by
  obtain ⟨D, D', step, V, V', hs, hw⟩ : ∃ (D D' : LinkDiagram)
      (step : Canon.LinkHomology.MovieStep D D') (V : D.Drawing F.link.toPeriodOne)
      (V' : D'.Drawing G.link.toPeriodOne), IsNoBirth step ∧ step.IsSweptOut E.toSlab 0 1 V V' := by
    obtain ⟨c, r, D, D', m, e, hpiece, hdrawn, -⟩ := h.exists_sweptOut
    rcases hdrawn with ⟨V, V', hm, -⟩ | ⟨V, V', hm, -⟩
    exacts [⟨D, D', .move m, V, V', trivial, c, r, hpiece, hm⟩,
      ⟨D', D, .unmove m, V, V', trivial, c, r, hpiece, hm⟩]
  obtain ⟨pre, hpre⟩ := F.toDrawing.exists_isMatched V
  obtain ⟨post, hpost⟩ := V'.exists_isMatched G.toDrawing
  obtain ⟨φ, hφ⟩ := Canon.LinkHomology.MovieStep.exists_isFormalStepMap (k := ℤ)
    F.toDrawing.isPlanar_ofLinkDiagram V.isPlanar_ofLinkDiagram (.relabel pre)
  obtain ⟨χ, hχ⟩ := step.exists_isFormalStepMap (k := ℤ) V.isPlanar_ofLinkDiagram
    V'.isPlanar_ofLinkDiagram
  obtain ⟨ψ, hψ⟩ := Canon.LinkHomology.MovieStep.exists_isFormalStepMap (k := ℤ)
    V'.isPlanar_ofLinkDiagram G.toDrawing.isPlanar_ofLinkDiagram (.relabel post)
  refine ⟨φ ≫ χ ≫ ψ, ?_, (isForced_of_isMatched F.link hpre hφ).comp ((isForced_of_isSweptOut hs hw
    zero_lt_one subset_rfl E.toSlab.slice_zero E.toSlab.slice_one hχ).comp
      (isForced_of_isMatched G.link hpost hψ))⟩
  rw [Functor.map_comp, Functor.map_comp]
  exact isFormalValue_changeDrawings
    (Canon.LinkCobordism.IsFormalValue.of_step (.refl E.toSlab) step hw hχ) pre hpre post hpost
    hφ hψ

/-- The death of a circle has such a value. -/
theorem hasForcedValue_of_deathStep (h : IsDeathStep F G E s) : HasForcedValue F G E := by
  obtain ⟨T, a, L, W, M, hT, ha0, ha1, hsl, hw, hw', -⟩ := h.exists_movie
  obtain ⟨ρ, hρ⟩ := Canon.LinkHomology.MovieStep.exists_isFormalStepMap (k := ℤ)
    F.toDrawing.isPlanar_ofLinkDiagram W.isPlanar_ofLinkDiagram (.relabel M)
  obtain ⟨δ, hδ⟩ := Canon.LinkHomology.MovieStep.exists_isFormalStepMap (k := ℤ)
    W.isPlanar_ofLinkDiagram G.toDrawing.isPlanar_ofLinkDiagram (.death (Y.1.toLinkDiagram Y.2))
  refine ⟨ρ ≫ δ, ⟨T, ((Canon.LinkHomology.Movie.nil F.toDrawing).cons _ ha0 hsl hw).cons _ ha1
      T.slice_one hw', ρ ≫ δ, hT, ?_, rfl⟩,
    (isForced_of_isSweptOut (s := .relabel M) trivial hw ha0 (Icc_subset_Icc le_rfl ha1.le)
      T.slice_zero hsl hρ).comp (isForced_of_isSweptOut (s := .death (Y.1.toLinkDiagram Y.2))
        trivial hw' ha1 (Icc_subset_Icc ha0.le le_rfl) hsl T.slice_one hδ)⟩
  refine (Canon.LinkHomology.Movie.isFormalMovieMap_cons_iff ℤ _ _ _ _ _ _ _ _).2
    ⟨W.isPlanar_ofLinkDiagram, ρ, δ, ?_, hδ, rfl⟩
  exact (Canon.LinkHomology.Movie.isFormalMovieMap_cons_iff ℤ _ _ _ _ _ _ _ _).2
    ⟨F.toDrawing.isPlanar_ofLinkDiagram, 𝟙 _, ρ,
      by rw [Canon.LinkHomology.Movie.IsFormalMovieMap], hρ, (Category.id_comp ρ).symm⟩

/-- A saddle has such a value. -/
theorem hasForcedValue_of_saddleStep (hk : s.kind = .saddle) (h : IsSaddleStep F G E s) :
    HasForcedValue F G E := by
  obtain ⟨-, T, a, c, C, b, L, L', V, V', pre, post,
    ⟨hT, ha, hac, hc, hL, hL', hw₁, hw₂, hw₃⟩, -⟩ := h.exists_movie_places hk
  obtain ⟨φ, hφ⟩ := Canon.LinkHomology.MovieStep.exists_isFormalStepMap (k := ℤ)
    F.toDrawing.isPlanar_ofLinkDiagram V.isPlanar_ofLinkDiagram (.relabel pre)
  obtain ⟨χ, hχ⟩ := Canon.LinkHomology.MovieStep.exists_isFormalStepMap (k := ℤ)
    V.isPlanar_ofLinkDiagram V'.isPlanar_ofLinkDiagram (.saddle C b)
  obtain ⟨ψ, hψ⟩ := Canon.LinkHomology.MovieStep.exists_isFormalStepMap (k := ℤ)
    V'.isPlanar_ofLinkDiagram G.toDrawing.isPlanar_ofLinkDiagram (.relabel post)
  refine ⟨(φ ≫ χ) ≫ ψ, ⟨T, (((Canon.LinkHomology.Movie.nil F.toDrawing).cons _ ha hL hw₁).cons _
      hac hL' hw₂).cons _ hc T.slice_one hw₃, (φ ≫ χ) ≫ ψ, hT, ?_, rfl⟩,
    ((isForced_of_isSweptOut (s := .relabel pre) trivial hw₁ ha
      (Icc_subset_Icc le_rfl (hac.trans hc).le) T.slice_zero hL hφ).comp
        (isForced_of_isSweptOut (s := .saddle C b) trivial hw₂ hac
          (Icc_subset_Icc ha.le hc.le) hL hL' hχ)).comp
            (isForced_of_isSweptOut (s := .relabel post) trivial hw₃ hc
              (Icc_subset_Icc (ha.trans hac).le le_rfl) hL' T.slice_one hψ)⟩
  refine (Canon.LinkHomology.Movie.isFormalMovieMap_cons_iff ℤ _ _ _ _ _ _ _ _).2
    ⟨V'.isPlanar_ofLinkDiagram, φ ≫ χ, ψ, ?_, hψ, rfl⟩
  refine (Canon.LinkHomology.Movie.isFormalMovieMap_cons_iff ℤ _ _ _ _ _ _ _ _).2
    ⟨V.isPlanar_ofLinkDiagram, φ, χ, ?_, hχ, rfl⟩
  exact (Canon.LinkHomology.Movie.isFormalMovieMap_cons_iff ℤ _ _ _ _ _ _ _ _).2
    ⟨F.toDrawing.isPlanar_ofLinkDiagram, 𝟙 _, φ,
      by rw [Canon.LinkHomology.Movie.IsFormalMovieMap], hφ, (Category.id_comp φ).symm⟩

/-- **A surface without births** has a formal value that is not zero between the winding colours of
its ends. -/
theorem exists_colourPairing_ne_zero (C : Knot.LinkCobordism F.link G.link)
    (hC : C.reverse.HasPosHessian) :
    ∃ φ : drawnBracket F.drawnDiagram ⟶ drawnBracket G.drawnDiagram,
      C.toSlab.IsFormalValue F.toDrawing G.toDrawing ((toKobUpToSign ℤ).map φ) ∧
        colourPairing (colouringCycles isCanonicalColour_windingColour F.drawnDiagram)
          (colouringCycles isCanonicalColour_windingColour G.drawnDiagram) φ ≠ 0 := by
  have hP : IsMovieClosed (fun F G S => HasForcedValue G F S.reverse) False :=
    { isotopic := fun h hp => hp.of_isotopicB h.reverse
      stack := fun {_ _ _ _ _ _ S S'} h h' =>
        (h'.stack h).of_isotopicB (isotopic_reverse_stack S S').symm
      step := fun {X Y F G E s} h hdeath _ => by
        unfold Knot.MovieStep.IsRealizedBy at h
        rcases hk : s.kind with _ | _ | _ | _ | _ <;> rw [hk] at h
        exacts [hasForcedValue_of_isotopyStep h.reverse,
          hasForcedValue_of_reidemeisterStep h.reverse, hasForcedValue_of_deathStep h.reverse,
          (hdeath hk).elim, hasForcedValue_of_saddleStep (by rw [s.kind_reverse, hk]; rfl)
            h.reverse] }
  obtain ⟨φ, hv, -, hφ⟩ :=
    hP.of_isotopicB_of_forall_hessian_pos (SameFrames.refl C.reverse).isotopicB hC
  exact ⟨φ, C.reverse_reverse ▸ hv, hφ⟩

end FurtherProofs.HaydenSundberg

end
