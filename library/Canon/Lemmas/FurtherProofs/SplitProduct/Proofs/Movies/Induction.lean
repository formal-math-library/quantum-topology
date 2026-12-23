/-
Every cobordism acts on the right factor beside far still links.
-/
import Canon.Lemmas.FurtherProofs.SplitProduct.Proofs.Movies.Commutes
import Canon.Lemmas.FurtherProofs.SplitProduct.Proofs.Movies.EventShift
import Canon.Lemmas.FurtherProofs.SplitProduct.Proofs.Movies.FlatEventBeside
import Canon.Lemmas.FurtherProofs.SplitProduct.Proofs.Movies.MoveEventBeside

/-!
# Induction along movies

A presenting movie cuts a cobordism into events.  A move or a flat piece slid right of the axis is
one beside every far still link, planar events and changes of drawing are traced by links of
regular projection, and stacks compose.  So every cobordism acts on the right factor.

## Main definitions

* `FurtherProofs.SplitProduct.HasTracedBeside`: traced cobordisms act on the right factor.
* `FurtherProofs.SplitProduct.HasSideMaps`: chain maps act on the right factor.

## Main results

* `FurtherProofs.SplitProduct.commutes_of_hasOneMovieMap`: **every cobordism does.**
-/

open Set GlFoam FoamCat Knot FloerLinks Lasagna.GlTwo FurtherNotions.CobordismSign
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.SplitProduct

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable (N : ℕ) (k : Type) [CommRing k]

/-- Cobordisms traced by links of regular projection act on the right factor. -/
def HasTracedBeside : Prop :=
  ∀ (A A' : DrawnLink) (R : LinkCobordism A.link A'.link)
    (Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) A.numComponents),
    IsTracedBy A A' R Φ →
    (∀ t ∈ Icc (0 : ℝ) 1, ∃ P : Diagram.PlaneDiagram A.numComponents, P.IsProjectionOf (Φ t)) →
    Commutes N k A A' R

/-- A chain map has one that is it on the right factor of joins, and such a map is the product
with the identity on split products of classes. -/
def HasSideMaps : Prop :=
  ∀ {D D₁ D₂ E₁ E₂ : DrawnDiagram} (B : Beside D D₁ D₂) (B' : Beside D E₁ E₂) {d : ℤ}
    (F : GradedChainMap N D₁ E₁ d),
    (∃ G : GradedChainMap N D₂ E₂ d, B.ActsOnRight B' F G) ∧
      ∀ (G : GradedChainMap N D₂ E₂ d), B.ActsOnRight B' F G →
        ∀ (hs : IsSideBySide D D₁ D₂) (hs' : IsSideBySide D E₁ E₂) (x : KhR N k D)
          (y : KhR N k D₁),
          G.homologyMap k (splitMul N k hs x y) = splitMul N k hs' x (F.homologyMap k y)

variable {N k} (hone : Ball.HasOneMovieMap N k) (htraced : HasTracedBeside N k)
  (hside : HasSideMaps N k)

include htraced in
/-- A change of drawing acts on the right factor. -/
theorem commutes_redraw {A B : DrawnLink} {C : LinkCobordism A.link B.link}
    (hC : (LinkCobordism.cylinder A.link).SameFrames C) : Commutes N k A B C :=
  htraced A B C (fun _ => A.link)
    ⟨fun i => (contMDiff_iff_contDiff.1 (A.link.contMDiff i)).comp contDiff_snd,
      fun t _ x => by rw [← hC.carrier_eq]; exact Iff.rfl⟩
    fun _ _ => A.draws.2.1

include hone htraced in
/-- A cobordism that acts so between two drawings right of the axis does between all. -/
theorem commutes_of_drawings {A₀ B₀ : DrawnLink} {E : LinkCobordism A₀.link B₀.link}
    (hA₀ : ∀ e, 0 < (A₀.diagram.tail e).1) (hB₀ : ∀ e, 0 < (B₀.diagram.tail e).1)
    (hE : Commutes N k A₀ B₀ E) {A B : DrawnLink} {R : LinkCobordism A.link B.link}
    (hR : E.SameFrames R) : Commutes N k A B R := by
  set cA := LinkCobordism.cylinder A.link
  set cB := LinkCobordism.cylinder B₀.link
  obtain ⟨C₁, hC₁⟩ := cA.exists_sameFrames_of_isSliceAt (M₀ := A.link) (M₁ := A₀.link)
    cA.toSlab.slice_zero
    (Canon.LinkCobordism.IsSliceAt.transfer R.toSlab.slice_zero
      ((hR.isSliceAt_iff ⟨le_rfl, zero_le_one⟩).1 E.toSlab.slice_zero) cA.toSlab.slice_one)
  obtain ⟨C₂, hC₂⟩ := cB.exists_sameFrames_of_isSliceAt (M₀ := B₀.link) (M₁ := B.link)
    cB.toSlab.slice_zero
    (Canon.LinkCobordism.IsSliceAt.transfer E.toSlab.slice_one
      ((hR.isSliceAt_iff ⟨zero_le_one, le_rfl⟩).2 R.toSlab.slice_one) cB.toSlab.slice_one)
  have hiso : E.IsotopicB (((LinkCobordism.cylinder A₀.link).stack E).stack cB) :=
    (LinkCobordism.isotopic_cylinder_stack E).comp (LinkCobordism.isotopic_stack_cylinder _)
  obtain ⟨R', hR', hRR'⟩ := hR.exists_isotopicB hiso
  have hA : (LinkCobordism.cylinder A₀.link).SameFrames C₁ :=
    ((LinkCobordism.sameFrames_cylinder R.toSlab.slice_zero
      ((hR.isSliceAt_iff ⟨le_rfl, zero_le_one⟩).1 E.toSlab.slice_zero)).symm).trans hC₁
  have hR'' : ((C₁.stack E).stack C₂).SameFrames R' :=
    (((hA.stack (LinkCobordism.SameFrames.refl E)).stack hC₂).symm).trans hR'
  exact (Commutes.stack hone (Commutes.stack hone (commutes_redraw htraced hC₁) hE hA₀)
    (commutes_redraw htraced hC₂) hB₀).of_isotopicB (hR''.isotopicB.comp hRR'.symm)

include hone htraced hside in
/-- An event right of the axis acts on the right factor. -/
theorem commutes_of_move {Y Y' : DrawnLink} {E : LinkCobordism Y.link Y'.link} {U : Set (ℝ × ℝ)}
    {F : GradedChainMap N Y.diagram Y'.diagram 0}
    {Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) Y.numComponents}
    {t₀ : ℝ} (hF : IsReidemeisterMap U F) (htr : IsTracedBy Y Y' E Φ)
    (heq : EqOn Y.chart Y'.chart (interior U)ᶜ)
    (hstill : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, planeProj x ∉ Y.chart '' U →
      ((x, t) ∈ E.carrier ↔ x ∈ Y.link.carrier))
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, t ≠ t₀ → ∃ P : Diagram.PlaneDiagram Y.numComponents,
      P.IsProjectionOf (Φ t))
    (hpos : ∀ p ∈ diagramSupport Y.diagram ∪ diagramSupport Y'.diagram ∪ U, 0 < p.1) :
    Commutes N k Y Y' E := by
  obtain ⟨b, hb, hev⟩ := exists_isMoveEvent_beside (k := k) hF htr heq hstill hreg hpos
  refine commutes_of_model hone (commutes_redraw htraced (LinkCobordism.SameFrames.refl _))
    (commutes_redraw htraced (LinkCobordism.SameFrames.refl _)) hb fun X hX hXd => ?_
  obtain ⟨Z, T, B, B', G, hT, hG, hact⟩ := hev X hX hXd
  refine ⟨Z.disjointFirst, Z.disjointLast, Z.first, Z.last, Z.besideFirst, Z.besideLast, T, hT,
    F.homologyMap k, G.homologyMap k,
    .event (.inr (.inl ⟨U, F, Φ, t₀, hF, rfl, htr, heq, hstill, hreg⟩))
      (LinkCobordism.SameFrames.refl E).isotopicB,
    .event (.inr (.inl hG)) (LinkCobordism.SameFrames.refl T).isotopicB, fun x y => ?_⟩
  rw [(hside B B' F).2 G hact Z.besideFirst.sideBySide Z.besideLast.sideBySide]

include hone htraced hside in
/-- A flat piece right of the axis acts on the right factor. -/
theorem commutes_of_flat {Y Y' : DrawnLink} {E : LinkCobordism Y.link Y'.link} {U : Set (ℝ × ℝ)}
    {d : ℤ} {T : LocalTerm N} {F : GradedChainMap N Y.diagram Y'.diagram d} {z₀ : ℝ}
    {H : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hF : IsFlatMap U T F) (heq : EqOn Y.chart Y'.chart (interior U)ᶜ)
    (hH : Continuous fun p : ℝ × (ℝ × ℝ) => H p.1 p.2)
    (hout : ∀ t ∈ Icc (0 : ℝ) 1, EqOn (H t) Y.chart (interior U)ᶜ)
    (hH₀ : EqOn (H 0) Y.chart (diagramSupport Y.diagram))
    (hH₁ : EqOn (H 1) Y'.chart (diagramSupport Y'.diagram))
    (hstill : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, planeProj x ∉ Y.chart '' U →
      ((x, t) ∈ E.carrier ↔ x ∈ Y.link.carrier))
    (hpiece : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, planeProj x ∈ Y.chart '' U →
      ((x, t) ∈ E.carrier ↔ x 2 = z₀ ∧ ∃ q ∈ U, H t q = planeProj x ∧ (q, t) ∈ T.support))
    (hpos : ∀ p ∈ diagramSupport Y.diagram ∪ diagramSupport Y'.diagram ∪ U, 0 < p.1) :
    Commutes N k Y Y' E := by
  obtain ⟨b, E', hiso, hb, hev⟩ := exists_isFlatEvent_beside (k := k) hF heq hH hout hH₀ hH₁
    hstill hpiece hpos
  refine (commutes_of_model hone (commutes_redraw htraced (LinkCobordism.SameFrames.refl _))
    (commutes_redraw htraced (LinkCobordism.SameFrames.refl _)) hb fun X hX hXd => ?_).of_isotopicB
      hiso.symm
  obtain ⟨Z, S, B, B', G, hS, hG, hact⟩ := hev X hX hXd fun B B' => (hside B B' F).1
  refine ⟨Z.disjointFirst, Z.disjointLast, Z.first, Z.last, Z.besideFirst, Z.besideLast, S, hS,
    sign E • F.homologyMap k, sign E • G.homologyMap k,
    .event (.inr (.inr ⟨U, T, d, F, z₀, H, hF, rfl, heq, hH, hout, hH₀, hH₁, hstill, hpiece⟩))
      hiso.symm,
    .event (.inr (.inr hG)) (LinkCobordism.SameFrames.refl S).isotopicB, fun x y => ?_⟩
  rw [LinearMap.smul_apply, LinearMap.smul_apply,
    (hside B B' F).2 G hact Z.besideFirst.sideBySide Z.besideLast.sideBySide, Units.smul_def,
    Units.smul_def, map_zsmul]

include hone htraced hside in
/-- An event acts on the right factor between all drawings of its ends. -/
theorem commutes_of_event {Y Y' : DrawnLink} {E : LinkCobordism Y.link Y'.link}
    {f : KhR N k Y.diagram →ₗ[k] KhR N k Y'.diagram}
    (h : IsPlanarEvent N k Y Y' E f ∨ IsMoveEvent N k Y Y' E f ∨ IsFlatEvent N k Y Y' E f)
    {A B : DrawnLink} {R : LinkCobordism A.link B.link} (hR : E.SameFrames R) :
    Commutes N k A B R := by
  have tails : ∀ (Z : DrawnLink), (∀ p ∈ diagramSupport Z.diagram, 0 < p.1) →
      ∀ e, 0 < (Z.diagram.tail e).1 := fun Z hZ e =>
    hZ _ (mem_iUnion.2 ⟨e, left_mem_segment ℝ _ _⟩)
  rcases h with ⟨ψ, σ, F, Φ, H, -, -, htr, -, hdraw, -, -⟩ |
    ⟨U, F, Φ, t₀, hF, -, htr, heq, hstill, hreg⟩ |
    ⟨U, T, d, F, z₀, H, hF, -, heq, hH, hout, hH₀, hH₁, hstill, hpiece⟩
  · obtain ⟨a, ha⟩ := exists_shift_event Y Y' (U := ∅) isCompact_empty
    exact commutes_of_drawings hone htraced (A₀ := shiftedLink Y a) (B₀ := shiftedLink Y' a)
      (E := E) (tails _ fun p hp => ha p (.inl (.inl hp)))
      (tails _ fun p hp => ha p (.inl (.inr hp)))
      (htraced (shiftedLink Y a) (shiftedLink Y' a) E Φ htr fun t ht => (hdraw t ht).2.1) hR
  · obtain ⟨m, -, -, hA, -⟩ := id hF
    obtain ⟨a, ha⟩ := exists_shift_event Y Y' hA.2.1
    obtain ⟨V, G, rfl, hG, heq', hstill'⟩ := exists_shifted_move a hF heq hstill
    exact commutes_of_drawings hone htraced (A₀ := shiftedLink Y a) (B₀ := shiftedLink Y' a)
      (E := E) (tails _ fun p hp => ha p (.inl (.inl hp)))
      (tails _ fun p hp => ha p (.inl (.inr hp)))
      (commutes_of_move (Y := shiftedLink Y a) (Y' := shiftedLink Y' a) (E := E) hone htraced
        hside hG htr heq' hstill' hreg ha) hR
  · have hF' := hF
    obtain ⟨m, hA, -⟩ := hF'
    obtain ⟨a, ha⟩ := exists_shift_event Y Y' hA.2.1
    obtain ⟨V, T', G, K, rfl, hG, heq', hK, hKout, hK₀, hK₁, hstill', hpiece'⟩ :=
      exists_shifted_flat a hF heq hH hout hH₀ hH₁ hstill hpiece
    exact commutes_of_drawings hone htraced (A₀ := shiftedLink Y a) (B₀ := shiftedLink Y' a)
      (E := E) (tails _ fun p hp => ha p (.inl (.inl hp)))
      (tails _ fun p hp => ha p (.inl (.inr hp)))
      (commutes_of_flat (Y := shiftedLink Y a) (Y' := shiftedLink Y' a) (E := E) hone htraced hside
        hG heq' hK hKout hK₀ hK₁ hstill' hpiece' ha) hR

include hone htraced hside in
/-- **Every cobordism acts on the right factor beside far still links.** -/
theorem commutes_of_hasOneMovieMap {A B : DrawnLink} (R : LinkCobordism A.link B.link) :
    Commutes N k A B R := by
  suffices key : ∀ {Y Y' : DrawnLink} {S : LinkCobordism Y.link Y'.link} {f},
      IsMovieMap N k Y Y' S f → ∀ {A B : DrawnLink} {R : LinkCobordism A.link B.link},
        S.SameFrames R → Commutes N k A B R from
    key (hone A B R).exists.choose_spec (LinkCobordism.SameFrames.refl R)
  intro Y Y' S f hf
  induction hf with
  | @event Y Y' E S f he hS =>
    intro A B R hR
    obtain ⟨R', hR', hRR'⟩ := hR.exists_isotopicB hS
    exact (commutes_of_event hone htraced hside he hR').of_isotopicB hRR'.symm
  | @comp Y M Y' S₁ S₂ S f g _ _ hS ih₁ ih₂ =>
    intro A B R hR
    obtain ⟨R', hR', hRR'⟩ := hR.exists_isotopicB hS
    obtain ⟨a, ha⟩ := exists_shift_event M M (U := ∅) isCompact_empty
    have hM : ∀ e, 0 < ((shiftedLink M a).diagram.tail e).1 := fun e =>
      ha _ (.inl (.inl (mem_iUnion.2 ⟨e, left_mem_segment ℝ _ _⟩)))
    obtain ⟨R₁, hR₁⟩ := S₁.exists_sameFrames_of_isSliceAt (M₀ := A.link)
      (M₁ := (shiftedLink M a).link)
      (Canon.LinkCobordism.IsSliceAt.transfer (S₁.stack S₂).toSlab.slice_zero
        ((hR'.isSliceAt_iff ⟨le_rfl, zero_le_one⟩).2 R'.toSlab.slice_zero) S₁.toSlab.slice_zero)
      S₁.toSlab.slice_one
    obtain ⟨R₂, hR₂⟩ := S₂.exists_sameFrames_of_isSliceAt (M₀ := (shiftedLink M a).link)
      (M₁ := B.link) S₂.toSlab.slice_zero
      (Canon.LinkCobordism.IsSliceAt.transfer (S₁.stack S₂).toSlab.slice_one
        ((hR'.isSliceAt_iff ⟨zero_le_one, le_rfl⟩).2 R'.toSlab.slice_one) S₂.toSlab.slice_one)
    have hiso : (R₁.stack R₂).IsotopicB R :=
      (((hR₁.stack hR₂).symm).trans hR').isotopicB.comp hRR'.symm
    exact (Commutes.stack hone (ih₁ hR₁) (ih₂ hR₂) hM).of_isotopicB hiso

end FurtherProofs.SplitProduct

end
