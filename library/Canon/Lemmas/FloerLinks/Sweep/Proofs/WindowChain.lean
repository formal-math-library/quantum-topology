/-
Chains of carried windows along a loop of links.
-/
import Canon.FoamCategories.Ball.Proofs.LocalMapsLaws
import Canon.FoamCategories.Ball.Proofs.PowerNormal
import Canon.Lemmas.FloerLinks.Ball.ChartLoop.Functor
import Canon.Lemmas.FloerLinks.Core.PictureAlgebra
import Canon.Lemmas.FloerLinks.SameLink.Joined
import Canon.Lemmas.FloerLinks.Sweep.CarriedLoop
import Canon.Lemmas.FloerLinks.Sweep.Proofs.ComparisonStep

/-!
# Chains of carried windows

An isotopy between drawn links is a carried step when its track has, as the map of a movie, that
of a chain map of power zero that carries marks and tracked pieces.  Windows and changes of the
drawing are such steps and steps compose, so a loop of the drawing of a closed braid that is one,
all crossings marked and all arcs tracked, has the identity as its value.

## Main definitions

* `FloerLinks.Sweep.IsCarriedIsotopy`: the carried steps.

## Main results

* `FloerLinks.Sweep.isMovieMap_of_isComparison`: comparisons are maps of movies.
* `FloerLinks.Sweep.IsCarriedIsotopy.of_forall`: from the value of every movie.
* `FloerLinks.Sweep.IsCarriedIsotopy.of_comparison`: changes of the drawing.
* `FloerLinks.Sweep.IsCarriedIsotopy.trans`: steps compose.
* `FloerLinks.Sweep.map_eq_id_of_isCarriedIsotopy`: **such a loop has the identity as value**.
-/

noncomputable section

open GlFoam GlFoam.BraidDrawing FoamCat Knot CategoryTheory
open FloerLinks.LocalMaps
open scoped Manifold ContDiff

namespace FloerLinks.Sweep

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {k : Type} [CommRing k] {n : ℕ}
  {L L' L'' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- A link read with period one and back is drawn alike. -/
theorem draws_ofPeriodOne_iff {D : DrawnDiagram} {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} :
    Draws D (Link.ofPeriodOne L.toPeriodOne (Equiv.refl _)) h ↔ Draws D L h :=
  iff_of_eq (congrArg (fun K => Draws D K h) (Link.ofPeriodOne_toPeriodOne L))

/-- A drawing on the link read with period one, as a drawn link on the link itself. -/
abbrev onLink (A : Drawn L.toPeriodOne) : DrawnLink where
  diagram := A.diagram
  uncoloured := A.uncoloured
  apart := A.apart
  numComponents := n
  link := L
  chart := A.chart
  draws := draws_ofPeriodOne_iff.1 A.draws

/-- Maps of movies of the product cobordism compose. -/
theorem isMovieMap_cylinder_comp {A B C : Drawn L.toPeriodOne}
    (f : KhR N k (onLink A).diagram →ₗ[k] KhR N k (onLink B).diagram)
    (g : KhR N k (onLink B).diagram →ₗ[k] KhR N k (onLink C).diagram)
    (hf : IsMovieMap N k (onLink A) (onLink B) (LinkCobordism.cylinder L) f)
    (hg : IsMovieMap N k (onLink B) (onLink C) (LinkCobordism.cylinder L) g) :
    IsMovieMap N k (onLink A) (onLink C) (LinkCobordism.cylinder L) (g.comp f) :=
  IsMovieMap.comp (X := onLink A) (Y := onLink B) (Z := onLink C) hf hg
    (LinkCobordism.isotopic_cylinder_stack (LinkCobordism.cylinder L))

set_option maxHeartbeats 1000000 in
-- the diagrams of `onLink` and `Drawn.kom` are compared through the instances of the homology
/-- **A comparison is the map of a movie** of the product cobordism. -/
theorem isMovieMap_of_isComparison {A B : Drawn L.toPeriodOne} {φ : A.kom N ⟶ B.kom N}
    (h : IsComparison A B φ) :
    IsMovieMap N k (onLink A) (onLink B) (LinkCobordism.cylinder L)
      (FoamKom.homologyMap k φ) := by
  induction h with
  | @step A B ψ σ F H hF hH hdraw h₀ h₁ =>
    refine .event (X := onLink A) (Y := onLink B) (S := LinkCobordism.cylinder L)
      (E := LinkCobordism.cylinder L)
      (Or.inl ⟨ψ, σ, F, fun _ => L, H, hF.isIsotopyMap, rfl, ⟨fun i => ?_, fun t _ x => Iff.rfl⟩,
        hH, fun t ht => draws_ofPeriodOne_iff.1 (hdraw t ht), h₀, h₁⟩)
      ⟨fun _ => Diffeomorph.refl _ _ _, contDiff_snd, fun _ => rfl, fun _ _ _ => rfl,
        Set.image_id _, fun V φ hφ => hφ⟩
    exact (contMDiff_iff_contDiff.1 (L.contMDiff i)).comp contDiff_snd
  | refl A =>
    rw [FoamKom.homologyMap_id]
    exact isMovieMap_cylinder k (onLink A)
  | @trans A B C φ χ _ _ ih ih' =>
    rw [FoamKom.homologyMap_comp]
    exact isMovieMap_cylinder_comp (A := A) (B := B) (C := C) (FoamKom.homologyMap k φ)
      (FoamKom.homologyMap k χ) ih ih'

variable (N k) in
/-- The track of the isotopy has, as the map of a movie, a chain map of power zero that carries
the marks and the tracked pieces. -/
def IsCarriedIsotopy (a : SameLink.Drawing L) (b : SameLink.Drawing L') {α P : Type*}
    (m : α → Fin a.diagram.numCrossings) (m' : α → Fin b.diagram.numCrossings)
    (π : P → a.diagram.Piece) (π' : P → b.diagram.Piece) (f : Link.Isotopy L L') : Prop :=
  ∃ F : GradedChainMap N a.diagram b.diagram 0, IsCarried F m m' π π' ∧ IsPowerNormal 0 F ∧
    ∀ S : LinkCobordism L L', S.IsTrackOf f →
      IsMovieMap N k a.toDrawnLink b.toDrawnLink S (F.homologyMap k)

variable {a : SameLink.Drawing L} {b : SameLink.Drawing L'} {c : SameLink.Drawing L''}
  {α P : Type*} {m : α → Fin a.diagram.numCrossings} {m' : α → Fin b.diagram.numCrossings}
  {m'' : α → Fin c.diagram.numCrossings} {π : P → a.diagram.Piece} {π' : P → b.diagram.Piece}
  {π'' : P → c.diagram.Piece}

/-- **Windows.**  An isotopy whose movies all have the map of such a chain map. -/
theorem IsCarriedIsotopy.of_forall (hM : Ball.HasOneMovieMap N k) {f : Link.Isotopy L L'}
    {F : GradedChainMap N a.diagram b.diagram 0} (hc : IsCarried F m m' π π')
    (hp : IsPowerNormal 0 F)
    (hF : ∀ S : LinkCobordism L L', S.IsTrackOf f →
      ∀ φ, IsMovieMap N k a.toDrawnLink b.toDrawnLink S φ → φ = F.homologyMap k) :
    IsCarriedIsotopy N k a b m m' π π' f := by
  refine ⟨F, hc, hp, fun S hS => ?_⟩
  obtain ⟨φ, hφ, -⟩ := hM a.toDrawnLink b.toDrawnLink S
  rwa [← hF S hS φ hφ]

/-- **Changes of the drawing.** -/
theorem IsCarriedIsotopy.of_comparison {b : SameLink.Drawing L}
    {m' : α → Fin b.diagram.numCrossings} {π' : P → b.diagram.Piece}
    {F : GradedChainMap N a.diagram b.diagram 0}
    (hF : IsComparison (ofDrawnLink a.toDrawnLink) (ofDrawnLink b.toDrawnLink) (FoamKom.homMk F))
    (hc : IsCarried F m m' π π') (hp : IsPowerNormal 0 F) :
    IsCarriedIsotopy N k a b m m' π π' (Link.Isotopy.refl L) := by
  refine ⟨F, hc, hp, fun S hS => Ball.isMovieMap_of_isotopicB
    (isMovieMap_of_isComparison (L := L) hF) ?_⟩
  exact Ball.isotopicB_of_isIsotopic (Lasagna.GlTwo.isIsotopic_self _) hS
    (Lasagna.GlTwo.isTrackOf_cylinder L)

/-- A carried chain map of degree zero with the map of every track gives a step. -/
theorem IsCarriedIsotopy.of_map {f : Link.Isotopy L L'} {d : ℤ} (e : d = 0)
    {F : GradedChainMap N a.diagram b.diagram d} (hc : IsCarried F m m' π π')
    (hp : IsPowerNormal 0 F) (hF : ∀ S : LinkCobordism L L', S.IsTrackOf f →
      IsMovieMap N k a.toDrawnLink b.toDrawnLink S (F.homologyMap k)) :
    IsCarriedIsotopy N k a b m m' π π' f := by
  subst e
  exact ⟨F, hc, hp, hF⟩

set_option maxHeartbeats 800000 in
-- the homology of the three diagrams is compared through the instances of the coefficients
/-- The composite of two maps of power zero with the maps of the tracks has that of the track of
the composite. -/
theorem compose_isMovieMap {f : Link.Isotopy L L'} {g : Link.Isotopy L' L''} {d d' : ℤ}
    {F : GradedChainMap N a.diagram b.diagram d} {G : GradedChainMap N b.diagram c.diagram d'}
    (hFp : IsPowerNormal 0 F) (hGp : IsPowerNormal 0 G)
    (hFS : ∀ S : LinkCobordism L L', S.IsTrackOf f →
      IsMovieMap N k a.toDrawnLink b.toDrawnLink S (F.homologyMap k))
    (hGS : ∀ S : LinkCobordism L' L'', S.IsTrackOf g →
      IsMovieMap N k b.toDrawnLink c.toDrawnLink S (G.homologyMap k)) :
    IsPowerNormal 0 (FoamKom.compose F G) ∧ ∀ S : LinkCobordism L L'', S.IsTrackOf (f.trans g) →
      IsMovieMap N k a.toDrawnLink c.toDrawnLink S ((FoamKom.compose F G).homologyMap k) := by
  obtain ⟨q, hq, hqn, hqb⟩ := hFp.compose b.uncoloured c.uncoloured (.inl rfl) hGp
  refine ⟨⟨q, by linarith, hqn, fun _ => hqb (add_zero 0)⟩, fun S hS => ?_⟩
  rw [FoamKom.homologyMap_compose]
  exact IsMovieMap.comp (X := a.toDrawnLink) (Y := b.toDrawnLink) (Z := c.toDrawnLink)
    (hFS _ (f.isTrackOf_track (Equiv.refl _) fun _ _ => rfl))
    (hGS _ (g.isTrackOf_track (Equiv.refl _) fun _ _ => rfl))
    (Ball.isotopicB_of_isIsotopic (Lasagna.GlTwo.isIsotopic_self _) hS
      (Lasagna.GlTwo.isTrackOf_stack (f.isTrackOf_track _ _) (g.isTrackOf_track _ _)))

/-- **Steps compose.** -/
theorem IsCarriedIsotopy.trans {f : Link.Isotopy L L'} {g : Link.Isotopy L' L''}
    (hf : IsCarriedIsotopy N k a b m m' π π' f) (hg : IsCarriedIsotopy N k b c m' m'' π' π'' g) :
    IsCarriedIsotopy N k a c m m'' π π'' (f.trans g) := by
  obtain ⟨F, hFc, hFp, hFS⟩ := hf
  obtain ⟨G, hGc, hGp, hGS⟩ := hg
  obtain ⟨hp, hS⟩ := compose_isMovieMap hFp hGp hFS hGS
  exact .of_map (add_zero 0) (hFc.compose hGc) hp hS

/-- Isotopic isotopies are steps alike. -/
theorem IsCarriedIsotopy.of_isIsotopic {f g : Link.Isotopy L L'} (h : f.IsIsotopic g)
    (hf : IsCarriedIsotopy N k a b m m' π π' f) : IsCarriedIsotopy N k a b m m' π π' g := by
  obtain ⟨F, hFc, hFp, hFS⟩ := hf
  exact ⟨F, hFc, hFp, fun S hS => Ball.isMovieMap_of_isotopicB
    (hFS _ (f.isTrackOf_track (Equiv.refl _) fun _ _ => rfl))
    (Ball.isotopicB_of_isIsotopic h (f.isTrackOf_track _ _) hS).symm⟩

/-- **A carried loop of a closed braid has the identity as its value.** -/
theorem map_eq_id_of_isCarriedIsotopy (hN : 1 ≤ N) (hM : Ball.HasOneMovieMap N k)
    (hL : Ball.HasLinkMaps N k) {r : ℕ} {w : List (Fin (r - 1) × Bool)}
    {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {hu : (diagram w).IsUncoloured} {ha : CrossingsApart (diagram w)}
    {hd : Draws (diagram w) L h} {P : Type*} {π : P → (diagram w).Piece}
    (hπ : ∀ p, IsArcPiece p → ∃ q, π q = p) {f : Link.Isotopy L L}
    (hf : IsCarriedIsotopy N k ⟨diagram w, h, hu, ha, hd⟩ ⟨diagram w, h, hu, ha, hd⟩ id id π π
      f) :
    (Ball.linkFunctor hL n).map f = 𝟙 _ := by
  obtain ⟨F, hc, ⟨p, hp, hroot, -⟩, hFS⟩ := hf
  obtain rfl : p = 0 := by linarith
  let a : SameLink.Drawing L := ⟨diagram w, h, hu, ha, hd⟩
  let Q : LinkPicture L := ⟨a.toDrawnLink, LinkCobordism.cylinder L, L, L, Link.Isotopy.refl L,
    Lasagna.GlTwo.isTrackOf_cylinder L⟩
  have hS : (f.track (Equiv.refl _) fun _ _ => rfl).IsTrackOf f := f.isTrackOf_track _ _
  refine ModuleCat.hom_ext (LinearMap.ext fun x => Ball.eval_injective hM Q ?_)
  have key := Ball.isKhRMap_linkFunctor_map hL f hS x Q Q _ _ (hFS _ hS)
    (isotopicB_trans (LinkCobordism.isotopic_cylinder_stack _).symm
      (LinkCobordism.isotopic_stack_cylinder _))
  rw [homologyMap_eq_id_of_isCarried hN k hπ hc hroot] at key
  exact key.symm

end FloerLinks.Sweep
