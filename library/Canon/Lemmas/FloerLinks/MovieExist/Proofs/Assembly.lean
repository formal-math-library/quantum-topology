/-
Properties of cobordisms between drawn links, from the elementary steps.
-/
import Canon.Lemmas.FloerLinks.Ball.MovieCore
import Canon.Bridge.Proofs.Knot.Movie.Exist.Existence

/-!
# Cobordisms between drawn links, from the elementary steps

A cobordism between drawn links is, up to isotopy, a stack of elementary steps between frames.  So a
property that passes along isotopies and stacks holds of all of them once links in general position
can be drawn, the property holds of the products between two drawings of one link, and it holds of
every elementary step between some drawings of its ends.  Such a property is that of having a map of
a movie.

## Main definitions

* `FloerLinks.MovieExist.IsStackClosed`: the property passes along isotopies and stacks.
* `FloerLinks.MovieExist.HasDrawnSlices`: links in general position can be drawn.
* `FloerLinks.MovieExist.HoldsOnProducts`: it holds between two drawings of one link.
* `FloerLinks.MovieExist.HoldsOnSteps`: it holds of the steps of one kind.
* `FloerLinks.MovieExist.HoldsOnPlanarEvents`: it holds of the isotopies of the plane.
* `FloerLinks.MovieExist.HasMovieMap`: the cobordism has a map of a movie.
* `FloerLinks.MovieExist.HasMovieMaps`, `FloerLinks.MovieExist.HasUniqueMovieMaps`: the two
  halves of `FloerLinks.Ball.HasOneMovieMap`.

## Main results

* `FloerLinks.MovieExist.IsStackClosed.holds`: the property from the steps.
* `FloerLinks.MovieExist.isStackClosed_hasMovieMap`: maps of movies.
* `FloerLinks.MovieExist.hasOneMovieMap_of_steps`: the core fact from the steps and uniqueness.
-/

noncomputable section

open FoamCat Knot
open scoped Manifold ContDiff

namespace FloerLinks.MovieExist

/-- Every link with a regular projection is, up to its parametrization, the link of a drawn
link. -/
def HasDrawnSlices : Prop :=
  ∀ (n : ℕ) (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (P : Diagram.PlaneDiagram n), P.IsProjectionOf L →
    ∃ X : DrawnLink, (LinkCobordism.cylinder L).toSlab.IsSliceAt 0 X.link.toPeriodOne

section Properties

variable (P : ∀ ⦃X Y : DrawnLink⦄, LinkCobordism X.link Y.link → Prop)

/-- The property of cobordisms between drawn links passes along isotopies and stacks. -/
structure IsStackClosed : Prop where
  /-- It passes along isotopies. -/
  isotopic : ∀ {X Y : DrawnLink} {S S' : LinkCobordism X.link Y.link}, S'.IsotopicB S → P S → P S'
  /-- It passes to stacks. -/
  stack : ∀ {X Y Z : DrawnLink} {S : LinkCobordism X.link Y.link} {S' : LinkCobordism Y.link Z.link},
    P S → P S' → P (S.stack S')

/-- The property holds of the products between two drawn links on one oriented link. -/
def HoldsOnProducts : Prop :=
  ∀ (X X' : DrawnLink) (T : LinkCobordism X.link X'.link),
    (LinkCobordism.cylinder X.link).SameFrames T → P T

/-- The property holds of the elementary cobordism of each step of the kind `K` between some
drawings of its ends; of a third move it is asked only if every dart is carried. -/
def HoldsOnSteps (K : MoveKind) : Prop :=
  ∀ (X Y : Σ P : Diagram.PD, P.Orientation) (F : Frame X) (G : Frame Y)
    (E : LinkCobordism F.link G.link) (s : MovieStep X Y), s.kind = K → s.IsRealizedBy F G E →
    (K = .reidemeister → X.1.numCrossings = Y.1.numCrossings → ∀ d, ∃ d', s.dart d d') →
    ∃ (A B : DrawnLink) (T : LinkCobordism A.link B.link), E.SameFrames T ∧ P T

/-- The property holds of the cobordisms with the map of an isotopy of the plane. -/
def HoldsOnPlanarEvents (N : ℕ) : Prop :=
  ∀ ⦃X Y : DrawnLink⦄ (E : LinkCobordism X.link Y.link) (f), IsPlanarEvent N ℤ X Y E f → P E

/-- The property holds of all cobordisms with this surface between drawn links on its ends. -/
def HoldsAlong {n₀ n₁ : ℕ}
    {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
    {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
    (S : LinkCobordism L₀ L₁) : Prop :=
  ∀ (X Y : DrawnLink) (T : LinkCobordism X.link Y.link), S.SameFrames T → P T

end Properties

namespace IsStackClosed

variable {P : ∀ ⦃X Y : DrawnLink⦄, LinkCobordism X.link Y.link → Prop} (hP : IsStackClosed P)
  {n₀ n₁ n₂ : ℕ} {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
  {L₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₂}

include hP

/-- The property holds along a surface, if it does between some drawings of its ends. -/
theorem holdsAlong_of_drawings (hcyl : HoldsOnProducts P) {E : LinkCobordism L₀ L₁}
    {A B : DrawnLink} {T₀ : LinkCobordism A.link B.link} (hT₀ : E.SameFrames T₀) (h : P T₀) :
    HoldsAlong P E := by
  intro X Y T hT
  have hTT : T₀.SameFrames T := hT₀.symm.trans hT
  set cX := LinkCobordism.cylinder X.link
  set cB := LinkCobordism.cylinder B.link
  obtain ⟨C₁, hC₁⟩ := cX.exists_sameFrames_of_isSliceAt (M₀ := X.link) (M₁ := A.link)
    cX.toSlab.slice_zero
    (Canon.LinkCobordism.IsSliceAt.transfer T.toSlab.slice_zero
      ((hTT.isSliceAt_iff ⟨le_rfl, zero_le_one⟩).1 T₀.toSlab.slice_zero) cX.toSlab.slice_one)
  obtain ⟨C₂, hC₂⟩ := cB.exists_sameFrames_of_isSliceAt (M₀ := B.link) (M₁ := Y.link)
    cB.toSlab.slice_zero
    (Canon.LinkCobordism.IsSliceAt.transfer T₀.toSlab.slice_one
      ((hTT.isSliceAt_iff ⟨zero_le_one, le_rfl⟩).2 T.toSlab.slice_one) cB.toSlab.slice_one)
  have hiso : T₀.IsotopicB (((LinkCobordism.cylinder A.link).stack T₀).stack cB) :=
    (LinkCobordism.isotopic_cylinder_stack T₀).comp (LinkCobordism.isotopic_stack_cylinder _)
  obtain ⟨T', hT', hTT'⟩ := hTT.exists_isotopicB hiso
  have hA : (LinkCobordism.cylinder A.link).SameFrames C₁ :=
    ((LinkCobordism.sameFrames_cylinder T.toSlab.slice_zero
      ((hTT.isSliceAt_iff ⟨le_rfl, zero_le_one⟩).1 T₀.toSlab.slice_zero)).symm).trans hC₁
  have hT'' : ((C₁.stack T₀).stack C₂).SameFrames T' :=
    (((hA.stack (LinkCobordism.SameFrames.refl T₀)).stack hC₂).symm).trans hT'
  exact hP.isotopic (hTT'.comp hT''.symm.isotopicB)
    (hP.stack (hP.stack (hcyl X A C₁ hC₁) h) (hcyl B Y C₂ hC₂))

/-- Holding along a surface passes along isotopies. -/
theorem holdsAlong_isotopicB {S S' : LinkCobordism L₀ L₁} (h : S'.IsotopicB S)
    (hS : HoldsAlong P S) : HoldsAlong P S' := fun A B _ hT =>
  let ⟨T', hT', hiso⟩ := hT.exists_isotopicB h
  hP.isotopic hiso (hS A B T' hT')

/-- Holding along surfaces passes to their stack, if the middle link can be drawn. -/
theorem holdsAlong_stack (hdraw : HasDrawnSlices) {S : LinkCobordism L₀ L₁}
    {S' : LinkCobordism L₁ L₂} {D : Diagram.PlaneDiagram n₁} (hD : D.IsProjectionOf L₁)
    (hS : HoldsAlong P S) (hS' : HoldsAlong P S') : HoldsAlong P (S.stack S') := by
  intro A C T hT
  obtain ⟨B, hB⟩ := hdraw n₁ L₁ D hD
  obtain ⟨T₁, hT₁⟩ := S.exists_sameFrames_of_isSliceAt (M₀ := A.link) (M₁ := B.link)
    (Canon.LinkCobordism.IsSliceAt.transfer (S.stack S').toSlab.slice_zero
      ((hT.isSliceAt_iff ⟨le_rfl, zero_le_one⟩).2 T.toSlab.slice_zero) S.toSlab.slice_zero)
    (Canon.LinkCobordism.IsSliceAt.transfer (LinkCobordism.cylinder L₁).toSlab.slice_zero hB
      S.toSlab.slice_one)
  obtain ⟨T₂, hT₂⟩ := S'.exists_sameFrames_of_isSliceAt (M₀ := B.link) (M₁ := C.link)
    (Canon.LinkCobordism.IsSliceAt.transfer (LinkCobordism.cylinder L₁).toSlab.slice_zero hB
      S'.toSlab.slice_zero)
    (Canon.LinkCobordism.IsSliceAt.transfer (S.stack S').toSlab.slice_one
      ((hT.isSliceAt_iff ⟨zero_le_one, le_rfl⟩).2 T.toSlab.slice_one) S'.toSlab.slice_one)
  exact hP.isotopic (hT.symm.trans (hT₁.stack hT₂)).isotopicB
    (hP.stack (hS A B T₁ hT₁) (hS' B C T₂ hT₂))

/-- Holding along a surface is closed under the steps of movies. -/
theorem isMovieClosed (hdraw : HasDrawnSlices) (hcyl : HoldsOnProducts P)
    (hstep : ∀ K, HoldsOnSteps P K) :
    IsMovieClosed fun {X Y} (F : Frame X) (G : Frame Y) (S : LinkCobordism F.link G.link) =>
      HoldsAlong P S where
  isotopic h hS := hP.holdsAlong_isotopicB h.symm hS
  step hs _ htot := by
    obtain ⟨A, B, T, hT, h⟩ := hstep _ _ _ _ _ _ _ rfl hs htot
    exact hP.holdsAlong_of_drawings hcyl hT h
  stack {_ _ _ _ G _ _ _} hS hS' := hP.holdsAlong_stack hdraw G.isProjectionOf hS hS'

/-- **The property holds of every cobordism between drawn links**, if links can be drawn and it
holds of products and steps. -/
theorem holds (hdraw : HasDrawnSlices) (hcyl : HoldsOnProducts P)
    (hstep : ∀ K, HoldsOnSteps P K) {X Y : DrawnLink} (S : LinkCobordism X.link Y.link) : P S := by
  obtain ⟨-, ⟨D, hD⟩, -⟩ := X.draws
  obtain ⟨Q, o, comp, par, hm⟩ := Diagram.PD.exists_presents D
  obtain ⟨-, ⟨D', hD'⟩, -⟩ := Y.draws
  obtain ⟨Q', o', comp', par', hm'⟩ := Diagram.PD.exists_presents D'
  let F : Frame ⟨Q, o⟩ := ⟨_, X.link, D, hD, comp, par, hm,
    (Finite.equivFinOfCardEq hm.2.2.2.2.2.2.symm).symm⟩
  let G : Frame ⟨Q', o'⟩ := ⟨_, Y.link, D', hD', comp', par', hm',
    (Finite.equivFinOfCardEq hm'.2.2.2.2.2.2.symm).symm⟩
  exact (hP.isMovieClosed hdraw hcyl hstep).all F G S X Y S (LinkCobordism.SameFrames.refl S)

end IsStackClosed

section Maps

variable (N : ℕ) (k : Type) [CommRing k]

/-- The cobordism has a map of a movie. -/
abbrev HasMovieMap ⦃X Y : DrawnLink⦄ (S : LinkCobordism X.link Y.link) : Prop :=
  ∃ f, IsMovieMap N k X Y S f

/-- Every cobordism between drawn links has some map of a movie. -/
def HasMovieMaps : Prop :=
  ∀ (X Y : DrawnLink) (S : LinkCobordism X.link Y.link), HasMovieMap N k S

/-- The movies presenting one cobordism have at most one map. -/
def HasUniqueMovieMaps : Prop :=
  ∀ (X Y : DrawnLink) (S : LinkCobordism X.link Y.link)
    (f g : KhR N k X.diagram →ₗ[k] KhR N k Y.diagram),
    IsMovieMap N k X Y S f → IsMovieMap N k X Y S g → f = g

/-- Two drawn links on one oriented link are joined by a map along a product. -/
abbrev HasSameLinkMaps : Prop := HoldsOnProducts (HasMovieMap N k)

/-- The elementary cobordism of each step of the kind `K` has a map between some drawings of its
ends. -/
abbrev HasStepMaps (K : MoveKind) : Prop := HoldsOnSteps (HasMovieMap N k) K

variable {N k}

/-- Having a map of a movie passes along isotopies and stacks. -/
theorem isStackClosed_hasMovieMap : IsStackClosed (HasMovieMap N k) where
  isotopic hiso := fun ⟨f, hf⟩ => by
    cases hf with
    | event he hE => exact ⟨_, .event he (hiso.comp hE)⟩
    | comp h₁ h₂ hE => exact ⟨_, .comp h₁ h₂ (hiso.comp hE)⟩
  stack := fun ⟨_, hf⟩ ⟨_, hg⟩ => ⟨_, .comp hf hg (LinkCobordism.SameFrames.refl _).isotopicB⟩

/-- Isotopies of the plane have maps. -/
theorem holdsOnPlanarEvents_hasMovieMap : HoldsOnPlanarEvents (HasMovieMap N k) N :=
  fun _ _ E _ ⟨ψ, σ, F, Φ, H, hF, _, h⟩ =>
    ⟨F.homologyMap k, .event (.inl ⟨ψ, σ, F, Φ, H, hF, rfl, h⟩)
      (LinkCobordism.SameFrames.refl E).isotopicB⟩

/-- Every cobordism between drawn links has a map, if links can be drawn and the steps have
maps. -/
theorem hasMovieMaps_of_steps (hdraw : HasDrawnSlices) (hcyl : HasSameLinkMaps N k)
    (hstep : ∀ K, HasStepMaps N k K) : HasMovieMaps N k := fun _ _ =>
  isStackClosed_hasMovieMap.holds hdraw hcyl hstep

/-- The core fact about maps of movies, from the steps and uniqueness. -/
theorem hasOneMovieMap_of_steps (hdraw : HasDrawnSlices) (hcyl : HasSameLinkMaps N k)
    (hstep : ∀ K, HasStepMaps N k K) (huniq : HasUniqueMovieMaps N k) :
    Ball.HasOneMovieMap N k := fun X Y S =>
  let ⟨f, hf⟩ := hasMovieMaps_of_steps hdraw hcyl hstep X Y S
  ⟨f, hf, fun g hg => huniq X Y S g f hg hf⟩

end Maps

end FloerLinks.MovieExist

end
