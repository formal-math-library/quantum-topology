/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FloerLinks.MovieDegree.Euler
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Assembly.Morphism
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Assembly.Proofs.Class
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Classes
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Extension
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Marks.ClosedMarks
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Patching.Movie
import Canon.Lemmas.FurtherTheorems.TangleMovieMap.Shifts

/-!
# The class of a closed movie

Let all frames of a movie of tangles be closed by the mirror image of the first frame.  A composite
of maps assigned to the steps of the movie, tensored with the identity of the mirror image, induces
on link homology the class of the closed cobordism.  So this class is the same for all movies that
present one tangle cobordism.  The case of one step is taken as a hypothesis here.

## Main definitions

* `FurtherTheorems.TangleCobordism.closedDatum`: the marked diagram of a closed frame.
* `FurtherTheorems.TangleCobordism.eulerShift`: the shift of the map of a link cobordism.
* `FurtherTheorems.TangleCobordism.AreMapsOf`: maps of two frames that induce the class of a cobordism
  between the closed frames.
* `FurtherTheorems.TangleCobordism.composites`: the composites of maps of chains along a movie.
* `FurtherTheorems.TangleCobordism.StepsHaveMaps`: the case of one step.

## Main results

* `FurtherTheorems.TangleCobordism.exists_isClass_of_isComposite`: the composites in `K_w` are the
  classes of those on chains.
* `FurtherTheorems.TangleCobordism.exists_areMapsOf`: the maps of all movies of a tangle cobordism.
-/

open CategoryTheory AlgebraicTopology KhovanovRozansky

noncomputable section

namespace FurtherTheorems.TangleCobordism

open FurtherTheorems.TangleMovie (Frame Movie Step movieQuiver stepShift IsAssignedMap IsClass)

variable {a b n : ℕ} {ε : Fin a ⊕ Fin b → Bool} {F G H I : Frame ε}
  {c d : Fin G.numArcs ≃ Fin F.numArcs} {c' d' : Fin H.numArcs ≃ Fin F.numArcs}
  {c'' d'' : Fin I.numArcs ≃ Fin F.numArcs}

/-- The marks of two frames on the frame `G`, closed by the mirror image of `F`. -/
def closedDatum (he : EndsAgree F.tangle G.tangle c d) :
    ClosureDatum F.diagram G.diagram (exists_isClosedMarks he).choose.linkMarking :=
  (exists_isClosedMarks he).choose_spec.choose

theorem isClosedMarks_closedDatum (he : EndsAgree F.tangle G.tangle c d) :
    IsClosedMarks _ (closedDatum he) :=
  (exists_isClosedMarks he).choose_spec.choose_spec

/-- There are maps in `A`, and all of them are morphisms of the complexes of two frames that are
closed by the mirror image of `F`; with the identity of the mirror image they induce on link
homology the class of the link cobordism `E`. -/
structure AreMapsOf (hn : 0 < n) (he : EndsAgree F.tangle G.tangle c d)
    (he' : EndsAgree F.tangle H.tangle c' d')
    (E : Knot.LinkCobordism (closedFrame he).link (closedFrame he').link)
    (A : Set (G.diagram.Chain n →ₗ[ℚ] H.diagram.Chain n)) : Prop where
  nonempty : A.Nonempty
  isMorphism : ∀ f ∈ A, IsMorphism
    (eulerCharacteristic E.surface + G.diagram.code.numCrossings + H.diagram.code.numCrossings)
    ((1 - n) * eulerCharacteristic E.surface) f
  hasClass : ∀ f ∈ A, ∃ g, (closedDatum he).Extends (closedDatum he') f g ∧
    HasClass g (linkClass hn (K := closedFrame he) (K' := closedFrame he') E)

/-- The shift `⟨χ⟩{(n - 1) χ}` of the map of a cobordism with the Euler characteristic `χ`. -/
def eulerShift (n : ℕ) (χ : ℤ) : ZMod 2 × ℤ :=
  (χ, (n - 1) * χ)

theorem eulerShift_zero : eulerShift n 0 = 0 :=
  Prod.ext Int.cast_zero (mul_zero _)

theorem eulerShift_add (χ χ' : ℤ) : eulerShift n χ + eulerShift n χ' = eulerShift n (χ + χ') :=
  Prod.ext (Int.cast_add _ _).symm (mul_add _ _ _).symm

/-- The shift in the map of a step is that of the Euler characteristic of a change of its kind. -/
theorem stepShift_eq_eulerShift (κ : Option Knot.MoveKind) :
    stepShift n κ = eulerShift n (κ.elim 0 stepEulerCharacteristic) := by
  rcases κ with _ | _ | _ | _ | _ | _
  all_goals simp [stepShift, eulerShift, stepEulerCharacteristic]
  all_goals rfl

variable {hn : 0 < n} {he : EndsAgree F.tangle G.tangle c d}
  {he' : EndsAgree F.tangle H.tangle c' d'} {he'' : EndsAgree F.tangle I.tangle c'' d''}
  {E E₁ : Knot.LinkCobordism (closedFrame he).link (closedFrame he').link}
  {E' : Knot.LinkCobordism (closedFrame he').link (closedFrame he'').link}
  {A : Set (G.diagram.Chain n →ₗ[ℚ] H.diagram.Chain n)}
  {A' : Set (H.diagram.Chain n →ₗ[ℚ] I.diagram.Chain n)}

/-- Isotopic cobordisms have the same maps. -/
theorem AreMapsOf.congr (h : AreMapsOf hn he he' E A) (hE : E.IsotopicB E₁) :
    AreMapsOf hn he he' E₁ A := by
  have e := Knot.LinkCobordism.eulerCharacteristic_congr hE
  refine ⟨h.nonempty, e ▸ h.isMorphism, fun f hf => ?_⟩
  rw [← linkClass_congr (K := closedFrame he) (K' := closedFrame he') hn hE]
  exact h.hasClass f hf

/-- The maps of a cobordism as morphisms to a shifted complex. -/
theorem AreMapsOf.isMorphism_eulerShift (h : AreMapsOf hn he he' E A)
    {f : G.diagram.Chain n →ₗ[ℚ] H.diagram.Chain n} (hf : f ∈ A) :
    let s := eulerShift n (eulerCharacteristic E.surface)
    IsMorphism (chainParity G.diagram H.diagram s) (-s.2) f := by
  have := h.isMorphism f hf
  rwa [← neg_sub, neg_mul] at this

theorem eulerCharacteristic_cylinder (he : EndsAgree F.tangle G.tangle c d) :
    eulerCharacteristic (Knot.LinkCobordism.cylinder (closedFrame he).link).surface = 0 :=
  Knot.LinkCobordism.eulerCharacteristic_of_traced _ (fun _ => (closedFrame he).link)
    (fun i => ((closedFrame he).link.contDiff i).comp contDiff_snd) fun _ _ _ => Iff.rfl

/-- The identity is a map of the cylinder. -/
theorem areMapsOf_cylinder (hn : 0 < n) (he : EndsAgree F.tangle G.tangle c d) :
    AreMapsOf hn he he (Knot.LinkCobordism.cylinder _) {LinearMap.id} := by
  refine ⟨⟨_, rfl⟩, ?_, ?_⟩
  · rintro _ rfl
    rw [eulerCharacteristic_cylinder, mul_zero, Int.cast_zero, zero_add, CharTwo.add_self_eq_zero]
    exact isMorphism_id
  · rintro _ rfl
    refine ⟨LinearMap.id, ClosureDatum.extends_id _, ?_⟩
    rw [linkClass, frameClass_eq_id_of_isPlanarIsotopy hn
      (Knot.Frame.isPlanarIsotopy_cylinder_self _), Category.id_comp, Iso.inv_hom_id]
    exact hasClass_id

/-- The composites of the maps of two cobordisms are maps of the stack. -/
theorem AreMapsOf.comp (h : AreMapsOf hn he he' E A) (h' : AreMapsOf hn he' he'' E' A') :
    AreMapsOf hn he he'' (E.stack E') (Set.image2 (fun f g => g ∘ₗ f) A A') := by
  refine ⟨h.nonempty.image2 h'.nonempty, ?_, ?_⟩
  · rintro _ ⟨f, hf, g, hg, rfl⟩
    convert (h.isMorphism f hf).comp (h'.isMorphism g hg) using 1
    · rw [Knot.LinkCobordism.eulerCharacteristic_surface_stack, Int.cast_add]
      linear_combination -CharTwo.add_self_eq_zero (H.diagram.code.numCrossings : ZMod 2)
    · rw [Knot.LinkCobordism.eulerCharacteristic_surface_stack, mul_add]
  · rintro _ ⟨f, hf, g, hg, rfl⟩
    obtain ⟨f', e, hf'⟩ := h.hasClass f hf
    obtain ⟨g', e', hg'⟩ := h'.hasClass g hg
    refine ⟨g' ∘ₗ f', e'.comp e, ?_⟩
    rw [linkClass_stack (K := closedFrame he) (K' := closedFrame he') (K'' := closedFrame he'')]
    exact hf'.comp hg'

/-- The composites of maps of chains assigned to the steps of a movie. -/
def composites (n : ℕ) {F : Frame ε} : ∀ {G : Frame ε}, Movie F G →
    Set (F.diagram.Chain n →ₗ[ℚ] G.diagram.Chain n)
  | _, @Quiver.Path.nil _ (movieQuiver _) _ => {LinearMap.id}
  | _, @Quiver.Path.cons _ (movieQuiver _) _ _ _ z s =>
    Set.image2 (fun f g => g ∘ₗ f) (composites n z) {f | IsAssignedMap s.marks n s.kind f}

/-- A composite in `K_w` of the maps of the steps is the class of a composite of maps of chains. -/
theorem exists_isClass_of_isComposite (z : Movie F G) {t : ZMod 2 × ℤ}
    {φ : ShiftedHom (F.diagram.complex n) (G.diagram.complex n) t} (h : z.IsComposite n φ) :
    ∃ f ∈ composites n z, IsClass φ f := by
  induction z generalizing t with
  | nil =>
    obtain ⟨h, rfl⟩ := h
    exact ⟨_, rfl, TangleMovieMap.isClass_id _ h⟩
  | cons z s ih =>
    obtain ⟨r, h, ψ, χ, hψ, ⟨g, hg, hχ⟩, rfl⟩ := h
    obtain ⟨f, hf, hψ⟩ := ih hψ
    exact ⟨g ∘ₗ f, ⟨f, hf, g, hg, rfl⟩, TangleMovieMap.isClass_comp hψ hχ h⟩

/-- The maps assigned to a step between frames that are closed by the mirror image of `F` are maps
of the closed part of a tangle cobordism that shows the step, and this part has the Euler
characteristic of a change of this kind. -/
def StepsHaveMaps (hn : 0 < n) (F : Frame ε) : Prop :=
  ∀ ⦃G H I : Frame ε⦄ ⦃c d : Fin G.numArcs ≃ Fin F.numArcs⦄ ⦃c' d' : Fin H.numArcs ≃ Fin F.numArcs⦄
    (he : EndsAgree F.tangle G.tangle c d) (he' : EndsAgree F.tangle H.tangle c' d')
    (κ : Option Knot.MoveKind) (R : G.diagram.Mark → H.diagram.Mark → Prop)
    (S : TangleMovie.TangleCobordism F.tangle I.tangle) (r t : ℝ)
    (E : Knot.LinkCobordism (closedFrame he).link (closedFrame he').link), S.Shows G H κ R r t →
      IsClosedPart F.tangle S.carrier r t E → AreMapsOf hn he he' E {f | IsAssignedMap R n κ f} ∧
        eulerCharacteristic E.surface = κ.elim 0 stepEulerCharacteristic

/-- **The maps of the movies of a tangle cobordism.** If the maps assigned to steps are maps of the
closed parts, then the composites of all movies of a tangle cobordism are maps of one link
cobordism, the closed tangle cobordism, and in `K_w` there are such composites. -/
theorem exists_areMapsOf (step : StepsHaveMaps hn F)
    (S : TangleMovie.TangleCobordism F.tangle G.tangle) :
    ∃ (c d : Fin G.numArcs ≃ Fin F.numArcs) (he : EndsAgree F.tangle G.tangle c d)
      (X : Knot.LinkCobordism (closedFrame (.refl F.tangle)).link (closedFrame he).link),
      IsClosedPart F.tangle S.carrier 0 1 X ∧ ∀ z : Movie F G, z.Presents S →
        AreMapsOf hn (.refl F.tangle) he X (composites n z) ∧
          ∃ φ : ShiftedHom (F.diagram.complex n) (G.diagram.complex n)
            (eulerShift n (eulerCharacteristic X.surface)), z.IsComposite n φ := by
  obtain ⟨c, d, he, X, hX, h⟩ := exists_closedCobordism S
  refine ⟨c, d, he, X, hX, fun z hz => h z hz (fun {G} _ _ he z X =>
    AreMapsOf hn (.refl F.tangle) he X (composites n z) ∧
      ∃ φ : ShiftedHom (F.diagram.complex n) (G.diagram.complex n)
        (eulerShift n (eulerCharacteristic X.surface)), z.IsComposite n φ) ⟨?_, ?_, ?_⟩⟩
  · intro G c d he m X Y hXY hm
    exact ⟨hm.1.congr hXY, Knot.LinkCobordism.eulerCharacteristic_congr hXY ▸ hm.2⟩
  · have e := (congrArg (eulerShift n) (eulerCharacteristic_cylinder (.refl F.tangle))).trans
      eulerShift_zero
    exact ⟨areMapsOf_cylinder hn _, .mk₀ _ e (𝟙 _), e, rfl⟩
  · intro G H c d c' d' he he' m s X I S r t E hm hs hE
    obtain ⟨h₁, h₂⟩ := step he he' _ _ S r t E hs hE
    obtain ⟨ψ, hψ⟩ := hm.2
    obtain ⟨f, hf⟩ := h₁.nonempty
    have e : stepShift n s.kind = eulerShift n (eulerCharacteristic E.surface) :=
      (stepShift_eq_eulerShift s.kind).trans (congrArg _ h₂.symm)
    have hf' : IsMorphism (chainParity G.diagram H.diagram (stepShift n s.kind))
      (-(stepShift n s.kind).2) f := e ▸ h₁.isMorphism_eulerShift hf
    obtain ⟨χ, hχ⟩ := hf'.exists_isClass
    refine ⟨hm.1.comp h₁, ψ.comp χ ?_, _, _, ψ, χ, hψ, ⟨f, hf, hχ⟩, rfl⟩
    rw [e, eulerShift_add, Knot.LinkCobordism.eulerCharacteristic_surface_stack, add_comm]

end FurtherTheorems.TangleCobordism
