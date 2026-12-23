/-
The values of cobordisms of drawn links on labelled states.
-/
import Canon.Bridge.Proofs.KhRTwo.BornCircle
import Canon.Bridge.Proofs.KhRTwo.Planar
import Canon.Bridge.Proofs.KhRTwo.SaddleValue
import Canon.Bridge.Proofs.KhRTwo.TrackOutside
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.CircleMaps
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.ShellClasses

/-!
# Values of mirrored cobordisms on labelled states

A cobordism of drawn links acts on the labelled states of their mirror images, on homology and up to
sign, by the value of its mirror image in Bar-Natan's theory.  These values compose, and those of
births, deaths, saddles and isotopies are the usual maps.

## Main definitions

* `KhRTwo.HasMirrorValue S f`: on homology the cobordism `S` has the value `f`.

## Main results

* `KhRTwo.HasMirrorValue.of_isotopicB`, `KhRTwo.HasMirrorValue.stack`.
* `KhRTwo.exists_hasMirrorValue_birth`, `KhRTwo.exists_hasMirrorValue_death`,
  `KhRTwo.exists_hasMirrorValue_saddle`, `KhRTwo.hasMirrorValue_relabel`.
* `KhRTwo.HasMirrorValue.exists_sign_linkClass`: the maps of shells.
-/

noncomputable section

open CategoryTheory FoamCat
open Canon.BarNatan (toKobUpToSign)
open Canon.LinkCobordism (drawnBracket)
open Canon.LinkHomology
open FoamCat.KirbyColour (IsShellImage)
open Lasagna (IsVerticalLink SphereLink)
open FurtherProofs.LasagnaAlgebra
  (isotopicB_mirrorCobordism mirrorCobordism mirrorCobordism_stack)
open TopologicalFour.BallSurfaces (isFormalValue_stack_map)

namespace KhRTwo

variable {X Y Z : DrawnLink} {S S' : Knot.LinkCobordism X.link Y.link}
  {f : Chains ℤ (mirrorDrawn X).diagram →ₗ[ℤ] Chains ℤ (mirrorDrawn Y).diagram}

/-- On homology **the cobordism has the value** `f`, a chain map of the labelled states of the
mirror images. -/
structure HasMirrorValue (S : Knot.LinkCobordism X.link Y.link)
    (f : Chains ℤ (mirrorDrawn X).diagram →ₗ[ℤ] Chains ℤ (mirrorDrawn Y).diagram) : Prop where
  comm : khovanovDifferential ℤ (mirrorDrawn Y).diagram ∘ₗ f =
    f ∘ₗ khovanovDifferential ℤ (mirrorDrawn X).diagram
  exists_formalValue : ∃ ψ : drawnBracket (mirrorDrawn X) ⟶ drawnBracket (mirrorDrawn Y),
    (mirrorCobordism S).toSlab.IsFormalValue (mirrorRecord X).frame.toDrawing
      (mirrorRecord Y).frame.toDrawing ((toKobUpToSign ℤ).map ψ) ∧
    EqOnHomology ℤ f (formalChains ℤ ψ)

/-- The map of a formal value is a value. -/
theorem HasMirrorValue.of_eq {ψ : drawnBracket (mirrorDrawn X) ⟶ drawnBracket (mirrorDrawn Y)}
    (hψ : (mirrorCobordism S).toSlab.IsFormalValue (mirrorRecord X).frame.toDrawing
      (mirrorRecord Y).frame.toDrawing ((toKobUpToSign ℤ).map ψ)) (h : formalChains ℤ ψ = f) :
    HasMirrorValue S f :=
  ⟨h ▸ khovanovDifferential_comp_formalChains ψ, ψ, hψ, .of_eq h.symm⟩

/-- Isotopic cobordisms have the same values. -/
theorem HasMirrorValue.of_isotopicB (h : HasMirrorValue S f) (hS : S'.IsotopicB S) :
    HasMirrorValue S' f := by
  obtain ⟨hc, ψ, hψ, hf⟩ := h
  exact ⟨hc, ψ, hψ.of_isotopic
    (Knot.LinkCobordism.isIsotopicRelBoundary_toSlab (isotopicB_mirrorCobordism hS)), hf⟩

/-- **One cobordism after the other** has the composite value. -/
theorem HasMirrorValue.stack {T : Knot.LinkCobordism Y.link Z.link}
    {g : Chains ℤ (mirrorDrawn Y).diagram →ₗ[ℤ] Chains ℤ (mirrorDrawn Z).diagram}
    (hf : HasMirrorValue S f) (hg : HasMirrorValue T g) : HasMirrorValue (S.stack T) (g ∘ₗ f) := by
  obtain ⟨hf', ψ, hψ, hf⟩ := hf
  obtain ⟨hg', χ, hχ, hg⟩ := hg
  refine ⟨comm_comp hg' hf', ψ ≫ χ, (isFormalValue_stack_map (F := (mirrorRecord X).frame)
    (G := (mirrorRecord Y).frame) (H := (mirrorRecord Z).frame) hψ hχ).of_isotopic
      (Knot.LinkCobordism.isIsotopicRelBoundary_toSlab (mirrorCobordism_stack S T)), ?_⟩
  rw [formalChains_comp]
  exact (hf.comp_left hg').trans (hg.comp_right (khovanovDifferential_comp_formalChains ψ))

/-! ### Elementary cobordisms -/

/-- **Births** put a circle in. -/
theorem exists_hasMirrorValue_birth {s} (hs : s.kind = .birth) (h : Knot.IsBirthStep
    (mirrorRecord X).frame (mirrorRecord Y).frame (mirrorCobordism S) s) :
    ∃ M : (mirrorDrawn X).diagram.addCircle.Relabelling (mirrorDrawn Y).diagram,
      IsAddedCircle (mirrorDrawn X) (mirrorDrawn Y) M ∧ HasMirrorValue S (circleIn M) := by
  obtain ⟨M, hM, ψ, hψ, he⟩ := exists_value_of_isBirthStep hs h
  exact ⟨M, hM, .of_eq hψ he⟩

/-- **Deaths** take a circle out. -/
theorem exists_hasMirrorValue_death {s} (hs : s.kind = .death) (h : Knot.IsDeathStep
    (mirrorRecord X).frame (mirrorRecord Y).frame (mirrorCobordism S) s) :
    ∃ M : (mirrorDrawn Y).diagram.addCircle.Relabelling (mirrorDrawn X).diagram,
      IsAddedCircle (mirrorDrawn Y) (mirrorDrawn X) M ∧ HasMirrorValue S (circleOut M) := by
  obtain ⟨M, hM, ψ, hψ, he⟩ := exists_value_of_isDeathStep hs h
  exact ⟨M, hM, .of_eq hψ he⟩

/-- **Saddles** have the map of a saddle of the diagrams. -/
theorem exists_hasMirrorValue_saddle {s} (hs : s.kind = .saddle) (h : Knot.IsSaddleStep
    (mirrorRecord X).frame (mirrorRecord Y).frame (mirrorCobordism S) s) :
    ∃ (C : Canon.LinkDiagram) (b : C.SaddleBand) (L L' : Canon.Link) (_ : C.Drawing L)
      (_ : (C.saddle b).Drawing L') (pre : (mirrorDrawn X).diagram.Relabelling C)
      (post : (C.saddle b).Relabelling (mirrorDrawn Y).diagram), IsSaddled pre post ∧
        HasMirrorValue S (saddleMap pre post) := by
  obtain ⟨C, b, L, L', V, V', pre, post, hp, ψ, hψ, he⟩ := exists_value_of_isSaddleStep hs h
  exact ⟨C, b, L, L', V, V', pre, post, hp, .of_eq hψ he⟩

/-- **Isotopies of the plane** relabel the states. -/
theorem hasMirrorValue_relabel {M : (mirrorDrawn X).diagram.Relabelling (mirrorDrawn Y).diagram}
    (hM : (mirrorCobordism S).toSlab.IsPlanarIsotopyPiece 0 1 (mirrorDrawn X).drawing
      (mirrorDrawn Y).drawing M) : HasMirrorValue S (relabelChains ℤ M) := by
  obtain ⟨ψ, hψ, he, -⟩ := exists_isFormalValue_relabel hM
  exact .of_eq hψ he

/-! ### Shells -/

section Shells

variable {k : Type} [Field k] {A : Lasagna.Theory.{0} k 2}
  {e : ∀ (X : DrawnLink) (K : SphereLink), IsVerticalLink K X.link → ∀ p,
    A.space K p ≃ₗ[k] KhR.part 2 k X.diagram (framedDegree 2 X p)}
  {K K' : SphereLink} {hK : IsVerticalLink K X.link} {hK' : IsVerticalLink K' Y.link}
  {E : Lasagna.Diagram (fun _ : Unit => K) K'}

/-- An integral chain map is a chain map over every ring. -/
theorem comm_extendStates (hf : khovanovDifferential ℤ (mirrorDrawn Y).diagram ∘ₗ f =
    f ∘ₗ khovanovDifferential ℤ (mirrorDrawn X).diagram) :
    khovanovDifferential k (mirrorDrawn Y).diagram ∘ₗ extendStates k f =
      extendStates k f ∘ₗ khovanovDifferential k (mirrorDrawn X).diagram :=
  hom_ext_castStates fun v => by
    simp only [LinearMap.comp_apply, extendStates_castStates, khovanovDifferential_castStates]
    exact congrArg _ (LinearMap.congr_fun hf v)

/-- **Cobordisms in shells act on classes by their values**, up to one sign. -/
theorem HasMirrorValue.exists_sign_linkClass [CharZero k] (he : ActsByMovies e)
    (hE : E.IsShellOver S) (hS : HasMirrorValue S f) : ∃ ε : ℤˣ, ∀ p q (x : A.space K p)
      (y : A.space K' q), IsShellImage E x y → linkClass e Y hK' q y = (ε : ℤ) •
        stateClassMap (extendStates k f) (comm_extendStates hS.comm) (linkClass e X hK p x) := by
  obtain ⟨hf, ψ, hψ, hf'⟩ := hS
  obtain ⟨ε, h⟩ := KhRTwo.exists_sign_linkClass hK hK' he hE hψ
  refine ⟨ε, fun p q x y hxy => (h p q x y hxy).trans (congrArg _ ?_)⟩
  refine (EqOnHomology.stateClassMap_eq (i := p.1) (j := -(framedDegree 2 X p).2) ?_ _ _ ?_).symm
  · have e : formalChains k ψ = extendStates k (formalChains ℤ ψ) := hom_ext_castStates fun v => by
      rw [extendStates_castStates, formalChains_castStates]
    exact e ▸ hf'.extendStates
  · exact range_linkClass e hK p ▸ LinearMap.mem_range_self _ x

end Shells

end KhRTwo

end
