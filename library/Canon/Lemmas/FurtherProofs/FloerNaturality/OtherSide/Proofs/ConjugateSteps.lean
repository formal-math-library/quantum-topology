/-
The steps of the Floer complexes on the other sides are those of the conjugate structure.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ChainSteps.Proofs.ChainFunctor
import Canon.Lemmas.FurtherProofs.FloerNaturality.Conjugation.ConjugateMaps
import Canon.Lemmas.FurtherProofs.FloerNaturality.OtherSide.Proofs.Comparison

/-!
# Conjugation and the other sides

The conjugate of a vertex is a vertex over the other side, for the conjugate structure, with an
isomorphic complex. So, when conjugation carries the identifications over each side and the
isomorphisms for bends to those of the conjugate structure, the functor of steps of the Floer
complexes read on the other sides is isomorphic to that of the conjugate structure.

## Main definitions

* `FurtherProofs.FloerNaturality.conjugateIso`: the complex at the conjugate of a vertex.
* `FurtherProofs.FloerNaturality.conjugated`: an isomorphism read on the conjugates.

## Main results

* `FurtherProofs.FloerNaturality.isSimpleOffLower_otherSides`: loops on the other sides.
-/

open CategoryTheory Metric Set FloerAnalysis HeegaardFloer HeegaardFloer.Conjugation
  FurtherTheory.FloerNaturality
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- An isomorphism in the middle of three, read through two squares. -/
private theorem trans_eq_of_squares {C : Type*} [Category C] {A A' A'' B B' B'' N N' N₁ N₁' : C}
    {i : A ≅ N} {m : N ≅ N'} {c : N' ≅ B} {a : A ≅ A'} {b : B ≅ B'} {e : N ≅ N₁} {e' : N' ≅ N₁'}
    {j : A' ≅ A''} {k : A'' ≅ N₁} {l : B' ≅ B''} {c₁ : N₁' ≅ B'} {c₂ : N₁' ≅ B''}
    (h₁ : i ≪≫ e = a ≪≫ j ≪≫ k) (h₂ : c ≪≫ b = e' ≪≫ c₁) (h₃ : c₁ ≪≫ l = c₂) :
    ((i ≪≫ m) ≪≫ c) ≪≫ b ≪≫ l = (a ≪≫ j) ≪≫ (k ≪≫ e.symm ≪≫ m ≪≫ e') ≪≫ c₂ := by
  subst h₃
  obtain rfl : i = (a ≪≫ j ≪≫ k) ≪≫ e.symm := by rw [← h₁]; simp
  obtain rfl : c = (e' ≪≫ c₁) ≪≫ b.symm := by rw [← h₂]; simp
  simp

variable {X : BasedThreeManifold} {f : Flavour} {s s' : X.SpinClass}
  (hs : SmoothEulerStructure.conj s = s')

/-- The side of the conjugate is the other side. -/
theorem side_conjugateVertex (n : FloerVertex X f s) :
    (conjugateVertex hs n).side = otherSide n.side := by
  refine BasedSide.ext ?_
  show interior n.diagram.upperBody = (closure n.side.carrier)ᶜ
  rw [closure_side]
  exact MOV.interior_fst_eq n.diagram.isDiagram.complexStructure.isHeegaardSplitting.symm

/-- **The complex at the conjugate** is isomorphic to that at the vertex. -/
def conjugateIso (n : FloerVertex X f s) :
    vertexComplex n ≅ vertexComplex (conjugateVertex hs n) :=
  VariableComplex.isoMk (C := vertexComplex n) (C' := vertexComplex (conjugateVertex hs n))
    (isEquivariantHomotopyInverse_of_equiv (isEquivariantChainMap_conjugationEquiv hs n))

/-- An isomorphism between the complexes at two vertices read on the conjugates. -/
def conjugated {n m : FloerVertex X f s} (φ : vertexComplex n ≅ vertexComplex m) :
    vertexComplex (conjugateVertex hs n) ≅ vertexComplex (conjugateVertex hs m) :=
  (conjugateIso hs n).symm ≪≫ φ ≪≫ conjugateIso hs m

/-- **The conjugate of a carried vertex** has the same identifications. -/
theorem pushComplex_trans_conjugateIso (n : FloerVertex X f s) {d : BasedDiffeomorphism X X}
    (hd : d.PushesForward s s) (hd' : d.PushesForward s' s') :
    pushComplex n hd ≪≫ conjugateIso hs (n.push d hd) =
      conjugateIso hs n ≪≫ pushComplex (conjugateVertex hs n) hd' := by
  let n' := conjugateVertex hs n
  have key : (n'.pushChains hd').toLinearMap ∘ₗ (conjugationEquiv hs n).toLinearMap ∘ₗ
      (n.pushChains hd).symm.toLinearMap = (conjugationEquiv hs (n.push d hd)).toLinearMap :=
    chainsCongr_comp_levelMap (B := (carriedDiagram d n.diagram).spinGenerators s)
      (B' := (carriedDiagram d n'.diagram).spinGenerators s') _ _ f.levels _ _ fun _ _ _ => rfl
  have hkey : (conjugationEquiv hs (n.push d hd)).toLinearMap ∘ₗ (n.pushChains hd).toLinearMap =
      (n'.pushChains hd').toLinearMap ∘ₗ (conjugationEquiv hs n).toLinearMap := by
    rw [← key]
    exact LinearMap.ext fun v => congrArg (fun w => n'.pushChains hd' (conjugationEquiv hs n w))
      ((n.pushChains hd).symm_apply_apply v)
  refine Iso.ext ((VariableComplex.homMk_eq_iff _ _).2 ?_)
  have hc : IsEquivariantChainMap n.chainU n.chainDifferential (n'.push d hd').chainU
      (n'.push d hd').chainDifferential
      ((n'.pushChains hd').toLinearMap ∘ₗ (conjugationEquiv hs n).toLinearMap) :=
    IsEquivariantChainMap.comp ⟨n'.pushChains_chainU hd', n'.pushChains_chainDifferential hd'⟩
      (isEquivariantChainMap_conjugationEquiv hs n)
  exact hkey ▸ hc.homotopic

variable {S : ComplexSystem X f s} {S' : ComplexSystem X f s'}
  (hS : ∀ (n m : FloerVertex X f s) (h : n.side = m.side)
    (h' : (conjugateVertex hs n).side = (conjugateVertex hs m).side),
      S.iso n m h ≪≫ conjugateIso hs m = conjugateIso hs n ≪≫ S'.iso _ _ h')
include hS

/-- Isomorphisms along diffeomorphisms are those at the conjugates. -/
theorem carry_trans_conjugateIso {n m : FloerVertex X f s} {d : BasedDiffeomorphism X X}
    (hd : d.PushesForward s s) (hd' : d.PushesForward s' s') (h : n.side.image d = m.side)
    (h' : (conjugateVertex hs n).side.image d = (conjugateVertex hs m).side) :
    S.carry hd h ≪≫ conjugateIso hs m = conjugateIso hs n ≪≫ S'.carry hd' h' := by
  have h1 : (conjugateVertex hs (n.push d hd)).side = (conjugateVertex hs m).side :=
    (side_push (conjugateVertex hs n) d hd').trans h'
  have h2 := pushComplex_trans_conjugateIso hs n hd hd'
  rw [ComplexSystem.carry, ComplexSystem.carry, Iso.trans_assoc, hS _ _ _ h1]
  refine (Iso.trans_assoc _ _ _).symm.trans ((congrArg (· ≪≫ S'.iso _ _ h1) h2).trans ?_)
  exact Iso.trans_assoc _ _ _

/-- **Loops on the other sides** are trivial when those of the conjugate structure are. -/
theorem isSimpleOffLower_otherSides
    {E : Set X.carrier → ∀ n n' : FloerVertex X f s, (vertexComplex n ≅ vertexComplex n') → Prop}
    {E' : Set X.carrier → ∀ n n' : FloerVertex X f s', (vertexComplex n ≅ vertexComplex n') → Prop}
    {hE : IsChainBendClass E} {hE' : IsChainBendClass E'}
    (hEE' : ∀ {B n m φ}, E B n m φ →
      E' B (conjugateVertex hs n) (conjugateVertex hs m) (conjugated hs φ))
    (h : IsSimpleOffLower (S'.steps hE')) : IsSimpleOffLower (otherSides (S.steps hE)) := by
  have hv : ∀ U : BasedSide X, (conjugateVertex hs (vertexOver f s (otherSide U))).side =
      (vertexOver f s' U).side := fun U => by
    rw [side_conjugateVertex, side_vertexOver, side_vertexOver, otherSide_otherSide]
  refine isSimpleOffLower_of_iso (S := otherSides (S.steps hE)) (S' := S'.steps hE')
    (fun U => conjugateIso hs (vertexOver f s (otherSide U)) ≪≫ S'.iso _ _ (hv U))
    (fun {U V} d hd hUV => ?_) (fun {U V ψ φ} hψ hφ => ?_) h
  · have hd' := pushesForward_of_isIsotopicToId hd s'
    have h1 : (conjugateVertex hs (vertexOver f s (otherSide U))).side.image d =
        (conjugateVertex hs (vertexOver f s (otherSide V))).side := by
      rw [hv, hv]
      exact image_side_vertexOver hUV
    have h2 := carry_trans_conjugateIso hs hS (pushesForward_of_isIsotopicToId hd s) hd'
      (image_side_vertexOver (image_otherSide hUV)) h1
    have h3 := S'.carry_trans_iso hd' h1 (hv V)
    have h4 := S'.iso_trans_carry hd' (hv U) (image_side_vertexOver hUV)
    refine (Iso.trans_assoc _ _ _).symm.trans ((congrArg (· ≪≫ S'.iso _ _ (hv V)) h2).trans
      ((Iso.trans_assoc _ _ _).trans ?_))
    rw [h3, ← h4]
    exact (Iso.trans_assoc _ _ _).symm
  · obtain ⟨n, n', m, d, hds, hU, hV, hm, hd, hr, rfl⟩ := hφ
    have hball : (turnedChart ψ).symm '' closedBall 0 128 = ψ.symm '' closedBall 0 128 := by
      show (ψ.symm ∘ turn.symm) '' _ = _
      rw [image_comp, turn.symm.image_closedBall, map_zero]
    rw [hball] at hm hr
    have hd' := pushesForward_of_isIsotopicToId hd s'
    have hU' : (conjugateVertex hs n).side = U := by
      rw [side_conjugateVertex, hU, otherSide_otherSide]
    have hV' : (conjugateVertex hs n').side.image d = V := by
      rw [side_conjugateVertex, ← otherSide_otherSide V]
      exact BasedSide.ext (image_otherSide (congrArg BasedSide.carrier hV))
    have h1 : (conjugateVertex hs (vertexOver f s (otherSide U))).side =
        (conjugateVertex hs n).side := (hv U).trans ((side_vertexOver U).trans hU'.symm)
    have h2 : (conjugateVertex hs n').side.image d =
        (conjugateVertex hs (vertexOver f s (otherSide V))).side :=
      hV'.trans ((hv V).trans (side_vertexOver V)).symm
    refine ⟨_, ⟨conjugateVertex hs n, conjugateVertex hs n', conjugated hs m, d, hd', hU', hV',
      hEE' hm, hd, hr, rfl⟩, trans_eq_of_squares ?_
        (carry_trans_conjugateIso hs hS hds hd' (hV.trans (side_vertexOver _).symm) h2)
        (S'.carry_trans_iso hd' h2 (hv V))⟩
    exact (hS _ _ _ h1).trans (congrArg (conjugateIso hs _ ≪≫ ·)
      (S'.iso_trans _ _ _ (hv U) ((side_vertexOver U).trans hU'.symm)).symm)

end FurtherProofs.FloerNaturality

end
