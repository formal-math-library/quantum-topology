/-
The numbered pointed diagrams of the proofs and the official Heegaard diagrams of links.
-/
import Canon.Lemmas.FloerAnalysis.LINK.MoveChain
import Canon.Published2.LinkFloer.Diagram
import Mathlib.Algebra.MvPolynomial.Rename

/-!
# Numbered pointed diagrams and Heegaard diagrams of links

The proofs take a pointed diagram, a numbering of its basepoints and as many further points, on
which they ask nothing.  The official Heegaard diagrams of links are those whose further points are
a second family of basepoints, together with their numbering.  The differentials of the two agree
up to the numbering of the variables.

## Main definitions

* `Published2.Links.LinkFloerDiagram.HasSecondFamily`: the further points are a second family of
  basepoints.
* `Published2.Links.LinkFloerDiagram.equiv`: the numbered diagrams of this kind are the official
  diagrams with a numbering.

## Main result

* `Published2.Links.LinkFloerDiagram.differential_eq`: the differential of the proofs is the
  official one with renumbered variables.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.Link MvPolynomial
open scoped Manifold ContDiff
open Published2.LinkFloer (LinkDiagram)

noncomputable section

namespace Published2.Links.LinkFloerDiagram

variable {k : ℕ}

/-- The further points of a numbered diagram are a second family of basepoints: all the points are
different, and every component of the surface without the circles of one family contains exactly
one further point. -/
structure HasSecondFamily (P : LinkPointed k) : Prop where
  /-- The basepoints and the further points are different points. -/
  injective : Function.Injective (Sum.elim P.w P.z)
  /-- Every component of the surface without the lower circles holds exactly one further point. -/
  lower : ∀ p ∉ ⋃ i, range (P.D.lower i),
    ∃! m, P.z m ∈ connectedComponentIn (⋃ i, range (P.D.lower i))ᶜ p
  /-- Every component of the surface without the upper circles holds exactly one further point. -/
  upper : ∀ p ∉ ⋃ j, range (P.D.upper j),
    ∃! m, P.z m ∈ connectedComponentIn (⋃ j, range (P.D.upper j))ᶜ p

/-- The numbering of the basepoints of the pointed diagram below a numbered diagram. -/
def numbering (P : LinkPointed k) : Fin k ≃ Fin P.D.k :=
  (Equiv.ofInjective P.w P.w_injective).trans
    ((Equiv.setCongr P.range_w).trans (Equiv.ofInjective P.D.w P.D.w_injective).symm)

/-- The numbering finds the basepoint with a number. -/
theorem w_numbering (P : LinkPointed k) (i : Fin k) : P.D.w (numbering P i) = P.w i :=
  Equiv.apply_ofInjective_symm P.D.w_injective _

/-- An official diagram and a numbering of its basepoints of both kinds give a numbered diagram. -/
def ofLinkDiagram (D : LinkDiagram) (σ : Fin k ≃ Fin D.k) : LinkPointed k where
  D := D.toPointedDiagram
  w := D.w ∘ σ
  z := D.z ∘ σ
  w_injective := D.w_injective.comp σ.injective
  range_w := σ.surjective.range_comp D.w

/-- The further points of that diagram are a second family of basepoints. -/
theorem hasSecondFamily_ofLinkDiagram (D : LinkDiagram) (σ : Fin k ≃ Fin D.k) :
    HasSecondFamily (ofLinkDiagram D σ) where
  injective := by
    have h : Sum.elim (ofLinkDiagram D σ).w (ofLinkDiagram D σ).z =
        Sum.elim D.w D.z ∘ Equiv.sumCongr σ σ := by
      funext i
      cases i <;> rfl
    rw [h]
    exact D.basepoint_injective.comp (Equiv.injective _)
  lower p hp := (σ.existsUnique_congr fun _ => Iff.rfl).2 (D.lower_component_z p hp)
  upper p hp := (σ.existsUnique_congr fun _ => Iff.rfl).2 (D.upper_component_z p hp)

/-- A numbered diagram whose further points are a second family of basepoints gives an official
diagram. -/
def toLinkDiagram (P : LinkPointed k) (h : HasSecondFamily P) : LinkDiagram where
  toPointedDiagram := P.D
  z := P.z ∘ (numbering P).symm
  basepoint_injective := by
    have he : Sum.elim P.D.w (P.z ∘ (numbering P).symm) =
        Sum.elim P.w P.z ∘ Equiv.sumCongr (numbering P).symm (numbering P).symm := by
      funext i
      rcases i with i | i
      · simpa using w_numbering P ((numbering P).symm i)
      · rfl
    rw [he]
    exact h.injective.comp (Equiv.injective _)
  lower_component_z p hp :=
    ((numbering P).symm.existsUnique_congr fun _ => Iff.rfl).2 (h.lower p hp)
  upper_component_z p hp :=
    ((numbering P).symm.existsUnique_congr fun _ => Iff.rfl).2 (h.upper p hp)

/-- The numbering of the diagram with a given numbering is the given one. -/
theorem numbering_ofLinkDiagram (D : LinkDiagram) (σ : Fin k ≃ Fin D.k) :
    numbering (ofLinkDiagram D σ) = σ :=
  Equiv.ext fun i => D.w_injective (w_numbering (ofLinkDiagram D σ) i)

/-- The numbered diagrams of the proofs whose further points are a second family of basepoints are
the official Heegaard diagrams of links with a numbering of the basepoints of both kinds. -/
def equiv (k : ℕ) :
    {P : LinkPointed k // HasSecondFamily P} ≃ Σ D : LinkDiagram, Fin k ≃ Fin D.k where
  toFun P := ⟨toLinkDiagram P.1 P.2, numbering P.1⟩
  invFun D := ⟨ofLinkDiagram D.1 D.2, hasSecondFamily_ofLinkDiagram D.1 D.2⟩
  left_inv P := by
    obtain ⟨P, h⟩ := P
    refine Subtype.ext ?_
    have hw : P.D.w ∘ numbering P = P.w := funext (w_numbering P)
    have hz : (P.z ∘ (numbering P).symm) ∘ numbering P = P.z :=
      funext fun i => congrArg P.z ((numbering P).symm_apply_apply i)
    show LinkPointed.mk P.D (P.D.w ∘ numbering P) ((P.z ∘ (numbering P).symm) ∘ numbering P) _ _ = P
    simp only [hw, hz]
  right_inv D := by
    obtain ⟨D, σ⟩ := D
    have h := numbering_ofLinkDiagram D σ
    have hz : ∀ τ : Fin k ≃ Fin D.k, τ = σ → (D.z ∘ σ) ∘ τ.symm = D.z := by
      rintro τ rfl
      exact funext fun i => congrArg D.z (τ.apply_symm_apply i)
    have hD : ∀ z h₁ h₂ h₃, z = D.z → LinkDiagram.mk D.toPointedDiagram z h₁ h₂ h₃ = D := by
      rintro _ _ _ _ rfl
      rfl
    have hE : ∀ E : LinkDiagram, E = D → ∀ τ : Fin k ≃ Fin E.k, HEq τ σ →
        (⟨E, τ⟩ : Σ D : LinkDiagram, Fin k ≃ Fin D.k) = ⟨D, σ⟩ := by
      rintro _ rfl _ hτ
      rw [eq_of_heq hτ]
    exact hE _ (hD _ _ _ _ (hz _ h)) _ (heq_of_eq h)

section Differential

/-- Renumbering the basepoints renumbers the variables in the differential over any model of the
symmetric product. -/
theorem rename_model {S X : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d l : ℕ}
    [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
    (q : (Fin d → S) → X) (a b : Fin d → Set S) (w : Fin l → S)
    (J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (σ : Fin k ≃ Fin l)
    (c : ↥(torus.model q a ∩ torus.model q b) →₀ MvPolynomial (Fin l) (ZMod 2)) :
    (minusDifferential.model q a b w J c).mapRange (rename σ.symm) (map_zero _) =
      minusDifferential.model q a b (w ∘ σ) J (c.mapRange (rename σ.symm) (map_zero _)) := by
  let ρ : MvPolynomial (Fin l) (ZMod 2) ≃+ MvPolynomial (Fin k) (ZMod 2) :=
    (renameEquiv (ZMod 2) σ.symm).toRingEquiv.toAddEquiv
  let R : (↥(torus.model q a ∩ torus.model q b) →₀ MvPolynomial (Fin l) (ZMod 2)) ≃+
      (↥(torus.model q a ∩ torus.model q b) →₀ MvPolynomial (Fin k) (ZMod 2)) :=
    Finsupp.mapRange.addEquiv ρ
  show R (minusDifferential.model q a b w J c) = minusDifferential.model q a b (w ∘ σ) J (R c)
  have hR : ∀ y p, R (Finsupp.single y p) = Finsupp.single y (ρ p) := fun y p =>
    Finsupp.mapRange_single (hf := map_zero ρ)
  have hs : ∀ p c, R (p • c) = ρ p • R c := fun p c => by
    ext y : 1
    exact map_mul (rename σ.symm) p (c y)
  induction c using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add c c' h h' => simp only [map_add, h, h']
  | single x p =>
    rw [hR]
    unfold minusDifferential.model
    rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single, hs,
      AddEquiv.map_finsum]
    refine congrArg _ (finsum_congr fun y => ?_)
    rw [hR, AddEquiv.map_finsum]
    refine congrArg _ ?_
    refine (finsum_congr fun m => ?_).trans
      (finsum_comp_equiv (Finsupp.domCongr σ.symm : (Fin l →₀ ℕ) ≃+ (Fin k →₀ ℕ)).toEquiv)
    refine (rename_monomial σ.symm m _).trans ?_
    rw [show m.mapDomain σ.symm = Finsupp.domCongr σ.symm m from
      (Finsupp.equivMapDomain_eq_mapDomain _ _).symm]
    refine congrArg (monomial _) (congrArg (diskCount q a b J _ _) (funext fun φ => ?_))
    exact congrArg _ (propext (σ.forall_congr fun i => Iff.rfl).symm)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d l : ℕ} (a b : Fin d → Set S) (w : Fin l → S)
  (J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)

/-- Renumbering the basepoints renumbers the variables in the official differential: for a
bijection `σ` of the numbers, the differential for the basepoints `w ∘ σ` is the one for `w` with
the variable `σ i` renamed to `i`. -/
theorem rename_minusDifferential (σ : Fin k ≃ Fin l)
    (c : ↥(torus a ∩ torus b) →₀ MvPolynomial (Fin l) (ZMod 2)) :
    (minusDifferential a b w J c).mapRange (rename σ.symm) (map_zero _) =
      minusDifferential a b (w ∘ σ) J (c.mapRange (rename σ.symm) (map_zero _)) :=
  rename_model SymmetricProductSpace.mk a b w J σ c

/-- The differential of the proofs is the official differential of the pointed diagram with the
variables renumbered: the variable of the basepoint `w i` is the variable `i`. -/
theorem differential_eq (P : LinkPointed k) (J : P.Path)
    (c : P.D.Generator →₀ MvPolynomial (Fin P.D.k) (ZMod 2)) :
    P.differential J (c.mapRange (rename (numbering P).symm) (map_zero _)) =
      (minusDifferential (range ∘ P.D.lower) (range ∘ P.D.upper) P.D.w J c).mapRange
        (rename (numbering P).symm) (map_zero _) := by
  rw [rename_minusDifferential, show P.D.w ∘ numbering P = P.w from funext (w_numbering P)]

end Differential

end Published2.Links.LinkFloerDiagram
