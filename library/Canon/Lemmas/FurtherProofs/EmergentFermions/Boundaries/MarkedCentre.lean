/-
Drinfeld centres of fusion 2-categories with a fermion, and the marks of their images.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.MatchedComparison
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.MatchedPoints
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.UniquePresentation
import Canon.Lemmas.FurtherProofs.EmergentFermions.Flux.MarkedCentre
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.AllMarks
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.Fusion
import Canon.Lemmas.FurtherProofs.EmergentFermions.Recognition.SoleFermion

/-!
# Marked centres

Let the simple objects of a fusion 2-category form a finite group under the tensor product, and let
a fermion be the only nontrivial simple endomorphism of the unit. The Drinfeld centre maps to the
objects that are marked by cells over the fermion. Two such homomorphisms out of one braided
monoidal 2-category have the same 2-morphisms between images.

## Main definitions and results

* `FurtherProofs.EmergentFermions.IsMarkedCentre`: the Drinfeld centre with its marks.
* `FurtherProofs.EmergentFermions.IsMarkedCentre.exists_comparison`: the comparison of images.
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory Limits HigherFusion FarTopology.Fusion

namespace FurtherProofs.EmergentFermions

private theorem existsUnique_comp {α β γ : Type*} {r : α → β → Prop} {t : β → γ → Prop}
    (hr : ∀ a, ∃! b, r a b) (ht : ∀ b, ∃! c, t b c) (a : α) : ∃! c, ∃ b, r a b ∧ t b c := by
  obtain ⟨b, hb, hu⟩ := hr a
  obtain ⟨c, hc, hu'⟩ := ht b
  exact ⟨c, ⟨b, hb, hc⟩, fun c' ⟨b', hb', hc'⟩ => hu' _ (hu _ hb' ▸ hc')⟩

variable {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {MZ : MonoidalBicategory Z}
  [∀ a b : Z, Preadditive (a ⟶ b)] [∀ a b : Z, Linear ℂ (a ⟶ b)]
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors} {D : Type u₂} [Bicategory.{w₂, v₂} D] {MD : MonoidalBicategory D}
  [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear ℂ (a ⟶ b)]

/-- `K` exhibits the Drinfeld centre of a fusion 2-category whose simple objects form the finite
group `Γ`. The fermion `s` is the only nontrivial simple endomorphism of the unit, and `m` are the
marks that the half-braidings of the centre give. -/
structure IsMarkedCentre (K : CentralHomomorphism Br MD) {Γ : Type} [Group Γ] {R : Γ → D}
    (p : ∀ a b, MD.tensorObj (R a) (R b) ⟶ R (a * b)) {U : CentreUnit MD}
    {s : (unitBraided U).obj ⟶ (unitBraided U).obj} (μ : s ≫ s ≅ 𝟙 (unitBraided U).obj)
    (m : ∀ z, (marked μ).Mark (K.obj z)) : Prop where
  isFusion : IsFusionTwoCategory ℂ MD
  isDrinfeldCentre : K.IsDrinfeldCentre
  isLinear : K.toPseudofunctor.IsLinear ℂ
  finite : Finite Γ
  simple_id (g : Γ) : Simple (𝟙 (R g))
  exists_equivalence (X : D) : Simple (𝟙 X) → ∃ g, Nonempty (Bicategory.Equivalence X (R g))
  exists_unit : ∃ e : MD.tensorUnit.unit ⟶ R 1, Bicategory.IsEquivalence e
  isEquivalence (a b : Γ) : Bicategory.IsEquivalence (p a b)
  simple : Simple s
  isEmpty_iso : IsEmpty (s ≅ 𝟙 _)
  iso_of_simple (t : (unitBraided U).obj ⟶ (unitBraided U).obj) :
    Simple t → Nonempty (t ≅ 𝟙 _) ∨ Nonempty (t ≅ s)
  endSwap (θ : MD.tensorUnit.lApp MD.tensorUnit.unit ≅ MD.tensorUnit.rApp MD.tensorUnit.unit) :
    (MD.tensorUnit.endSwap θ s s).hom = -𝟙 (s ≫ s)
  lifts : (marked μ).Lifts K m
  isMarkOf (z : Z) : IsMarkOf (K.halfBraiding z).squares (m z).1

namespace IsMarkedCentre

variable {K : CentralHomomorphism Br MD} {Γ : Type} [Group Γ] {R : Γ → D}
  {p : ∀ a b, MD.tensorObj (R a) (R b) ⟶ R (a * b)} {U : CentreUnit MD}
  {s : (unitBraided U).obj ⟶ (unitBraided U).obj} {μ : s ≫ s ≅ 𝟙 (unitBraided U).obj}
  {m : ∀ z, (marked μ).Mark (K.obj z)} (h : IsMarkedCentre K p μ m)
include h

/-- The point particles of the fusion 2-category are those of a fermion. -/
theorem exists_hasPointParticles : ∃ S : FiniteSupergroup.{0}, S.IsFermionic ∧
    Nat.card S.carrier = 2 ∧ HasPointParticles ℂ MD S := by
  have := h.isFusion.isLinear.toLocallyLinear
  have := isFusion_endUnit h.isFusion
  obtain ⟨θ⟩ := nonempty_unitorsIso MD
  let _ := UnitBraiding.endSwapBraided MD.tensorUnit θ
  have hS : IsSoleFermion (C := EndMonoidal MD.tensorUnit.unit) s :=
    ⟨h.simple, h.isEmpty_iso, ⟨μ⟩, h.endSwap θ, h.iso_of_simple⟩
  obtain ⟨S, h₁, h₂, e, he, h₃, h₄⟩ := hS.exists_equivalence ℂ
  exact ⟨S, h₁, h₂, θ, e, he, h₃, h₄⟩

/-- The marked objects are a fusion 2-category. -/
theorem isFusionTwoCategory_marked : IsFusionTwoCategory ℂ (marked μ).monoidal :=
  EmergentFermions.isFusionTwoCategory_marked μ h.isFusion fun _ hX =>
    exists_inverse_of_group h.exists_equivalence h.exists_unit p h.isEquivalence hX

/-- All objects have marks. -/
theorem nonempty_mark (y : D) : Nonempty ((marked μ).Mark y) := by
  have := h.simple
  refine EmergentFermions.nonempty_mark h.isFusion (fun x hx => ?_) y
  obtain ⟨z, ⟨e⟩, ⟨e'⟩⟩ := exists_inverse_of_group h.exists_equivalence h.exists_unit p
    h.isEquivalence hx
  obtain ⟨κ, hκ⟩ := exists_isInvolutive_of_invertible h.isFusion μ h.isEmpty_iso h.iso_of_simple e
    e'
  exact ⟨κ, hκ⟩

/-- Every simple marked object receives a nonzero 1-morphism from an image of the centre. -/
theorem exists_hom_from_marked_image {X : (marked μ).Obj} (hX : Simple (𝟙 X)) :
    ∃ (b : Z) (x : h.lifts.central.obj b ⟶ X), ¬ IsZero x :=
  have := h.finite
  have := h.simple
  EmergentFermions.exists_hom_from_marked_image h.isFusion h.isDrinfeldCentre h.simple_id
    h.exists_equivalence h.exists_unit p h.isEquivalence h.isEmpty_iso h.iso_of_simple h.lifts
    h.isMarkOf hX

variable {D' : Type u₃} [Bicategory.{w₃, v₃} D'] {MD' : MonoidalBicategory D'}
  [∀ a b : D', Preadditive (a ⟶ b)] [∀ a b : D', Linear ℂ (a ⟶ b)]
  {K' : CentralHomomorphism Br MD'} {Γ' : Type} [Group Γ'] {R' : Γ' → D'}
  {p' : ∀ a b, MD'.tensorObj (R' a) (R' b) ⟶ R' (a * b)} {U' : CentreUnit MD'}
  {s' : (unitBraided U').obj ⟶ (unitBraided U').obj} {μ' : s' ≫ s' ≅ 𝟙 (unitBraided U').obj}
  {m' : ∀ z, (marked μ').Mark (K'.obj z)}

/-- **Two fusion 2-categories with the same centre have the same 2-morphisms between images.** -/
theorem exists_comparison (h' : IsMarkedCentre K' p' μ' m') {S : FiniteSupergroup.{0}}
    (hZ : HasPointParticles ℂ MZ S) :
    ∃ β : ImageComparison K.toMonoidalHomomorphism.toPseudofunctor
      K'.toMonoidalHomomorphism.toPseudofunctor, β.IsMonoidal ∧
      ∀ {a b : Z} {f g : a ⟶ b} (φ ψ : K.map f ⟶ K.map g) (c : ℂ),
        β.equiv f g (φ + c • ψ) = β.equiv f g φ + c • β.equiv f g ψ := by
  have := h.finite
  have := h'.finite
  obtain ⟨S₀, h₀, h₂, hP⟩ := h.exists_hasPointParticles
  obtain ⟨S₀', h₀', h₂', hP'⟩ := h'.exists_hasPointParticles
  obtain ⟨q⟩ := nonempty_matchedPoints hZ h.isFusion h'.isFusion h₀ h₂ hP h₀' h₂' hP' K h.isLinear
    K' h'.isLinear
  have hK {a b : Z} {f g : a ⟶ b} := existsUnique_presents h.isFusion h.isDrinfeldCentre h.simple_id
    h.exists_equivalence h.exists_unit p h.isEquivalence q.bijective (f := f) (g := g)
  have hK' {a b : Z} {f g : a ⟶ b} := existsUnique_presents h'.isFusion h'.isDrinfeldCentre
    h'.simple_id h'.exists_equivalence h'.exists_unit p' h'.isEquivalence q.bijective' (f := f)
    (g := g)
  have e {a b : Z} {f g : a ⟶ b} : ∀ φ : K.map f ⟶ K.map g, ∃! φ', q.Matches φ φ' :=
    existsUnique_comp hK.1 hK'.2
  have e' {a b : Z} {f g : a ⟶ b} (φ' : K'.map f ⟶ K'.map g) : ∃! φ, q.Matches φ φ' := by
    simpa only [and_comm, MatchedPoints.Matches] using existsUnique_comp hK'.1 hK.2 φ'
  exact ⟨q.comparison e e', q.comparison_isMonoidal e e', fun φ ψ c => q.comparison_apply_eq e e'
    ((q.matches_comparison e e' φ).add_smul h.isFusion.isLinear h.isLinear h'.isFusion.isLinear
      h'.isLinear (q.matches_comparison e e' ψ) c)⟩

end IsMarkedCentre

end FurtherProofs.EmergentFermions
