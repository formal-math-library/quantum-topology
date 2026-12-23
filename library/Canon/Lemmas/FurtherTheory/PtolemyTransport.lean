import Canon.Lemmas.FareySet.FeedTransport
import Canon.QuantumTeichmuller.PtolemyGroupoid

/-!
# Composites of flips as feed cluster transformations

A composite of flips and relabellings from `T` to `T'` gives a feed cluster transformation from
the feed of `T` to the feed of `T'`, with the same operator. In the saturated cluster modular
groupoid this transformation is the transport between the two feeds, so it depends only on `T`
and `T'`.

## Main definitions and results

* `FurtherTheory.forwardPath`: the transformation of feeds.
* `FurtherTheory.map_forwardPath_eq`: composites with the same ends give one morphism.
* `FurtherTheory.quantumIntertwiner_forwardPath`: its operator is the operator of the composite.
* `FurtherTheory.ptolemyOperator_comp`: composites give composites in the reversed order.
-/

noncomputable section

open CategoryTheory Cluster FareySet FareySet.IdealTriangulation

namespace FurtherTheory

universe u

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type u}

section

variable [Finite ι]

/-- The step of feeds along a flip or relabelling: the mutation at the flipped edge, or the
isomorphism that moves the label `l` to `σ l`. -/
def forwardStep {T T' : FareySet.IdealTriangulation G p cusp ι} :
    PtolemyStep T T' → ((Paths.of IndexedFeed.{u}).obj T.indexedFeed ⟶
      (Paths.of IndexedFeed.{u}).obj T'.indexedFeed)
  | .inl k => mutationPath (f := T.indexedFeed) (g := T'.indexedFeed) k.1 (Equiv.refl ι)
      k.2.isMutation_surfaceFeed
  | .inr σ => isoPath (f := T.indexedFeed) (g := T'.indexedFeed) σ.1
      (isIsomorphism_surfaceFeed (α := σ.1.symm) σ.2)

/-- The feed cluster transformation along a composite of flips and relabellings. -/
def forwardPath {T : FareySet.IdealTriangulation G p cusp ι} :
    {T' : FareySet.IdealTriangulation G p cusp ι} → Quiver.Path T T' →
      ((Paths.of IndexedFeed.{u}).obj T.indexedFeed ⟶
        (Paths.of IndexedFeed.{u}).obj T'.indexedFeed)
  | _, .nil => 𝟙 _
  | _, .cons c e => forwardPath c ≫ forwardStep e

/-- Composites of flips and relabellings with the same ends give the same morphism of the saturated
cluster modular groupoid. -/
theorem map_forwardPath_eq {T T' : FareySet.IdealTriangulation G p cusp ι}
    (c c' : Quiver.Path T T') :
    (CategoryTheory.Quotient.functor SaturatedRel.{u}).map (forwardPath c) =
      (CategoryTheory.Quotient.functor SaturatedRel.{u}).map (forwardPath c') := by
  classical
  have := T.isFareyAction
  obtain ⟨Φ, ⟨hcomp, hflip, hre⟩, -⟩ :=
    existsUnique_feedTransport (S := S) (G := G) (p := p) (cusp := cusp) (ι := ι)
  have hrefl : ∀ U : FareySet.IdealTriangulation G p cusp ι, (Φ U U).hom = 𝟙 _ := by
    intro U
    have h := congrArg Iso.hom (hcomp U U U)
    rw [Iso.trans_hom] at h
    exact (cancel_mono (Φ U U).hom).mp (h.trans (Category.id_comp _).symm)
  suffices H : ∀ {V : FareySet.IdealTriangulation G p cusp ι} (d : Quiver.Path T V),
      (CategoryTheory.Quotient.functor SaturatedRel.{u}).map (forwardPath d) = (Φ T V).hom by
    rw [H c, H c']
  intro V d
  induction d with
  | nil =>
    rw [hrefl]
    exact CategoryTheory.Functor.map_id _ _
  | @cons V W c e ih =>
    rw [forwardPath, Functor.map_comp, ih, ← hcomp T V W, Iso.trans_hom]
    congr 1
    rcases e with ⟨k, hk⟩ | ⟨σ, hσ⟩
    · exact (congrArg Iso.hom (hflip V W k hk)).symm
    · exact (congrArg Iso.hom (hre V W σ.symm hσ)).symm

end

attribute [local instance] FintypeCat.fintype

/-- The operator of a composite followed by another is the composite of the operators in the
reversed order. -/
theorem ptolemyOperator_comp [Fintype ι] [DecidableEq ι] (ħ : ℝ)
    {T T' T'' : FareySet.IdealTriangulation G p cusp ι} (c₁ : Quiver.Path T T')
    (c₂ : Quiver.Path T' T'') :
    ptolemyOperator ħ (c₁.comp c₂) = ptolemyOperator ħ c₁ ∘L ptolemyOperator ħ c₂ := by
  induction c₂ with
  | nil => rfl
  | cons c e ih =>
    rw [Quiver.Path.comp_cons, ptolemyOperator, ih]
    rfl

open Classical in
/-- The operator of the transformation of feeds is the operator of the composite, the index set
carrying the same finiteness and decidable equality. -/
theorem quantumIntertwiner_forwardPath [Finite ι] (ħ : ℝ)
    {T T' : FareySet.IdealTriangulation G p cusp ι} (c : Quiver.Path T T') :
    letI := Fintype.ofFinite ι
    quantumIntertwiner ħ (forwardPath c) = ptolemyOperator ħ c := by
  let := Fintype.ofFinite ι
  induction c with
  | nil => rfl
  | cons c e ih =>
    rcases e with ⟨k, hk⟩ | ⟨σ, hσ⟩ <;>
      exact congrArg (· ∘L _) ih

end FurtherTheory
