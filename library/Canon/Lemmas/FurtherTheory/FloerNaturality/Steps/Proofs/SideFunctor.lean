/-
Functors of steps between the sides of a based three-manifold.
-/
import Canon.Lemmas.FloerAnalysis.Naturality.BasedDiffeomorphism
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.BendOff
import Mathlib.CategoryTheory.Iso

/-!
# Functors of steps

A side of a based three-manifold is the open lower part of a Heegaard splitting whose surface passes
through the basepoint. Two kinds of steps lead from one side to another: a based diffeomorphism
isotopic to the identity carries a side along, and a bend in a chart off the basepoint adds a handle
to it. A functor of steps has an object for every side and isomorphisms for the steps. A loop of
steps off a set has a composite, and the question is whether it is the identity.

## Main definitions

* `FurtherTheory.FloerNaturality.BasedSide`: the sides;
* `FurtherTheory.FloerNaturality.IsBendIn`: bends in a given chart;
* `FurtherTheory.FloerNaturality.SideFunctor`: functors of steps;
* `FurtherTheory.FloerNaturality.SideFunctor.IsCompositeOff`: the composites of steps off a set;
* `FurtherTheory.FloerNaturality.SideFunctor.IsSimpleOff`: the loops off a set are trivial;
* `FurtherTheory.FloerNaturality.SideFunctor.IsSimpleOffParallels`: so they are off a parallel copy
  of either part of a splitting;
* `FurtherTheory.FloerNaturality.SideFunctor.IsLocal`: diffeomorphisms at rest near the surface act
  trivially.
-/

noncomputable section

open CategoryTheory Set Metric FloerAnalysis
open scoped Manifold ContDiff Topology

universe u v

namespace FurtherTheory.FloerNaturality

open Canon Canon.BirthModel HandleCalculus

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-! ### Bends -/

section Bend

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M]

/-- In the chart `ψ` about the ball of radius `128` the sets `U` and `V` are the negative sides of
the model functions of a birth with the signs `1` and `-1`; outside the chart they agree. -/
structure IsBendIn (ψ : OpenPartialHomeomorph M E3) (U V : Set M) : Prop where
  mem_maximalAtlas : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M
  closedBall_subset : closedBall 0 128 ⊆ ψ.target
  mem_iff : ∀ x ∈ ψ.source, (x ∈ U ↔ flat 1 (-1) (ψ x) < 0) ∧ (x ∈ V ↔ height 1 (-1) 0 (ψ x) < 0)
  mem_iff_of_notMem : ∀ x ∉ ψ.source, (x ∈ V ↔ x ∈ U)

/-- A bend off a set is a bend in a chart off it. -/
theorem isBendOff_iff {N U V : Set M} :
    IsBendOff N U V ↔ ∃ ψ, IsBendIn ψ U V ∧ Disjoint ψ.source N :=
  ⟨fun ⟨ψ, h1, h2, h3, h4, h5⟩ => ⟨ψ, ⟨h1, h3, h4, h5⟩, h2⟩,
    fun ⟨ψ, ⟨h1, h3, h4, h5⟩, h2⟩ => ⟨ψ, h1, h2, h3, h4, h5⟩⟩

end Bend

/-! ### Sides -/

variable {X : BasedThreeManifold}

variable (X) in
/-- A side of the based manifold: the lower side of a splitting of a Morse function, with the
basepoint on its boundary. -/
structure BasedSide where
  /-- The open set. -/
  carrier : Set X.carrier
  exists_isSplittingSet : ∃ g : X.carrier → ℝ, IsMorseFunction (𝓡 3) g ∧ IsSplittingSet g carrier
  mem_frontier : X.basepoint ∈ frontier carrier

/-- A side is determined by its open set. -/
theorem BasedSide.ext {U V : BasedSide X} (h : U.carrier = V.carrier) : U = V := by
  obtain ⟨A, _, _⟩ := U
  obtain ⟨B, _, _⟩ := V
  obtain rfl : A = B := h
  rfl

/-- Some Morse function with the germ of `f` about `A` has the side `U` as a lower side, and `A`
lies in it but for the basepoint. -/
def BasedSide.IsAbove (f : X.carrier → ℝ) (A : Set X.carrier) (U : BasedSide X) : Prop :=
  ∃ g, IsMorseFunction (𝓡 3) g ∧ (∀ x ∈ A, g =ᶠ[𝓝 x] f) ∧ IsSplittingSet g U.carrier ∧
    ∀ x ∈ A, x ≠ X.basepoint → x ∈ U.carrier

/-- Some Morse function with the germ of `f` about `B` has the side `U` as a lower side, and `B`
lies off its closure but for the basepoint. -/
def BasedSide.IsBelow (f : X.carrier → ℝ) (B : Set X.carrier) (U : BasedSide X) : Prop :=
  ∃ g, IsMorseFunction (𝓡 3) g ∧ (∀ x ∈ B, g =ᶠ[𝓝 x] f) ∧ IsSplittingSet g U.carrier ∧
    ∀ x ∈ B, x ≠ X.basepoint → x ∉ closure U.carrier

/-! ### Functors of steps -/

variable (X) in
/-- A functor of steps: objects for the sides and isomorphisms for the based diffeomorphisms
isotopic to the identity, which compose, and for the bends off the basepoint. -/
structure SideFunctor (C : Type u) [Category.{v} C] where
  /-- The object of a side. -/
  obj : BasedSide X → C
  /-- The isomorphism of a diffeomorphism. -/
  carry {U V : BasedSide X} (d : BasedDiffeomorphism X X) (hd : d.IsIsotopicToId)
    (h : d.toDiffeomorph '' U.carrier = V.carrier) : obj U ≅ obj V
  carry_trans {U V W : BasedSide X} (d e f : BasedDiffeomorphism X X) (hd : d.IsIsotopicToId)
    (he : e.IsIsotopicToId) (hf : f.IsIsotopicToId) (hU : d.toDiffeomorph '' U.carrier = V.carrier)
    (hV : e.toDiffeomorph '' V.carrier = W.carrier) (h : ∀ x, f x = e (d x))
    (hW : f.toDiffeomorph '' U.carrier = W.carrier) : carry d hd hU ≪≫ carry e he hV = carry f hf hW
  /-- The isomorphisms of the bends in a chart. -/
  IsBend {U V : BasedSide X} (ψ : OpenPartialHomeomorph X.carrier E3) (φ : obj U ≅ obj V) : Prop
  exists_isBend {U V : BasedSide X} {ψ : OpenPartialHomeomorph X.carrier E3}
    (hψ : IsBendIn ψ U.carrier V.carrier) (hw : X.basepoint ∉ ψ.source) :
    ∃ φ : obj U ≅ obj V, IsBend ψ φ

namespace SideFunctor

variable {C : Type u} [Category.{v} C] (S : SideFunctor X C)

/-- The isomorphism is a composite of steps, and inverses of steps, between sides with the property
`P`, in which nothing moves near `K`. -/
inductive IsCompositeOff (P : BasedSide X → Prop) (K : Set X.carrier) :
    ∀ {U V : BasedSide X}, (S.obj U ≅ S.obj V) → Prop
  /-- No step. -/
  | refl (U : BasedSide X) (hU : P U) : IsCompositeOff P K (Iso.refl (S.obj U))
  /-- A diffeomorphism. -/
  | carry {U V : BasedSide X} (d : BasedDiffeomorphism X X) (hd : d.IsIsotopicToId) (hU : P U)
      (hV : P V) (h : d.toDiffeomorph '' U.carrier = V.carrier)
      (hK : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, d y = y) : IsCompositeOff P K (S.carry d hd h)
  /-- A bend. -/
  | bend {U V : BasedSide X} {ψ : OpenPartialHomeomorph X.carrier E3} {φ : S.obj U ≅ S.obj V}
      (hU : P U) (hV : P V) (hψ : IsBendIn ψ U.carrier V.carrier) (hw : X.basepoint ∉ ψ.source)
      (hK : Disjoint ψ.source K) (hφ : S.IsBend ψ φ) : IsCompositeOff P K φ
  /-- Steps backwards. -/
  | symm {U V : BasedSide X} {φ : S.obj U ≅ S.obj V} (h : IsCompositeOff P K φ) :
      IsCompositeOff P K φ.symm
  /-- Steps one after the other. -/
  | trans {U V W : BasedSide X} {φ : S.obj U ≅ S.obj V} {φ' : S.obj V ≅ S.obj W}
      (h : IsCompositeOff P K φ) (h' : IsCompositeOff P K φ') : IsCompositeOff P K (φ ≪≫ φ')

/-- The loops at `U` of steps off `K` between sides with the property `P` are trivial. -/
def IsSimpleOff (P : BasedSide X → Prop) (K : Set X.carrier) (U : BasedSide X) : Prop :=
  ∀ φ : S.obj U ≅ S.obj U, S.IsCompositeOff P K φ → φ = Iso.refl (S.obj U)

/-- The loops off a parallel copy of either part of a splitting are trivial: of the two cuts of one
field, whose levels touch in the basepoint, the one is the boundary of the side and the other bounds
the part of the manifold where nothing moves. -/
structure IsSimpleOffParallels : Prop where
  high {f b : X.carrier → ℝ} {Z : X.carrier → E3} {U : BasedSide X} (hf : IsMorseFunction (𝓡 3) f)
    (hb : IsSplitting f Z b) (hs : IsSplitting f Z f) (hbw : b X.basepoint = 0)
    (hfw : f X.basepoint = 0) (h : ∀ x, x ≠ X.basepoint → f x ≤ 0 → b x < 0)
    (hU : U.carrier = {x | f x < 0}) :
    S.IsSimpleOff (BasedSide.IsBelow f {x | 0 ≤ b x}) {x | 0 ≤ b x} U
  low {f a : X.carrier → ℝ} {Z : X.carrier → E3} {U : BasedSide X} (hf : IsMorseFunction (𝓡 3) f)
    (ha : IsSplitting f Z a) (hs : IsSplitting f Z f) (haw : a X.basepoint = 0)
    (hfw : f X.basepoint = 0) (h : ∀ x, x ≠ X.basepoint → a x ≤ 0 → f x < 0)
    (hU : U.carrier = {x | f x < 0}) :
    S.IsSimpleOff (BasedSide.IsAbove f {x | a x ≤ 0}) {x | a x ≤ 0} U

/-- Diffeomorphisms which keep a side and are at rest near its boundary act trivially. -/
structure IsLocal : Prop where
  carry_of_germ (d : BasedDiffeomorphism X X) (hd : d.IsIsotopicToId) (U : BasedSide X)
    (h : d.toDiffeomorph '' U.carrier = U.carrier)
    (hU : ∀ x ∈ frontier U.carrier, ∀ᶠ y in 𝓝 x, d y = y) : S.carry d hd h = Iso.refl (S.obj U)

variable {S} {P P' : BasedSide X → Prop} {K K' : Set X.carrier} {U V : BasedSide X}

/-- Composites off a set are composites off every smaller one, through more sides. -/
theorem IsCompositeOff.mono {φ : S.obj U ≅ S.obj V} (h : S.IsCompositeOff P K φ)
    (hP : ∀ W, P W → P' W) (hK : K' ⊆ K) : S.IsCompositeOff P' K' φ := by
  induction h with
  | refl U hU => exact .refl U (hP U hU)
  | carry d hd hU hV h hd' => exact .carry d hd (hP _ hU) (hP _ hV) h fun x hx => hd' x (hK hx)
  | bend hU hV hψ hw hd hφ => exact .bend (hP _ hU) (hP _ hV) hψ hw (hd.mono_right hK) hφ
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'

/-- When the loops at a side are trivial, composites from it are determined by their ends. -/
theorem IsSimpleOff.unique (h : S.IsSimpleOff P K U) {φ φ' : S.obj U ≅ S.obj V}
    (hφ : S.IsCompositeOff P K φ) (hφ' : S.IsCompositeOff P K φ') : φ = φ' := by
  have h1 := h (φ ≪≫ φ'.symm) (hφ.trans hφ'.symm)
  rw [← Iso.trans_refl φ, ← Iso.symm_self_id φ', ← Iso.trans_assoc, h1, Iso.refl_trans]

/-- When the loops at a side are trivial, so are those at all sides that steps lead to. -/
theorem IsSimpleOff.of_composite (h : S.IsSimpleOff P K U) {φ : S.obj U ≅ S.obj V}
    (hφ : S.IsCompositeOff P K φ) : S.IsSimpleOff P K V := fun χ hχ => by
  have h1 := h.unique (hφ.trans hχ) hφ
  rw [← Iso.refl_trans χ, ← Iso.symm_self_id φ, Iso.trans_assoc, h1]

end SideFunctor

end FurtherTheory.FloerNaturality

end
