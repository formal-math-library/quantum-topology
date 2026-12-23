import Canon.Lemmas.InfinityCat.LocalAlongExistence

/-!
# Universal maps, functorially

For a small family of monomorphisms over a base, the small object argument gives the universal
maps to left fibrations local along them functorially: an endofunctor of simplicial sets over the
base with a natural universal map to it.

## Main results

* `SSet.exists_functorial_isUniversalMapTo_of_mono`.
-/

universe u

open CategoryTheory

noncomputable section

namespace SSet

variable {B : SSet.{u}}

/-- The maps to the terminal object, as a functor to arrows. -/
def terminalArrowFunctor : Over B ⥤ Arrow (Over B) where
  obj X := Arrow.mk (Over.mkIdTerminal.from X)
  map f := Arrow.homMk f (𝟙 _) (Over.mkIdTerminal.hom_ext _ _)

/-- **Existence of functorial universal maps.** If a property of left fibrations is locality
along a small family of monomorphisms, there is an endofunctor of simplicial sets over the base
with a natural transformation to it that is a universal map at every object. -/
theorem exists_functorial_isUniversalMapTo_of_mono {ι : Type u} {A A' : ι → Over B}
    (e : ∀ i, A i ⟶ A' i) [∀ i, Mono (e i).left] (P : ObjectProperty (Over B))
    (hP : ∀ W : Over B, leftFibrations W.hom → (P W ↔ ∀ i, IsLocalAlong (e i) W)) :
    ∃ (L : Over B ⥤ Over B) (η : 𝟭 (Over B) ⟶ L), ∀ T, IsUniversalMapTo P (η.app T) := by
  open InfinityCat.LeftLocalization in
  have := hasSmallObjectArgument_gen e
  open InfinityCat.LeftLocalization in
  let F := MorphismProperty.functorialFactorizationData (MorphismProperty.ofHoms (gen e)).rlp.llp
    (MorphismProperty.ofHoms (gen e)).rlp
  refine ⟨terminalArrowFunctor ⋙ F.Z,
    { app := fun X => F.i.app (terminalArrowFunctor.obj X)
      naturality := fun X Y f => F.i.naturality (terminalArrowFunctor.map f) }, fun T => ?_⟩
  let Z := F.Z.obj (terminalArrowFunctor.obj T)
  have hW : InfinityCat.LeftLocalization.IsLocal e Z := by
    refine InfinityCat.LeftLocalization.isLocal_of_rlp e ?_
    have hp : F.p.app (terminalArrowFunctor.obj T) = Over.mkIdTerminal.from Z :=
      Over.mkIdTerminal.hom_ext _ _
    exact hp ▸ F.hp _
  refine ⟨hW.leftFibration,
    (hP Z hW.leftFibration).2 fun i =>
      isLocalAlong_of_restricts hW.leftFibration (hW.restricts i),
    fun V hV hPV => isLocalAlong_of_restricts hV
      (InfinityCat.LeftLocalization.restricts_of_llp_rlp e (F.hi _) ⟨hV, fun i => ?_⟩)⟩
  exact (isLocalAlong_iff_restricts (e i) hV).1 ((hP V hV).1 hPV i)

end SSet

end
