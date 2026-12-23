/-
Colimits of diagrams on ordered sets in the two notations.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Agree.SliceFinal
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.CoveringMaps
import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.Cocones
import Canon.Published2.WeissCodescent

/-!
# Colimits over parts of ordered sets

Codescent says that the value of a functor on an ordered set is the colimit of its values at the
members of a part of the set.  The proofs write the cone over the part in one way and the official
`Published2.WeissCodescent` in another, and the proofs often have a larger ordered set.

## Main results

* `Published2.Links.WeissCodescent.isColimitCocone_nerveCocone_iff`: the two ways agree.
* `Published2.Links.WeissCodescent.isColimitCylinder_coneChain_iff`: the cone point may be moved
  along an inequality that the functor inverts. -/

universe w

open CategoryTheory MonoidalCategory Simplicial Opposite SSet InfinityCat
open CartesianMonoidalCategory (fst snd lift)

noncomputable section

namespace Published2.Links.WeissCodescent

section Part

variable {P X : Type w} [PartialOrder P] [PartialOrder X] (i : P ↪o X) {p : P → Prop} {D : Set X}

/-- Let `P` be a part of an ordered set `X`, embedded by `i`, and let `D` consist of the members of
`P` with the property `p`.  This is the map from the members with the property to `D`. -/
def partMap (hD : ∀ x, x ∈ D ↔ ∃ b, p b ∧ i b = x) : Subtype p ⥤ D :=
  Monotone.functor (f := fun b : Subtype p => (⟨i b.1, (hD _).2 ⟨b.1, b.2, rfl⟩⟩ : D))
    fun _ _ h => i.le_iff_le.2 h

/-- The map is an isomorphism on chains. -/
instance isIso_nerveMap_partMap (hD : ∀ x, x ∈ D ↔ ∃ b, p b ∧ i b = x) :
    IsIso (nerveMap (partMap i hD)) := by
  choose g hg hgi using fun x : D => (hD x.1).1 x.2
  refine ⟨nerveMap (Monotone.functor (f := fun x : D => (⟨g x, hg x⟩ : Subtype p))
    fun x y h => i.le_iff_le.1 (by rw [hgi, hgi]; exact h)), ?_, ?_⟩
  · exact SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => chain_ext fun a =>
      Subtype.ext (i.injective (hgi _))
  · exact SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => chain_ext fun a =>
      Subtype.ext (hgi _)

/-- The cone over the members with the property in the larger set is the cone over them in `P`. -/
theorem partMap_coneChain (hD : ∀ x, x ∈ D ↔ ∃ b, p b ∧ i b = x) {u : P}
    (hu : u ∈ upperBounds (Set.range (Subtype.mono_coe p).functor.obj)) (hx : ∀ t : D, t.1 ≤ i u) :
    nerveMap (partMap i hD) ▷ Δ[1] ≫ coneChain (partIncl D) (i u) hx =
      nerveCocone (Preorder.coconeOfUpperBound (Subtype.mono_coe p).functor hu) ≫
        nerveMap i.monotone.functor := by
  refine SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun q => chain_ext fun a => ?_
  change (if (stdSimplex.objEquiv q.2).toOrderHom a = 0 then i (q.1.obj a).1 else i u) =
    i ((transformationFunctor (Preorder.coconeOfUpperBound (Subtype.mono_coe p).functor hu).ι).obj
      ((stdSimplex.objEquiv q.2).toOrderHom a, q.1.obj a))
  generalize (stdSimplex.objEquiv q.2).toOrderHom a = b
  fin_cases b <;> rfl

/-- **Colimits over a part of an ordered set.**  For a functor on the larger set, its value at `u`
is officially the colimit of its values at the members of `P` with the property `p` if and only if
it is the colimit of its values at the members of `D` in the sense of the proofs. -/
theorem isColimitCocone_nerveCocone_iff (hD : ∀ x, x ∈ D ↔ ∃ b, p b ∧ i b = x) {u : P}
    (hu : u ∈ upperBounds (Set.range (Subtype.mono_coe p).functor.obj)) (hx : ∀ t : D, t.1 ≤ i u)
    {Y : SSet.{w}} [Quasicategory Y] (Φ : CategoryTheory.nerve X ⟶ Y) :
    IsColimitCocone (nerveCocone (Preorder.coconeOfUpperBound (Subtype.mono_coe p).functor hu) ≫
        nerveMap i.monotone.functor ≫ Φ)
        ((nerveMap i.monotone.functor ≫ Φ).app _ (nerveEquiv.symm u)) ↔
      IsColimitCylinder (coneChain (partIncl D) (i u) hx ≫ Φ) (Φ.app _ (elementVertex (i u))) := by
  rw [isColimitCocone_iff_isColimitCylinder, ← Category.assoc, ← partMap_coneChain i hD hu hx,
    Category.assoc, Canon.RelativeExtension.isColimitCylinder_precomp_isIso_iff]
  refine iff_of_eq (congrArg (IsColimitCylinder _) (congrArg (Φ.app _) ?_))
  exact chain_ext fun _ => rfl

end Part

section Cone

variable {T : Type w} [Category.{w} T] {X : Type w} [Preorder X]

/-- The cone point of a colimit may be moved along an inequality that becomes invertible. -/
theorem isColimitCylinder_coneChain_iff (f : T ⥤ X) {x y : X} (hx : ∀ t, f.obj t ≤ x)
    (hy : ∀ t, f.obj t ≤ y) (hxy : x ≤ y) {Y : SSet.{w}} [Quasicategory Y]
    (Φ : CategoryTheory.nerve X ⟶ Y) (he : IsEquivalenceEdge_o ((elementEdge hxy).map Φ)) :
    IsColimitCylinder (coneChain f x hx ≫ Φ) (Φ.app _ (elementVertex x)) ↔
      IsColimitCylinder (coneChain f y hy ≫ Φ) (Φ.app _ (elementVertex y)) := by
  let L : Homotopy (coneChain f x hx ≫ Φ) (coneChain f y hy ≫ Φ) :=
    Homotopy.ofCylinder (coneChainSquare (f := f) (g := f) hx hy (fun _ => le_rfl) hxy ≫ Φ)
      (by rw [← Category.assoc]; congr 1)
      (by rw [← Category.assoc]; congr 1)
  refine IsColimitCylinder.iff_of_homotopy L (fun v => ?_) _ he ?_
  · by_cases hv : (stdSimplex.objEquiv v.2).toOrderHom 0 = 0
    · refine isEquivalenceEdge_of_edge_eq (e := (Edge.id (elementVertex (f.obj (v.1.obj 0)))).map Φ)
        (congrArg (Φ.app _) (chain_ext fun i ↦ ?_))
        ⟨(Edge.InvStruct.invStructId (elementVertex (f.obj (v.1.obj 0)))).map Φ⟩
      fin_cases i
      · show f.obj (v.1.obj 0) = if (stdSimplex.objEquiv v.2).toOrderHom 0 = 0 then
          f.obj (v.1.obj 0) else x
        rw [if_pos hv]
      · show f.obj (v.1.obj 0) = if (stdSimplex.objEquiv v.2).toOrderHom 0 = 0 then
          f.obj (v.1.obj 0) else y
        rw [if_pos hv]
    · refine isEquivalenceEdge_of_edge_eq (congrArg (Φ.app _) (chain_ext fun i ↦ ?_)) he
      fin_cases i
      · show x = if (stdSimplex.objEquiv v.2).toOrderHom 0 = 0 then f.obj (v.1.obj 0) else x
        rw [if_neg hv]
      · show y = if (stdSimplex.objEquiv v.2).toOrderHom 0 = 0 then f.obj (v.1.obj 0) else y
        rw [if_neg hv]
  · show ι₁ ▷ Δ[1] ≫ coneChainSquare (f := f) (g := f) hx hy (fun _ => le_rfl) hxy ≫ Φ =
      snd _ _ ≫ yonedaEquiv.symm (Φ.app _ (elementEdge hxy).edge)
    rw [← yonedaEquiv_symm_comp, ← Category.assoc, ← Category.assoc]
    congr 1
    exact SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun p ↦ chain_ext fun i ↦ by
      show (if (stdSimplex.objEquiv p.2).toOrderHom i = 0 then x else y) =
        (ComposableArrows.mk₁ (homOfLE hxy)).obj ((stdSimplex.objEquiv p.2).toOrderHom i)
      generalize (stdSimplex.objEquiv p.2).toOrderHom i = a
      fin_cases a <;> rfl

end Cone

end Published2.Links.WeissCodescent
