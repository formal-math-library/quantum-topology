import Canon.Lemmas.LanglandsSatake.Convolution.GradedClassesWhisker
import Canon.Lemmas.LanglandsSatake.Convolution.GradedClassesAssociator
import Canon.Lemmas.LanglandsSatake.Convolution.ProductParts

/-!
# Following a product with a universal class and the associativity of products

A map of graded classes along an isomorphism of spaces by an isomorphism of modules has a left
inverse, so following by it is injective. So following by the product of an object with a class
and then by the associativity is injective wherever following by the product is, and that product
is the map of the image family. The degrees of the parts of a composite are even when those of
both factors are, as they are for the composites of compositions of graphs.

## Main results

* `LanglandsSatake.PullbackSystem.Classes.isSplitMono_classHom`
* `LanglandsSatake.AssociatorSystem.injOn_comp_wl_assoc`
* `LanglandsSatake.even_of_relativeDimensionPart_comp_ne_bot`,
  `LanglandsSatake.even_partIndex_graphComp_map_id_comp`
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

universe w v v' v'' u u' u''

namespace LanglandsSatake

variable {V : Type u'} [Category.{v'} V] {M : V → Type u} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] [∀ P, HasExt.{w} (M P)] [∀ P, EnoughInjectives (M P)]

namespace PullbackSystem.Classes

variable {Φ : PullbackSystem M} {P W : V}

/-- **A map along an isomorphism by an isomorphism has a left inverse.** -/
theorem isSplitMono_classHom (μ : P ⟶ W) [IsIso μ] {Z : M W} {K : M P} (m : (Φ.pull μ).obj Z ⟶ K)
    [IsIso m] [IsIso ((Φ.compMap μ (inv μ) (𝟙 P) (IsIso.hom_inv_id μ)).app K)]
    [IsIso ((Φ.compMap (inv μ) μ (𝟙 W) (IsIso.inv_hom_id μ)).app Z)] :
    IsSplitMono
      (classHom μ (gradedOf m) (isEven_gradedOf m) : (⟨W, Z⟩ : Φ.Classes) ⟶ ⟨P, K⟩) := by
  let c := (Φ.compMap (inv μ) μ (𝟙 W) (IsIso.inv_hom_id μ)).app Z
  let d := (Φ.pull (inv μ)).map (inv m) ≫ inv c ≫ (Φ.idMap W).app Z
  refine IsSplitMono.mk' ⟨classHom (inv μ) (gradedOf d) (isEven_gradedOf d),
    Hom.ext' (IsIso.inv_hom_id μ) ?_⟩
  change gradedComp (gradedPre ((Φ.compMap (inv μ) μ _ rfl).app Z)
      (gradedMap (Φ.pull (inv μ)) (gradedOf m))) (gradedOf d) =
    gradedPre (eqToHom _) (gradedOf ((Φ.idMap W).app Z))
  rw [gradedMap_gradedOf, gradedPre_gradedOf, gradedPre_gradedOf, gradedOf_gradedComp,
    gradedPre_gradedOf, Φ.compMap_congr (inv μ) μ rfl (IsIso.inv_hom_id μ) Z]
  refine congrArg gradedOf ?_
  simp [c, d]

end PullbackSystem.Classes

namespace AssociatorSystem

open PullbackSystem PullbackSystem.Classes

variable {Φ : PullbackSystem M} {E : ExternalSystem Φ} (N : AssociatorSystem E)

/-- **Following by a product and the associativity is injective** where following by the product
is and the associativity has trivial kernel. -/
theorem injOn_comp_wl_assoc {X A B C D : Φ.Classes} (p : X ⟶ E.prodObj C D)
    {Z : Φ.Classes} {s : Set (Z ⟶ E.prodObj (E.prodObj A B) X)}
    [Mono (N.assoc (E.prodObj A B) C D)]
    (h : Set.InjOn (fun q => q ≫ E.prodHom (𝟙 (E.prodObj A B)) p) s) :
    Set.InjOn (fun q => q ≫ E.prodHom (𝟙 (E.prodObj A B)) p ≫ N.assoc (E.prodObj A B) C D) s :=
  fun q hq q' hq' e => h hq hq' ((cancel_mono (N.assoc (E.prodObj A B) C D)).1
    (by simpa only [Category.assoc] using e))

/-- The associativity has trivial kernel where the associativity of the spaces and the comparison
along it are invertible. -/
theorem mono_assoc (X Y Z : Φ.Classes) [IsIso (N.assocV X.space Y.space Z.space)]
    [IsIso (N.assocM X.module Y.module Z.module)]
    [∀ {P Q R : V} (f : P ⟶ Q) (g : Q ⟶ R) (h : P ⟶ R) (e : f ≫ g = h) (K : M R),
      IsIso ((Φ.compMap f g h e).app K)] :
    Mono (N.assoc X Y Z) :=
  have : IsSplitMono (N.assoc X Y Z) :=
    PullbackSystem.Classes.isSplitMono_classHom (N.assocV X.space Y.space Z.space)
      (N.assocM X.module Y.module Z.module)
  inferInstance

end AssociatorSystem

section Parts

universe z

open AlgebraicGeometry TopologicalSpace DerivedGeometry ClassicalLanglands LanglandsStatement

variable {k : Type z} [Field k] {X Y Z : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] [Smooth Z.hom]

/-- **The relative dimensions of a composite are even** when those of both maps are. -/
theorem even_of_relativeDimensionPart_comp_ne_bot (g : X ⟶ Y) (f : Y ⟶ Z)
    (hg : ∀ r, relativeDimensionPart g r ≠ ⊥ → Even r)
    (hf : ∀ r, relativeDimensionPart f r ≠ ⊥ → Even r) {r : ℤ}
    (h : relativeDimensionPart (g ≫ f) r ≠ ⊥) : Even r := by
  rw [relativeDimensionPart_comp] at h
  obtain ⟨x, hx⟩ := (Opens.ne_bot_iff_nonempty _).1 h
  obtain ⟨i, h₁, h₂⟩ := Opens.mem_iSup.1 hx
  have hi := hg i ((Opens.ne_bot_iff_nonempty _).2 ⟨x, h₁⟩)
  have hj := hf (r - i) ((Opens.ne_bot_iff_nonempty _).2 ⟨_, h₂⟩)
  simpa using hi.add hj

variable {H : Type z} [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)

/-- The degrees of the classes along a composite of two compositions of graphs are even. -/
theorem even_partIndex_graphComp_map_id_comp (a b c d m m' : ℕ)
    (r : PartIndex (prod.map (graphComp ρ b c d) (𝟙 (graphAmbient ρ a b)) ≫ graphComp ρ a b d)) :
    Even (r.1 - ((jetsDimension k H (2 * m) + jetsDimension k H (2 * m') : ℕ) : ℤ)) := by
  have := smooth_graphAmbient ρ a b
  have := smooth_graphAmbient ρ a d
  have := smooth_graphAmbient ρ b d
  have h₁ := smooth_prod_hom (smooth_graphAmbient ρ c d) (smooth_graphAmbient ρ b c)
  have h₂ := smooth_prod_hom h₁ (smooth_graphAmbient ρ a b)
  have h₃ := smooth_prod_hom (smooth_graphAmbient ρ b d) (smooth_graphAmbient ρ a b)
  push_cast
  exact (even_of_relativeDimensionPart_comp_ne_bot _ _
    (fun _ => even_of_relativeDimensionPart_graphComp_map_id_ne_bot ρ b c d)
    (fun _ => even_of_relativeDimensionPart_graphComp_ne_bot ρ a b d) r.2).sub
      ((even_jetsDimension k H m).add (even_jetsDimension k H m'))

end Parts

end LanglandsSatake

end
