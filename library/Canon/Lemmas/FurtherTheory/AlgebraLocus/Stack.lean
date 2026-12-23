import Canon.Lemmas.DerivedGeometry.AlgebraEdges
import Canon.Lemmas.DerivedGeometry.AnimatedDG.GroundInitial
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.DiscreteConerves
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.DiscreteProducts
import Canon.Lemmas.DerivedGeometry.InvertingLocusStack
import Canon.Lemmas.FurtherTheory.AlgebraLocus.Local
import Canon.Lemmas.FurtherTheory.AnimatedColimits.Conerve
import Canon.Lemmas.InfinityCat.CechConerveEdge

/-!
# The two conditions on derived stacks for loci of algebras

A locus of algebras takes finite products to products as soon as its property passes to finite
products of algebras, and only then on products of discrete algebras.  It has étale descent as soon
as its property descends along étale faithfully flat maps of algebras.  Every map of algebras out
of the ground ring has a Čech conerve of animated algebras, and a locus that is local along it has
its property at the ground ring once it holds at the target.

## Main results

* `FurtherTheory.AlgebraLocus.preservesFiniteProductsOfPoints`: products of loci.
* `FurtherTheory.AlgebraLocus.isProductDiagram_algebraProduct`: products of algebras are product
  diagrams of discrete animated algebras.
* `FurtherTheory.AlgebraLocus.property_pi_of_preservesFiniteProductsOfPoints`: the converse.
* `FurtherTheory.AlgebraLocus.hasEtaleDescent`: descent of loci.
* `FurtherTheory.AlgebraLocus.property_of_isLocalAlong`,
  `FurtherTheory.AlgebraLocus.property_of_hasEtaleDescent`: descent of the property.
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
  InfinityCat DerivedGeometry

noncomputable section

namespace FurtherTheory.AlgebraLocus

variable {k : Type u} [CommRing k] {P : CommAlgCat.{u} k → Prop}
  {hP : ∀ ⦃R S : CommAlgCat.{u} k⦄, (R ⟶ S) → P R → P S}

/-- A locus whose property passes to finite products takes finite products to products. -/
theorem preservesFiniteProductsOfPoints
    (hprod : ∀ ⦃n : ℕ⦄ ⦃R : CommAlgCat.{u} k⦄ ⦃S : Fin n → CommAlgCat.{u} k⦄ (g : ∀ i, R ⟶ S i),
      Function.Bijective (fun (r : R) i => (g i).hom r) → (∀ i, P (S i)) → P R) :
    PreservesFiniteProductsOfPoints (algebraLocus P hP).obj :=
  fun _ _ hF => isLocalAlong_factors hprod rfl hF

/-- A finite family of algebras with its product, as a diagram of the shape of a product. -/
def algebraProduct {n : ℕ} (B : Fin n → CommAlgCat.{u} k) :
    nerve (ProductShape.{u} n)ᵒᵖ ⟶ (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) :=
  nerveMap ((WithTerminal.lift
      (Discrete.functor fun i : ULift.{u + 1} (Fin n) => op (B i.down))
      (Z := op (CommAlgCat.of k (∀ i, B i)))
      (fun i => (CommAlgCat.ofHom (Pi.evalAlgHom k (fun i => B i) i.as.down)).op)
      fun i j f => by
        obtain rfl : i = j := Discrete.ext (Discrete.eq_of_hom f)
        rw [Subsingleton.elim f (𝟙 i), CategoryTheory.Functor.map_id, Category.id_comp]).leftOp ⋙
    AsSmall.up) ≫ nerveOfAsSmall (CommAlgCat.{u} k)

/-- **Finite products of algebras are product diagrams of discrete animated algebras.** -/
theorem isProductDiagram_algebraProduct {n : ℕ} (B : Fin n → CommAlgCat.{u} k) :
    IsProductDiagram (algebraProduct B ≫ animatedAlgebras.ofAlgebraFunctor k) :=
  isProductDiagram_comp_ofAlgebraFunctor
    (isProductDiagram_of_bijective_legs _ Function.bijective_id)

/-- If the locus takes finite products to products, its property holds of a product of algebras
once it holds of the factors. -/
theorem property_pi_of_preservesFiniteProductsOfPoints
    (h : PreservesFiniteProductsOfPoints (algebraLocus P hP).obj) {n : ℕ}
    (B : Fin n → CommAlgCat.{u} k) (hB : ∀ i, P (B i)) : P (CommAlgCat.of k (∀ i, B i)) := by
  let F := algebraProduct B ≫ animatedAlgebras.ofAlgebraFunctor k
  obtain ⟨-, -, G, -⟩ := h n F (isProductDiagram_algebraProduct B)
  let T : Over (animatedAlgebras k) := Over.mk (nerveMap (WithTerminal.incl
    (C := Discrete (ULift.{u + 1} (Fin n)))).op ≫ F)
  obtain ⟨φ⟩ : Nonempty (T ⟶ (algebraLocus P hP).obj) :=
    nonempty_hom_algebraLocus_iff.2 fun v => by
      obtain ⟨⟨i⟩, rfl⟩ := nerveEquiv.symm.surjective v
      exact hP (piZeroOfAlgebraIso (B i.as.down)).inv (hB _)
  let σ : (overSHom T (algebraLocus P hP).obj) _⦋0⦌ :=
    overSHomOfMap (fst _ _ ≫ φ.left) (by rw [Category.assoc, Over.w])
  have := nonempty_hom_algebraLocus_iff.1 ⟨overHomOfSimplex (G.app _ σ)⟩
    (nerveEquiv.symm (op (WithTerminal.star : ProductShape.{u} n)))
  exact hP (piZeroOfAlgebraIso _).hom this

/-- A locus whose property descends along étale faithfully flat maps of algebras has étale
descent. -/
theorem hasEtaleDescent
    (hff : ∀ ⦃R S : CommAlgCat.{u} k⦄ (f : R ⟶ S), f.hom.toRingHom.Etale →
      f.hom.toRingHom.FaithfullyFlat → P S → P R) :
    HasEtaleDescent (algebraLocus P hP).obj := by
  refine fun A B f het hfl X hX => isLocalAlong _ fun h => ?_
  refine hX.forall_vertex (P := fun C => P (piZeroObj C))
    (fun e h => (nonempty_hom_piZero e).elim fun g => hP g h) (fun h => ?_) fun a => ?_
  · obtain ⟨e₀, e₁⟩ := InfinityCat.obj_app_edge (animatedAlgebras.piZero k) f
    exact (congrArg P e₀).mp (hff _ het.2 hfl.2 ((congrArg P e₁).mpr h))
  · exact (congrArg (fun t => P (piZeroObj (X.app (op ⦋0⦌) t)))
      (ComposableArrows.ext₀ rfl)).mp (h (nerveEquiv.symm (AsSmall.up.obj a)))

/-- **If the locus is local along a conerve of a map out of the ground ring, its property holds of
the ground ring once it holds of the target.** -/
theorem property_of_isLocalAlong {S : CommAlgCat.{u} k} {f : CommAlgCat.of k k ⟶ S}
    {X : nerve (AsSmall.{u + 1} AugmentedSimplexCategory) ⟶ animatedAlgebras k}
    (hX : IsAugmentedCechConerve (discreteEdge f) X)
    (h : IsLocalAlong (Over.homMk cosimplicialInclusion rfl :
      Over.mk (cosimplicialInclusion ≫ X) ⟶ Over.mk X) (algebraLocus P hP).obj)
    (hS : P S) : P (CommAlgCat.of k k) := by
  have := DerivedGeometry.animatedAlgebras.quasicategory k
  obtain ⟨-, -, G, -⟩ := h
  obtain ⟨p, r, hp, -, -⟩ := IsAugmentedCechConerve.exists_homMk_augmentation hX
  -- the property holds at every term of the conerve
  have hc := hP (piZeroOfAlgebraIso S).inv hS
  let T : Over (animatedAlgebras k) := Over.mk (cosimplicialInclusion ≫ X)
  obtain ⟨φ⟩ : Nonempty (T ⟶ (algebraLocus P hP).obj) :=
    nonempty_hom_algebraLocus_iff.2 fun v => by
      obtain ⟨⟨n⟩, rfl⟩ := nerveEquiv.symm.surjective v
      let a : SSet.Edge (X := (nerve (AsSmall.{u + 1} AugmentedSimplexCategory) : SSet.{u + 1}))
          (nerveEquiv.symm (AsSmall.up.obj (WithInitial.of ⦋0⦌)))
          (nerveEquiv.symm (AsSmall.up.obj (WithInitial.of n))) :=
        nerve.edgeMk (AsSmall.up.map (WithInitial.incl.map (SimplexCategory.const ⦋0⦌ n 0)))
      refine (congrArg (fun t => P (piZeroObj (X.app (op ⦋0⦌) t)))
        (ComposableArrows.ext₀ rfl)).mp
        ((nonempty_hom_piZero (a.map X)).elim fun g => hP g ?_)
      exact (nonempty_hom_piZero r).elim fun g => hP g hc
  let σ : (overSHom T (algebraLocus P hP).obj) _⦋0⦌ :=
    overSHomOfMap (fst _ _ ≫ φ.left) (by rw [Category.assoc, Over.w])
  have hstar := nonempty_hom_algebraLocus_iff.1 ⟨overHomOfSimplex (G.app _ σ)⟩
    (nerveEquiv.symm (AsSmall.up.obj WithInitial.star))
  obtain ⟨p', -⟩ := hp
  exact hP (piZeroOfAlgebraIso _).hom ((nonempty_hom_piZero p').elim fun g => hP g hstar)

/-- Maps of algebras out of the ground ring have augmented Čech conerves of animated algebras. -/
theorem exists_isAugmentedCechConerve {S : CommAlgCat.{u} k} (f : CommAlgCat.of k k ⟶ S) :
    ∃ X, IsAugmentedCechConerve (discreteEdge f) X := by
  have h : IsStronglyInitial ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (nerveEquiv.symm (CommAlgCat.of k k))) := isStronglyInitial_ofAlgebraFunctor_ground k
  exact AnimatedColimits.exists_isAugmentedCechConerve h (discreteEdge f)

/-- If the locus has étale descent, its property holds of the ground ring once it holds of an
étale faithfully flat algebra. -/
theorem property_of_hasEtaleDescent (h : HasEtaleDescent (algebraLocus P hP).obj)
    {S : CommAlgCat.{u} k} (f : CommAlgCat.of k k ⟶ S) (he : f.hom.toRingHom.Etale)
    (hf : f.hom.toRingHom.FaithfullyFlat) (hS : P S) : P (CommAlgCat.of k k) := by
  obtain ⟨X, hX⟩ := exists_isAugmentedCechConerve f
  have h' := h _ _ (discreteEdge f) (isEtale_ofAlgebra f he) (isFaithfullyFlat_ofAlgebra f hf) X hX
  exact property_of_isLocalAlong hX h' hS

end FurtherTheory.AlgebraLocus

end
