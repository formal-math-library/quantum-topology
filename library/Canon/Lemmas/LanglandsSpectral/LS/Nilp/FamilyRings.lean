import Canon.Lemmas.LanglandsSpectral.LS.EvaluationChange

/-!
# The rings of naturally equivalent families of points over discrete algebras

A family of points over discrete animated algebras that is isomorphic in the homotopy category of
points, naturally, to a family over constant simplicial algebras identifies each algebra with the
ring of its discrete animated algebra, naturally in the index.

## Main definitions

* `LanglandsSpectral.discreteRing`, `LanglandsSpectral.discreteRingMap`: the ring of a discrete
  animated algebra.
* `LanglandsSpectral.constantIso`: the ring of a point over a constant algebra.
* `LanglandsSpectral.familyRingIso`: the identification.

## Main results

* `LanglandsSpectral.familyRingIso_natural`
* `LanglandsSpectral.PreservesConstants.isEvaluationAlong`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat CommDGAlgCat DerivedGeometry
  DerivedGeometry.Prestack
open SSet (hoObj edgeClass)

noncomputable section

namespace LanglandsSpectral

section

variable {C : Type (u + 1)} [Category.{u} C]

/-- Edges of a nerve with one simplex give one arrow. -/
theorem homEquiv_eq_of_edge_eq {x y x' y' : (nerve C : SSet.{u + 1}) _⦋0⦌} (e : Edge x y)
    (e' : Edge x' y') (he : e.edge = e'.edge) (hx : x = x') (hy : y = y') :
    nerve.homEquiv e =
      eqToHom (congrArg nerveEquiv hx) ≫ nerve.homEquiv e' ≫
        eqToHom (congrArg nerveEquiv hy.symm) := by
  subst hx hy
  obtain rfl : e = e' := Edge.ext he
  simp

/-- An edge with a degenerate simplex gives an identity. -/
theorem homEquiv_of_edge_eq_σ {x y : (nerve C : SSet.{u + 1}) _⦋0⦌} (e : Edge x y)
    (he : e.edge = (nerve C).σ 0 x) (hy : y = x) :
    nerve.homEquiv e = eqToHom (congrArg nerveEquiv hy.symm) := by
  refine (homEquiv_eq_of_edge_eq e (Edge.id x) (he.trans (Edge.id_edge x).symm) rfl hy).trans ?_
  refine (congrArg (fun z => eqToHom _ ≫ z ≫ eqToHom _) (nerve.homEquiv_id x)).trans ?_
  simp

variable {B D : Type (u + 1)} [Category.{u} B] [Category.{u} D]
  {h : (nerve B : SSet.{u + 1}) ⟶ nerve D} {φ : (nerve C : SSet.{u + 1}) ⟶ nerve D} {G : C ⥤ B}

/-- The values of a map of nerves through a functor. -/
theorem value_eq_of_eq_nerveMap_comp (e : φ = nerveMap G ≫ h) (A : C) :
    φ.app (op ⦋0⦌) (ComposableArrows.mk₀ A) = h.app (op ⦋0⦌) (ComposableArrows.mk₀ (G.obj A)) := by
  subst e
  exact congrArg (h.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)

/-- The arrows of a map of nerves through a functor. -/
theorem homEquiv_map_of_eq_nerveMap_comp (e : φ = nerveMap G ≫ h) {A A' : C} (m : A ⟶ A') :
    nerve.homEquiv ((nerve.edgeMk m).map φ) =
      eqToHom (congrArg nerveEquiv (value_eq_of_eq_nerveMap_comp e A)) ≫
        nerve.homEquiv ((nerve.edgeMk (G.map m)).map h) ≫
          eqToHom (congrArg nerveEquiv (value_eq_of_eq_nerveMap_comp e A').symm) := by
  refine homEquiv_eq_of_edge_eq _ _ ?_ (value_eq_of_eq_nerveMap_comp e A)
    (value_eq_of_eq_nerveMap_comp e A')
  subst e
  exact congrArg (h.app (op ⦋1⦌)) (CategoryTheory.nerveMap_app_mk₁ G m)

end

/-- Two squares followed by an identification of objects. -/
theorem natural_of_squares {D : Type*} [Category D] {K K' P P' Q Q' S S' : D} {γ : K ⟶ K'}
    {c : K ⟶ P} {c' : K' ⟶ P'} {p : P ⟶ P'} {u : P ⟶ Q} {u' : P' ⟶ Q'} {q : Q ⟶ Q'}
    {γ' : S ⟶ S'} (h₁ : γ ≫ c' = c ≫ p) (h₂ : p ≫ u' = u ≫ q) (e : Q = S) (e' : Q' = S')
    (hq : q = eqToHom e ≫ γ' ≫ eqToHom e'.symm) :
    γ ≫ c' ≫ u' ≫ eqToHom e' = (c ≫ u ≫ eqToHom e) ≫ γ' := by
  subst e e'
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hq ⊢
  subst hq
  rw [reassoc_of% h₁, h₂, Category.assoc]

variable {k : Type u} [CommRing k]

section

variable {X B : SSet.{u + 1}} (π : B ⟶ nerve (CommAlgCat.{u} k)) (q : X ⟶ B)
  {x y z : X _⦋0⦌}

/-- The map of rings of a class of maps of points. -/
def classRingMap (n : hoObj x ⟶ hoObj y) : pointRing π q x ⟶ pointRing π q y :=
  (pointRingFunctor π q).map n

/-- It is functorial. -/
theorem classRingMap_comp (n : hoObj x ⟶ hoObj y) (n' : hoObj y ⟶ hoObj z) :
    classRingMap π q (n ≫ n') = classRingMap π q n ≫ classRingMap π q n' :=
  (pointRingFunctor π q).map_comp n n'

/-- The identity class gives the identity. -/
theorem classRingMap_id : classRingMap π q (𝟙 (hoObj x)) = 𝟙 _ :=
  (pointRingFunctor π q).map_id _

/-- On the class of an edge it is the map of rings of the edge. -/
theorem classRingMap_homMk (e : Edge x y) :
    classRingMap π q (Truncated.HomotopyCategory.homMk e.toTruncated) = pointMap π q e :=
  pointRingFunctor_map_homMk π q e

/-- The map of rings of an isomorphism. -/
def classRingIso (n : hoObj x ≅ hoObj y) : pointRing π q x ≅ pointRing π q y where
  hom := classRingMap π q n.hom
  inv := classRingMap π q n.inv
  hom_inv_id := by rw [← classRingMap_comp, n.hom_inv_id, classRingMap_id]
  inv_hom_id := by rw [← classRingMap_comp, n.inv_hom_id, classRingMap_id]

end

/-- The ring of the components of a discrete animated algebra. -/
def discretePi : nerve (CommAlgCat.{u} k) ⟶ nerve (CommAlgCat.{u} k) :=
  animatedAlgebras.ofAlgebraFunctor k ≫ animatedAlgebras.piZero k

/-- The ring of the discrete animated algebra of an algebra. -/
def discreteRing (K : CommAlgCat.{u} k) : CommAlgCat.{u} k :=
  nerveEquiv ((discretePi (k := k)).app (op ⦋0⦌) (ComposableArrows.mk₀ K))

/-- The map of these rings of a map of algebras. -/
def discreteRingMap {K K' : CommAlgCat.{u} k} (γ : K ⟶ K') :
    discreteRing K ⟶ discreteRing K' :=
  nerve.homEquiv ((nerve.edgeMk γ).map discretePi)

variable {Y : Prestack k} {C : Type (u + 1)} [Category.{u} C] {r : C ⥤ CommAlgCat.{u} k}
  {f : (nerve C : SSet.{u + 1}) ⟶ Y.points}

/-- A family over discrete algebras, read on the rings of components. -/
theorem comp_proj_piZero (hf : f ≫ Y.proj = nerveMap r ≫ animatedAlgebras.ofAlgebraFunctor k) :
    f ≫ Y.proj ≫ animatedAlgebras.piZero k = nerveMap r ≫ discretePi :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ animatedAlgebras.piZero k) hf).trans
    (Category.assoc _ _ _))

/-- A point of a family over discrete algebras has the ring of the discrete algebra. -/
theorem pointRing_discreteFamily
    (hf : f ≫ Y.proj = nerveMap r ≫ animatedAlgebras.ofAlgebraFunctor k) (A : C) :
    pointRing (animatedAlgebras.piZero k) Y.proj (f.app (op ⦋0⦌) (ComposableArrows.mk₀ A)) =
      discreteRing (r.obj A) :=
  congrArg nerveEquiv (value_eq_of_eq_nerveMap_comp (comp_proj_piZero hf) A)

/-- The maps of rings of a family over discrete algebras are those of the algebras. -/
theorem pointMap_discreteFamily
    (hf : f ≫ Y.proj = nerveMap r ≫ animatedAlgebras.ofAlgebraFunctor k) {A A' : C} (m : A ⟶ A') :
    pointMap (animatedAlgebras.piZero k) Y.proj ((nerve.edgeMk m).map f) =
      eqToHom (pointRing_discreteFamily hf A) ≫ discreteRingMap (r.map m) ≫
        eqToHom (pointRing_discreteFamily hf A').symm :=
  homEquiv_map_of_eq_nerveMap_comp (comp_proj_piZero hf) m

variable [Algebra ℚ k]

/-- An isomorphism of algebras, in the category of algebras. -/
def algIso {K K' : CommAlgCat.{u} k} (e : K ≃ₐ[k] K') : K ≅ K' where
  hom := CommAlgCat.ofHom e.toAlgHom
  inv := CommAlgCat.ofHom e.symm.toAlgHom
  hom_inv_id := CommAlgCat.hom_ext (AlgHom.ext fun c => e.symm_apply_apply c)
  inv_hom_id := CommAlgCat.hom_ext (AlgHom.ext fun c => e.apply_symm_apply c)

/-- The ring of a point over the constant algebra of `K`. -/
def constantIso {K : CommAlgCat.{u} k} {σ : Y.points _⦋0⦌}
    (hσ : Y.proj.app _ σ = constantVertex K) :
    K ≅ pointRing (animatedAlgebras.piZero k) Y.proj σ :=
  algIso (constantEquiv hσ)

omit [Algebra ℚ k] in
/-- A square of algebras with two isomorphisms, on elements. -/
theorem comp_algIso_hom {K K' L L' : CommAlgCat.{u} k} (e : K ≃ₐ[k] L) (e' : K' ≃ₐ[k] L')
    (γ : K ⟶ K') (p : L ⟶ L') (h : ∀ c, p.hom (e c) = e' (γ.hom c)) :
    γ ≫ (algIso e').hom = (algIso e).hom ≫ p :=
  CommAlgCat.hom_ext (AlgHom.ext fun c => (h c).symm)

/-- An edge over a map of constant algebras maps the rings by it. -/
theorem comp_constantIso {K K' : CommAlgCat.{u} k} {σ σ' : Y.points _⦋0⦌}
    (hσ : Y.proj.app _ σ = constantVertex K) (hσ' : Y.proj.app _ σ' = constantVertex K')
    (e : Edge σ σ') (γ : K ⟶ K')
    (he : Y.proj.app _ e.edge = (animatedAlgebras.ofSimplicialAlgebraFunctor k).app (op ⦋1⦌)
      (ComposableArrows.mk₁ ((Functor.const SimplexCategoryᵒᵖ).map γ))) :
    γ ≫ (constantIso hσ').hom =
      (constantIso hσ).hom ≫ pointMap (animatedAlgebras.piZero k) Y.proj e := by
  refine comp_algIso_hom (constantEquiv hσ) (constantEquiv hσ') γ _ fun c => ?_
  rw [constantEquiv_apply, constantEquiv_apply]
  exact pointMap_constantEdge hσ hσ' e γ he c

omit [Algebra ℚ k] in
/-- The points of a prestack form a quasicategory. -/
theorem quasicategory_points (Y : Prestack k) : Quasicategory Y.points :=
  have := animatedAlgebras.quasicategory k
  have := Y.property.innerFibration
  quasicategory_of_innerFibration Y.proj

attribute [local instance] quasicategory_points

/-- A class between points over one constant algebra preserves constants if its map of rings is
the identity of the algebra. -/
def PreservesConstants {K : CommAlgCat.{u} k} {τ σ : Y.points _⦋0⦌}
    (hτ : Y.proj.app _ τ = constantVertex K) (hσ : Y.proj.app _ σ = constantVertex K)
    (n : hoObj τ ⟶ hoObj σ) : Prop :=
  (constantIso hτ).hom ≫ classRingMap (animatedAlgebras.piZero k) Y.proj n =
    (constantIso hσ).hom

/-- **A class that preserves constants keeps evaluations.** -/
theorem PreservesConstants.isEvaluationAlong {K : CommAlgCat.{u} k} {τ σ : Y.points _⦋0⦌}
    {hτ : Y.proj.app _ τ = constantVertex K} {hσ : Y.proj.app _ σ = constantVertex K}
    {n : hoObj τ ⟶ hoObj σ} (hn : PreservesConstants hτ hσ n)
    {v : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {a : hoObj v.1.1 ⟶ hoObj τ}
    {θ : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ v)).1 →ₐ[k] K}
    (ha : dgPoints.IsEvaluationAlong a θ) : dgPoints.IsEvaluationAlong (a ≫ n) θ := by
  refine (isEvaluationAlong_iff hσ).2 fun z => ?_
  refine (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom
    (classRingMap_comp (animatedAlgebras.piZero k) Y.proj a n)) _).trans ?_
  refine (congrArg (classRingMap (animatedAlgebras.piZero k) Y.proj n).hom
    ((isEvaluationAlong_iff hτ).1 ha z)).trans ?_
  exact DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom hn) (θ z)

variable {g : (nerve C : SSet.{u + 1}) ⟶ Y.points}
  (hf : f ≫ Y.proj = nerveMap r ≫ animatedAlgebras.ofAlgebraFunctor k)
  (hg : ∀ A, Y.proj.app _ (g.app (op ⦋0⦌) (ComposableArrows.mk₀ A)) = constantVertex (r.obj A))
  (hgm : ∀ {A A' : C} (m : A ⟶ A'), Y.proj.app _ ((nerve.edgeMk m).map g).edge =
    (animatedAlgebras.ofSimplicialAlgebraFunctor k).app (op ⦋1⦌)
      (ComposableArrows.mk₁ ((Functor.const SimplexCategoryᵒᵖ).map (r.map m))))
  (a : ∀ A : C, hoObj (g.app (op ⦋0⦌) (ComposableArrows.mk₀ A)) ≅
    hoObj (f.app (op ⦋0⦌) (ComposableArrows.mk₀ A)))

/-- The identification of the algebras with the rings of their discrete algebras. -/
def familyRingIso (A : C) : r.obj A ≅ discreteRing (r.obj A) :=
  constantIso (hg A) ≪≫ classRingIso (animatedAlgebras.piZero k) Y.proj (a A) ≪≫
    eqToIso (pointRing_discreteFamily hf A)

include hgm in
/-- **It is natural** when the isomorphisms are. -/
theorem familyRingIso_natural
    (ha : ∀ (A A' : C) (m : A ⟶ A'),
      Truncated.HomotopyCategory.homMk ((nerve.edgeMk m).map g).toTruncated ≫ (a A').hom =
        (a A).hom ≫ Truncated.HomotopyCategory.homMk ((nerve.edgeMk m).map f).toTruncated)
    {A A' : C} (m : A ⟶ A') :
    r.map m ≫ (familyRingIso hf hg a A').hom =
      (familyRingIso hf hg a A).hom ≫ discreteRingMap (r.map m) := by
  let π := animatedAlgebras.piZero k
  have h₁ : r.map m ≫ (constantIso (hg A')).hom =
      (constantIso (hg A)).hom ≫ pointMap π Y.proj ((nerve.edgeMk m).map g) :=
    comp_constantIso (hg A) (hg A') _ (r.map m) (hgm m)
  have h₂ : pointMap π Y.proj ((nerve.edgeMk m).map g) ≫ classRingMap π Y.proj (a A').hom =
      classRingMap π Y.proj (a A).hom ≫ pointMap π Y.proj ((nerve.edgeMk m).map f) :=
    (congrArg (· ≫ _) (classRingMap_homMk π Y.proj _).symm).trans
      ((classRingMap_comp π Y.proj _ _).symm.trans ((congrArg _ (ha A A' m)).trans
        ((classRingMap_comp π Y.proj _ _).trans (congrArg (_ ≫ ·)
            (classRingMap_homMk π Y.proj _)))))
  exact natural_of_squares h₁ h₂ (pointRing_discreteFamily hf A) (pointRing_discreteFamily hf A')
    (pointMap_discreteFamily hf m)

end LanglandsSpectral

end
