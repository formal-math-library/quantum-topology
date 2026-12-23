import Canon.Lemmas.DerivedGeometry.Laft.FormsDiagram
import Canon.Lemmas.FurtherNotions.LocallyFiniteType.Proofs.FilteredRecognition
import Canon.Lemmas.FurtherNotions.LocallyFiniteType.SphereColimits

/-!
# Filtered unions of dg algebras are colimits of animated algebras

Over a `ℚ`-algebra let a cocone of commutative dg algebras on a filtered category be a colimit on
elements.  The animated algebras of its members and of its point form a colimit cocone.

## Main definitions and results

* `FurtherNotions.LocallyFiniteType.ofDGAlgebras k`: the animated algebras of dg algebras, with maps.
* `FurtherNotions.LocallyFiniteType.strictCocone d`: the cocone of animated algebras.
* `FurtherNotions.LocallyFiniteType.isColimitCocone_strictCocone`: the theorem.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open MonoidalClosed Limits
open InfinityCat DerivedGeometry DerivedGeometry.animatedAlgebras InfinityCat.FunctorNerve

noncomputable section

namespace FurtherNotions.LocallyFiniteType

/-- Evaluation of strict functors to Kan complexes is evaluation of functors. -/
theorem kanPresheaves_evalAt {C : Type} [Category.{u} C] (a : C) :
    kanPresheaves C ≫ SSet.evalAt SSet.infinityCategoryOfSpaces.{u} (opVertex a) =
      nerveMap ((evaluation Cᵒᵖ InfinityCat.Kan.{u}).obj (op a)) ≫ kanToSpaces := by
  rw [kanPresheaves, InfinityCat.comp_evalAt, ofFunctorNerve, ← curry_natural_right,
    uncurry_curry, ← Category.assoc]
  refine congrArg (· ≫ kanToSpaces) (NatTrans.ext (funext fun d =>
    ConcreteCategory.hom_ext _ _ fun x => ?_))
  exact CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq
    ((congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _))

/-- An invariant of Kan complexes on strict maps. -/
theorem kanToSpaces_invariantMap {P : InfinityCat.Kan.{u} ⥤ Type u}
    (hP : CoherentNerve.IsConstantOnEdges P) : kanToSpaces ≫ invariantMap hP = nerveMap P := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  exact CoherentNerve.toNerveApp_ofOrderFunctor hP d.unop.len x

variable {k : Type u} [CommRing k]

/-- The dg algebras and their maps, as animated algebras. -/
abbrev ofDGAlgebras (k : Type u) [CommRing k] :
    (nerve (CommDGAlgCat.{u} k) : SSet.{u + 1}) ⟶ animatedAlgebras k :=
  formsDiagram (𝟭 (CommDGAlgCat.{u} k))

/-- The classes of maps from spheres, on strict maps. -/
theorem ofDGAlgebras_classesMap (n : ℕ) :
    ofDGAlgebras k ≫ lineSpace k ≫ classesMap (sphere.{u} n) = nerveMap (pointClasses k n) := by
  rw [← Category.assoc, ← Category.assoc (ofDGAlgebras k), formsDiagram_ι]
  simp only [Category.assoc]
  rw [← Category.assoc (kanPresheaves _), kanPresheaves_evalAt, Category.assoc,
    kanToSpaces_invariantMap]
  rfl

/-- An edge of a nerve with a given underlying arrow. -/
theorem homEquiv_heq_of_edge_eq {C : Type (u + 1)} [Category.{u} C] {x y : (nerve C) _⦋0⦌}
    (e : SSet.Edge x y) {a b : C} (f : a ⟶ b) (h : e.edge = ComposableArrows.mk₁ f) :
    nerveEquiv x = a ∧ nerveEquiv y = b ∧ nerve.homEquiv e ≍ f := by
  have h' := (edge_eq_mk₁ e).symm.trans h
  exact ⟨congrArg (fun z : ComposableArrows C 1 => z.obj 0) h',
    congrArg (fun z : ComposableArrows C 1 => z.obj 1) h',
    congr_arg_heq (fun z : ComposableArrows C 1 => z.map' 0 1) h'⟩

/-- Equal maps of sets take equal values. -/
theorem apply_heq_of_heq {A B A' B' : Type u} (hA : A = A') (hB : B = B') {f : A ⟶ B}
    {f' : A' ⟶ B'} (hf : f ≍ f') {a : A} {a' : A'} (ha : a ≍ a') : f a ≍ f' a' := by
  subst hA hB
  rw [eq_of_heq hf, eq_of_heq ha]

/-- The classes along the edge of a strict map. -/
theorem classesAlong_heq (n : ℕ) {x y : (animatedAlgebras k) _⦋0⦌} (e : SSet.Edge x y)
    {A B : CommDGAlgCat.{u} k} (f : A ⟶ B)
    (h : e.edge = (ofDGAlgebras k).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) :
    Classes n x = (pointClasses k n).obj A ∧ Classes n y = (pointClasses k n).obj B ∧
      ∀ (c : Classes n x) (c' : (pointClasses k n).obj A), c ≍ c' →
        classesAlong n e c ≍ (pointClasses k n).map f c' := by
  have hf := homEquiv_heq_of_edge_eq ((e.map (lineSpace k)).map (classesMap (sphere.{u} n)))
    ((pointClasses k n).map f) (by
      refine (congrArg (fun t => (classesMap (sphere.{u} n)).app (op ⦋1⦌)
        ((lineSpace k).app (op ⦋1⦌) t)) h).trans ?_
      refine (congrArg (fun φ : (nerve (CommDGAlgCat.{u} k) : SSet.{u + 1}) ⟶ nerve (Type u) =>
        φ.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) (ofDGAlgebras_classesMap n)).trans ?_
      exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
  exact ⟨hf.1, hf.2.1, fun c c' hc => apply_heq_of_heq hf.1 hf.2.1 hf.2.2 hc⟩

section Strict

attribute [local instance] uliftCategory

variable {J : Type u} [SmallCategory J]

/-- The chains of a small category, with its objects in the universe of the algebras. -/
def chainsMap (J : Type u) [SmallCategory J] :
    nerve (AsSmall.{u + 1} J) ⟶ nerve (ULift.{u + 1} J) where
  app _ := ↾fun x => ((x : ComposableArrows (AsSmall.{u + 1} J) _) ⋙ AsSmall.down ⋙
    ULift.upFunctor :)
  naturality _ _ _ := rfl

variable {D : J ⥤ CommDGAlgCat.{u} k} (d : Cocone D)

/-- A strict cocone of dg algebras, as a cocone of animated algebras. -/
def strictCocone : nerve (AsSmall.{u + 1} J) ⊗ Δ[1] ⟶ animatedAlgebras k :=
  (chainsMap J ▷ Δ[1]) ≫ nerveCocone (d.whisker ULift.downFunctor) ≫ ofDGAlgebras k

/-- The end of the cocone. -/
theorem ι₁_strictCocone : ι₁ ≫ strictCocone d =
    SSet.const ((ofDGAlgebras k).app _ (nerveEquiv.symm d.pt)) := by
  rw [strictCocone, ι₁_comp_assoc, ι₁_nerveCocone_assoc]
  exact (congrArg (_ ≫ ·) (SSet.const_comp _ _)).trans (SSet.comp_const _ _)

/-- The diagram of the cocone. -/
theorem ι₀_strictCocone : ι₀ ≫ strictCocone d =
    chainsMap J ≫ nerveMap (ULift.downFunctor ⋙ D) ≫ ofDGAlgebras k := by
  rw [strictCocone, ι₀_comp_assoc, ι₀_nerveCocone_assoc]

/-- The objects of the diagram of the cocone. -/
theorem ι₀_strictCocone_app (a : AsSmall.{u + 1} J) :
    (ι₀ ≫ strictCocone d).app (op ⦋0⦌) (nerveEquiv.symm a) =
      (ofDGAlgebras k).app (op ⦋0⦌) (nerveEquiv.symm (D.obj (AsSmall.down.obj a))) := by
  rw [ι₀_strictCocone]
  exact congrArg ((ofDGAlgebras k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)

/-- The arrows of the diagram of the cocone. -/
theorem ι₀_strictCocone_edge {a b : AsSmall.{u + 1} J} (f : a ⟶ b) :
    ((nerve.edgeMk f).map (ι₀ ≫ strictCocone d)).edge =
      (ofDGAlgebras k).app (op ⦋1⦌) (ComposableArrows.mk₁ (D.map (AsSmall.down.map f))) := by
  rw [ι₀_strictCocone]
  exact congrArg ((ofDGAlgebras k).app (op ⦋1⦌)) (ComposableArrows.ext₁ rfl rfl
    ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- The legs of the cocone. -/
theorem leg_strictCocone_edge (a : AsSmall.{u + 1} J) :
    (leg rfl (ι₁_strictCocone d) a).edge =
      (ofDGAlgebras k).app (op ⦋1⦌) (ComposableArrows.mk₁ (d.ι.app (AsSmall.down.obj a))) := by
  have h := component_nerveHomotopy (d.whisker ULift.downFunctor.{u, u, u + 1}).ι
    (ULift.up (AsSmall.down.obj a))
  refine Eq.trans ?_ (congrArg ((ofDGAlgebras k).app (op ⦋1⦌)) h)
  rfl

/-- **Filtered colimits of dg algebras on elements are colimits of animated algebras.** -/
theorem isColimitCocone_strictCocone [Algebra ℚ k] [IsFiltered J] {d : Cocone D}
    (hd : IsElementColimit d) : InfinityCat.IsColimitCocone (strictCocone d)
      ((ofDGAlgebras k).app _ (nerveEquiv.symm d.pt)) := by
  have key := fun n a => classesAlong_heq n _ _ (leg_strictCocone_edge d a)
  refine isColimitCocone_of_classes rfl (ι₁_strictCocone d) (fun n c => ?_) fun n a c c' h => ?_
  · obtain ⟨j, e, he⟩ := hd.exists_stage_pointClasses
      (cast (key n (AsSmall.up.obj IsFiltered.nonempty.some)).2.1 c)
    refine ⟨AsSmall.up.obj j, cast (key n (AsSmall.up.obj j)).1.symm e, eq_of_heq ?_⟩
    exact ((key n (AsSmall.up.obj j)).2.2 _ e (cast_heq _ _)).trans
      ((heq_of_eq he).trans (cast_heq _ c))
  · obtain ⟨E, -, H⟩ := key n a
    obtain ⟨l, f, hf⟩ := hd.exists_later_pointClasses (cast E c) (cast E c') (eq_of_heq
      ((H c _ (cast_heq _ _).symm).symm.trans ((heq_of_eq h).trans (H c' _ (cast_heq _ _).symm))))
    let f' : a ⟶ AsSmall.up.obj l := AsSmall.up.map f
    have H' := (classesAlong_heq n _ _ (ι₀_strictCocone_edge d f')).2.2
    exact ⟨_, f', eq_of_heq ((H' c _ (cast_heq _ _).symm).trans
      ((heq_of_eq hf).trans (H' c' _ (cast_heq _ _).symm).symm))⟩

end Strict

end FurtherNotions.LocallyFiniteType
