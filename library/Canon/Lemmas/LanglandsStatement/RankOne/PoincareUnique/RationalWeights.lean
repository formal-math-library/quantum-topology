import Canon.Lemmas.LanglandsSpectral.RK1.CurveClasses.BundleMap
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareUnique.FamilyFunctors
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareUnique.NaturalUnits

/-!
# Weights at the rational points of a scheme

A rational point of a scheme is a point of its prestack, where every line bundle is the trivial one.
Natural weights on the points of a reduced scheme of finite type over an algebraically closed field
are trivial if they are so at the rational points.

## Main definitions

* `LanglandsSpectral.RankOne.rationalPointMap`: a rational point as a point of the prestack.

## Main results

* `LanglandsSpectral.RankOne.nonempty_trivialPointGm_hom`: the line bundle at a rational point.
* `LanglandsSpectral.RankOne.eq_one_of_rationalPoint`: natural weights.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open DerivedGeometry DerivedGeometry.ClassicalPrestack
open ClassicalLanglands (schemePrestack)
open LanglandsStatement.RankOne (gmSpec gmPointsEquiv gmPointsEquiv_map)
open LanglandsSpectral.RK1 (trivialPointGm baseToConst finalScheme trivialBundleGm
  isGroupoid_classifyingGmPoints)
open LanglandsSpectral.CurveClasses (bundleMap bundlePoint)

noncomputable section

namespace LanglandsSpectral.RankOne

section Points

variable {k : CommRingCat.{u}} {V : Over (Spec k)}

/-- The values of a rational point of a scheme over all algebras. -/
def constantPoint (v : finalScheme k ⟶ V) :
    (CategoryTheory.Functor.const (CommAlgCat.{u} k)).obj PUnit.{u + 1} ⟶
      (Scheme.schemePoints k).obj V where
  app R := TypeCat.ofHom fun _ =>
    (Over.homMk ((algSpec k).obj (op R)).hom (Category.comp_id _) :
      (algSpec k).obj (op R) ⟶ finalScheme k) ≫ v
  naturality R S f := by
    ext x
    refine Eq.trans ?_ (Category.assoc _ _ _)
    exact congrArg (· ≫ v) (Over.OverMorphism.ext (Over.w ((algSpec k).map f.op))).symm

/-- A rational point of a scheme as a point of its prestack. -/
def rationalPointMap (v : finalScheme k ⟶ V) :
    (ClassicalPrestack.base k).toBasedCategory ⥤ᵇ (schemePrestack V).toBasedCategory :=
  (baseToConst k).comp (ofFunctorMap (constantPoint v))

/-- Transformations to composites after a map. -/
theorem nonempty_comp_hom {k : Type u} [CommRing k] {A B C D : ClassicalPrestack k}
    (F : A.toBasedCategory ⥤ᵇ B.toBasedCategory) (G : B.toBasedCategory ⥤ᵇ C.toBasedCategory)
    (H : C.toBasedCategory ⥤ᵇ D.toBasedCategory) {K : B.toBasedCategory ⥤ᵇ D.toBasedCategory}
    (α : Nonempty (K ⟶ G.comp H)) : Nonempty (F.comp K ⟶ (F.comp G).comp H) :=
  α.map (BasedCategory.whiskerLeft F)

/-- **At a rational point a line bundle is the trivial one**, if it is so over the base. -/
theorem nonempty_trivialPointGm_hom {N : V.left.Modules} (hN : N.IsInvertible)
    (v : finalScheme k ⟶ V)
    (e : (Scheme.LineBundle.trivial (Spec k)).1 ≅ (Scheme.Modules.pullback v.left).obj N) :
    Nonempty (trivialPointGm k ⟶ (rationalPointMap v).comp (bundleMap hN)) :=
  nonempty_comp_hom (baseToConst k) (ofFunctorMap (constantPoint v)) (bundleMap hN)
    (nonempty_ofElementsMap_hom (algSpec k).rightOp (classifyingStackGm (Spec k))
      (isGroupoid_classifyingGmPoints k) (Quiver.Hom.op v) (c := bundlePoint hN)
      (c' := trivialBundleGm k) (Core.isoMk (ObjectProperty.isoMk _ e)).hom (constantPoint v)
      (fun p => Quiver.Hom.op (Over.homMk ((algSpec k).obj (op p.1)).hom (Category.comp_id _) :
        (algSpec k).obj (op p.1) ⟶ finalScheme k))
      (fun φ => congrArg Quiver.Hom.op (Over.OverMorphism.ext (Over.w ((algSpec k).map φ.1.op))))
      (fun p => Quiver.Hom.op (X := (algSpec k).obj (op p.1)) (Y := V) p.2)
      (fun φ => congrArg Quiver.Hom.op φ.2) fun _ => rfl)

/-- Points over an algebra isomorphic to the base are rational. -/
theorem exists_rationalPoint (S : CommAlgCat.{u} k) [IsIso ((algSpec k).obj (op S)).hom]
    (q : ((Scheme.schemePoints k).obj V).obj S) :
    ∃ v : finalScheme k ⟶ V, (rationalPointMap v).obj S = (⟨S, q⟩ : (schemePrestack V).obj) := by
  let q' : (algSpec k).obj (op S) ⟶ V := q
  let p : (algSpec k).obj (op S) ⟶ finalScheme k :=
    Over.homMk ((algSpec k).obj (op S)).hom (Category.comp_id _)
  have : IsIso ((Over.forget (Spec k)).map p) :=
    inferInstanceAs (IsIso ((algSpec k).obj (op S)).hom)
  have : IsIso p := isIso_of_reflects_iso p (Over.forget _)
  exact ⟨inv p ≫ q', congrArg (fun q => (⟨S, q⟩ : (schemePrestack V).obj))
    (IsIso.hom_inv_id_assoc p q')⟩

/-- The points of the product with the multiplicative group are pairs. -/
theorem exists_prod_point (V : Over (Spec k)) (R : CommAlgCat.{u} k)
    (v : ((Scheme.schemePoints k).obj V).obj R) (t : Rˣ) :
    ∃ p, ((Scheme.schemePoints k).map (fst V (gmSpec k))).app R p = v ∧
      gmPointsEquiv R (((Scheme.schemePoints k).map (snd V (gmSpec k))).app R p) = t := by
  let v' : (algSpec k).obj (op R) ⟶ V := v
  let s : (algSpec k).obj (op R) ⟶ gmSpec k := (gmPointsEquiv R).symm t
  exact ⟨lift v' s, lift_fst v' s, (congrArg (gmPointsEquiv R) (lift_snd v' s)).trans
    ((gmPointsEquiv R).apply_symm_apply t)⟩

end Points

section Weights

/-- Natural weights on a functor are natural units on its product with the units. -/
theorem eq_one_of_prod {k : Type u} [CommRing k] {W P Q : CommAlgCat.{u} k ⥤ Type u} (a : W ⟶ P)
    (b : W ⟶ Q) {q : ∀ R, Q.obj R → Rˣ}
    (hq : ∀ {R S : CommAlgCat.{u} k} (f : R ⟶ S) x,
      q S (Q.map f x) = Units.map f.hom.toRingHom.toMonoidHom (q R x))
    (hab : ∀ R v t, ∃ p, a.app R p = v ∧ q R (b.app R p) = t) {R₀ : CommAlgCat.{u} k}
    (H : ∀ ε : ∀ R : CommAlgCat.{u} k, W.obj R → Rˣ, (∀ {R S : CommAlgCat.{u} k} (f : R ⟶ S) x,
      ε S (W.map f x) = Units.map f.hom.toRingHom.toMonoidHom (ε R x)) → (∀ x, ε R₀ x = 1) →
        ∀ R x, ε R x = 1)
    (δ : ∀ R : CommAlgCat.{u} k, P.obj R → Rˣ → Rˣ)
    (hδ : ∀ {R S : CommAlgCat.{u} k} (f : R ⟶ S) v t, δ S (P.map f v)
      (Units.map f.hom.toRingHom.toMonoidHom t) = Units.map f.hom.toRingHom.toMonoidHom (δ R v t))
    (h : ∀ v t, δ R₀ v t = 1) (R v t) : δ R v t = 1 := by
  obtain ⟨p, rfl, rfl⟩ := hab R v t
  refine H (fun R p => δ R (a.app R p) (q R (b.app R p))) (fun {R S} f p => ?_) (fun p => h _ _) R p
  simp only [NatTrans.naturality_apply, hq, hδ]

variable {k : Type u} [Field k]

/-- The spectrum of the base is final. -/
theorem isIso_hom_algSpec : IsIso ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k))).hom :=
  inferInstanceAs (IsIso (Spec.map (𝟙 (CommRingCat.of k))))

/-- **Natural weights on a scheme** are trivial if they are so at the rational points. -/
theorem eq_one_of_rationalPoint [IsAlgClosed k] {V : Over (Spec (CommRingCat.of k))}
    [IsReduced (V ⊗ gmSpec (CommRingCat.of k)).left] [LocallyOfFiniteType V.hom]
    (δ : ∀ y : (schemePrestack V).obj,
      ((schemePrestack V).p.obj y)ˣ → ((schemePrestack V).p.obj y)ˣ)
    (hδ : ∀ {y z : (schemePrestack V).obj} (φ : y ⟶ z) (t : ((schemePrestack V).p.obj y)ˣ),
        δ z (Units.map ((schemePrestack V).p.map φ).hom.toRingHom.toMonoidHom t) =
          Units.map ((schemePrestack V).p.map φ).hom.toRingHom.toMonoidHom (δ y t))
    (h : ∀ (v : finalScheme (CommRingCat.of k) ⟶ V) x t, δ ((rationalPointMap v).obj x) t = 1)
    (y : (schemePrestack V).obj) (t : ((schemePrestack V).p.obj y)ˣ) : δ y t = 1 := by
  let G := gmSpec (CommRingCat.of k)
  have : LocallyOfFiniteType G.hom := locallyOfFiniteType_gmSpec
  have : LocallyOfFiniteType (V ⊗ G).hom :=
    inferInstanceAs (LocallyOfFiniteType (Limits.pullback.fst V.hom G.hom ≫ V.hom))
  have := isIso_hom_algSpec (k := k)
  refine eq_one_of_prod (k := k) ((Scheme.schemePoints (CommRingCat.of k)).map (fst V G))
    ((Scheme.schemePoints (CommRingCat.of k)).map (snd V G))
    (q := fun R => gmPointsEquiv (k := CommRingCat.of k) R)
    (gmPointsEquiv_map (k := CommRingCat.of k)) (exists_prod_point V)
    (fun ε hε h => eq_one_of_forall_point ε hε h)
    (fun R v t => δ (⟨R, v⟩ : (schemePrestack V).obj) t)
    (fun {R S} f v t => hδ (y := ⟨R, v⟩)
      (z := ⟨S, ((Scheme.schemePoints (CommRingCat.of k)).obj V).map f v⟩) ⟨f, rfl⟩ t)
    (fun v t => ?_) y.1 y.2 t
  obtain ⟨v', hv⟩ := exists_rationalPoint (k := CommRingCat.of k) (CommAlgCat.of k k) v
  exact (congrArg (fun z => ∀ t, δ z t = 1) hv).mp (h v' (CommAlgCat.of k k)) t

end Weights

end LanglandsSpectral.RankOne

end
