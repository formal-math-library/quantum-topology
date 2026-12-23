import Canon.Lemmas.LanglandsSpectral.RK1.Laumon.TorsorPointFunctor
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareUnique.ClassifiedMaps
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareUnique.TorsorLines

/-!
# The line of a torsor at the points of its base

The line of a torsor of the multiplicative group on a scheme gives line bundles at the points of
the scheme, its inverse images.  They are the lines of the torsors at the points.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5.4.

## Main definitions

* `LanglandsSpectral.RankOne.torsorPoints`: the torsors at the points.

## Main results

* `LanglandsSpectral.RankOne.nonempty_characterLines_hom`: their lines are the inverse images.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Opposite
open AlgebraicGeometry AlgebraicGeometry.SchemeTorsor AlgebraicGeometry.LineBundleTensor
open DerivedGeometry LanglandsTheory.BunPicard
open ClassicalLanglands hiding associatedBundle baseMap
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)

namespace LanglandsSpectral.RankOne

variable {k : Type u} [Field k]

/-- The line of a torsor as an object of the stack of line bundles. -/
abbrev linePoint (T : LocallyTrivialTorsor k (LaurentPolynomial k)) :
    (lineBundleStack (Over.forget (Spec (CommRingCat.of k)))).obj ⟨(specAlgebra k).obj T.base⟩ :=
  ((torsorLinesFunctor k).obj T).fiber

/-- Its module is the line. -/
theorem stackModule_linePoint_heq (T : LocallyTrivialTorsor k (LaurentPolynomial k)) :
    HEq (stackModule (linePoint T)) (torsorScheme T).characterLine :=
  HEq.rfl

/-- The comparison of lines along a map of torsors. -/
def stackLineIso {S T : LocallyTrivialTorsor k (LaurentPolynomial k)} (m : S ⟶ T) :
    (Scheme.Modules.pullback ((Over.forget (Spec (CommRingCat.of k))).map
      ((specAlgebra k).map m.base).unop)).obj (stackModule (linePoint S)) ≅
        stackModule (linePoint T) :=
  lineComparisonIso (torsorSchemeMap m) (torsorLine_scheme_eq S) (torsorLine_scheme_eq T)
    (torsorLine_base_heq m) (stackModule_linePoint_heq S) (stackModule_linePoint_heq T)

/-- The map of lines under a map of torsors. -/
theorem torsorLinesFunctor_map_heq {S T : LocallyTrivialTorsor k (LaurentPolynomial k)}
    (m : S ⟶ T) : HEq ((torsorLinesFunctor k).map m)
      (⟨m.base, stackHom (F := Over.forget (Spec (CommRingCat.of k)))
        ((specAlgebra k).map m.base).toLoc (linePoint S) (linePoint T) (stackLineIso m)⟩ :
        (⟨S.base, linePoint S⟩ : Pseudofunctor.Grothendieck (points
          (Over.forget (Spec (CommRingCat.of k))) (specAlgebra k))) ⟶ ⟨T.base, linePoint T⟩) :=
  HEq.rfl

variable {Y : Over (Spec (CommRingCat.of k))} (P : SchemeTorsor (multiplicativeGroup k) Y)

/-- The line of a torsor as an object of the stack of line bundles. -/
def characterPoint : (lineBundleStack (Over.forget (Spec (CommRingCat.of k)))).obj ⟨op Y⟩ :=
  ⟨⟨P.characterLine, P.isInvertible_characterLine⟩⟩

/-- Its module is the line. -/
theorem stackModule_characterPoint_heq : HEq (stackModule (characterPoint P)) P.characterLine :=
  HEq.rfl

/-- The map out of the base at a point. -/
def pointBase (a : SchemePoint Y) : op Y ⟶ (specAlgebra k).obj a.1 :=
  Quiver.Hom.op (affinePoint a)

/-- It is natural. -/
theorem pointBase_comp {a b : SchemePoint Y} (f : a ⟶ b) :
    pointBase a ≫ (specAlgebra k).map f.1 = pointBase b :=
  congrArg Quiver.Hom.op f.2

/-- The inverse images of the line of a torsor at the points of its base. -/
def characterLines : (schemePrestack Y).toBasedCategory ⥤ᵇ
    (bundlePrestack (Over.forget (Spec (CommRingCat.of k))) (specAlgebra k)).toBasedCategory :=
  ClassicalPrestack.ofElementsMap (P := (Scheme.schemePoints (CommRingCat.of k)).obj Y)
    (specAlgebra k) (lineBundleStack (Over.forget (Spec (CommRingCat.of k))))
    (fun _ => inferInstanceAs (IsGroupoid (Core _))) (characterPoint P) pointBase pointBase_comp

variable [Infinite k] [Algebra.Smooth k (LaurentPolynomial k)]

/-- The inverse image of a torsor at a point maps to the torsor. -/
theorem exists_mapOver_pointTorsors (a : SchemePoint Y) :
    ∃ e : MapOver (affinePoint a) (torsorScheme ((pointTorsors P).obj a)) P,
      e.hom = (pointRestriction P a).point := by
  let r := pointRestriction P a
  have : Algebra.FinitePresentation k (LaurentPolynomial k) := .of_finiteType.1
    (inferInstanceAs (Algebra.FiniteType k (AddMonoidAlgebra k ℤ)))
  have : Algebra.FinitePresentation a.1 r.torsor.A := r.torsor.isTorsor.finitePresentation
  obtain ⟨m, hm⟩ := r.isModel.exists_mapOver_of_algHom (isModel_ofAlgebra r.torsor.isAlgebraCoaction
    r.torsor.isTorsor) (j := AlgHom.id k a.1) (AlgHom.id k r.torsor.A) (fun _ => rfl)
      (HopfAlgebra.AffineTorsor.Hom.id r.torsor).isEquivariant
  refine ⟨m.compOver (MapOver.ofPullback P (affinePoint a)) ?_, ?_⟩
  · exact (congrArg (· ≫ affinePoint a) algHomEquivSpec_id).trans (Category.id_comp _)
  · have h : m.hom = r.iso.inv := hm.trans ((Category.id_comp _).trans
      ((congrArg (· ≫ r.iso.inv) algHomEquivSpec_id).trans (Category.id_comp _)))
    exact congrArg (· ≫ P.pullbackFst (affinePoint a)) h

/-- The inverse image of a torsor at a point maps to the torsor. -/
def pointTorsorsMap (a : SchemePoint Y) :
    MapOver (affinePoint a) (torsorScheme ((pointTorsors P).obj a)) P :=
  (exists_mapOver_pointTorsors P a).choose

/-- These maps are compatible with maps of points. -/
theorem torsorSchemeMap_pointTorsorsMap {a b : SchemePoint Y} (f : a ⟶ b) :
    (torsorSchemeMap ((pointTorsors P).map f)).hom ≫ (pointTorsorsMap P a).hom =
      (pointTorsorsMap P b).hom := by
  refine (congrArg₂ (· ≫ ·) (torsorSchemeMap_hom _)
    (exists_mapOver_pointTorsors P a).choose_spec).trans
      (Eq.trans ?_ (exists_mapOver_pointTorsors P b).choose_spec.symm)
  exact (existsUnique_pointHom P f).exists.choose_spec

/-- The inverse image of the line at a point is the line of the inverse image. -/
def stackPointIso (a : SchemePoint Y) :
    (Scheme.Modules.pullback ((Over.forget (Spec (CommRingCat.of k))).map (affinePoint a))).obj
        (stackModule (characterPoint P)) ≅ stackModule (linePoint ((pointTorsors P).obj a)) :=
  lineComparisonIso (pointTorsorsMap P a) rfl (torsorLine_scheme_eq ((pointTorsors P).obj a))
    HEq.rfl (stackModule_characterPoint_heq P) (stackModule_linePoint_heq ((pointTorsors P).obj a))

/-- These comparisons are compatible with maps of points. -/
theorem stackPointIso_eq {a b : SchemePoint Y} (f : a ⟶ b)
    (e : (Over.forget (Spec (CommRingCat.of k))).map ((specAlgebra k).map f.1).unop ≫
      (Over.forget (Spec (CommRingCat.of k))).map (affinePoint a) =
        (Over.forget (Spec (CommRingCat.of k))).map (affinePoint b)) :
    (stackPointIso P b).hom = composeMaps e (stackPointIso P a).hom
      (stackLineIso ((pointTorsors P).map f)).hom :=
  lineComparisonIso_eq_composeMaps (torsorSchemeMap ((pointTorsors P).map f)) (pointTorsorsMap P a)
    (pointTorsorsMap P b) (torsorSchemeMap_pointTorsorsMap P f).symm (map_affinePoint f)
    rfl (torsorLine_scheme_eq ((pointTorsors P).obj a))
    (torsorLine_scheme_eq ((pointTorsors P).obj b))
    (torsorLine_base_heq ((pointTorsors P).map f)) HEq.rfl HEq.rfl
    (stackModule_characterPoint_heq P)
    (stackModule_linePoint_heq ((pointTorsors P).obj a))
    (stackModule_linePoint_heq ((pointTorsors P).obj b)) e

/-- The same for maps of objects of the stack of line bundles. -/
theorem ofElementsFiber_stackPointIso {a b : SchemePoint Y} (f : a ⟶ b) :
    Pseudofunctor.Grothendieck.ofElementsFiber (specAlgebra k)
        (lineBundleStack (Over.forget (Spec (CommRingCat.of k)))) (characterPoint P)
        (P := (Scheme.schemePoints (CommRingCat.of k)).obj Y) pointBase pointBase_comp f ≫
          stackHom (pointBase b).toLoc (characterPoint P)
            (linePoint ((pointTorsors P).obj b)) (stackPointIso P b) =
      ((lineBundleStack (Over.forget (Spec (CommRingCat.of k)))).map
        ((specAlgebra k).map f.1).toLoc).toFunctor.map
          (stackHom (pointBase a).toLoc (characterPoint P)
            (linePoint ((pointTorsors P).obj a)) (stackPointIso P a)) ≫
        stackHom ((specAlgebra k).map f.1).toLoc (linePoint ((pointTorsors P).obj a))
          (linePoint ((pointTorsors P).obj b)) (stackLineIso ((pointTorsors P).map f)) :=
  ofElementsFiber_stackHom (characterPoint P) pointBase pointBase_comp f
    (linePoint ((pointTorsors P).obj a)) (linePoint ((pointTorsors P).obj b)) (stackPointIso P a)
    (stackPointIso P b) (stackLineIso ((pointTorsors P).map f)) (congrArg CommaMorphism.left f.2)
    (stackPointIso_eq P f _)

/-- The torsors at the points of the base. -/
def torsorPoints : (schemePrestack Y).toBasedCategory ⥤ᵇ
    (ClassicalPrestack.torsors k (LaurentPolynomial k)).toBasedCategory where
  toFunctor := pointTorsors P
  w := rfl

/-- **The inverse images of the line of a torsor** at the points are the lines of the torsors at
the points. -/
theorem nonempty_characterLines_hom :
    Nonempty (characterLines P ⟶ BasedFunctor.comp (torsorPoints P) (torsorLines k)) :=
  ClassicalPrestack.nonempty_ofElementsMap_hom_of_fibers (specAlgebra k)
    (lineBundleStack (Over.forget (Spec (CommRingCat.of k))))
    (fun _ => inferInstanceAs (IsGroupoid (Core _))) (characterPoint P)
    (P := (Scheme.schemePoints (CommRingCat.of k)).obj Y) pointBase pointBase_comp
    (fun p => linePoint ((pointTorsors P).obj p))
    (fun {p q} φ => stackHom ((specAlgebra k).map φ.1).toLoc (linePoint ((pointTorsors P).obj p))
      (linePoint ((pointTorsors P).obj q)) (stackLineIso ((pointTorsors P).map φ)))
    (fun p => stackHom (pointBase p).toLoc (characterPoint P)
      (linePoint ((pointTorsors P).obj p)) (stackPointIso P p))
    (BasedFunctor.comp (torsorPoints P) (torsorLines k))
    (fun φ => ofElementsFiber_stackPointIso P φ) (fun _ => rfl)
    (fun φ => torsorLinesFunctor_map_heq ((pointTorsors P).map φ))

end LanglandsSpectral.RankOne

end
