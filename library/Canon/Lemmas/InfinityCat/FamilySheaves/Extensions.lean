import Canon.Lemmas.InfinityCat.CommaAdjoint
import Canon.Lemmas.InfinityCat.FamilySheaves.Setup
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.InitialBase
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.RestrictionChangeOfBase
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.SectionBaseChange
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.SliceFinal

/-!
# Pushforward of sheaves of a family from extensions of sections

Pullback of sheaves along `z` is restriction of sections, so a sheaf on the target with an arrow
from its pullback to `d` is an extension of the section `d` along `z`.  Pointwise final extensions
give the right adjoint of pullback and make exchange maps along left fibrations invertible, and
conversely a right adjoint is pointwise as soon as over slices of the target its counits are sent
to final objects (Ben-Zvi, Francis and Nadler, proof of Proposition 3.10).

## Main definitions and results

* `InfinityCat.FamilySheaves.extensionsMap`: the comparison, a trivial fibration.
* `InfinityCat.FamilySheaves.HasPointwisePushforward`: every section has a pointwise extension.
* `InfinityCat.FamilySheaves.exists_adjunction_of_hasPointwisePushforward`: the right adjoint.
* `InfinityCat.FamilySheaves.isStronglyFinal_mapSquare_counitObject`: base change.
* `InfinityCat.FamilySheaves.hasPointwisePushforward_of_isStronglyFinal_mapSquare`: the criterion.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
open InfinityCat.MarkedPair InfinityCat.LocalComma InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace InfinityCat.FamilySheaves

variable {M S K L K' L' : SSet.{u}} {p : M ⟶ S ⊗ NFin.{u}} [Quasicategory S]

/-- Pushforward of sections along `z` is pointwise: every section along it has a pointwise final
extension. -/
abbrev HasPointwisePushforward (p : M ⟶ S ⊗ NFin.{u}) (v : K ⟶ S) (z : L ⟶ K) : Prop :=
  ∀ d : (sectionsOver (oneProj p) (z ≫ v)) _⦋0⦌,
    ∃ t : (restrictionComma (oneProj p) v z d) _⦋0⦌,
      IsPointwiseFinal ((toComma (oneProj p) v z d).app _ t)

variable (hp : IsCoCartesianFamily p) {v : K ⟶ S} (z : L ⟶ K)

/-- **Sheaves with an arrow of their pullback to `d` as extensions of sections.** -/
def extensionsMap (d : (underlyingQCat (sheaves hp (z ≫ v))).obj _⦋0⦌) :
    overObjects (pullbackFunctor hp z (rfl : z ≫ v = z ≫ v)).hom d ⟶
      restrictionComma (oneProj p) v z ((sectionsIso hp (z ≫ v)).inv.app _ d) :=
  overObjects.mapSquare (sectionsIso hp v).inv (sectionsIso hp (z ≫ v)).inv
    (sectionsIso_inv_comp_restriction hp z rfl).symm rfl

/-- The comparison is a trivial fibration. -/
theorem trivialFibrations_extensionsMap (d : (underlyingQCat (sheaves hp (z ≫ v))).obj _⦋0⦌) :
    trivialFibrations (extensionsMap hp z d) :=
  overObjects.trivialFibrations_mapSquare (fun _ _ _ _ => inferInstance)
    (fun _ _ _ _ => inferInstance)

/-- Final sheaves over `d` are final extensions. -/
theorem isStronglyFinal_extensionsMap_iff {d : (underlyingQCat (sheaves hp (z ≫ v))).obj _⦋0⦌}
    (x : (overObjects (pullbackFunctor hp z (rfl : z ≫ v = z ≫ v)).hom d) _⦋0⦌) :
    IsStronglyFinal ((extensionsMap hp z d).app _ x) ↔ IsStronglyFinal x :=
  ⟨IsStronglyFinal.of_trivialFibration (trivialFibrations_extensionsMap hp z d),
    fun h => h.app_of_trivialFibration (trivialFibrations_extensionsMap hp z d)⟩

section Square

variable {z} {g : K' ⟶ K} {f : L' ⟶ K'} {a : L' ⟶ L} (w : a ≫ z = f ≫ g)

include w in
omit [Quasicategory S] in
/-- The composites to the parameters of a square agree. -/
theorem square_comp (v : K ⟶ S) : a ≫ z ≫ v = f ≫ g ≫ v := by
  rw [← Category.assoc, w, Category.assoc]

include w in
/-- The square of pullbacks along a commutative square. -/
theorem pullbackFunctor_square :
    (pullbackFunctor hp z (rfl : z ≫ v = z ≫ v)).hom ≫
        (pullbackFunctor hp a (square_comp w v)).hom =
      (pullbackFunctor hp g (rfl : g ≫ v = g ≫ v)).hom ≫
        (pullbackFunctor hp f (rfl : f ≫ g ≫ v = f ≫ g ≫ v)).hom := by
  have key : ∀ (r : L' ⟶ K) (h : r ≫ v = f ≫ g ≫ v) (_ : a ≫ z = r),
      pullbackFunctor hp (a ≫ z) (by rw [Category.assoc, square_comp w]) =
        pullbackFunctor hp r h := by
    rintro _ _ rfl
    rfl
  exact congrArg (fun φ => φ.hom) ((pullbackFunctor_comp hp z rfl a (square_comp w v)).trans
    ((key _ (by rw [Category.assoc]) w).trans (pullbackFunctor_comp hp g rfl f rfl).symm))

/-- The section of a pulled back sheaf is the restriction of its section. -/
theorem restriction_sectionsIso_app (d : (underlyingQCat (sheaves hp (z ≫ v))).obj _⦋0⦌) :
    (restriction (oneProj p) a (square_comp w v)).app _ ((sectionsIso hp (z ≫ v)).inv.app _ d) =
      (sectionsIso hp (f ≫ g ≫ v)).inv.app _
        ((pullbackFunctor hp a (square_comp w v)).hom.app _ d) := by
  rw [← NatTrans.comp_app_apply, sectionsIso_inv_comp_restriction, NatTrans.comp_app_apply]

/-- The comparisons commute with commutative squares. -/
theorem mapSquare_comp_extensionsMap (d : (underlyingQCat (sheaves hp (z ≫ v))).obj _⦋0⦌) :
    overObjects.mapSquare (pullbackFunctor hp g (rfl : g ≫ v = g ≫ v)).hom
          (pullbackFunctor hp a (square_comp w v)).hom (pullbackFunctor_square hp w) rfl ≫
        extensionsMap hp f ((pullbackFunctor hp a (square_comp w v)).hom.app _ d) =
      extensionsMap hp z d ≫
        restrictionBaseMap w (oneProj p) v (restriction_sectionsIso_app hp w d) := by
  unfold extensionsMap restrictionBaseMap restrictionSquare
  exact overObjects.mapSquare_comp_eq (sectionsIso_inv_comp_restriction hp g rfl).symm
    (sectionsIso_inv_comp_restriction hp a _).symm

/-- **A commutative square keeps an object final exactly when restriction keeps the extension
final.** -/
theorem isStronglyFinal_mapSquare_iff {d : (underlyingQCat (sheaves hp (z ≫ v))).obj _⦋0⦌}
    (x : (overObjects (pullbackFunctor hp z (rfl : z ≫ v = z ≫ v)).hom d) _⦋0⦌) :
    IsStronglyFinal ((overObjects.mapSquare (pullbackFunctor hp g (rfl : g ≫ v = g ≫ v)).hom
        (pullbackFunctor hp a (square_comp w v)).hom (pullbackFunctor_square hp w) rfl).app _ x) ↔
      IsStronglyFinal ((restrictionBaseMap w (oneProj p) v
        (restriction_sectionsIso_app hp w d)).app _ ((extensionsMap hp z d).app _ x)) := by
  refine (isStronglyFinal_extensionsMap_iff hp f _).symm.trans
    (Iff.of_eq (congrArg IsStronglyFinal ?_))
  exact congrArg (fun φ => φ.app (op ⦋0⦌) x) (mapSquare_comp_extensionsMap hp w d)

end Square

variable (hext : HasPointwisePushforward p v z) [Quasicategory K]

include hext in
/-- **Pointwise pushforward gives the right adjoint of pullback.** -/
theorem exists_adjunction_of_hasPointwisePushforward :
    ∃ G, Nonempty (InfinityCat.Adjunction (pullbackFunctor hp z (rfl : z ≫ v = z ≫ v)) G) := by
  refine exists_adjunction_of_overObjects _ fun d => ?_
  obtain ⟨u, hu⟩ := hext ((sectionsIso hp (z ≫ v)).inv.app _ d)
  have hφ := trivialFibrations_extensionsMap hp z d
  obtain ⟨s, -, hs, -⟩ := exists_section_homotopy_over _ fun n =>
    hφ _ (MorphismProperty.monomorphisms.infer_property _)
  refine ⟨s.app _ u, (isStronglyFinal_extensionsMap_iff hp z _).1 ?_⟩
  rw [← NatTrans.comp_app_apply, hs]
  exact isStronglyFinal_of_toComma (isCoCartesianFibration_oneProj hp.1) hu

variable {G : underlyingQCat (sheaves hp (z ≫ v)) ⟶ underlyingQCat (sheaves hp v)}
  (adj : InfinityCat.Adjunction (pullbackFunctor hp z (rfl : z ≫ v = z ≫ v)) G)

include hext in
/-- **The counits are pointwise final extensions.** -/
theorem isPointwiseFinal_counitObject (d : (underlyingQCat (sheaves hp (z ≫ v))).obj _⦋0⦌) :
    IsPointwiseFinal ((toComma (oneProj p) v z _).app _
      ((extensionsMap hp z d).app _ (adj.counitObject d))) := by
  have hq := isCoCartesianFibration_oneProj hp.1
  obtain ⟨u, hu⟩ := hext ((sectionsIso hp (z ≫ v)).inv.app _ d)
  have hc := (isStronglyFinal_extensionsMap_iff hp z _).2 (adj.isStronglyFinal_counitObject d)
  have hu' := isStronglyFinal_of_toComma hq hu
  obtain ⟨e⟩ := hc.nonempty_edge u
  exact hu.of_invertible hq.1 (IsInvertibleEdge.map (hu'.isInvertibleEdge hc e) _)

include hext in
/-- **Base change along left fibrations**: counits go to final objects. -/
theorem isStronglyFinal_mapSquare_counitObject [Quasicategory K'] {g : K' ⟶ K} {f : L' ⟶ K'}
    {a : L' ⟶ L} (hg : leftFibrations g) (hsq : IsPullback a f z g)
    (d : (underlyingQCat (sheaves hp (z ≫ v))).obj _⦋0⦌) :
    IsStronglyFinal ((overObjects.mapSquare (pullbackFunctor hp g (rfl : g ≫ v = g ≫ v)).hom
      (pullbackFunctor hp a (square_comp hsq.w v)).hom (pullbackFunctor_square hp hsq.w) rfl).app _
        (adj.counitObject d)) :=
  (isStronglyFinal_mapSquare_iff hp hsq.w _).2
    (isStronglyFinal_restrictionBaseMap hsq.w _ _ _ (isCoCartesianFibration_oneProj hp.1) hg hsq
      (isPointwiseFinal_counitObject hp z hext adj d))

omit [Quasicategory K] in
/-- **Pointwise pushforward from base change over slices.**  If every vertex of the target is the
image of a strongly initial one along a left fibration over which the images of the counits are
final, pushforward is pointwise. -/
theorem hasPointwisePushforward_of_isStronglyFinal_mapSquare
    (h : ∀ c : K _⦋0⦌, ∃ (K' L' : SSet.{u}) (g : K' ⟶ K) (a : L' ⟶ L) (f : L' ⟶ K')
      (hsq : IsPullback a f z g) (x : K' _⦋0⦌),
      leftFibrations g ∧ g.app _ x = c ∧ IsStronglyInitial x ∧
        ∀ d, IsStronglyFinal ((overObjects.mapSquare
          (pullbackFunctor hp g (rfl : g ≫ v = g ≫ v)).hom
          (pullbackFunctor hp a (square_comp hsq.w v)).hom (pullbackFunctor_square hp hsq.w)
            rfl).app _ (adj.counitObject d))) :
    HasPointwisePushforward p v z := by
  intro d
  obtain ⟨d₀, rfl⟩ := ((ConcreteCategory.bijective_of_isIso
    ((sectionsIso hp (z ≫ v)).inv.app (op ⦋0⦌))).2 d)
  refine ⟨(extensionsMap hp z _).app _ (adj.counitObject d₀),
    isPointwiseFinal_toComma_of_restrictions (isCoCartesianFibration_oneProj hp.1) fun c => ?_⟩
  obtain ⟨K', L', g, a, f, hsq, x, hg, hgx, hx, hfin⟩ := h c
  refine ⟨K', L', g, f, a, hsq, x, hg, hgx, hx, ?_⟩
  have key : ∀ {d'} (e : _ = d'),
      IsStronglyFinal ((restrictionBaseMap hsq.w (oneProj p) v
        (d := (sectionsIso hp (z ≫ v)).inv.app _ d₀) (d' := d') e).app _
          ((extensionsMap hp z _).app _ (adj.counitObject d₀))) →
      IsStronglyFinal ((restrictionBaseMap hsq.w (oneProj p) v
        (d := (sectionsIso hp (z ≫ v)).inv.app _ d₀) rfl).app _
          ((extensionsMap hp z _).app _ (adj.counitObject d₀))) := by
    rintro _ rfl h'
    exact h'
  exact key _ ((isStronglyFinal_mapSquare_iff hp hsq.w _).1 (hfin d₀))

end InfinityCat.FamilySheaves

end
