import Canon.DerivedGeometry.ExteriorProduct
import Canon.Lemmas.DerivedGeometry.LinearSheaves.Stable
import Canon.Lemmas.DerivedGeometry.QCohSymmetricMonoidal
import Canon.Lemmas.FurtherTheory.InfinityCat.ModuleForgetConservative
import Canon.Lemmas.InfinityCat.AdjointCriteria
import Canon.Lemmas.InfinityCat.HomotopyCategoryAdjunction
import Canon.Lemmas.InfinityCat.InvertibleClass
import Canon.Lemmas.InfinityCat.LeftModuleFamily.UnderlyingComparison
import Canon.Lemmas.InfinityCat.Operators.UnderlyingFunctor
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.InfinityCat.Stable.Additive.ZeroObject

/-!
# Sheaves without global sections

If all maps to a sheaf `F` on `Y` from the sheaves pulled back from `S` are homotopic, then its
direct image to `S` is zero.  On a prestack that is weakly 0-affine such a sheaf is zero, as global
sections are conservative.

## Main results

* `FurtherNotions.isZero_of_isGlobalSectionsFunctor`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat InfinityCat.Operators DerivedGeometry DerivedGeometry.Prestack

namespace FurtherNotions

/-- An edge of the underlying infinity-category is invertible if its class in the total space is. -/
theorem isInvertibleEdge_map_underlying {M : SymmetricMonoidalInfinityCategory.{u}} {X Z : SSet.{u}}
    {Φ : X ⟶ Z} {Ψ : Z ⟶ underlying M.proj} {Γ : X ⟶ M.total}
    (h : Φ ≫ Ψ ≫ (underlying M.proj).ι = Γ) {x y : X _⦋0⦌} (e : Edge x y)
    (he : IsIso (Truncated.HomotopyCategory.homMk (e.map Γ).toTruncated)) :
    IsInvertibleEdge ((e.map Φ).map Ψ) := by
  subst h
  exact leftModuleFamily.isInvertibleEdge_fibre_of_map M.isSymmetricMonoidal.isCoCartesianFibration
    _ ((isInvertibleEdge_iff_isIso_homMk (e.map _)).2 he)

section

variable {C D : SymmetricMonoidalInfinityCategory.{u}} {F : C.total ⟶ D.total}
  (hF : IsSymMonFunctor C.proj D.proj F) {y : (underlying D.proj : SSet.{u}) _⦋0⦌}
  (hy : ∀ w, Subsingleton (hoObj ((underlyingMap F hF.1).app _ w) ⟶ hoObj y))
include hy

/-- If all maps to `y` from images of objects are homotopic, then so are all maps over the same map
of pointed finite sets. -/
theorem hom_eq_of_subsingleton (v : (underlying C.proj : SSet.{u}) _⦋0⦌)
    {f g : (homotopyMap hF).functor.obj (fibreObj C v) ⟶ fibreObj D y}
    (h : (homotopyIndex D.proj).map g = (homotopyIndex D.proj).map f) : f = g := by
  have ho (z) : (homotopyIndex D.proj).obj ((homotopyMap hF).functor.obj z) =
      (homotopyIndex C.proj).obj z := Functor.congr_obj (homotopyMap hF).over_eq z
  obtain ⟨b, a, ha⟩ := exists_universalArrow C (fibreObj C v)
    (eqToHom (ho _).symm ≫ (homotopyIndex D.proj).map f)
  have := ha.toIsHomLift
  have hb := IsHomLift.codomain_eq (homotopyIndex C.proj)
    (eqToHom (ho _).symm ≫ (homotopyIndex D.proj).map f) a
  obtain ⟨w, rfl⟩ := exists_fibreObj_eq C b (hb.trans ((mem_fibre_iff D y.1).1 y.2))
  have key (g : (homotopyMap hF).functor.obj (fibreObj C v) ⟶ fibreObj D y)
      (h : (homotopyIndex D.proj).map g = (homotopyIndex D.proj).map f) :
      ∃ e : Edge ((underlyingMap F hF.1).app _ w) y,
        (homotopyMap hF).functor.map a ≫ fibreClass D e = g := by
    obtain ⟨χ, ⟨hχ, h'⟩, -⟩ := (homotopyMap hF).preservesUniversal a
      (isUniversalArrow_of_isStronglyCocartesian ha) _ g (eqToHom ((ho _).trans hb)) (by
        have h₁ := IsHomLift.fac' (homotopyIndex C.proj)
          (eqToHom (ho _).symm ≫ (homotopyIndex D.proj).map f) a
        have h₂ := Functor.congr_hom (homotopyMap hF).over_eq a
        rw [Functor.comp_map] at h₂
        rw [h₂, h₁, h]
        simp)
    obtain ⟨e, he⟩ := exists_fibre_edge (x := (underlyingMap F hF.1).app _ w) χ hχ
    exact ⟨e, (congrArg (_ ≫ ·) he).trans h'⟩
  obtain ⟨e₁, he₁⟩ := key f rfl
  obtain ⟨e₂, he₂⟩ := key g h
  exact he₁.symm.trans ((congrArg ((homotopyMap hF).functor.map a ≫ ·)
    (edgeClass_fibre_congr D (@Subsingleton.elim _ (hy w) _ _))).trans he₂)

/-- A right adjoint sends all maps to such an object to one class, where its values are objects. -/
theorem map_fibreClass_eq {G : D.total ⟶ C.total} (hG : IsLeftAdjoint F G)
    {x : (underlying D.proj : SSet.{u}) _⦋0⦌} (hx : G.app _ x.1 ∈ (underlying C.proj).obj _)
    (e e' : Edge x y) :
    (Truncated.mapHomotopyCategory ((truncation 2).map G)).map (fibreClass D e) =
      (Truncated.mapHomotopyCategory ((truncation 2).map G)).map (fibreClass D e') := by
  obtain ⟨adj⟩ := IsLeftAdjoint.nonempty_adjunction
    (F := (ObjectProperty.homMk F :
      (⟨C.total, inferInstance⟩ : QCat.{u}) ⟶ ⟨D.total, inferInstance⟩))
    (G := ObjectProperty.homMk G) hG
  let a := adj.homotopyCategoryAdjunction
  let ε : (homotopyMap hF).functor.obj (fibreObj C ⟨_, hx⟩) ⟶ fibreObj D x :=
    a.counit.app (fibreObj D x)
  have h := hom_eq_of_subsingleton hF hy ⟨_, hx⟩ (f := ε ≫ fibreClass D e)
    (g := ε ≫ fibreClass D e') (by
      rw [Functor.map_comp, Functor.map_comp, map_edgeClass_fibre, map_edgeClass_fibre])
  refine (a.homEquiv _ _).symm.injective ?_
  rw [a.homEquiv_counit, a.homEquiv_counit]
  exact (a.counit_naturality _).trans (h.trans (a.counit_naturality _).symm)

/-- A right adjoint inverts a retraction of such an object, if it sends the object to an object. -/
theorem isIso_map_fibreClass {G : D.total ⟶ C.total} (hG : IsLeftAdjoint F G)
    (h : G.app _ y.1 ∈ (underlying C.proj).obj _) {z : (underlying D.proj : SSet.{u}) _⦋0⦌}
    (e : Edge y z) (e' : Edge z y) (he : Nonempty (Edge.CompStruct e' e (Edge.id z))) :
    IsIso ((Truncated.mapHomotopyCategory ((truncation 2).map G)).map (fibreClass D e)) := by
  let H := Truncated.mapHomotopyCategory ((truncation 2).map G)
  let U := Truncated.mapHomotopyCategory ((truncation 2).map (underlying D.proj).ι)
  obtain ⟨c, hc⟩ := TwoCells.exists_homMk_eq (E := (underlying D.proj : SSet.{u})) (x := y) (y := y)
    (Truncated.HomotopyCategory.homMk (V := (truncation 2).obj _) e.toTruncated ≫
      Truncated.HomotopyCategory.homMk (V := (truncation 2).obj _) e'.toTruncated)
  have hid (x) : fibreClass D (Edge.id x) = 𝟙 _ :=
    (congrArg U.map (Truncated.HomotopyCategory.homMk_id _)).trans (U.map_id _)
  refine ⟨H.map (fibreClass D e'), ?_, ?_⟩
  · exact (H.map_comp _ _).symm.trans ((congrArg H.map ((U.map_comp _ _).symm.trans
      (congrArg U.map hc.symm))).trans ((map_fibreClass_eq hF hy hG h c (Edge.id y)).trans
        ((congrArg H.map (hid y)).trans (H.map_id _))))
  · exact (H.map_comp _ _).symm.trans ((congrArg H.map ((U.map_comp _ _).symm.trans
      ((congrArg U.map ((TwoCells.nonempty_compStruct_iff e' e _).1 he)).trans (hid z)))).trans
        (H.map_id _))

end

variable {k : Type u} [CommRing k] [Algebra ℚ k]
  {S : Prestack k} {s : (dgPoints S : SSet.{u + 1}) _⦋0⦌} {Y : Over S}
  {A : (commutativeAlgebras (modProj ((dgPoints.algebra S).app _ s))) _⦋0⦌}
  {Φ : (QCoh Y.left : SSet.{u + 1}) ⟶ underlying (commutativeModulesOver.proj (modProj _) A)}

/-- **A sheaf without global sections is zero** on a prestack whose sheaves are the modules over its
functions: `Φ` is an equivalence that takes a sheaf to its global sections, the value at `s` of its
direct image to `S`, as a module over `A`. -/
theorem isZero_of_isGlobalSectionsFunctor
    (h : ∃ G, IsLeftAdjoint (pullback Y.hom) G ∧
      Φ ≫ moduleForget _ A ≫ (underlying (modProj ((dgPoints.algebra S).app _ s))).ι =
        (underlying (qcohProj Y.left)).ι ≫ G ≫ evaluation S s)
    (hΦ : IsEquivalence Φ) {F : (QCoh Y.left : SSet.{u + 1}) _⦋0⦌}
    (hF : ∀ V, Subsingleton (hoObj ((underlyingPullback Y.hom).app _ V) ⟶ hoObj F)) :
    IsZero (hoObj F) := by
  obtain ⟨G, hG, hι⟩ := h
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have hM : IsSymmetricMonoidal (modProj ((dgPoints.algebra S).app _ s)) := by
    obtain ⟨R, hR⟩ := exists_algebraVertex_eq ((dgPoints.algebra S).app _ s)
    exact hR ▸ isSymmetricMonoidal_modProj R
  let C : SymmetricMonoidalInfinityCategory := ⟨_, qcohProj S, isSymmetricMonoidal_qcohProj hq S⟩
  let D : SymmetricMonoidalInfinityCategory :=
    ⟨_, qcohProj Y.left, isSymmetricMonoidal_qcohProj hq Y.left⟩
  have hp : IsSymMonFunctor C.proj D.proj (pullback Y.hom) := isSymMonFunctor_pullback hq Y.hom
  obtain ⟨z, hz⟩ := (LinearSheaves.isStableCategory_qcoh Y.left).exists_zero
  have := (LinearSheaves.isStableCategory_qcoh Y.left).quasicategory
  replace hz := isZero_hoObj hz
  have hFib (x : (QCoh Y.left : SSet.{u + 1}) _⦋0⦌) : G.app _ x.1 ∈ (underlying C.proj).obj _ := by
    have := ConcreteCategory.congr_hom (NatTrans.congr_app hι (op ⦋0⦌)) x
    refine (vertex_mem_fibre_iff _ _ _).2 ?_
    change (qcohProj S).app _ _ = _
    rw [← evaluation_proj S s]
    refine (congrArg ((modProj _).app _) this.symm).trans ((vertex_mem_fibre_iff _ _ _).1 ?_)
    exact ((moduleForget _ A).app _ (Φ.app _ x)).2
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq (hz.from_ (hoObj F))
  obtain ⟨e', he'⟩ := TwoCells.exists_homMk_eq (hz.to_ (hoObj F))
  have hi := isIso_map_fibreClass hp (y := F) hF hG (hFib F) e e'
    ((TwoCells.nonempty_compStruct_iff e' e _).2 (hz.eq_of_src _ _))
  let M : SymmetricMonoidalInfinityCategory := ⟨_, modProj _, hM⟩
  have h₁ : IsInvertibleEdge ((e.map Φ).map (moduleForget _ A)) :=
    isInvertibleEdge_map_underlying (M := M) hι e
      ((Truncated.mapHomotopyCategory ((truncation 2).map (evaluation S s))).mapIso
        (@asIso _ _ _ _ _ hi)).isIso_hom
  have h₂ : IsInvertibleEdge e :=
    hΦ.isInvertibleEdge_of_map e (FurtherTheory.isConservative_moduleForget A _ h₁)
  have := (isInvertibleEdge_iff_isIso_class e).1 h₂
  exact hz.of_iso (@asIso _ _ _ _ (Truncated.HomotopyCategory.homMk e.toTruncated) this)

end FurtherNotions
