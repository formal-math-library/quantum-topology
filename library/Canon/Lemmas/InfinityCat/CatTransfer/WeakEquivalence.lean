import Canon.HigherCat.WeakEquivalence
import Canon.Lemmas.InfinityCat.CatTransfer.EdgeEnds
import Canon.Lemmas.InfinityCat.CatTransfer.Uniqueness
import Canon.Lemmas.InfinityCat.CatTransfer.Localization
import Canon.Lemmas.HigherCat.WeakEquivalence
import Canon.Lemmas.InfinityCat.LocalAlongExistence
import Canon.Lemmas.SSet.UliftUniverse

/-!
# Localisations at all edges are weak homotopy equivalences

If restriction along `f` is an equivalence of the infinity-categories of maps into every Kan
complex, it is bijective on homotopy classes.  So a localisation at all edges is a weak homotopy
equivalence (Lurie, *Higher topos theory*, Corollary 3.3.4.6).

## Main results

* `InfinityCat.CatTransfer.bijective_precomp`
* `InfinityCat.CatTransfer.isWeakEquivalence_of_isLocalization`,
  `InfinityCat.CatTransfer.isWeakEquivalence_of_isLocalization_uliftMap`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open MonoidalClosed (pre curry uncurry)
open SSet (yonedaEquiv)

namespace InfinityCat.CatTransfer

open HigherCat (HomotopyClass)

variable {A X Y W : SSet.{u}}

/-- An edge between vertices of maps joins them by a homotopy. -/
theorem mk_eq_of_edge {v w : ((ihom X).obj W) _⦋0⦌} (e : Edge v w) :
    HomotopyClass.mk ((homVertexEquiv X W).symm v) =
      HomotopyClass.mk ((homVertexEquiv X W).symm w) :=
  SSet.homotopyClass_mk_eq_of_cylinder _ (homVertexEquiv_symm_ends e).1
    (homVertexEquiv_symm_ends e).2

/-- A homotopy is an edge between vertices of maps. -/
theorem nonempty_edge_of_homotopy {f g : X ⟶ W} (H : SSet.Homotopy f g) :
    Nonempty (Edge (homVertexEquiv X W f) (homVertexEquiv X W g)) := by
  obtain ⟨h₀, h₁⟩ := homVertexEquiv_symm_ends (Edge.mk' (yonedaEquiv (curry H.h)))
  have he : uncurry (yonedaEquiv.symm (Edge.mk' (yonedaEquiv (curry H.h))).edge) = H.h := by
    rw [Edge.mk'_edge, Equiv.symm_apply_apply, MonoidalClosed.uncurry_curry]
  rw [he, H.h₀] at h₀
  rw [he, H.h₁] at h₁
  exact ⟨Edge.mk (yonedaEquiv (curry H.h)) ((Equiv.eq_symm_apply _).1 h₀).symm
    ((Equiv.eq_symm_apply _).1 h₁).symm⟩

/-- Natural equivalence moves a vertex along an edge. -/
theorem exists_edge_of_areNaturallyEquivalent {F G : A ⟶ X} (h : AreNaturallyEquivalent F G)
    (a : A _⦋0⦌) : Nonempty (Edge (F.app _ a) (G.app _ a)) := by
  obtain ⟨H, h₀, h₁, -⟩ := h
  exact ⟨(Edge.mk' (yonedaEquiv (lift (SSet.const a) (𝟙 Δ[1]) ≫ H))).ofEq
    ((δ_one_component _ _).trans (by rw [h₀])) ((δ_zero_component _ _).trans (by rw [h₁]))⟩

/-- If restriction along `f` is an equivalence of maps into `W`, it is bijective on homotopy
classes. -/
theorem bijective_precomp {f : X ⟶ Y} (hf : IsEquivalence ((pre f).app W)) :
    Function.Bijective (HomotopyClass.precomp f W) := by
  obtain ⟨-, -, G, h₁, h₂⟩ := hf
  have hv : ∀ g : Y ⟶ W, homVertexEquiv X W (f ≫ g) =
      ((pre f).app W).app _ (homVertexEquiv Y W g) := fun g => by
    apply (homVertexEquiv X W).symm.injective
    rw [Equiv.symm_apply_apply, homVertexEquiv_symm_pre_app, Equiv.symm_apply_apply]
  let inv : HomotopyClass X W → HomotopyClass Y W :=
    Quot.lift (fun g => HomotopyClass.mk ((homVertexEquiv Y W).symm
      (G.app _ (homVertexEquiv X W g)))) fun g g' ⟨H⟩ => by
        obtain ⟨e⟩ := nonempty_edge_of_homotopy H
        exact mk_eq_of_edge (e.map G)
  refine ⟨Function.LeftInverse.injective (g := inv) ?_,
    Function.RightInverse.surjective (g := inv) ?_⟩
  · rintro ⟨g⟩
    obtain ⟨e⟩ := exists_edge_of_areNaturallyEquivalent h₁ (homVertexEquiv Y W g)
    refine Eq.trans ?_ ((mk_eq_of_edge e).symm.trans
      (congrArg HomotopyClass.mk ((homVertexEquiv Y W).symm_apply_apply g)))
    exact congrArg (fun v => HomotopyClass.mk ((homVertexEquiv Y W).symm (G.app _ v))) (hv g)
  · rintro ⟨g⟩
    obtain ⟨e⟩ := exists_edge_of_areNaturallyEquivalent h₂ (homVertexEquiv X W g)
    refine Eq.trans ?_ ((mk_eq_of_edge e).trans
      (congrArg HomotopyClass.mk ((homVertexEquiv X W).symm_apply_apply g)))
    refine congrArg HomotopyClass.mk ?_
    exact (homVertexEquiv_symm_pre_app f _).symm

/-- All functors to a Kan complex invert every edge, so a localisation restricts maps into a Kan
complex by an equivalence. -/
theorem isEquivalence_pre_of_isLocalization {f : X ⟶ Y} {S : Set (X _⦋1⦌)}
    (hf : IsLocalization f S) (W : SSet.{u}) [KanComplex W] :
    IsEquivalence ((pre f).app W) := by
  obtain ⟨R, hR, hReq⟩ := hf.2 W inferInstance
  have htop : fullSubcomplex ((ihom X).obj W) (invertingFunctors S W) = ⊤ :=
    top_le_iff.1 fun d x _ v a _ => Straightening.isInvertibleEdge_of_kan _
  rw [← hR]
  refine hReq.comp ?_
  have := quasicategory_fullSubcomplex (X := (ihom X).obj W) (invertingFunctors S W)
  have : IsIso (fullSubcomplex ((ihom X).obj W) (invertingFunctors S W)).ι := by
    rw [htop]
    infer_instance
  exact isEquivalence_of_isIso _

/-- **A localisation at a class of edges is a weak homotopy equivalence.** -/
theorem isWeakEquivalence_of_isLocalization {f : X ⟶ Y} {S : Set (X _⦋1⦌)}
    (hf : IsLocalization f S) : HigherCat.IsWeakEquivalence f :=
  fun W _ => bijective_precomp (isEquivalence_pre_of_isLocalization hf W)

/-- The comparison of a simplicial set with its lift to the same universe. -/
noncomputable def toULiftSelf (X : SSet.{u}) : X ⟶ SSet.uliftFunctor.{u, u}.obj X where
  app _ := ↾fun x => ULift.up x
  naturality _ _ _ := rfl

instance (X : SSet.{u}) : IsIso (toULiftSelf X) :=
  (NatTrans.isIso_iff_isIso_app _).2 fun _ =>
    (isIso_iff_bijective _).2 ⟨fun _ _ h => congrArg ULift.down h, fun x => ⟨x.down, rfl⟩⟩

/-- A map whose lift to the same universe is a localisation is a weak homotopy equivalence. -/
theorem isWeakEquivalence_of_isLocalization_uliftMap {f : X ⟶ Y}
    {S : Set ((SSet.uliftFunctor.{u, u}.obj X) _⦋1⦌)}
    (hf : IsLocalization (SSet.uliftFunctor.{u, u}.map f) S) : HigherCat.IsWeakEquivalence f :=
  (HigherCat.isWeakEquivalence_of_isIso (toULiftSelf Y)).of_comp_right
    (show HigherCat.IsWeakEquivalence (toULiftSelf X ≫ SSet.uliftFunctor.{u, u}.map f) from
      (HigherCat.isWeakEquivalence_of_isIso (toULiftSelf X)).comp
        (isWeakEquivalence_of_isLocalization hf))

end InfinityCat.CatTransfer
