import Canon.Lemmas.CobordismGeneral.Localisation.NatEquiv
import Canon.Lemmas.InfinityCat.InvertibleClass
import Canon.Lemmas.InfinityCat.LocalizationNerve
import Canon.Lemmas.InfinityCat.Monadicity.Transfer
import Canon.Lemmas.InfinityCat.NerveEdges
import Canon.Lemmas.InfinityCat.RelativeLocalization.Comparison

/-!
# Edges of a localisation of a nerve are roofs

Let `L : N A ⟶ C` be a localisation at `W` in which morphisms of the localised category are
represented by roofs, as for complexes and quasi-isomorphisms.  Then every edge of `C` between
images is a roof too, so a map out of `C` is conservative as soon as it reflects `W`.

## Main results

* `InfinityCat.isIso_map_of_isInvertibleEdge`: invertible images come from isomorphisms.
* `InfinityCat.exists_roof_of_isLocalizationAt`: edges are roofs.
* `InfinityCat.isConservative_of_roofs`: the criterion of conservativity.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

open CobordismGeneral.Localisation SSet.Truncated

section Nerves

variable {A : Type (u + 1)} [Category.{u} A] {D : Type (u + 1)} [Category.{u + 1} D]

/-- An isomorphism between the functors of two maps of nerves makes the maps equivalent. -/
theorem areNaturallyEquivalent_of_iso_functorOfMap {P R : nerve A ⟶ nerve D}
    (θ : functorOfMap P ≅ functorOfMap R) : AreNaturallyEquivalent P R := by
  obtain ⟨H, h₀, h₁, hH⟩ := exists_homotopy_of_natTrans θ.hom
  refine ⟨H, h₀, h₁, fun k => ?_⟩
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective k
  have he : IsInvertibleEdge (X := nerve D) (nerve.edgeMk (θ.hom.app a)) :=
    (isInvertibleEdge_iff_isIso_homEquiv _).2 (by
      rw [nerve.homEquiv_edgeMk]
      exact (θ.app a).isIso_hom)
  refine isInvertibleEdge_of_edge_eq (f := nerve.edgeMk (θ.hom.app a)) ?_ he
  exact (hH a).symm

end Nerves

variable {A : Type (u + 1)} [Category.{u} A] {W : MorphismProperty A} {C : SSet.{u + 1}}
  [Quasicategory C] {L : nerve A ⟶ C}

/-- A commutative triangle stays one when its sides are identified with other arrows. -/
theorem comp_eq_of_arrowMk {E : Type*} [Category E] {x y z a b c : E} {f : x ⟶ y} {g : y ⟶ z}
    {h : x ⟶ z} {F : a ⟶ b} {G : b ⟶ c} {H : a ⟶ c} (hF : Arrow.mk f = Arrow.mk F)
    (hG : Arrow.mk g = Arrow.mk G) (hH : Arrow.mk h = Arrow.mk H) (w : f ≫ g = h) :
    F ≫ G = H := by
  obtain ⟨rfl, rfl, hf⟩ := (Arrow.mk_eq_mk_iff _ _).1 hF
  obtain ⟨_, rfl, hg⟩ := (Arrow.mk_eq_mk_iff _ _).1 hG
  obtain ⟨_, _, hh⟩ := (Arrow.mk_eq_mk_iff _ _).1 hH
  simpa [hf, hg, hh] using w

/-- A map to a nerve on an edge, followed by the nerve of a functor. -/
theorem arrowMk_homEquiv_map_comp_nerveMap {X : SSet.{u + 1}} {D D' : Type (u + 1)}
    [Category.{u + 1} D] [Category.{u + 1} D'] (F : X ⟶ nerve D) (G : D ⥤ D') {x y : X _⦋0⦌}
    (e : SSet.Edge x y) : Arrow.mk (nerve.homEquiv (e.map (F ≫ nerveMap G))) =
      Arrow.mk (G.map (nerve.homEquiv (e.map F))) :=
  (arrowMk_homEquiv_eq_of_edge_eq (e.map (F ≫ nerveMap G)) ((e.map F).map (nerveMap G)) rfl).trans
    (arrowMk_map_nerveMap G (e.map F))

/-- **Edges are roofs.**  If every morphism of the localised category between images is a roof,
so is every edge of the localisation between images. -/
theorem exists_roof_of_isLocalizationAt
    (hL : IsLocalizationAt (fun e => W (e : ComposableArrows A 1).hom) L)
    {D : Type (u + 1)} [Category.{u + 1} D] (Q : A ⥤ D) [Q.IsLocalization W] {a b : A}
    (hroof : ∀ φ : Q.obj a ⟶ Q.obj b,
      ∃ (a' : A) (s : a' ⟶ a) (g : a' ⟶ b), W s ∧ Q.map s ≫ φ = Q.map g)
    (e : SSet.Edge (L.app (op ⦋0⦌) (nerveEquiv.symm a)) (L.app (op ⦋0⦌) (nerveEquiv.symm b))) :
    ∃ (a' : A) (s : a' ⟶ a) (g : a' ⟶ b), W s ∧
      HomotopyCategory.homMk ((nerve.edgeMk s).map L).toTruncated ≫
          HomotopyCategory.homMk e.toTruncated =
        HomotopyCategory.homMk ((nerve.edgeMk g).map L).toTruncated := by
  obtain ⟨η, hη, -, hinv⟩ := exists_functor_homotopyCategory hL
  obtain ⟨F, ⟨ψ⟩⟩ := exists_extension_of_isLocalizationAt hL Q
    (fun _ _ _ hf => Localization.inverts Q W _ hf)
  let G := Localization.lift (functorOfMap (L ≫ η)) hinv Q
  obtain ⟨⟨κ⟩, -⟩ := exists_iso_functorOfMap_comp_nerveMap (L ≫ F) G
  have hcomp : AreNaturallyEquivalent (L ≫ F ≫ nerveMap G) (L ≫ η) := by
    refine areNaturallyEquivalent_of_iso_functorOfMap ?_
    exact eqToIso (congrArg functorOfMap (Category.assoc L F (nerveMap G)).symm) ≪≫ κ ≪≫
      Functor.isoWhiskerRight ψ G ≪≫ Localization.fac _ hinv Q
  obtain ⟨θ, hθ⟩ := exists_natural_iso_of_natEquiv.{u + 1, u + 1}
    (natEquiv_of_comp hL inferInstance (natEquiv_of_areNaturallyEquivalent hcomp))
  obtain ⟨a', s, g, hs, h⟩ := hroof (ψ.inv.app a ≫ nerve.homEquiv (e.map F) ≫ ψ.hom.app b)
  refine ⟨a', s, g, hs, ?_⟩
  have hF : nerve.homEquiv (((nerve.edgeMk s).map L).map F) ≫ nerve.homEquiv (e.map F) =
      nerve.homEquiv (((nerve.edgeMk g).map L).map F) := by
    refine (cancel_mono (ψ.hom.app b)).1 ((Category.assoc _ _ _).trans
      (Eq.trans ?_ (ψ.hom.naturality g).symm))
    refine Eq.trans ?_ (congrArg (ψ.hom.app a' ≫ ·) h)
    exact Eq.trans (congrArg (_ ≫ ·) (Iso.hom_inv_id_app_assoc ψ a _).symm)
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (ψ.hom.naturality s)).trans
        (Category.assoc _ _ _)))
  have hFG := comp_eq_of_arrowMk
    (arrowMk_homEquiv_map_comp_nerveMap F G ((nerve.edgeMk s).map L)).symm
    (arrowMk_homEquiv_map_comp_nerveMap F G e).symm
    (arrowMk_homEquiv_map_comp_nerveMap F G ((nerve.edgeMk g).map L)).symm
    ((G.map_comp _ _).symm.trans (congrArg G.map hF))
  have hE : nerve.homEquiv (((nerve.edgeMk s).map L).map η) ≫ nerve.homEquiv (e.map η) =
      nerve.homEquiv (((nerve.edgeMk g).map L).map η) :=
    (cancel_epi (θ (L.app _ (nerveEquiv.symm a'))).hom).1
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hθ _).symm).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hθ _).symm).trans
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hFG).trans (hθ _)))))))
  exact comp_eq_of_arrowMk (hη _) (hη _) (hη _) hE

/-- Every localisation functor inverts a morphism whose image in the localisation of the nerve is
invertible. -/
theorem isIso_map_of_isInvertibleEdge
    (hL : IsLocalizationAt (fun e => W (e : ComposableArrows A 1).hom) L)
    {D : Type (u + 1)} [Category.{u + 1} D] (Q : A ⥤ D) [Q.IsLocalization W] {a b : A}
    {g : a ⟶ b} (hg : IsInvertibleEdge ((nerve.edgeMk g).map L)) : IsIso (Q.map g) := by
  obtain ⟨F, ⟨ψ⟩⟩ := exists_extension_of_isLocalizationAt hL Q
    (fun _ _ _ hf => Localization.inverts Q W _ hf)
  refine (NatIso.isIso_map_iff ψ g).1 ?_
  exact (isInvertibleEdge_iff_isIso_homEquiv (((nerve.edgeMk g).map L).map F)).1 (hg.map F)

/-- **Conservativity from roofs.**  A map out of a localisation of a nerve is conservative when
the morphisms of the localised category are roofs and it inverts the image of a morphism only if
that lies in the class. -/
theorem isConservative_of_roofs
    (hL : IsLocalizationAt (fun e => W (e : ComposableArrows A 1).hom) L)
    {D : Type (u + 1)} [Category.{u + 1} D] (Q : A ⥤ D) [Q.IsLocalization W]
    (hroof : ∀ {a b : A} (φ : Q.obj a ⟶ Q.obj b),
      ∃ (a' : A) (s : a' ⟶ a) (g : a' ⟶ b), W s ∧ Q.map s ≫ φ = Q.map g)
    {E : SSet.{u + 1}} [Quasicategory E] (R : C ⟶ E)
    (hR : ∀ {a b : A} (g : a ⟶ b),
      IsInvertibleEdge (((nerve.edgeMk g).map L).map R) → W g) : IsConservative R := by
  intro x y e he
  let H := (hoFunctor.map R).toFunctor
  rw [isInvertibleEdge_iff_isIso_class] at he ⊢
  have he' : IsIso (H.map (HomotopyCategory.homMk e.toTruncated)) := he
  obtain ⟨a, ⟨α⟩⟩ := exists_vertexIso_of_isLocalizationAt hL x
  obtain ⟨b, ⟨β⟩⟩ := exists_vertexIso_of_isLocalizationAt hL y
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective a
  obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective b
  obtain ⟨e', hee'⟩ := TwoCells.exists_homMk_eq
    (α.hom ≫ HomotopyCategory.homMk e.toTruncated ≫ β.inv)
  obtain ⟨a', s, g, hs, hsg⟩ := exists_roof_of_isLocalizationAt hL Q hroof e'
  have hinv : ∀ {p q : A} (f : p ⟶ q), W f →
      IsIso (HomotopyCategory.homMk ((nerve.edgeMk f).map L).toTruncated) := fun f hf =>
    (SSet.isInvertibleEdge_iff_isIso_homMk _).1 (hL.1 (ComposableArrows.mk₁ f) hf)
  have hsi := hinv s hs
  have hg : IsIso (HomotopyCategory.homMk ((nerve.edgeMk g).map L).toTruncated) := by
    refine hinv g (hR g ?_)
    rw [isInvertibleEdge_iff_isIso_class]
    change IsIso (H.map (HomotopyCategory.homMk ((nerve.edgeMk g).map L).toTruncated))
    rw [← hsg, hee']
    exact (H.map_comp _ _).symm ▸ IsIso.comp_isIso' (@Functor.map_isIso _ _ _ _ _ _ H _ hsi)
      ((H.map_comp _ _).symm ▸ IsIso.comp_isIso' (Functor.map_isIso H α.hom)
        ((H.map_comp _ _).symm ▸ IsIso.comp_isIso' he' (Functor.map_isIso H β.inv)))
  have h' : IsIso (HomotopyCategory.homMk e'.toTruncated) := by
    rw [← hsg] at hg
    exact IsIso.of_isIso_comp_left (HomotopyCategory.homMk ((nerve.edgeMk s).map L).toTruncated) _
  have heq : HomotopyCategory.homMk e.toTruncated =
      α.inv ≫ HomotopyCategory.homMk e'.toTruncated ≫ β.hom := by
    rw [hee']
    exact (Iso.inv_hom_id_assoc α _).symm.trans (congrArg (α.inv ≫ ·)
      ((congrArg (α.hom ≫ ·) ((Category.comp_id _).symm.trans
        ((congrArg (_ ≫ ·) β.inv_hom_id.symm).trans (Category.assoc _ _ _).symm))).trans
          (Category.assoc _ _ _).symm))
  rw [heq]
  exact IsIso.comp_isIso' α.isIso_inv (IsIso.comp_isIso' h' β.isIso_hom)

end InfinityCat

end
