import Canon.InfinityCat.LinearAdjunction
import Canon.Lemmas.CategoryTheory.AdjunctionAlongEquivalences
import Canon.Lemmas.CategoryTheory.FiberedCategory.SegalActionSpan
import Canon.Lemmas.InfinityCat.DualWords.Basic
import Canon.Lemmas.InfinityCat.HomotopyCategoryAdjunction
import Canon.Lemmas.InfinityCat.InvertibleEdge
import Canon.Lemmas.InfinityCat.LeftTensoredHomotopy
import Canon.Lemmas.InfinityCat.LinearFibreVertices

/-!
# Comparison maps of adjoints and mates on homotopy categories

An adjoint of the underlying functor of a linear functor gives an adjoint on the homotopy category
of the underlying infinity-category, and a comparison edge `a ⊗ G n ⟶ G (a ⊗ n)` has as its class
the mate of the compatibility with the action of `a`, up to the identifications of the spans with
the action.  So the comparison edges are invertible where the mates are.

## Main results

* `InfinityCat.IsLinearFunctor.isIso_iff_mate_right`,
  `InfinityCat.IsLinearFunctor.isIso_iff_mate_left`: comparisons read off from spans of arrows of
  homotopy categories are invertible exactly when the mates are.
* `InfinityCat.IsLinearFunctor.isInvertibleEdge_rightComparison`: right adjoints.
* `InfinityCat.IsLinearFunctor.isInvertibleEdge_leftComparison`: left adjoints.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)
open CategoryTheory.SegalAction
open InfinityCat.HomotopyAction

namespace InfinityCat

variable {A M N : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {r' : N ⟶ A} {F : M ⟶ N}

/-- An object of the underlying infinity-category of `A` lies over `[1]`. -/
theorem baseFunctor_obj_deltaUnderlying (a : (deltaUnderlying 1 p : SSet.{u}) _⦋0⦌) :
    (baseFunctor p).obj (HomotopyCategory.mk a.1) = ordinal 1 :=
  (congrArg nerveEquiv ((vertex_mem_fibre_iff _ _ _).1 a.2)).trans
    (nerveEquiv.apply_symm_apply _)

/-- The word of an object of the underlying infinity-category of `A`. -/
noncomputable abbrev objectWord (p : A ⟶ NDelta.{u} 1)
    (a : (deltaUnderlying 1 p : SSet.{u}) _⦋0⦌) :
    Word (baseFunctor p) (ordinal 0) IsLastVertex :=
  DualWords.word (HomotopyCategory.mk a.1) (baseFunctor_obj_deltaUnderlying a)

/-- An edge over a degenerate edge of `A` has an identity as image. -/
theorem toBaseHo_map_eq_eqToHom {X : SSet.{u}} (g : X ⟶ A) {x y : X _⦋0⦌} (e : Edge x y)
    {a : A _⦋0⦌} (h : g.app _ e.edge = (Edge.id a).edge) :
    ∃ hxy : (toBaseHo g).obj (HomotopyCategory.mk x) = (toBaseHo g).obj (HomotopyCategory.mk y),
      (toBaseHo g).map (HomotopyCategory.homMk e.toTruncated) = eqToHom hxy := by
  have key : ∀ {s t : A _⦋0⦌} (d : Edge s t), d.edge = (Edge.id a).edge →
      ∃ hst : HomotopyCategory.mk (V := (truncation 2).obj A) s = HomotopyCategory.mk t,
        HomotopyCategory.homMk d.toTruncated = eqToHom hst := by
    intro s t d hd
    obtain rfl : s = a := d.src_eq.symm.trans ((congrArg _ hd).trans (Edge.id a).src_eq)
    obtain rfl : t = s := d.tgt_eq.symm.trans ((congrArg _ hd).trans (Edge.id s).tgt_eq)
    exact ⟨rfl, (congrArg (fun d : Edge _ _ => HomotopyCategory.homMk d.toTruncated)
      (Edge.ext hd)).trans (HomotopyCategory.homMk_id _)⟩
  exact key (e.map g) h

namespace IsActionSpan

variable [Quasicategory M] {a : (deltaUnderlying 1 p : SSet.{u}) _⦋0⦌}
  {m y : (tensoredUnderlying p r : SSet.{u}) _⦋0⦌} {x : M _⦋0⦌} {π : Edge x m.1} {c : Edge x y.1}

/-- An edge of `M` that is coCartesian over a map of `Δ` from `[0]` to `[1]` gives a strongly
cocartesian arrow. -/
theorem isStronglyCocartesian_homMk {x z : M _⦋0⦌} (e : Edge x z) (j : Fin 2) (i : Fin 2)
    (hj : SimplexCategory.δ (n := 0) j = SimplexCategory.const ⦋0⦌ ⦋1⦌ i)
    (he : (r ≫ p).app _ e.edge = (NDelta.edgeOf.{u} (SimplexCategory.δ (n := 0) j)).edge)
    (hc : IsCoCartesianEdge (r ≫ p) e.edge) {R : (DeltaN.{u} 1)ᵒᵖ} (hR : R = ordinal 1) :
    (toBaseHo r ⋙ baseFunctor p).IsStronglyCocartesian (eqToHom hR ≫ vertexHom 1 i)
      (HomotopyCategory.homMk e.toTruncated) := by
  subst hR
  rw [eqToHom_refl, Category.id_comp, toBaseHo_comp_baseFunctor]
  refine IsCoCartesianEdge.isStronglyCocartesian_homMk
    (p := (show M ⟶ nerve (DeltaN.{u} 1)ᵒᵖ from r ≫ p)) (e := e) hc (vertexHom 1 i) (he.trans ?_)
  exact congrArg (fun g => ComposableArrows.mk₁ (DualWords.ordHom g)) hj

/-- The edge to the object acted on is strongly cocartesian over the marked vertex of the
word. -/
theorem isStronglyCocartesian_fst (h : IsActionSpan p r a m y π c) :
    (toBaseHo r ⋙ baseFunctor p).IsStronglyCocartesian (objectWord p a).t
      (HomotopyCategory.homMk π.toTruncated) :=
  isStronglyCocartesian_homMk π 0 (Fin.last 1) (by decide) h.2.1.1 h.2.1.2 _

/-- The edge to the result is strongly cocartesian over the other vertex of the word. -/
theorem isStronglyCocartesian_snd (h : IsActionSpan p r a m y π c) :
    (toBaseHo r ⋙ baseFunctor p).IsStronglyCocartesian (objectWord p a).s
      (HomotopyCategory.homMk c.toTruncated) :=
  isStronglyCocartesian_homMk c 1 0 (by decide) h.2.2.1 h.2.2.2 _

omit [Quasicategory M] in
/-- The source of a span lies over the word. -/
theorem toBaseHo_obj (h : IsActionSpan p r a m y π c) :
    (toBaseHo r).obj (HomotopyCategory.mk x) = (objectWord p a).obj :=
  congrArg HomotopyCategory.mk h.1

end IsActionSpan

variable [hM₀ : Quasicategory (tensoredUnderlying p r : SSet.{u})]
  [hN₀ : Quasicategory (tensoredUnderlying p r' : SSet.{u})]

/-- For spans of cocartesian arrows of homotopy categories, the comparison of a right adjoint is
invertible exactly when the mate for the action of the word is. -/
theorem IsLinearFunctor.isIso_iff_mate_right [Quasicategory M] [Quasicategory N]
    (hF : IsLinearFunctor p r r' F) (hM : IsLeftTensored p r) (hN : IsLeftTensored p r')
    {G : (⟨_, hN₀⟩ : QCat.{u}) ⟶ ⟨_, hM₀⟩}
    (adj : InfinityCat.Adjunction
      (ObjectProperty.homMk hF.underlying : (⟨_, hM₀⟩ : QCat.{u}) ⟶ ⟨_, hN₀⟩) G)
    (W : Word (baseFunctor p) (ordinal 0) IsLastVertex)
    {n z : ((truncation 2).obj (tensoredUnderlying p r' : SSet.{u})).HomotopyCategory}
    {y : ((truncation 2).obj (tensoredUnderlying p r : SSet.{u})).HomotopyCategory}
    {x : ((truncation 2).obj M).HomotopyCategory} {x' : ((truncation 2).obj N).HomotopyCategory}
    (gA : (toBaseHo r).obj x ≅ W.obj)
    [(baseFunctor p).IsHomLift (𝟙 ((baseFunctor p).obj W.obj)) gA.hom]
    (gA' : (toBaseHo r').obj x' ≅ W.obj)
    [(baseFunctor p).IsHomLift (𝟙 ((baseFunctor p).obj W.obj)) gA'.hom]
    (π : x ⟶ Functor.Fiber.fiberInclusion.obj ((fibreHo p r 0).obj ((HoCat.functor G).obj n)))
    [(toBaseHo r ⋙ baseFunctor p).IsStronglyCocartesian W.t π]
    (c : x ⟶ Functor.Fiber.fiberInclusion.obj ((fibreHo p r 0).obj y))
    [(toBaseHo r ⋙ baseFunctor p).IsStronglyCocartesian W.s c]
    (π' : x' ⟶ Functor.Fiber.fiberInclusion.obj ((fibreHo p r' 0).obj n))
    [(toBaseHo r' ⋙ baseFunctor p).IsStronglyCocartesian W.t π']
    (c' : x' ⟶ Functor.Fiber.fiberInclusion.obj ((fibreHo p r' 0).obj z))
    [(toBaseHo r' ⋙ baseFunctor p).IsStronglyCocartesian W.s c']
    (V : (hF.homotopyLinearHom hM hN).toFunctor.obj x ⟶ x')
    (hV : (toBaseHo r').map V ≫ gA'.hom =
      (hF.homotopyLinearHom hM hN).overIso.hom.app x ≫ gA.hom)
    (θ : (HoCat.functor (ObjectProperty.homMk hF.underlying :
      (⟨_, hM₀⟩ : QCat.{u}) ⟶ ⟨_, hN₀⟩)).obj y ⟶ z)
    (hπ : (hF.homotopyLinearHom hM hN).toFunctor.map π ≫ Functor.Fiber.fiberInclusion.map
      ((fibreHo p r' 0).map (adj.homotopyCategoryAdjunction.counit.app n)) = V ≫ π')
    (hc : (hF.homotopyLinearHom hM hN).toFunctor.map c ≫
      Functor.Fiber.fiberInclusion.map ((fibreHo p r' 0).map θ) = V ≫ c')
    (e : y ⟶ (HoCat.functor G).obj z)
    (he : (adj.homotopyCategoryAdjunction.homEquiv y z).symm e = θ)
    {G₀ : (toBaseHo r' ⋙ baseFunctor p).Fiber (ordinal 0) ⥤
      (toBaseHo r ⋙ baseFunctor p).Fiber (ordinal 0)}
    (adj₀ : (hF.homotopyLinearHom hM hN).fibreFunctor ⊣ G₀) :
    IsIso e ↔ IsIso (adj₀.homEquiv
      ((act hM.isTensored_homotopy W).obj (G₀.obj ((fibreHo p r' 0).obj n)))
      ((act hN.isTensored_homotopy W).obj ((fibreHo p r' 0).obj n))
      (((hF.homotopyLinearHom hM hN).compIso hM.isTensored_homotopy hN.isTensored_homotopy W).hom.app
          (G₀.obj ((fibreHo p r' 0).obj n)) ≫
        (act hN.isTensored_homotopy W).map (adj₀.counit.app ((fibreHo p r' 0).obj n)))) := by
  have := isEquivalence_fibreHo (p := p) (r := r) hM.isCoCartesianFibration.1 0
  have := isEquivalence_fibreHo (p := p) (r := r') hN.isCoCartesianFibration.1 0
  let H := hF.homotopyLinearHom hM hN
  let E := fibreHo p r 0
  let E' := fibreHo p r' 0
  let ah := adj.homotopyCategoryAdjunction
  let i := eqToIso (hF.fibreHo_comp_fibreFunctor hM hN 0)
  obtain ⟨u, hu⟩ := ah.exists_iso_counit_along (Φ := E) (Ψ := E') i adj₀ n
  obtain ⟨w, hw⟩ := ah.exists_iso_counit_along (Φ := E) (Ψ := E') i adj₀ z
  have hi : ∀ k, i.inv.app k = 𝟙 _ := fun k => by
    obtain ⟨k, rfl⟩ := HomotopyCategory.mk_surjective k
    exact (eqToHom_app (hF.fibreHo_comp_fibreFunctor hM hN 0).symm _).trans (eqToHom_refl _ rfl)
  have hu' : H.fibreFunctor.map u.hom ≫ adj₀.counit.app (E'.obj n) = E'.map (ah.counit.app n) :=
    hu.trans ((congrArg (· ≫ _) (hi _)).trans (Category.id_comp _))
  have hw' : H.fibreFunctor.map w.hom ≫ adj₀.counit.app (E'.obj z) = E'.map (ah.counit.app z) :=
    hw.trans ((congrArg (· ≫ _) (hi _)).trans (Category.id_comp _))
  have hm : ∀ {a b} (g : a ⟶ b), H.fibreFunctor.map (E.map g) = E'.map ((HoCat.functor
      (ObjectProperty.homMk hF.underlying : (⟨_, hM₀⟩ : QCat.{u}) ⟶ ⟨_, hN₀⟩)).map g) := by
    intro a b g
    obtain ⟨a, rfl⟩ := HomotopyCategory.mk_surjective a
    obtain ⟨b, rfl⟩ := HomotopyCategory.mk_surjective b
    exact ((Functor.congr_hom (hF.fibreHo_comp_fibreFunctor hM hN 0) g).trans
      ((Category.id_comp _).trans (Category.comp_id _))).symm
  let π₀ : x ⟶ Functor.Fiber.fiberInclusion.obj (G₀.obj (E'.obj n)) :=
    π ≫ Functor.Fiber.fiberInclusion.map u.hom
  have : (toBaseHo r ⋙ baseFunctor p).IsStronglyCocartesian W.t π₀ := by
    have hl : (toBaseHo r ⋙ baseFunctor p).IsHomLift (𝟙 (ordinal 0))
        (Functor.Fiber.fiberInclusion.map u.hom) := u.hom.2
    have := Functor.IsStronglyCocartesian.of_isIso (toBaseHo r ⋙ baseFunctor p) (𝟙 (ordinal 0))
      (Functor.Fiber.fiberInclusion.map u.hom)
    rw [← Category.comp_id W.t]
    infer_instance
  have hπ₀ : H.toFunctor.map π₀ ≫
      Functor.Fiber.fiberInclusion.map (adj₀.counit.app (E'.obj n)) = V ≫ π' := by
    refine ((congrArg (· ≫ _) (H.toFunctor.map_comp _ _)).trans (Category.assoc _ _ _)).trans
      (Eq.trans ?_ hπ)
    exact congrArg (_ ≫ ·) ((Functor.Fiber.fiberInclusion.map_comp _ _).symm.trans
      (congrArg Functor.Fiber.fiberInclusion.map hu'))
  have he₀ : H.fibreFunctor.map (E.map e ≫ w.hom) ≫ adj₀.counit.app (E'.obj z) = E'.map θ := by
    refine ((congrArg (· ≫ _) (H.fibreFunctor.map_comp _ _)).trans (Category.assoc _ _ _)).trans ?_
    refine (congrArg (_ ≫ ·) hw').trans ?_
    rw [← he, ah.homEquiv_counit, E'.map_comp]
    exact congrArg (· ≫ _) (hm e)
  refine Iff.trans ?_ (LinearHom.isIso_iff_of_spans_right hM.isTensored_homotopy W
    hN.isTensored_homotopy H adj₀ (y := E.obj y) (z := E'.obj z) gA gA' π₀ c π' c' V hV
    (E'.map θ) hπ₀ hc (E.map e ≫ w.hom) he₀)
  refine ⟨fun _ => inferInstance, fun _ => ?_⟩
  have : IsIso (E.map e) := IsIso.of_isIso_comp_right _ w.hom
  exact isIso_of_reflects_iso e E

/-- For spans of cocartesian arrows of homotopy categories, the comparison of a left adjoint is
invertible exactly when the mate for the action of the word is. -/
theorem IsLinearFunctor.isIso_iff_mate_left [Quasicategory M] [Quasicategory N]
    (hF : IsLinearFunctor p r r' F) (hM : IsLeftTensored p r) (hN : IsLeftTensored p r')
    {L : (⟨_, hN₀⟩ : QCat.{u}) ⟶ ⟨_, hM₀⟩}
    (adj : InfinityCat.Adjunction L
      (ObjectProperty.homMk hF.underlying : (⟨_, hM₀⟩ : QCat.{u}) ⟶ ⟨_, hN₀⟩))
    (W : Word (baseFunctor p) (ordinal 0) IsLastVertex)
    {n z : ((truncation 2).obj (tensoredUnderlying p r' : SSet.{u})).HomotopyCategory}
    {y : ((truncation 2).obj (tensoredUnderlying p r : SSet.{u})).HomotopyCategory}
    {x : ((truncation 2).obj M).HomotopyCategory} {x' : ((truncation 2).obj N).HomotopyCategory}
    (gA : (toBaseHo r).obj x ≅ W.obj)
    [(baseFunctor p).IsHomLift (𝟙 ((baseFunctor p).obj W.obj)) gA.hom]
    (gA' : (toBaseHo r').obj x' ≅ W.obj)
    [(baseFunctor p).IsHomLift (𝟙 ((baseFunctor p).obj W.obj)) gA'.hom]
    (π : x ⟶ Functor.Fiber.fiberInclusion.obj ((fibreHo p r 0).obj ((HoCat.functor L).obj n)))
    [(toBaseHo r ⋙ baseFunctor p).IsStronglyCocartesian W.t π]
    (c : x ⟶ Functor.Fiber.fiberInclusion.obj ((fibreHo p r 0).obj y))
    [(toBaseHo r ⋙ baseFunctor p).IsStronglyCocartesian W.s c]
    (π' : x' ⟶ Functor.Fiber.fiberInclusion.obj ((fibreHo p r' 0).obj n))
    [(toBaseHo r' ⋙ baseFunctor p).IsStronglyCocartesian W.t π']
    (c' : x' ⟶ Functor.Fiber.fiberInclusion.obj ((fibreHo p r' 0).obj z))
    [(toBaseHo r' ⋙ baseFunctor p).IsStronglyCocartesian W.s c']
    (V : x' ⟶ (hF.homotopyLinearHom hM hN).toFunctor.obj x)
    (hV : (toBaseHo r').map V ≫ (hF.homotopyLinearHom hM hN).overIso.hom.app x ≫ gA.hom = gA'.hom)
    (θ : z ⟶ (HoCat.functor (ObjectProperty.homMk hF.underlying :
      (⟨_, hM₀⟩ : QCat.{u}) ⟶ ⟨_, hN₀⟩)).obj y)
    (hπ : π' ≫ Functor.Fiber.fiberInclusion.map
      ((fibreHo p r' 0).map (adj.homotopyCategoryAdjunction.unit.app n)) =
        V ≫ (hF.homotopyLinearHom hM hN).toFunctor.map π)
    (hc : c' ≫ Functor.Fiber.fiberInclusion.map ((fibreHo p r' 0).map θ) =
      V ≫ (hF.homotopyLinearHom hM hN).toFunctor.map c)
    (e : (HoCat.functor L).obj z ⟶ y)
    (he : adj.homotopyCategoryAdjunction.homEquiv z y e = θ)
    {L₀ : (toBaseHo r' ⋙ baseFunctor p).Fiber (ordinal 0) ⥤
      (toBaseHo r ⋙ baseFunctor p).Fiber (ordinal 0)}
    (adj₀ : L₀ ⊣ (hF.homotopyLinearHom hM hN).fibreFunctor) :
    IsIso e ↔ IsIso ((adj₀.homEquiv
      ((act hN.isTensored_homotopy W).obj ((fibreHo p r' 0).obj n))
      ((act hM.isTensored_homotopy W).obj (L₀.obj ((fibreHo p r' 0).obj n)))).symm
      ((act hN.isTensored_homotopy W).map (adj₀.unit.app ((fibreHo p r' 0).obj n)) ≫
        ((hF.homotopyLinearHom hM hN).compIso hM.isTensored_homotopy
          hN.isTensored_homotopy W).inv.app (L₀.obj ((fibreHo p r' 0).obj n)))) := by
  have := isEquivalence_fibreHo (p := p) (r := r) hM.isCoCartesianFibration.1 0
  have := isEquivalence_fibreHo (p := p) (r := r') hN.isCoCartesianFibration.1 0
  let H := hF.homotopyLinearHom hM hN
  let E := fibreHo p r 0
  let E' := fibreHo p r' 0
  let ah := adj.homotopyCategoryAdjunction
  let i := eqToIso (hF.fibreHo_comp_fibreFunctor hM hN 0)
  obtain ⟨u, hu⟩ := ah.exists_iso_unit_along (Φ := E) (Ψ := E') i adj₀ n
  obtain ⟨w, hw⟩ := ah.exists_iso_unit_along (Φ := E) (Ψ := E') i adj₀ z
  have hi : ∀ k, i.hom.app k = 𝟙 _ := fun k => by
    obtain ⟨k, rfl⟩ := HomotopyCategory.mk_surjective k
    exact (eqToHom_app (hF.fibreHo_comp_fibreFunctor hM hN 0) _).trans (eqToHom_refl _ rfl)
  have hu' : adj₀.unit.app (E'.obj n) ≫ H.fibreFunctor.map u.hom = E'.map (ah.unit.app n) :=
    hu.trans ((congrArg (_ ≫ ·) (hi _)).trans (Category.comp_id _))
  have hw' : adj₀.unit.app (E'.obj z) ≫ H.fibreFunctor.map w.hom = E'.map (ah.unit.app z) :=
    hw.trans ((congrArg (_ ≫ ·) (hi _)).trans (Category.comp_id _))
  have hm : ∀ {a b} (g : a ⟶ b), H.fibreFunctor.map (E.map g) = E'.map ((HoCat.functor
      (ObjectProperty.homMk hF.underlying : (⟨_, hM₀⟩ : QCat.{u}) ⟶ ⟨_, hN₀⟩)).map g) := by
    intro a b g
    obtain ⟨a, rfl⟩ := HomotopyCategory.mk_surjective a
    obtain ⟨b, rfl⟩ := HomotopyCategory.mk_surjective b
    exact ((Functor.congr_hom (hF.fibreHo_comp_fibreFunctor hM hN 0) g).trans
      ((Category.id_comp _).trans (Category.comp_id _))).symm
  let π₀ : x ⟶ Functor.Fiber.fiberInclusion.obj (L₀.obj (E'.obj n)) :=
    π ≫ Functor.Fiber.fiberInclusion.map u.inv
  have : (toBaseHo r ⋙ baseFunctor p).IsStronglyCocartesian W.t π₀ := by
    have hl : (toBaseHo r ⋙ baseFunctor p).IsHomLift (𝟙 (ordinal 0))
        (Functor.Fiber.fiberInclusion.map u.inv) := u.inv.2
    have := Functor.IsStronglyCocartesian.of_isIso (toBaseHo r ⋙ baseFunctor p) (𝟙 (ordinal 0))
      (Functor.Fiber.fiberInclusion.map u.inv)
    rw [← Category.comp_id W.t]
    infer_instance
  have hπ₀ : π' ≫ Functor.Fiber.fiberInclusion.map (adj₀.unit.app (E'.obj n)) =
      V ≫ H.toFunctor.map π₀ := by
    have e₁ : adj₀.unit.app (E'.obj n) = E'.map (ah.unit.app n) ≫ H.fibreFunctor.map u.inv := by
      refine Eq.trans ?_ (congrArg (· ≫ _) hu')
      exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        ((H.fibreFunctor.map_comp _ _).symm.trans ((congrArg H.fibreFunctor.map u.hom_inv_id).trans
          (H.fibreFunctor.map_id _)))).trans (Category.comp_id _))).symm
    refine (congrArg (_ ≫ ·) ((congrArg Functor.Fiber.fiberInclusion.map e₁).trans
      (Functor.Fiber.fiberInclusion.map_comp _ _))).trans ?_
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hπ)).trans
      ((Category.assoc _ _ _).trans (congrArg (V ≫ ·) ?_))
    exact (H.toFunctor.map_comp _ _).symm
  have he₀ : adj₀.unit.app (E'.obj z) ≫ H.fibreFunctor.map (w.hom ≫ E.map e) = E'.map θ := by
    refine ((congrArg (_ ≫ ·) (H.fibreFunctor.map_comp _ _)).trans
      (Category.assoc _ _ _).symm).trans ?_
    refine (congrArg (· ≫ _) hw').trans ?_
    rw [← he, ah.homEquiv_unit, E'.map_comp]
    exact congrArg (_ ≫ ·) (hm e)
  refine Iff.trans ?_ (LinearHom.isIso_iff_of_spans_left hM.isTensored_homotopy W
    hN.isTensored_homotopy H adj₀ (y := E.obj y) (z := E'.obj z) gA gA' π₀ c π' c' V hV
    (E'.map θ) hπ₀ hc (w.hom ≫ E.map e) he₀)
  refine ⟨fun _ => inferInstance, fun _ => ?_⟩
  have : IsIso (E.map e) := IsIso.of_isIso_comp_left w.hom _
  exact isIso_of_reflects_iso e E

/-- A comparison edge for a right adjoint at `a` is invertible exactly when the mate for the
action of the word of `a` is. -/
theorem IsLinearFunctor.isInvertibleEdge_rightComparison_iff (hF : IsLinearFunctor p r r' F)
    (hM : IsLeftTensored p r) (hN : IsLeftTensored p r')
    {G : (⟨_, hN₀⟩ : QCat.{u}) ⟶ ⟨_, hM₀⟩}
    (adj : InfinityCat.Adjunction
      (ObjectProperty.homMk hF.underlying : (⟨_, hM₀⟩ : QCat.{u}) ⟶ ⟨_, hN₀⟩) G)
    (a : (deltaUnderlying 1 p : SSet.{u}) _⦋0⦌)
    {G₀ : (toBaseHo r' ⋙ baseFunctor p).Fiber (ordinal 0) ⥤
        (toBaseHo r ⋙ baseFunctor p).Fiber (ordinal 0)}
    (adj₀ : (hF.homotopyLinearHom hM hN).fibreFunctor ⊣ G₀)
    (n : (tensoredUnderlying p r' : SSet.{u}) _⦋0⦌)
    (ψ : (tensoredUnderlying p r : SSet.{u}) _⦋1⦌)
    (h : IsRightAdjointComparison hF G.hom adj.counit a n ψ) :
    SSet.IsInvertibleEdge _ ψ ↔ IsIso (adj₀.homEquiv
      ((act hM.isTensored_homotopy (objectWord p a)).obj
        (G₀.obj ((fibreHo p r' 0).obj (HomotopyCategory.mk n))))
      ((act hN.isTensored_homotopy (objectWord p a)).obj
        ((fibreHo p r' 0).obj (HomotopyCategory.mk n)))
      (((hF.homotopyLinearHom hM hN).compIso hM.isTensored_homotopy hN.isTensored_homotopy
        (objectWord p a)).hom.app (G₀.obj ((fibreHo p r' 0).obj (HomotopyCategory.mk n))) ≫
          (act hN.isTensored_homotopy (objectWord p a)).map
            (adj₀.counit.app ((fibreHo p r' 0).obj (HomotopyCategory.mk n))))) := by
  obtain ⟨x, x', y, z, π, c, π', c', v, εn, εz, θ, e, d, d', rfl, hεn, hεz, hs, hs', hv,
    ⟨s₁⟩, ⟨s₂⟩, ⟨s₃⟩, ⟨s₄⟩, ⟨s₅⟩⟩ := h
  have := hM.isCoCartesianFibration.quasicategory_nDelta
  have := hN.isCoCartesianFibration.quasicategory_nDelta
  have := isEquivalence_fibreHo (p := p) (r := r) hM.isCoCartesianFibration.1 0
  have := isEquivalence_fibreHo (p := p) (r := r') hN.isCoCartesianFibration.1 0
  let ah := adj.homotopyCategoryAdjunction
  have counit_eq : ∀ (k : (tensoredUnderlying p r' : SSet.{u}) _⦋0⦌)
      (εk : Edge (hF.underlying.app _ (G.hom.app _ k)) k),
      εk.edge = yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ adj.counit) →
        ah.counit.app (HomotopyCategory.mk k) = HomotopyCategory.homMk εk.toTruncated :=
    fun k εk hk => congrArg (fun d : Edge _ _ => HomotopyCategory.homMk d.toTruncated)
      (Edge.ext hk.symm)
  have : (baseFunctor p).IsHomLift (𝟙 ((baseFunctor p).obj (objectWord p a).obj))
      (eqToIso hs.toBaseHo_obj).hom :=
    IsHomLift.eqToHom_codomain_lift_id hs.toBaseHo_obj rfl
  have : (baseFunctor p).IsHomLift (𝟙 ((baseFunctor p).obj (objectWord p a).obj))
      (eqToIso hs'.toBaseHo_obj).hom :=
    IsHomLift.eqToHom_codomain_lift_id hs'.toBaseHo_obj rfl
  have hV : (toBaseHo r').map (HomotopyCategory.homMk v.toTruncated) ≫
      (eqToIso hs'.toBaseHo_obj).hom =
        (hF.homotopyLinearHom hM hN).overIso.hom.app _ ≫ (eqToIso hs.toBaseHo_obj).hom := by
    obtain ⟨hxy, hxy'⟩ := toBaseHo_map_eq_eqToHom r' v hv
    obtain ⟨hx₀, hov⟩ : ∃ h, (hF.homotopyLinearHom hM hN).overIso.hom.app
        (HomotopyCategory.mk x) = eqToHom h :=
      ⟨_, eqToHom_app ((toBaseHo_comp F r').symm.trans (congrArg toBaseHo hF.1)) _⟩
    exact (congrArg (· ≫ _) hxy').trans
      ((eqToHom_trans hxy hs'.toBaseHo_obj).trans
        ((congrArg (· ≫ _) hov).trans (eqToHom_trans hx₀ hs.toBaseHo_obj)).symm)
  let π₀ : HomotopyCategory.mk x ⟶ Functor.Fiber.fiberInclusion.obj ((fibreHo p r 0).obj
      ((HoCat.functor G).obj (HomotopyCategory.mk n))) :=
    HomotopyCategory.homMk π.toTruncated
  let c₀ : HomotopyCategory.mk x ⟶
      Functor.Fiber.fiberInclusion.obj ((fibreHo p r 0).obj (HomotopyCategory.mk y)) :=
    HomotopyCategory.homMk c.toTruncated
  let π₀' : HomotopyCategory.mk x' ⟶
      Functor.Fiber.fiberInclusion.obj ((fibreHo p r' 0).obj (HomotopyCategory.mk n)) :=
    HomotopyCategory.homMk π'.toTruncated
  let c₀' : HomotopyCategory.mk x' ⟶
      Functor.Fiber.fiberInclusion.obj ((fibreHo p r' 0).obj (HomotopyCategory.mk z)) :=
    HomotopyCategory.homMk c'.toTruncated
  have : (toBaseHo r ⋙ baseFunctor p).IsStronglyCocartesian (objectWord p a).t π₀ :=
    hs.isStronglyCocartesian_fst
  have : (toBaseHo r ⋙ baseFunctor p).IsStronglyCocartesian (objectWord p a).s c₀ :=
    hs.isStronglyCocartesian_snd
  have : (toBaseHo r' ⋙ baseFunctor p).IsStronglyCocartesian (objectWord p a).t π₀' :=
    hs'.isStronglyCocartesian_fst
  have : (toBaseHo r' ⋙ baseFunctor p).IsStronglyCocartesian (objectWord p a).s c₀' :=
    hs'.isStronglyCocartesian_snd
  rw [isInvertibleEdge_iff_isIso_homMk]
  refine (hF.isIso_iff_mate_right hM hN adj (objectWord p a) (n := HomotopyCategory.mk n)
    (z := HomotopyCategory.mk z) (y := HomotopyCategory.mk y)
    (eqToIso hs.toBaseHo_obj) (eqToIso hs'.toBaseHo_obj)
    (π := π₀) (c := c₀) (π' := π₀') (c' := c₀')
    (HomotopyCategory.homMk v.toTruncated) hV (HomotopyCategory.homMk θ.toTruncated) ?_ ?_
    (HomotopyCategory.homMk e.toTruncated) ?_ adj₀)
  · rw [counit_eq n εn hεn]
    exact (HomotopyCategory.homMk_comp_homMk s₁.toTruncated).trans
      (HomotopyCategory.homMk_comp_homMk s₂.toTruncated).symm
  · exact (HomotopyCategory.homMk_comp_homMk s₃.toTruncated).trans
      (HomotopyCategory.homMk_comp_homMk s₄.toTruncated).symm
  · refine (ah.homEquiv_counit _ _ _).trans ((congrArg (_ ≫ ·) (counit_eq z εz hεz)).trans ?_)
    exact HomotopyCategory.homMk_comp_homMk s₅.toTruncated

/-- A comparison edge for a right adjoint at `a` is invertible when the mates for the action of
the word of `a` are. -/
theorem IsLinearFunctor.isInvertibleEdge_rightComparison (hF : IsLinearFunctor p r r' F)
    (hM : IsLeftTensored p r) (hN : IsLeftTensored p r')
    {G : (⟨_, hN₀⟩ : QCat.{u}) ⟶ ⟨_, hM₀⟩}
    (adj : InfinityCat.Adjunction
      (ObjectProperty.homMk hF.underlying : (⟨_, hM₀⟩ : QCat.{u}) ⟶ ⟨_, hN₀⟩) G)
    (a : (deltaUnderlying 1 p : SSet.{u}) _⦋0⦌)
    (hmate : ∀ {G₀ : (toBaseHo r' ⋙ baseFunctor p).Fiber (ordinal 0) ⥤
        (toBaseHo r ⋙ baseFunctor p).Fiber (ordinal 0)}
      (adj₀ : (hF.homotopyLinearHom hM hN).fibreFunctor ⊣ G₀) (k),
      IsIso (adj₀.homEquiv ((act hM.isTensored_homotopy (objectWord p a)).obj (G₀.obj k))
        ((act hN.isTensored_homotopy (objectWord p a)).obj k)
        (((hF.homotopyLinearHom hM hN).compIso hM.isTensored_homotopy hN.isTensored_homotopy
          (objectWord p a)).hom.app (G₀.obj k) ≫
            (act hN.isTensored_homotopy (objectWord p a)).map (adj₀.counit.app k))))
    (n : (tensoredUnderlying p r' : SSet.{u}) _⦋0⦌)
    (ψ : (tensoredUnderlying p r : SSet.{u}) _⦋1⦌)
    (h : IsRightAdjointComparison hF G.hom adj.counit a n ψ) :
    SSet.IsInvertibleEdge _ ψ := by
  have := hM.isCoCartesianFibration.quasicategory_nDelta
  have := hN.isCoCartesianFibration.quasicategory_nDelta
  have := isEquivalence_fibreHo (p := p) (r := r) hM.isCoCartesianFibration.1 0
  have := isEquivalence_fibreHo (p := p) (r := r') hN.isCoCartesianFibration.1 0
  obtain ⟨G₀, ⟨adj₀⟩⟩ := adj.homotopyCategoryAdjunction.exists_rightAdjoint_along
    (Φ := fibreHo p r 0) (Ψ := fibreHo p r' 0)
    (eqToIso (hF.fibreHo_comp_fibreFunctor hM hN 0))
  exact (hF.isInvertibleEdge_rightComparison_iff hM hN adj a adj₀ n ψ h).2 (hmate adj₀ _)

/-- A comparison edge for a left adjoint at `a` is invertible when the mates for the action of
the word of `a` are. -/
theorem IsLinearFunctor.isInvertibleEdge_leftComparison (hF : IsLinearFunctor p r r' F)
    (hM : IsLeftTensored p r) (hN : IsLeftTensored p r')
    {L : (⟨_, hN₀⟩ : QCat.{u}) ⟶ ⟨_, hM₀⟩}
    (adj : InfinityCat.Adjunction L
      (ObjectProperty.homMk hF.underlying : (⟨_, hM₀⟩ : QCat.{u}) ⟶ ⟨_, hN₀⟩))
    (a : (deltaUnderlying 1 p : SSet.{u}) _⦋0⦌)
    (hmate : ∀ {L₀ : (toBaseHo r' ⋙ baseFunctor p).Fiber (ordinal 0) ⥤
        (toBaseHo r ⋙ baseFunctor p).Fiber (ordinal 0)}
      (adj₀ : L₀ ⊣ (hF.homotopyLinearHom hM hN).fibreFunctor) (k),
      IsIso ((adj₀.homEquiv ((act hN.isTensored_homotopy (objectWord p a)).obj k)
        ((act hM.isTensored_homotopy (objectWord p a)).obj (L₀.obj k))).symm
        ((act hN.isTensored_homotopy (objectWord p a)).map (adj₀.unit.app k) ≫
          ((hF.homotopyLinearHom hM hN).compIso hM.isTensored_homotopy hN.isTensored_homotopy
            (objectWord p a)).inv.app (L₀.obj k))))
    (n : (tensoredUnderlying p r' : SSet.{u}) _⦋0⦌)
    (ψ : (tensoredUnderlying p r : SSet.{u}) _⦋1⦌)
    (h : IsLeftAdjointComparison hF L.hom adj.unit a n ψ) :
    SSet.IsInvertibleEdge _ ψ := by
  obtain ⟨x, x', y, z, π, c, π', c', v, ηn, ηz, θ, e, d, d', rfl, hηn, hηz, hs, hs', hv,
    ⟨s₁⟩, ⟨s₂⟩, ⟨s₃⟩, ⟨s₄⟩, ⟨s₅⟩⟩ := h
  have := hM.isCoCartesianFibration.quasicategory_nDelta
  have := hN.isCoCartesianFibration.quasicategory_nDelta
  have := isEquivalence_fibreHo (p := p) (r := r) hM.isCoCartesianFibration.1 0
  have := isEquivalence_fibreHo (p := p) (r := r') hN.isCoCartesianFibration.1 0
  let ah := adj.homotopyCategoryAdjunction
  obtain ⟨L₀, ⟨adj₀⟩⟩ := ah.exists_leftAdjoint_along (Φ := fibreHo p r 0) (Ψ := fibreHo p r' 0)
    (eqToIso (hF.fibreHo_comp_fibreFunctor hM hN 0))
  have unit_eq : ∀ (k : (tensoredUnderlying p r' : SSet.{u}) _⦋0⦌)
      (ηk : Edge k (hF.underlying.app _ (L.hom.app _ k))),
      ηk.edge = yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ adj.unit) →
        ah.unit.app (HomotopyCategory.mk k) = HomotopyCategory.homMk ηk.toTruncated :=
    fun k ηk hk => congrArg (fun d : Edge _ _ => HomotopyCategory.homMk d.toTruncated)
      (Edge.ext hk.symm)
  have : (baseFunctor p).IsHomLift (𝟙 ((baseFunctor p).obj (objectWord p a).obj))
      (eqToIso hs.toBaseHo_obj).hom :=
    IsHomLift.eqToHom_codomain_lift_id hs.toBaseHo_obj rfl
  have : (baseFunctor p).IsHomLift (𝟙 ((baseFunctor p).obj (objectWord p a).obj))
      (eqToIso hs'.toBaseHo_obj).hom :=
    IsHomLift.eqToHom_codomain_lift_id hs'.toBaseHo_obj rfl
  have hV : (toBaseHo r').map (show HomotopyCategory.mk x' ⟶
        (hF.homotopyLinearHom hM hN).toFunctor.obj (HomotopyCategory.mk x) from
          HomotopyCategory.homMk v.toTruncated) ≫
      (hF.homotopyLinearHom hM hN).overIso.hom.app _ ≫ (eqToIso hs.toBaseHo_obj).hom =
        (eqToIso hs'.toBaseHo_obj).hom := by
    obtain ⟨hxy, hxy'⟩ := toBaseHo_map_eq_eqToHom r' v hv
    obtain ⟨hx₀, hov⟩ : ∃ h, (hF.homotopyLinearHom hM hN).overIso.hom.app
        (HomotopyCategory.mk x) = eqToHom h :=
      ⟨_, eqToHom_app ((toBaseHo_comp F r').symm.trans (congrArg toBaseHo hF.1)) _⟩
    exact (congrArg₂ (· ≫ ·) hxy' ((congrArg (· ≫ (eqToIso hs.toBaseHo_obj).hom) hov).trans
      (eqToHom_trans hx₀ hs.toBaseHo_obj))).trans (eqToHom_trans _ _)
  let π₀ : HomotopyCategory.mk x ⟶ Functor.Fiber.fiberInclusion.obj ((fibreHo p r 0).obj
      ((HoCat.functor L).obj (HomotopyCategory.mk n))) :=
    HomotopyCategory.homMk π.toTruncated
  let c₀ : HomotopyCategory.mk x ⟶
      Functor.Fiber.fiberInclusion.obj ((fibreHo p r 0).obj (HomotopyCategory.mk y)) :=
    HomotopyCategory.homMk c.toTruncated
  let π₀' : HomotopyCategory.mk x' ⟶
      Functor.Fiber.fiberInclusion.obj ((fibreHo p r' 0).obj (HomotopyCategory.mk n)) :=
    HomotopyCategory.homMk π'.toTruncated
  let c₀' : HomotopyCategory.mk x' ⟶
      Functor.Fiber.fiberInclusion.obj ((fibreHo p r' 0).obj (HomotopyCategory.mk z)) :=
    HomotopyCategory.homMk c'.toTruncated
  have : (toBaseHo r ⋙ baseFunctor p).IsStronglyCocartesian (objectWord p a).t π₀ :=
    hs.isStronglyCocartesian_fst
  have : (toBaseHo r ⋙ baseFunctor p).IsStronglyCocartesian (objectWord p a).s c₀ :=
    hs.isStronglyCocartesian_snd
  have : (toBaseHo r' ⋙ baseFunctor p).IsStronglyCocartesian (objectWord p a).t π₀' :=
    hs'.isStronglyCocartesian_fst
  have : (toBaseHo r' ⋙ baseFunctor p).IsStronglyCocartesian (objectWord p a).s c₀' :=
    hs'.isStronglyCocartesian_snd
  rw [isInvertibleEdge_iff_isIso_homMk]
  refine (hF.isIso_iff_mate_left hM hN adj (objectWord p a) (n := HomotopyCategory.mk n)
    (z := HomotopyCategory.mk z) (y := HomotopyCategory.mk y)
    (eqToIso hs.toBaseHo_obj) (eqToIso hs'.toBaseHo_obj)
    (π := π₀) (c := c₀) (π' := π₀') (c' := c₀')
    (HomotopyCategory.homMk v.toTruncated) hV (HomotopyCategory.homMk θ.toTruncated) ?_ ?_
    (HomotopyCategory.homMk e.toTruncated) ?_ adj₀).2 (hmate adj₀ _)
  · rw [unit_eq n ηn hηn]
    exact (HomotopyCategory.homMk_comp_homMk s₁.toTruncated).trans
      (HomotopyCategory.homMk_comp_homMk s₂.toTruncated).symm
  · exact (HomotopyCategory.homMk_comp_homMk s₃.toTruncated).trans
      (HomotopyCategory.homMk_comp_homMk s₄.toTruncated).symm
  · refine (ah.homEquiv_unit _ _ _).trans ((congrArg (· ≫ _) (unit_eq z ηz hηz)).trans ?_)
    exact HomotopyCategory.homMk_comp_homMk s₅.toTruncated

end InfinityCat
