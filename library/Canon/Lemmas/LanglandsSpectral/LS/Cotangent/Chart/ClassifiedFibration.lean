import Canon.Lemmas.InfinityCat.NerveFiberPullback
import Canon.Lemmas.InfinityCat.NerveToHomotopy
import Canon.Lemmas.InfinityCat.ArrowFamily
import Canon.Lemmas.InfinityCat.KanInvertible
import Canon.Lemmas.InfinityCat.LocalizationDescent
import Canon.Lemmas.InfinityCat.RelativeFibreMaps
import Canon.Lemmas.HigherCat.HoPullbackLift
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.ComponentsFunctor
import Canon.Lemmas.LanglandsSpectral.LS.HomotopyTransport

/-!
# Left fibrations classified by a category

Let a category `𝔇` over `M` be cofibred in groupoids and let its nerve map to a left fibration
`D` over the nerve of `C`, over a functor `T : M ⥤ C`, by weak equivalences of fibres.  Then the
fibre category at `V` is equivalent to the homotopy category of the fibre of `D` at `T V`, arrows
give transports, and commuting squares of arrows give the transports of morphisms.

## Main definitions

* `LanglandsSpectral.classifiedFunctor`, `LanglandsSpectral.classifiedPoint`.

## Main results

* `LanglandsSpectral.isEquivalence_classifiedFunctor`.
* `LanglandsSpectral.π₀_mk_classifiedPoint_eq_iff`.
* `LanglandsSpectral.exists_hom_map_classifiedFunctor`: transports of morphisms.
* `LanglandsSpectral.nonempty_iso_classifiedFunctor`: maps of classified fibrations.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat
open HigherCat (hoMap hoVertex edgeHom)
open SSet (leftFibrations overFibreMap edgeClass)

noncomputable section

namespace LanglandsSpectral

/-- **The homotopy category of a nerve is the category.** -/
theorem bijective_nerveToHo_map {C : Type (u + 1)} [Category.{u} C] (x y : C) :
    Function.Bijective (nerveToHo.map : (x ⟶ y) → _) := by
  refine ⟨fun f g h ↦ ?_, fun m ↦ ?_⟩
  · obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff (nerve.edgeMk f) (nerve.edgeMk (𝟙 y))
      (nerve.edgeMk g)).2 ((congrArg (_ ≫ ·) (nerveToHo.map_id y)).trans
        ((Category.comp_id _).trans h))
    exact ((Category.comp_id f).symm.trans ((nerve.nonempty_compStruct_iff f (𝟙 y) g).1 ⟨s⟩))
  · obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq m
    obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective e
    exact ⟨f, rfl⟩

/-- The homotopy category of a nerve is equivalent to the category. -/
theorem isEquivalence_nerveToHo {C : Type (u + 1)} [Category.{u} C] :
    (nerveToHo : C ⥤ _).IsEquivalence :=
  { faithful := ⟨(bijective_nerveToHo_map _ _).injective.eq_iff.1⟩
    full := ⟨(bijective_nerveToHo_map _ _).surjective⟩
    essSurj := ⟨fun X ↦ by
      obtain ⟨x, rfl⟩ := SSet.Truncated.HomotopyCategory.mk_surjective X
      obtain ⟨c, rfl⟩ := nerveEquiv.symm.surjective x
      exact ⟨c, ⟨Iso.refl _⟩⟩⟩ }

/-- Edges on one simplex have one class, moved along the equalities of their ends. -/
theorem edgeHom_comp_eqToHom_of_edge_eq {X : SSet.{u}} {x y x' y' : X _⦋0⦌} (e : SSet.Edge x y)
    (e' : SSet.Edge x' y') (hx : x = x') (hy : y = y') (h : e.edge = e'.edge) :
    edgeHom e ≫ eqToHom (congrArg hoVertex hy) = eqToHom (congrArg hoVertex hx) ≫ edgeHom e' := by
  subst hx hy
  obtain rfl : e = e' := SSet.Edge.ext h
  simp

/-- A relation moved to the other side of an equality of objects. -/
theorem eqToHom_symm_comp_eq {A : Type*} [Category A] {a b : A} (h : a = b) (g : a ⟶ a)
    (g' : b ⟶ b) (e : g ≫ eqToHom h = eqToHom h ≫ g') :
    eqToHom h.symm ≫ g = g' ≫ eqToHom h.symm := by
  subst h
  simpa using e

variable {M C 𝔇 : Type (u + 1)} [Category.{u} M] [Category.{u} C] [Category.{u} 𝔇] {p : 𝔇 ⥤ M}
  {T : M ⥤ C}

/-- The nerve of a functor on the vertex of an object. -/
theorem nerveMap_app_objectVertex (F : M ⥤ C) (V : M) :
    (nerveMap F).app _ (objectVertex V) = objectVertex (F.obj V) :=
  ComposableArrows.ext₀ rfl

variable {D : Over (nerve C : SSet.{u + 1})} (Ψ : nerve 𝔇 ⟶ D.left)
  (hΨ : Ψ ≫ D.hom = nerveMap p ≫ nerveMap T)

/-- The map from the nerve of a fibre category to the fibre it classifies. -/
def classifiedFibreMap (V : M) : nerve (p.Fiber V) ⟶ objectFibre D (T.obj V) :=
  nerveFiberToPullback p V ≫
    mapOver.fibrePushforward (P := Over.mk (nerveMap p)) Ψ hΨ (nerveMap_app_objectVertex T V)

/-- The value of the classifying map. -/
theorem classifiedFibreMap_fst (V : M) :
    classifiedFibreMap Ψ hΨ V ≫ pullback.fst _ _ =
      nerveMap Functor.Fiber.fiberInclusion ≫ Ψ := by
  simp only [classifiedFibreMap, mapOver.fibrePushforward, pullback.map, Category.assoc,
    pullback.lift_fst]
  exact pullback.lift_fst_assoc _ _ _ _

variable {V V' : M}

/-- The point of an object over `V`. -/
abbrev classifiedPoint (x : p.Fiber V) : (objectFibre D (T.obj V)) _⦋0⦌ :=
  (classifiedFibreMap Ψ hΨ V).app _ (objectVertex x)

/-- The image of the point of an object. -/
theorem fst_app_classifiedPoint (x : p.Fiber V) :
    (pullback.fst _ _ : _ ⟶ D.left).app _ (classifiedPoint Ψ hΨ x) =
      Ψ.app _ (objectVertex x.1) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (classifiedFibreMap_fst Ψ hΨ V) (op ⦋0⦌))
    (objectVertex x) :).trans
      (congrArg (Ψ.app (op ⦋0⦌)) (nerveMap_app_objectVertex Functor.Fiber.fiberInclusion x))

/-- **The functor from a fibre category** to the homotopy category of the fibre it classifies. -/
def classifiedFunctor (V : M) : p.Fiber V ⥤ FibreHo D (objectVertex (T.obj V)) :=
  nerveToHo ⋙ hoMap (classifiedFibreMap Ψ hΨ V)

variable (hp : leftFibrations (nerveMap p)) (hD : leftFibrations D.hom)
  (hfib : ∀ a, HigherCat.IsWeakEquivalence
    (mapOver.fibrePushforward (P := Over.mk (nerveMap p)) Ψ hΨ
      (rfl : (nerveMap T).app _ a = _)))

include hp in
/-- The nerve of a fibre category is a Kan complex. -/
theorem kanComplex_nerve_fiber (V : M) : SSet.KanComplex (nerve (p.Fiber V)) :=
  have := InfinityCat.kanComplex_fibre_of_leftFibration hp
    (nerveEquiv.symm V)
  HigherCat.kanComplex_of_isIso (nerveFiberToPullback p V)

include hfib in
/-- The classifying map of fibres is a weak equivalence. -/
theorem isWeakEquivalence_classifiedFibreMap (V : M) :
    HigherCat.IsWeakEquivalence (classifiedFibreMap Ψ hΨ V) := by
  refine (HigherCat.isWeakEquivalence_of_isIso _).comp ?_
  have : ∀ (b : (nerve C : SSet.{u + 1}) _⦋0⦌) (hb : (nerveMap T).app _ (objectVertex V) = b),
      HigherCat.IsWeakEquivalence
        (mapOver.fibrePushforward (P := Over.mk (nerveMap p)) Ψ hΨ hb) := by
    rintro _ rfl
    exact hfib _
  exact this _ _

include hp hD hfib

/-- **The fibre category is the homotopy category of the fibre.** -/
theorem isEquivalence_classifiedFunctor (V : M) :
    (classifiedFunctor Ψ hΨ V).IsEquivalence :=
  have := kanComplex_nerve_fiber hp V
  have := InfinityCat.kanComplex_fibre_of_leftFibration hD (objectVertex (T.obj V))
  have := isEquivalence_hoMap (isWeakEquivalence_classifiedFibreMap Ψ hΨ hfib V)
  have := isEquivalence_nerveToHo (C := p.Fiber V)
  inferInstanceAs (nerveToHo ⋙ hoMap (classifiedFibreMap Ψ hΨ V)).IsEquivalence

/-- Every component is that of an object. -/
theorem exists_π₀_mk_classifiedPoint_eq (c : SSet.π₀ (objectFibre D (T.obj V))) :
    ∃ x : p.Fiber V, SSet.π₀.mk (classifiedPoint Ψ hΨ x) = c := by
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective c
  have := InfinityCat.kanComplex_fibre_of_leftFibration hD (objectVertex (T.obj V))
  have := isEquivalence_classifiedFunctor Ψ hΨ hp hD hfib V
  exact ⟨_, π₀_mk_eq_iff_nonempty_hom.2
    ⟨((classifiedFunctor Ψ hΨ V).objObjPreimageIso (hoVertex y)).hom⟩⟩

/-- **Two objects give one component exactly when a map over the identity joins them.** -/
theorem π₀_mk_classifiedPoint_eq_iff {x x' : p.Fiber V} :
    SSet.π₀.mk (classifiedPoint Ψ hΨ x) = SSet.π₀.mk (classifiedPoint Ψ hΨ x') ↔
      Nonempty (x ⟶ x') := by
  have := InfinityCat.kanComplex_fibre_of_leftFibration hD (objectVertex (T.obj V))
  have := isEquivalence_classifiedFunctor Ψ hΨ hp hD hfib V
  rw [π₀_mk_eq_iff_nonempty_hom]
  exact ⟨fun ⟨m⟩ ↦ ⟨(classifiedFunctor Ψ hΨ V).preimage m⟩,
    fun ⟨g⟩ ↦ ⟨(classifiedFunctor Ψ hΨ V).map g⟩⟩

omit hp hD hfib

/-- **An arrow gives a transport.** -/
theorem transports_classifiedPoint {f : V ⟶ V'} {x : p.Fiber V} {x' : p.Fiber V'}
    (φ : x.1 ⟶ x'.1) [p.IsHomLift f φ] :
    Transports (arrowClass (T.map f)) (classifiedPoint Ψ hΨ x) (classifiedPoint Ψ hΨ x') := by
  refine Transports.of_edge _ (((nerve.edgeMk φ).map Ψ).ofEq
    (fst_app_classifiedPoint Ψ hΨ x).symm (fst_app_classifiedPoint Ψ hΨ x').symm) ?_
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app hΨ (op ⦋1⦌))
    (ComposableArrows.mk₁ φ) :).trans ?_
  have hf : p.map φ = eqToHom (IsHomLift.domain_eq p f φ) ≫ f ≫
      eqToHom (IsHomLift.codomain_eq p f φ).symm := IsHomLift.fac' p f φ
  refine ComposableArrows.ext₁ (congrArg T.obj x.2) (congrArg T.obj x'.2) ?_
  change T.map (p.map φ) = eqToHom _ ≫ T.map f ≫ eqToHom _
  rw [hf, T.map_comp, T.map_comp, eqToHom_map, eqToHom_map]

/-! ### Transports of morphisms -/

/-- Simplices of a fibre are told apart by their images. -/
theorem fibre_simplex_ext {X B : SSet.{u}} {q : X ⟶ B} {b : B _⦋0⦌} {m : SimplexCategoryᵒᵖ}
    {a a' : (pullback q (SSet.const (X := Δ[0]) b)).obj m}
    (h : (pullback.fst _ _ : _ ⟶ X).app _ a = (pullback.fst _ _ : _ ⟶ X).app _ a') : a = a' :=
  have : Mono (SSet.const (X := Δ[0]) b) := SSet.stdSimplex.isTerminalObj₀.mono_from _
  injective_of_mono ((pullback.fst q (SSet.const (X := Δ[0]) b)).app m) h

/-- The value at a vertex of a family of maps over a base. -/
theorem fst_app_evalTo_curry {K L X B : SSet.{u}} {e : K ⟶ B} {q : X ⟶ B} (G : K ⊗ L ⟶ X)
    (hG : G ≫ q = fst _ _ ≫ e) {v : K _⦋0⦌} {b : B _⦋0⦌} (hv : e.app _ v = b)
    {m : SimplexCategoryᵒᵖ} (l : L.obj m) :
    (pullback.fst _ _ : _ ⟶ X).app _ ((mapOver.evalTo q hv).app _
      ((mapOver.curry e q G hG).app _ l)) = G.app _ ((SSet.const (X := L) v).app _ l, l) := by
  have h : mapOver.curry e q G hG ≫ mapOver.evalTo q hv ≫ pullback.fst _ _ =
      lift (SSet.const v) (𝟙 L) ≫ G := by
    rw [mapOver.evalTo_fst, ← Category.assoc, comp_lift, SSet.comp_const, Category.comp_id]
    conv_rhs => rw [← mapOver.whiskerLeft_curry_ev e q G hG]
    rw [← Category.assoc, lift_whiskerLeft, Category.id_comp]
  have h' := ConcreteCategory.congr_hom (NatTrans.congr_app h m) l
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at h'
  exact h'

/-- An arrow over `f`, as a path in the nerve, lies over that of `f`. -/
theorem arrowPath_over {f : V ⟶ V'} {x : p.Fiber V} {x' : p.Fiber V'} (φ : x.1 ⟶ x'.1)
    [p.IsHomLift f φ] :
    SSet.yonedaEquiv.symm (nerve.edgeMk φ).edge ≫ nerveMap p =
      SSet.yonedaEquiv.symm (nerve.edgeMk f).edge := by
  refine SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans
    ((congrArg ((nerveMap p).app (op ⦋1⦌)) (Equiv.apply_symm_apply _ _)).trans
      (Eq.trans ?_ (Equiv.apply_symm_apply _ _).symm)))
  exact ComposableArrows.ext₁ x.2 x'.2 (IsHomLift.fac' p f φ)

/-- An arrow over an identity lies over a degenerate edge. -/
theorem nerveMap_app_fiberHom {U : M} {w w' : p.Fiber U} (a : w ⟶ w') :
    (nerveMap p).app (op ⦋1⦌) (nerve.edgeMk a.1).edge =
      (nerve M : SSet.{u + 1}).σ 0 (objectVertex U) := by
  have := a.2
  exact (ComposableArrows.ext₁ w.2 w'.2 (IsHomLift.fac' p (𝟙 U) a.1)).trans
    (nerve.σ₀_mk₀_eq U).symm

/-- A commutative square of an arrow and endomorphisms over identities, as a cylinder over `f`. -/
theorem exists_squareCylinder {f : V ⟶ V'} {x : p.Fiber V} {x' : p.Fiber V'} (φ : x.1 ⟶ x'.1)
    [p.IsHomLift f φ] (g : x ⟶ x) (g' : x' ⟶ x') (h : g.1 ≫ φ = φ ≫ g'.1) :
    ∃ H : Δ[1] ⊗ Δ[1] ⟶ nerve 𝔇,
      H ≫ nerveMap p = fst _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk f).edge ∧
      SSet.ι₀ ≫ H = SSet.yonedaEquiv.symm (nerve.edgeMk φ).edge ∧
      SSet.ι₁ ≫ H = SSet.yonedaEquiv.symm (nerve.edgeMk φ).edge ∧
      H.app _ ((Δ[1] : SSet.{u + 1}).σ 0 (SSet.stdSimplex.obj₀Equiv.symm 0),
          SSet.yonedaEquiv (𝟙 Δ[1])) = (nerve.edgeMk g.1).edge ∧
      H.app _ ((Δ[1] : SSet.{u + 1}).σ 0 (SSet.stdSimplex.obj₀Equiv.symm 1),
          SSet.yonedaEquiv (𝟙 Δ[1])) = (nerve.edgeMk g'.1).edge := by
  let α : Arrow.mk g.1 ⟶ Arrow.mk g'.1 := Arrow.homMk (u := φ) (v := φ) h.symm
  let S : Δ[1] ⟶ nerve (Arrow 𝔇) := SSet.yonedaEquiv.symm (nerve.edgeMk α).edge
  have hside : ∀ (F : Arrow 𝔇 ⥤ 𝔇),
      (nerveMap F).app (op ⦋1⦌) (nerve.edgeMk α).edge = (nerve.edgeMk φ).edge →
        S ≫ nerveMap F = SSet.yonedaEquiv.symm (nerve.edgeMk φ).edge := fun F e =>
    SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans
      ((congrArg ((nerveMap F).app (op ⦋1⦌)) (Equiv.apply_symm_apply _ _)).trans
        (e.trans (Equiv.apply_symm_apply _ _).symm)))
  have hleft := hside Arrow.leftFunc
    (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
  have hright := hside Arrow.rightFunc
    (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
  have hc₀ := arrowCylinder_component.{u + 1, u} S (SSet.stdSimplex.obj₀Equiv.symm 0)
  have hc₁ := arrowCylinder_component.{u + 1, u} S (SSet.stdSimplex.obj₀Equiv.symm 1)
  rw [show S.app _ (SSet.stdSimplex.obj₀Equiv.symm 0) = objectVertex (Arrow.mk g.1) from
    edge_app_zero (nerve.edgeMk α)] at hc₀
  rw [show S.app _ (SSet.stdSimplex.obj₀Equiv.symm 1) = objectVertex (Arrow.mk g'.1) from
    edge_app_one (nerve.edgeMk α)] at hc₁
  have h₀ := (ι₀_nerveArrowCylinder.{u + 1, u} S).trans hleft
  have h₁ := (ι₁_nerveArrowCylinder.{u + 1, u} S).trans hright
  refine ⟨nerveArrowCylinder.{u + 1, u} S, ?_, h₀, h₁, hc₀, hc₁⟩
  refine cylinder_hom_ext ?_ ?_ fun t ↦ ?_
  · rw [← Category.assoc, h₀, arrowPath_over (f := f) φ, SSet.ι₀_fst_assoc]
  · rw [← Category.assoc, h₁, arrowPath_over (f := f) φ, SSet.ι₁_fst_assoc]
  refine Eq.trans ?_ (SSet.σ_naturality_apply
    (SSet.yonedaEquiv.symm (nerve.edgeMk f).edge) 0 t).symm
  obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective t
  match i with
  | 0 =>
    exact ((congrArg ((nerveMap p).app (op ⦋1⦌)) hc₀).trans (nerveMap_app_fiberHom g)).trans
      (congrArg ((nerve M : SSet.{u + 1}).σ 0) (edge_app_zero (nerve.edgeMk f)).symm)
  | 1 =>
    exact ((congrArg ((nerveMap p).app (op ⦋1⦌)) hc₁).trans (nerveMap_app_fiberHom g')).trans
      (congrArg ((nerve M : SSet.{u + 1}).σ 0) (edge_app_one (nerve.edgeMk f)).symm)

/-- The image of a point or edge of the nerve of a fibre category. -/
theorem fst_app_nerveFiberToPullback (U : M) {m : SimplexCategoryᵒᵖ}
    (a : (nerve (p.Fiber U)).obj m) :
    (pullback.fst _ _ : _ ⟶ nerve 𝔇).app _ ((nerveFiberToPullback p U).app _ a) =
      (nerveMap Functor.Fiber.fiberInclusion).app _ a :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst (f := nerveMap p)
    (g := SSet.const (X := Δ[0]) (nerveEquiv.symm U)) _ _ _) m) a

/-- Commuting endomorphisms of the ends of an arrow over `f` form an edge of the maps over `f`
with the given values. -/
theorem exists_mapOver_edge {f : V ⟶ V'} {x : p.Fiber V} {x' : p.Fiber V'} (φ : x.1 ⟶ x'.1)
    [p.IsHomLift f φ] :
    ∃ ζ : (mapOver (SSet.yonedaEquiv.symm (nerve.edgeMk f).edge) (nerveMap p)) _⦋0⦌,
      (mapOver.evalTo (nerveMap p) (edge_app_zero (nerve.edgeMk f))).app _ ζ =
          (nerveFiberToPullback p V).app _ (objectVertex x) ∧
        (mapOver.evalTo (nerveMap p) (edge_app_one (nerve.edgeMk f))).app _ ζ =
          (nerveFiberToPullback p V').app _ (objectVertex x') ∧
        ∀ (g : x ⟶ x) (g' : x' ⟶ x'), g.1 ≫ φ = φ ≫ g'.1 → ∃ γ : SSet.Edge ζ ζ,
          (γ.map (mapOver.evalTo (nerveMap p) (edge_app_zero (nerve.edgeMk f)))).edge =
              ((nerve.edgeMk g).map (nerveFiberToPullback p V)).edge ∧
            (γ.map (mapOver.evalTo (nerveMap p) (edge_app_one (nerve.edgeMk f)))).edge =
              ((nerve.edgeMk g').map (nerveFiberToPullback p V')).edge := by
  let e := SSet.yonedaEquiv.symm (nerve.edgeMk f).edge
  let s : Δ[1] ⟶ nerve 𝔇 := SSet.yonedaEquiv.symm (nerve.edgeMk φ).edge
  have hs : (fst Δ[1] Δ[0] ≫ s) ≫ nerveMap p = fst _ _ ≫ e := by
    rw [Category.assoc, arrowPath_over (f := f) φ]
  let pt := mapOver.curry e (nerveMap p) (fst Δ[1] Δ[0] ≫ s) hs
  let ζ := SSet.yonedaEquiv pt
  have hζ : ∀ (v : (Δ[1] : SSet.{u + 1}) _⦋0⦌) {U : M} (hv : e.app _ v = objectVertex U)
      (w : p.Fiber U), s.app _ v = objectVertex w.1 →
      (mapOver.evalTo (nerveMap p) hv).app _ ζ =
        (nerveFiberToPullback p U).app _ (objectVertex w) := by
    intro v U hv w hw
    refine fibre_simplex_ext ((fst_app_evalTo_curry _ hs hv _).trans ?_)
    refine ((congrArg (s.app (op ⦋0⦌)) (SSet.const_app_vertex (Z := Δ[0]) v
      (SSet.stdSimplex.obj₀Equiv.symm 0))).trans hw).trans ?_
    exact ((fst_app_nerveFiberToPullback U _).trans (nerveMap_app_objectVertex _ w)).symm
  refine ⟨ζ, hζ _ _ x (edge_app_zero (nerve.edgeMk φ)), hζ _ _ x' (edge_app_one (nerve.edgeMk φ)),
    fun g g' hgg ↦ ?_⟩
  obtain ⟨H, hH, h₀, h₁, hc₀, hc₁⟩ := exists_squareCylinder (f := f) φ g g' hgg
  let C₁ := mapOver.curry e (nerveMap p) H hH
  have hend : ∀ i : Fin 2, lift (𝟙 Δ[1]) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ H = s :=
    fun i ↦ match i with
    | 0 => h₀
    | 1 => h₁
  have hvertex : ∀ i : Fin 2, SSet.const (SSet.stdSimplex.obj₀Equiv.symm i) ≫ C₁ = pt := fun i ↦ by
    refine mapOver.hom_ext _ _ ?_
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_curry_ev,
      mapOver.whiskerLeft_curry_ev, ← hend i, ← Category.assoc (fst Δ[1] Δ[0]), comp_lift,
      Category.comp_id, SSet.comp_const]
    exact congrArg (· ≫ H) (CartesianMonoidalCategory.hom_ext _ _ (by simp)
      (by rw [whiskerLeft_snd, lift_snd, SSet.comp_const]))
  let γ : SSet.Edge ζ ζ := SSet.Edge.mk (SSet.yonedaEquiv C₁)
    (by
      rw [← SSet.stdSimplex.yonedaEquiv_δ_comp]
      refine congrArg SSet.yonedaEquiv (Eq.trans (congrArg (· ≫ C₁) ?_) (hvertex 0))
      exact SSet.yonedaEquiv.injective (by ext j; fin_cases j; rfl))
    (by
      rw [← SSet.stdSimplex.yonedaEquiv_δ_comp]
      refine congrArg SSet.yonedaEquiv (Eq.trans (congrArg (· ≫ C₁) ?_) (hvertex 1))
      exact SSet.yonedaEquiv.injective (by ext j; fin_cases j; rfl))
  have hval : ∀ (v : (Δ[1] : SSet.{u + 1}) _⦋0⦌) {U : M} (hv : e.app _ v = objectVertex U)
      {w : p.Fiber U} (a : w ⟶ w),
      H.app _ ((Δ[1] : SSet.{u + 1}).σ 0 v, SSet.yonedaEquiv (𝟙 Δ[1])) =
          (nerve.edgeMk a.1).edge →
      (γ.map (mapOver.evalTo (nerveMap p) hv)).edge =
        ((nerve.edgeMk a).map (nerveFiberToPullback p U)).edge := by
    intro v U hv w a hw
    refine fibre_simplex_ext ((fst_app_evalTo_curry H hH hv (SSet.yonedaEquiv (𝟙 Δ[1]))).trans ?_)
    have hc : (SSet.const (X := Δ[1]) v).app _ (SSet.yonedaEquiv (𝟙 Δ[1])) =
        (Δ[1] : SSet.{u + 1}).σ 0 v :=
      congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ ↦ (Δ[1] : SSet.{u + 1}).map θ.op v) (Subsingleton.elim _ _)
    rw [hc]
    refine hw.trans ((fst_app_nerveFiberToPullback U _).trans ?_).symm
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact ⟨γ, hval _ _ g hc₀, hval _ _ g' hc₁⟩

include hD in
/-- **Transports of morphisms**: along an arrow `φ` over `f`, the transport takes the class of
`g` to that of `g'` when `g ≫ φ = φ ≫ g'`, up to one morphism. -/
theorem exists_hom_map_classifiedFunctor {f : V ⟶ V'} {x : p.Fiber V} {x' : p.Fiber V'}
    (φ : x.1 ⟶ x'.1) [p.IsHomLift f φ]
    {Φ : FibreHo D (objectVertex (T.obj V)) ⥤ FibreHo D (objectVertex (T.obj V'))}
    (hΦ : IsTransport (arrowClass (T.map f)) Φ) :
    ∃ θ : Φ.obj ((classifiedFunctor Ψ hΨ V).obj x) ⟶ (classifiedFunctor Ψ hΨ V').obj x',
      ∀ (g : x ⟶ x) (g' : x' ⟶ x'), g.1 ≫ φ = φ ≫ g'.1 →
        Φ.map ((classifiedFunctor Ψ hΨ V).map g) ≫ θ =
          θ ≫ (classifiedFunctor Ψ hΨ V').map g' := by
  obtain ⟨i⟩ := hΦ.isEdgeTransport hD (e := nerve.edgeMk (T.map f)) rfl
  obtain ⟨ζ, h₀, h₁, hγ⟩ := exists_mapOver_edge φ (p := p) (f := f)
  let Q := mapOver.pushforward (P := Over.mk (nerveMap p)) (F := D) Ψ hΨ
    (e := SSet.yonedaEquiv.symm (nerve.edgeMk f).edge)
    (e' := SSet.yonedaEquiv.symm (nerve.edgeMk (T.map f)).edge) (by
      refine SSet.yonedaEquiv.injective ?_
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
  have comm : ∀ (v : (Δ[1] : SSet.{u + 1}) _⦋0⦌) {U : M}
      (hv : (SSet.yonedaEquiv.symm (nerve.edgeMk f).edge).app _ v = objectVertex U)
      (hv' : (SSet.yonedaEquiv.symm (nerve.edgeMk (T.map f)).edge).app _ v =
        objectVertex (T.obj U)),
      Q ≫ mapOver.evalTo D.hom hv' = mapOver.evalTo (nerveMap p) hv ≫
        mapOver.fibrePushforward (P := Over.mk (nerveMap p)) Ψ hΨ
          (nerveMap_app_objectVertex T U) :=
    fun v U hv hv' ↦ (mapOver.evalTo_fibrePushforward (P := Over.mk (nerveMap p)) Ψ hΨ _ v hv hv'
      (nerveMap_app_objectVertex T U)).symm
  have key : ∀ (v : (Δ[1] : SSet.{u + 1}) _⦋0⦌) {U : M}
      (hv : (SSet.yonedaEquiv.symm (nerve.edgeMk f).edge).app _ v = objectVertex U)
      (hv' : (SSet.yonedaEquiv.symm (nerve.edgeMk (T.map f)).edge).app _ v =
        objectVertex (T.obj U)) {w : p.Fiber U},
      (mapOver.evalTo (nerveMap p) hv).app _ ζ =
        (nerveFiberToPullback p U).app _ (objectVertex w) →
      ∃ P : (classifiedFunctor Ψ hΨ U).obj w =
          (hoMap (mapOver.evalTo D.hom hv')).obj (hoVertex (Q.app _ ζ)),
        ∀ (a : w ⟶ w) (γ : SSet.Edge ζ ζ),
          (γ.map (mapOver.evalTo (nerveMap p) hv)).edge =
            ((nerve.edgeMk a).map (nerveFiberToPullback p U)).edge →
          (classifiedFunctor Ψ hΨ U).map a ≫ eqToHom P = eqToHom P ≫
            (hoMap (mapOver.evalTo D.hom hv')).map (edgeHom (γ.map Q)) := by
    intro v U hv hv' w hw
    let F := mapOver.fibrePushforward (P := Over.mk (nerveMap p)) Ψ hΨ
      (nerveMap_app_objectVertex T U)
    have hP : (classifiedFibreMap Ψ hΨ U).app _ (objectVertex w) =
        (mapOver.evalTo D.hom hv').app _ (Q.app _ ζ) :=
      (congrArg (F.app (op ⦋0⦌)) hw.symm).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app (comm v hv hv') (op ⦋0⦌)) ζ).symm
    refine ⟨congrArg hoVertex hP, fun a γ ha ↦ ?_⟩
    refine edgeHom_comp_eqToHom_of_edge_eq _ _ hP hP ?_
    exact (congrArg (F.app (op ⦋1⦌)) ha.symm).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (comm v hv hv') (op ⦋1⦌)) γ.edge).symm
  obtain ⟨P₀, hP₀⟩ := key _ (edge_app_zero (nerve.edgeMk f))
    (edge_app_zero (nerve.edgeMk (T.map f))) h₀
  obtain ⟨P₁, hP₁⟩ := key _ (edge_app_one (nerve.edgeMk f))
    (edge_app_one (nerve.edgeMk (T.map f))) h₁
  refine ⟨Φ.map (eqToHom P₀) ≫ i.hom.app (hoVertex (Q.app _ ζ)) ≫ eqToHom P₁.symm,
    fun g g' hgg ↦ ?_⟩
  obtain ⟨γ, hγ₀, hγ₁⟩ := hγ g g' hgg
  have n := i.hom.naturality (edgeHom (γ.map Q))
  have n' : Φ.map ((hoMap (mapOver.evalTo D.hom (edge_app_zero (nerve.edgeMk (T.map f))))).map
      (edgeHom (γ.map Q))) ≫ i.hom.app (hoVertex (Q.app _ ζ)) =
        i.hom.app (hoVertex (Q.app _ ζ)) ≫ (hoMap (mapOver.evalTo D.hom
          (edge_app_one (nerve.edgeMk (T.map f))))).map (edgeHom (γ.map Q)) := n
  have e₁ := hP₁ g' γ hγ₁
  rw [← Category.assoc, ← Φ.map_comp, hP₀ g γ hγ₀, Φ.map_comp, Category.assoc]
  refine (congrArg (Φ.map (eqToHom P₀) ≫ ·) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ eqToHom P₁.symm) n').trans (Category.assoc _ _ _)))).trans ?_
  exact (congrArg (fun m ↦ Φ.map (eqToHom P₀) ≫ i.hom.app (hoVertex (Q.app _ ζ)) ≫ m)
    (eqToHom_symm_comp_eq P₁ _ _ e₁).symm).trans
      ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm)

/-! ### Maps of classified fibrations -/

section Maps

variable {𝔇' : Type (u + 1)} [Category.{u} 𝔇'] {p' : 𝔇' ⥤ M}
  {D' : Over (nerve C : SSet.{u + 1})} (Ψ' : nerve 𝔇' ⟶ D'.left)
  (hΨ' : Ψ' ≫ D'.hom = nerveMap p' ≫ nerveMap T) (G : 𝔇 ⥤ 𝔇') (hG : G ⋙ p' = p)

/-- The functor of fibre categories of a functor over `M`. -/
abbrev fiberMapFunctor (V : M) : p.Fiber V ⥤ p'.Fiber V :=
  Functor.Fiber.inducedFunctor (F := Functor.Fiber.fiberInclusion ⋙ G)
    (hF := by rw [Functor.assoc, hG, Functor.Fiber.fiberInclusion_comp_eq_const])

include hp in
/-- **Maps of classified fibrations**: a map of left fibrations that agrees with a functor of the
classifying categories up to a homotopy over the base does so on the fibre categories. -/
theorem nonempty_iso_classifiedFunctor (hD' : leftFibrations D'.hom) (r : D ⟶ D')
    (H : nerve 𝔇 ⊗ Δ[1] ⟶ D'.left) (h₀ : SSet.ι₀ ≫ H = Ψ ≫ r.left)
    (h₁ : SSet.ι₁ ≫ H = nerveMap G ≫ Ψ')
    (hH : H ≫ D'.hom = fst _ _ ≫ nerveMap p ≫ nerveMap T) (V : M) :
    Nonempty (classifiedFunctor Ψ hΨ V ⋙ hoMap (overFibreMap r (objectVertex (T.obj V))) ≅
      fiberMapFunctor G hG V ⋙ classifiedFunctor Ψ' hΨ' V) := by
  have := kanComplex_nerve_fiber hp V
  have := InfinityCat.kanComplex_fibre_of_leftFibration hD' (objectVertex (T.obj V))
  let ι := nerveMap (Functor.Fiber.fiberInclusion : p.Fiber V ⥤ 𝔇)
  have hι : (fst (nerve (p.Fiber V)) Δ[1] ≫ ι) ≫ nerveMap p ≫ nerveMap T =
      SSet.stdSimplex.isTerminalObj₀.from _ ≫ SSet.const (objectVertex (T.obj V)) := by
    rw [Category.assoc, ← Category.assoc ι,
      show ι ≫ nerveMap p = SSet.const (objectVertex V) from
        (congrArg nerveMap Functor.Fiber.fiberInclusion_comp_eq_const).trans (nerveMap_const V),
      SSet.const_comp, nerveMap_app_objectVertex, SSet.comp_const, SSet.comp_const]
  let h : nerve (p.Fiber V) ⊗ Δ[1] ⟶ objectFibre D' (T.obj V) :=
    pullback.lift ((ι ▷ Δ[1]) ≫ H) (SSet.stdSimplex.isTerminalObj₀.from _)
      (by rw [Category.assoc, hH, whiskerRight_fst_assoc, ← Category.assoc, hι])
  have e₀ : SSet.ι₀ ≫ h = classifiedFibreMap Ψ hΨ V ≫ overFibreMap r _ := by
    refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, Category.assoc, pullback.lift_fst, SSet.ι₀_comp_assoc, h₀,
      show overFibreMap r (objectVertex (T.obj V)) ≫ pullback.fst _ _ = pullback.fst _ _ ≫ r.left
        from pullback.lift_fst _ _ _, reassoc_of% (classifiedFibreMap_fst Ψ hΨ V)]
  have e₁ : SSet.ι₁ ≫ h =
      nerveMap (fiberMapFunctor G hG V) ≫ classifiedFibreMap Ψ' hΨ' V := by
    refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, Category.assoc, pullback.lift_fst, SSet.ι₁_comp_assoc, h₁,
      classifiedFibreMap_fst, ← Category.assoc (nerveMap _)]
    rfl
  obtain ⟨i⟩ := (show AreNaturallyEquivalent _ _ from
    ⟨h, e₀, e₁, fun k ↦ InfinityCat.isInvertibleEdge_of_kanComplex _⟩).nonempty_iso_hoFunctor
  refine ⟨Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft nerveToHo
    (eqToIso (hoMap_comp _ _).symm ≪≫ i ≪≫ eqToIso (hoMap_comp _ _)) ≪≫
    (Functor.associator _ _ _).symm ≪≫ eqToIso ?_⟩
  exact congrArg (· ⋙ hoMap (classifiedFibreMap Ψ' hΨ' V)) (nerveToHo_comp_nerveMap _)

end Maps

end LanglandsSpectral

end
