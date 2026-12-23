import Canon.Lemmas.HigherCat.ConnectedLegsComponents
import Canon.Lemmas.InfinityCat.PathFibreProduct.MapTerms
import Canon.Lemmas.InfinityCat.PathFibreProduct.MapOver
import Canon.Lemmas.LanglandsSpectral.LS.HomotopyTransport

/-!
# Loops at a section of a left fibration

For a section `s` of a left fibration `V` over `B` the components of the fibre of the fibre
product by paths of `s` with itself are the automorphisms of the value of `s` in the homotopy
category of the fibre of `V`.  Maps of left fibrations and transports along the base keep
composition.

## Main definitions

* `LanglandsSpectral.sectionValue`, `LanglandsSpectral.loopAtSection`.

## Main results

* `LanglandsSpectral.π₀_mk_eq_iff_loopAtSection`, `LanglandsSpectral.exists_loopAtSection_eq`.
* `LanglandsSpectral.loopAtSection_mapTerms`: naturality.
* `LanglandsSpectral.exists_hom_map_loopAtSection`: transports of loops.
* `LanglandsSpectral.loopAtSection_comp_of_transports`: transports keep composition.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat
open HigherCat (hoMap hoVertex pathClass loopAt imageHom)
open SSet (leftFibrations overFibreMap hoObj edgeClass)
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace LanglandsSpectral

variable {B : SSet.{u}} {V : Over B} (s : Over.mk (𝟙 B) ⟶ V) (b : B _⦋0⦌)

/-- The point over a vertex of the base itself. -/
def identityFibrePoint : (pullback (Over.mk (𝟙 B)).hom (SSet.const (X := Δ[0]) b)) _⦋0⦌ :=
  (exists_fibre_point (W := Over.mk (𝟙 B)) b rfl).choose

variable {b} in
/-- It is the only point. -/
theorem eq_identityFibrePoint (x : (pullback (Over.mk (𝟙 B)).hom (SSet.const (X := Δ[0]) b)) _⦋0⦌) :
    x = identityFibrePoint b :=
  fibre_point_ext ((hom_app_fst x).trans
    (exists_fibre_point (W := Over.mk (𝟙 B)) b rfl).choose_spec.symm)

/-- The value of a section in a fibre. -/
abbrev sectionValue : (pullback V.hom (SSet.const (X := Δ[0]) b)) _⦋0⦌ :=
  (overFibreMap s b).app _ (identityFibrePoint b)

variable {b}

/-- The class of a loop at a section. -/
def loopAtSection (z : (pullback (pathFibreProduct s s).hom (SSet.const (X := Δ[0]) b)) _⦋0⦌) :
    hoVertex (sectionValue s b) ⟶ hoVertex (sectionValue s b) :=
  pathClass ((pathFibreProduct.toFibreHoPullback s s b).app _ z) (x := identityFibrePoint b)
    (y := identityFibrePoint b) (eq_identityFibrePoint _) (eq_identityFibrePoint _)

/-- Every automorphism of the value is the class of a loop. -/
theorem exists_loopAtSection_eq [SSet.Quasicategory (pullback V.hom (SSet.const (X := Δ[0]) b))]
    (m : hoVertex (sectionValue s b) ⟶ hoVertex (sectionValue s b)) :
    ∃ z, loopAtSection s z = m := by
  obtain ⟨v, hx, hy, rfl⟩ := HigherCat.exists_pathClass_eq
    (a := SSet.pullbackFibreMap s.left (Over.w s) (SSet.const (X := Δ[0]) b))
    (b := SSet.pullbackFibreMap s.left (Over.w s) (SSet.const (X := Δ[0]) b))
    (x := identityFibrePoint b) (y := identityFibrePoint b) m
  obtain ⟨z, rfl⟩ := ((asIso (pathFibreProduct.toFibreHoPullback s s b)).app
    (op ⦋0⦌)).toEquiv.surjective v
  exact ⟨z, rfl⟩

/-- The identity is a left fibration. -/
theorem leftFibrations_id (B : SSet.{u}) : leftFibrations (Over.mk (𝟙 B)).hom :=
  (SSet.leftHornInclusions.{u}.rlp).id_mem B

/-- An edge of a fibre of the identity is degenerate. -/
theorem edge_identityFibrePoint (e : SSet.Edge (identityFibrePoint b) (identityFibrePoint b)) :
    e.edge =
      (pullback (Over.mk (𝟙 B)).hom (SSet.const (X := Δ[0]) b)).σ 0 (identityFibrePoint b) := by
  have : IsIso (pullback.snd (Over.mk (𝟙 B)).hom (SSet.const (X := Δ[0]) b)) :=
    inferInstanceAs (IsIso (pullback.snd (𝟙 B) _))
  refine (asIso (pullback.snd (Over.mk (𝟙 B)).hom
    (SSet.const (X := Δ[0]) b))).app (op ⦋1⦌) |>.toEquiv.injective ?_
  exact HigherCat.eq_of_point _ _

/-- The class of the image of a path is the image of its class. -/
theorem pathClass_eq_of_map {A C D A' C' D' : SSet.{u}} {a : A ⟶ C} {c : D ⟶ C} {a' : A' ⟶ C'}
    {c' : D' ⟶ C'} (α : A ⟶ A') (β : D ⟶ D') (γ : C ⟶ C') (hα : a ≫ γ = α ≫ a')
    (hβ : c ≫ γ = β ≫ c') {x : A _⦋0⦌} {y : D _⦋0⦌} {x' : A' _⦋0⦌} {y' : D' _⦋0⦌}
    {v : (HigherCat.hoPullback a c) _⦋0⦌} {w : (HigherCat.hoPullback a' c') _⦋0⦌}
    (e : w = (HigherCat.hoPullback.map α β γ hα hβ).app _ v)
    {hx : (HigherCat.hoPullback.fst a c).app _ v = x}
    {hy : (HigherCat.hoPullback.snd a c).app _ v = y}
    (hx' : (HigherCat.hoPullback.fst a' c').app _ w = x')
    (hy' : (HigherCat.hoPullback.snd a' c').app _ w = y')
    (p : hoVertex (a'.app _ x') = hoVertex (γ.app _ (a.app _ x)))
    (q : hoVertex (γ.app _ (c.app _ y)) = hoVertex (c'.app _ y')) :
    pathClass w hx' hy' = eqToHom p ≫ imageHom γ (pathClass v hx hy) ≫ eqToHom q := by
  subst e
  have ex : x' = α.app _ x := by
    rw [← hx', ← hx]
    exact congrArg (fun m => m.app (op ⦋0⦌) v) (HigherCat.hoPullback.map_fst α β γ hα hβ)
  have ey : y' = β.app _ y := by
    rw [← hy', ← hy]
    exact congrArg (fun m => m.app (op ⦋0⦌) v) (HigherCat.hoPullback.map_snd α β γ hα hβ)
  subst ex ey
  exact HigherCat.pathClass_map α β γ hα hβ hx hy hx' hy'

/-- Conjugation by an equality keeps composition. -/
theorem eqToHom_conj_comp_iff {C : Type*} [Category C] {X Y : C} (P : X = Y) (f₁ f₂ f₃ : Y ⟶ Y) :
    (eqToHom P ≫ f₃ ≫ eqToHom P.symm =
      (eqToHom P ≫ f₁ ≫ eqToHom P.symm) ≫ eqToHom P ≫ f₂ ≫ eqToHom P.symm) ↔ f₃ = f₁ ≫ f₂ := by
  subst P
  simp

/-- A natural relation between conjugations by equalities. -/
theorem map_conj_comp_eq {C D : Type*} [Category C] [Category D] (Φ : C ⥤ D) {X Y : C} {X' Y' : D}
    (P : X = Y) (Q : X' = Y') (n : Φ.obj Y ⟶ Y') (f : Y ⟶ Y) (g : Y' ⟶ Y')
    (h : Φ.map f ≫ n = n ≫ g) :
    Φ.map (eqToHom P ≫ f ≫ eqToHom P.symm) ≫ Φ.map (eqToHom P) ≫ n ≫ eqToHom Q.symm =
      (Φ.map (eqToHom P) ≫ n ≫ eqToHom Q.symm) ≫ eqToHom Q ≫ g ≫ eqToHom Q.symm := by
  subst P Q
  simpa using h

/-- **Loops with one class are in one component, and conversely.** -/
theorem π₀_mk_eq_iff_loopAtSection (hV : leftFibrations V.hom)
    {z z' : (pullback (pathFibreProduct s s).hom (SSet.const (X := Δ[0]) b)) _⦋0⦌} :
    SSet.π₀.mk z = SSet.π₀.mk z' ↔ loopAtSection s z = loopAtSection s z' := by
  have hB := leftFibrations_id B
  have := InfinityCat.kanComplex_fibre_of_leftFibration hV b
  have := InfinityCat.kanComplex_fibre_of_leftFibration hB b
  rw [← (HigherCat.isWeakEquivalence_of_isIso
    (pathFibreProduct.toFibreHoPullback s s b)).bijective_mapπ₀.1.eq_iff,
    SSet.mapπ₀_mk, SSet.mapπ₀_mk,
    HigherCat.π₀_mk_eq_iff_pathClass (x := identityFibrePoint b) (y := identityFibrePoint b)
      (x' := identityFibrePoint b) (y' := identityFibrePoint b) (eq_identityFibrePoint _)
      (eq_identityFibrePoint _) (eq_identityFibrePoint _) (eq_identityFibrePoint _)]
  have key : ∀ m : hoVertex (identityFibrePoint b) ⟶ hoVertex (identityFibrePoint b),
      m = 𝟙 _ := fun m => by
    obtain ⟨e, rfl⟩ := InfinityCat.TwoCells.exists_homMk_eq m
    exact HigherCat.edgeHom_eq_id e (edge_identityFibrePoint e)
  constructor
  · rintro ⟨α, β, h⟩
    rw [key α, key β, CategoryTheory.Functor.map_id] at h
    exact (Category.comp_id _).symm.trans (h.trans (Category.id_comp _))
  · intro h
    exact ⟨𝟙 _, 𝟙 _, by
      rw [CategoryTheory.Functor.map_id]
      exact (Category.comp_id _).trans (h.trans (Category.id_comp _).symm)⟩

/-- **Maps of left fibrations keep the classes.** -/
theorem loopAtSection_mapTerms {V' : Over B} {s' : Over.mk (𝟙 B) ⟶ V'} (r : V ⟶ V')
    (h : s ≫ r = 𝟙 _ ≫ s')
    (z : (pullback (pathFibreProduct s s).hom (SSet.const (X := Δ[0]) b)) _⦋0⦌) :
    ∃ (p : hoVertex (sectionValue s' b) = hoVertex ((overFibreMap r b).app _ (sectionValue s b))),
      loopAtSection s' ((overFibreMap (pathFibreProduct.mapTerms (𝟙 _) (𝟙 _) r h h) b).app _ z) =
        eqToHom p ≫ (hoMap (overFibreMap r b)).map (loopAtSection s z) ≫ eqToHom p.symm := by
  have hc := pathFibreProduct.fibreMap_comm h b
  have hm := pathFibreProduct.toFibreHoPullback_map _
    (pathFibreProduct.mapTerms_fst (𝟙 _) (𝟙 _) r h h)
    (pathFibreProduct.mapTerms_snd ..) (pathFibreProduct.mapTerms_homotopy ..) h h b
  have hp : (overFibreMap r b).app _ (sectionValue s b) =
      (overFibreMap s' b).app _ (identityFibrePoint b) :=
    (congrArg (fun m => m.app (op ⦋0⦌) (identityFibrePoint b)) hc).trans
      (congrArg ((overFibreMap s' b).app (op ⦋0⦌)) (eq_identityFibrePoint _))
  refine ⟨(congrArg hoVertex hp).symm, ?_⟩
  have hz := congrArg (fun m => m.app (op ⦋0⦌) z) hm
  exact pathClass_eq_of_map _ _ _ hc hc (v := (pathFibreProduct.toFibreHoPullback s s b).app _ z)
    hz _ _ _ _

variable [SSet.Quasicategory B]

/-- **Transports of loops**: the transport takes the class of a loop to that of a transport of
it, up to one morphism of the values of the section. -/
theorem exists_hom_map_loopAtSection (hV : leftFibrations V.hom) {v : B _⦋0⦌}
    {c : hoObj b ⟶ hoObj v} {Φ : FibreHo V b ⥤ FibreHo V v} (hΦ : IsTransport c Φ) :
    ∃ θ : Φ.obj (hoVertex (sectionValue s b)) ⟶ hoVertex (sectionValue s v),
      ∀ {z : (pullback (pathFibreProduct s s).hom (SSet.const (X := Δ[0]) b)) _⦋0⦌}
        {w : (pullback (pathFibreProduct s s).hom (SSet.const (X := Δ[0]) v)) _⦋0⦌},
        Transports c z w → Φ.map (loopAtSection s z) ≫ θ = θ ≫ loopAtSection s w := by
  obtain ⟨e, rfl⟩ := InfinityCat.TwoCells.exists_homMk_eq c
  obtain ⟨i⟩ := hΦ.isEdgeTransport hV (e := e) rfl
  let p := SSet.yonedaEquiv.symm e.edge
  have hB := leftFibrations_id B
  have hP := pathFibreProduct.leftFibrations_hom s s hB hB hV
  have := hV.kanComplex_mapOver p
  have := fun b => InfinityCat.kanComplex_fibre_of_leftFibration hV b
  -- the value over the edge
  obtain ⟨y, -, -⟩ := exists_mapOver_point hB e (identityFibrePoint b)
  have huniq : ∀ x : (mapOver p (Over.mk (𝟙 B)).hom) _⦋0⦌, x = y := fun x => Subtype.ext
    (((Category.comp_id _).symm.trans x.2).trans ((Category.comp_id _).symm.trans y.2).symm)
  let T := pathFibreProduct.toMapOverHoPullback s s p
  let cls (ζ : (mapOver p (pathFibreProduct s s).hom) _⦋0⦌) :=
    pathClass (T.app _ ζ) (x := y) (y := y) (huniq _) (huniq _)
  let M := mapOver.postcomp p s.left (Over.w s)
  have : ∀ {j : B _⦋0⦌} {t : (Δ[1] : SSet.{u}) _⦋0⦌} (ht : p.app _ t = j),
      ∃ (P : hoVertex (sectionValue s j) = hoVertex ((mapOver.evalTo V.hom ht).app _ (M.app _ y))),
        ∀ ζ, loopAtSection s ((mapOver.evalTo (pathFibreProduct s s).hom ht).app _ ζ) =
          eqToHom P ≫ (hoMap (mapOver.evalTo V.hom ht)).map (cls ζ) ≫ eqToHom P.symm := by
    intro j t ht
    have hc := mapOver.postcomp_evalTo _ s.left (Over.w s) ht
    have hp : (mapOver.evalTo V.hom ht).app _ (M.app _ y) = sectionValue s j :=
      (congrArg (fun m => m.app (op ⦋0⦌) y) hc).trans
        (congrArg ((overFibreMap s j).app (op ⦋0⦌)) (eq_identityFibrePoint _))
    refine ⟨(congrArg hoVertex hp).symm, fun ζ => ?_⟩
    have hz := congrArg (fun m => m.app (op ⦋0⦌) ζ)
      (pathFibreProduct.evalTo_toFibreHoPullback s s p ht)
    exact pathClass_eq_of_map _ _ _ hc hc (v := T.app _ ζ) hz.symm _ _ _ _
  obtain ⟨P₀, h₀⟩ := this (edge_app_zero e)
  obtain ⟨P₁, hP₁⟩ := this (edge_app_one e)
  refine ⟨Φ.map (eqToHom P₀) ≫ i.hom.app (hoVertex (M.app _ y)) ≫ eqToHom P₁.symm,
    fun {z w} hzw => ?_⟩
  obtain ⟨ζ, hζ, hT⟩ := exists_mapOver_point hP e z
  rw [((π₀_mk_eq_iff_loopAtSection s hV).1 hζ.symm).trans (h₀ ζ),
    ((π₀_mk_eq_iff_loopAtSection s hV).1 (hzw.π₀_mk_eq hP hT)).trans (hP₁ ζ)]
  have n : Φ.map ((hoMap (mapOver.evalTo V.hom (edge_app_zero e))).map (cls ζ)) ≫
      i.hom.app (hoVertex (M.app _ y)) =
    i.hom.app (hoVertex (M.app _ y)) ≫
      (hoMap (mapOver.evalTo V.hom (edge_app_one e))).map (cls ζ) := i.hom.naturality (cls ζ)
  exact map_conj_comp_eq Φ P₀ P₁ _ _ _ n

/-- **Transports keep composition**: if the class of `z₃` is that of `z₁` followed by that of
`z₂`, so it is for their transports. -/
theorem loopAtSection_comp_of_transports (hV : leftFibrations V.hom) {v : B _⦋0⦌}
    {c : hoObj b ⟶ hoObj v}
    {z₁ z₂ z₃ : (pullback (pathFibreProduct s s).hom (SSet.const (X := Δ[0]) b)) _⦋0⦌}
    {w₁ w₂ w₃ : (pullback (pathFibreProduct s s).hom (SSet.const (X := Δ[0]) v)) _⦋0⦌}
    (h₁ : Transports c z₁ w₁) (h₂ : Transports c z₂ w₂) (h₃ : Transports c z₃ w₃)
    (h : loopAtSection s z₃ = loopAtSection s z₁ ≫ loopAtSection s z₂) :
    loopAtSection s w₃ = loopAtSection s w₁ ≫ loopAtSection s w₂ := by
  obtain ⟨Φ, hΦ⟩ := exists_isTransport hV c
  obtain ⟨θ, hθ⟩ := exists_hom_map_loopAtSection s hV hΦ
  have := InfinityCat.kanComplex_fibre_of_leftFibration hV v
  have := isIso_hom θ
  refine (cancel_epi θ).1 ?_
  rw [← hθ h₃, h, Φ.map_comp, Category.assoc, hθ h₂, ← Category.assoc, hθ h₁, Category.assoc]

end LanglandsSpectral

end
