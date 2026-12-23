import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.SectionLoops

/-!
# Components of a fibre product by paths at sections

For left fibrations with sections `t`, `t'` over one section `s` of the base of a fibre product
by paths, the loops at `s` give points of the fibre product.  These are the points whose legs are
in the components of `t` and `t'`, and two of them are in one component exactly when their classes
differ by the images of loops at `t` and `t'`.

## Main definitions

* `LanglandsSpectral.gluingBoundary`.

## Main results

* `LanglandsSpectral.exists_π₀_mk_legs`, `LanglandsSpectral.exists_gluingBoundary_eq`.
* `LanglandsSpectral.π₀_mk_gluingBoundary_eq_iff`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat
open HigherCat (hoMap hoVertex pathClass imageHom)
open SSet (leftFibrations overFibreMap)
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace LanglandsSpectral

section Helpers

variable {C : SSet.{u}}

/-- The map of fibres of an identity. -/
theorem pullbackFibreMap_id_left {B : SSet.{u}} (V : Over B) (b : B _⦋0⦌) :
    SSet.pullbackFibreMap (𝟙 V : V ⟶ V).left (Over.w _) (SSet.const (X := Δ[0]) b) = 𝟙 _ :=
  pullback.hom_ext (by simp [SSet.pullbackFibreMap]) (by simp [SSet.pullbackFibreMap])

variable [SSet.Quasicategory C]

/-- The image of a class under a map that is an identity. -/
theorem eqToHom_comp_imageHom_of_eq_id {γ : C ⟶ C} (hγ : γ = 𝟙 C) {a b a' b' : C _⦋0⦌}
    (m : hoVertex a ⟶ hoVertex b) (p : hoVertex a' = hoVertex (γ.app _ a))
    (q : hoVertex (γ.app _ b) = hoVertex b') (p' : hoVertex a' = hoVertex a)
    (q' : hoVertex b = hoVertex b') :
    eqToHom p ≫ imageHom γ m ≫ eqToHom q = eqToHom p' ≫ m ≫ eqToHom q' := by
  subst hγ
  obtain ⟨e, rfl⟩ := InfinityCat.TwoCells.exists_homMk_eq m
  rfl

/-- A relation between classes moved along equalities of their ends. -/
theorem eqToHom_conj_comm_iff {D : Type*} [Category D] {X Y Y' : D} (p : X = Y) (q : Y = Y')
    (L L' : Y ⟶ Y) (F : X ⟶ X) (G : Y' ⟶ Y') :
    (eqToHom p ≫ L ≫ eqToHom q) ≫ G = F ≫ (eqToHom p ≫ L' ≫ eqToHom q) ↔
      L ≫ eqToHom q ≫ G ≫ eqToHom q.symm = (eqToHom p.symm ≫ F ≫ eqToHom p) ≫ L' := by
  subst p q
  simp

/-- Conjugations by equalities cancel. -/
theorem eqToHom_conj_cancel {D : Type*} [Category D] {X X' X₁ X₂ Y Y' : D} (p : X = X')
    (p' : X' = X) (q : Y' = Y) (q' : Y = Y') (F : X ⟶ X₁) (P : X₁ ⟶ X₂) (G : X₂ ⟶ Y) :
    eqToHom p ≫ (eqToHom p' ≫ F ≫ P ≫ G ≫ eqToHom q') ≫ eqToHom q = F ≫ P ≫ G := by
  subst p q
  simp

/-- A composite followed by an inverse of its last map. -/
theorem comp_comp_comp_eq {D : Type*} [Category D] {X X₁ X₂ Y : D} {F : X ⟶ X₁} {P : X₁ ⟶ X₂}
    {G : X₂ ⟶ Y} {G' : Y ⟶ X₂} (e : G ≫ G' = 𝟙 X₂) : (F ≫ P ≫ G) ≫ G' = F ≫ P := by
  simp [e]

end Helpers

variable {B : SSet.{u}} {X U V : Over B} {f : X ⟶ V} {g : U ⟶ V} {s : Over.mk (𝟙 B) ⟶ V}
  {t : Over.mk (𝟙 B) ⟶ X} {t' : Over.mk (𝟙 B) ⟶ U} (h : t ≫ f = s) (h' : t' ≫ g = s)

/-- **The boundary**: a loop at `s` as a point of the fibre product over `t` and `t'`. -/
def gluingBoundary : pathFibreProduct s s ⟶ pathFibreProduct f g :=
  pathFibreProduct.mapTerms t t' (𝟙 V) ((Category.comp_id s).trans h.symm)
    ((Category.comp_id s).trans h'.symm)

variable {b : B _⦋0⦌}

/-- The value of a section goes to that of its image. -/
theorem overFibreMap_sectionValue {W W' : Over B} (r : W ⟶ W') {c : Over.mk (𝟙 B) ⟶ W}
    {c' : Over.mk (𝟙 B) ⟶ W'} (e : c ≫ r = c') :
    (overFibreMap r b).app _ (sectionValue c b) = sectionValue c' b := by
  have hc := pathFibreProduct.fibreMap_comm (e.trans (Category.id_comp c').symm) b
  exact (congrArg (fun m => m.app (op ⦋0⦌) (identityFibrePoint b)) hc).trans
    (congrArg ((overFibreMap c' b).app (op ⦋0⦌)) (eq_identityFibrePoint _))

/-- The first leg of a point of a fibre. -/
theorem toFibreHoPullback_fst_app
    (z : (pullback (pathFibreProduct f g).hom (SSet.const (X := Δ[0]) b)) _⦋0⦌) :
    (HigherCat.hoPullback.fst _ _).app _ ((pathFibreProduct.toFibreHoPullback f g b).app _ z) =
      (overFibreMap (pathFibreProduct.fst f g) b).app _ z := by
  have e : pathFibreProduct.toFibreHoPullback f g b ≫ HigherCat.hoPullback.fst _ _ =
      SSet.pullbackFibreMap (pathFibreProduct.fst f g).left (Over.w _) _ :=
    HigherCat.hoPullback.mk_fst ..
  exact congrArg (fun m : pullback (pathFibreProduct f g).hom (SSet.const (X := Δ[0]) b) ⟶
    pullback X.hom (SSet.const (X := Δ[0]) b) => m.app (op ⦋0⦌) z) e

/-- The second leg of a point of a fibre. -/
theorem toFibreHoPullback_snd_app
    (z : (pullback (pathFibreProduct f g).hom (SSet.const (X := Δ[0]) b)) _⦋0⦌) :
    (HigherCat.hoPullback.snd _ _).app _ ((pathFibreProduct.toFibreHoPullback f g b).app _ z) =
      (overFibreMap (pathFibreProduct.snd f g) b).app _ z := by
  have e : pathFibreProduct.toFibreHoPullback f g b ≫ HigherCat.hoPullback.snd _ _ =
      SSet.pullbackFibreMap (pathFibreProduct.snd f g).left (Over.w _) _ :=
    HigherCat.hoPullback.mk_snd ..
  exact congrArg (fun m : pullback (pathFibreProduct f g).hom (SSet.const (X := Δ[0]) b) ⟶
    pullback U.hom (SSet.const (X := Δ[0]) b) => m.app (op ⦋0⦌) z) e

variable (hV : leftFibrations V.hom)

include h h' hV in
/-- The legs of the boundary are the values of the sections. -/
theorem exists_pathClass_gluingBoundary
    (l : (pullback (pathFibreProduct s s).hom (SSet.const (X := Δ[0]) b)) _⦋0⦌) :
    ∃ (hx : (HigherCat.hoPullback.fst _ _).app _ ((pathFibreProduct.toFibreHoPullback f g b).app _
        ((overFibreMap (gluingBoundary h h') b).app _ l)) = sectionValue t b)
      (hy : (HigherCat.hoPullback.snd _ _).app _ ((pathFibreProduct.toFibreHoPullback f g b).app _
        ((overFibreMap (gluingBoundary h h') b).app _ l)) = sectionValue t' b)
      (p : hoVertex ((overFibreMap f b).app _ (sectionValue t b)) = hoVertex (sectionValue s b))
      (q : hoVertex (sectionValue s b) = hoVertex ((overFibreMap g b).app _ (sectionValue t' b))),
      pathClass _ hx hy = eqToHom p ≫ loopAtSection s l ≫ eqToHom q := by
  have := InfinityCat.kanComplex_fibre_of_leftFibration hV b
  have ha : s ≫ 𝟙 V = t ≫ f := (Category.comp_id s).trans h.symm
  have hb : s ≫ 𝟙 V = t' ≫ g := (Category.comp_id s).trans h'.symm
  have hm := congrArg (fun m => m.app (op ⦋0⦌) l)
    (pathFibreProduct.toFibreHoPullback_map _ (pathFibreProduct.mapTerms_fst t t' (𝟙 V) ha hb)
      (pathFibreProduct.mapTerms_snd ..) (pathFibreProduct.mapTerms_homotopy ..) ha hb b)
  refine ⟨?_, ?_, congrArg hoVertex (overFibreMap_sectionValue f h),
    congrArg hoVertex (overFibreMap_sectionValue g h').symm, ?_⟩
  · refine ((congrArg ((HigherCat.hoPullback.fst _ _).app _) hm).trans
      (congrArg (fun m : HigherCat.hoPullback _ _ ⟶ _ =>
          m.app (op ⦋0⦌) ((pathFibreProduct.toFibreHoPullback s s b).app _ l))
        (HigherCat.hoPullback.map_fst (SSet.pullbackFibreMap t.left (Over.w t) _)
          (SSet.pullbackFibreMap t'.left (Over.w t') _) _
          (pathFibreProduct.fibreMap_comm ha b) (pathFibreProduct.fibreMap_comm hb b)))).trans ?_
    exact congrArg ((overFibreMap t b).app (op ⦋0⦌)) (eq_identityFibrePoint _)
  · refine ((congrArg ((HigherCat.hoPullback.snd _ _).app _) hm).trans
      (congrArg (fun m : HigherCat.hoPullback _ _ ⟶ _ =>
          m.app (op ⦋0⦌) ((pathFibreProduct.toFibreHoPullback s s b).app _ l))
        (HigherCat.hoPullback.map_snd (SSet.pullbackFibreMap t.left (Over.w t) _)
          (SSet.pullbackFibreMap t'.left (Over.w t') _) _
          (pathFibreProduct.fibreMap_comm ha b) (pathFibreProduct.fibreMap_comm hb b)))).trans ?_
    exact congrArg ((overFibreMap t' b).app (op ⦋0⦌)) (eq_identityFibrePoint _)
  · refine (pathClass_eq_of_map _ _ _ (pathFibreProduct.fibreMap_comm ha b)
      (pathFibreProduct.fibreMap_comm hb b)
      (v := (pathFibreProduct.toFibreHoPullback s s b).app _ l)
      (hx := eq_identityFibrePoint _) (hy := eq_identityFibrePoint _) hm _ _ ?_ ?_).trans
      (eqToHom_comp_imageHom_of_eq_id ?_ _ _ _ _ _)
    · rw [pullbackFibreMap_id_left]
      exact congrArg hoVertex (overFibreMap_sectionValue f h)
    · rw [pullbackFibreMap_id_left]
      exact congrArg hoVertex (overFibreMap_sectionValue g h').symm
    · exact pullbackFibreMap_id_left V b

variable (hX : leftFibrations X.hom) (hU : leftFibrations U.hom)

include hX hU hV in
/-- Components of the legs with one image are the legs of a component. -/
theorem exists_π₀_mk_legs {x : (pullback X.hom (SSet.const (X := Δ[0]) b)) _⦋0⦌}
    {y : (pullback U.hom (SSet.const (X := Δ[0]) b)) _⦋0⦌}
    (e : SSet.π₀.mk ((overFibreMap f b).app _ x) = SSet.π₀.mk ((overFibreMap g b).app _ y)) :
    ∃ z, SSet.π₀.mk ((overFibreMap (pathFibreProduct.fst f g) b).app _ z) = SSet.π₀.mk x ∧
      SSet.π₀.mk ((overFibreMap (pathFibreProduct.snd f g) b).app _ z) = SSet.π₀.mk y := by
  have := InfinityCat.kanComplex_fibre_of_leftFibration hX b
  have := InfinityCat.kanComplex_fibre_of_leftFibration hU b
  have := InfinityCat.kanComplex_fibre_of_leftFibration hV b
  obtain ⟨m⟩ := π₀_mk_eq_iff_nonempty_hom.1 e
  obtain ⟨v, hx, hy, -⟩ := HigherCat.exists_pathClass_eq m
  obtain ⟨z, rfl⟩ := ((asIso (pathFibreProduct.toFibreHoPullback f g b)).app
    (op ⦋0⦌)).toEquiv.surjective v
  refine ⟨z, congrArg SSet.π₀.mk ?_, congrArg SSet.π₀.mk ?_⟩
  · exact (toFibreHoPullback_fst_app z).symm.trans hx
  · exact (toFibreHoPullback_snd_app z).symm.trans hy

include hX hU hV in
/-- A point with legs in the components of the sections is a boundary. -/
theorem exists_gluingBoundary_eq
    (z : (pullback (pathFibreProduct f g).hom (SSet.const (X := Δ[0]) b)) _⦋0⦌)
    (e₁ : SSet.π₀.mk ((overFibreMap (pathFibreProduct.fst f g) b).app _ z) =
      SSet.π₀.mk (sectionValue t b))
    (e₂ : SSet.π₀.mk ((overFibreMap (pathFibreProduct.snd f g) b).app _ z) =
      SSet.π₀.mk (sectionValue t' b)) :
    ∃ l, SSet.π₀.mk ((overFibreMap (gluingBoundary h h') b).app _ l) = SSet.π₀.mk z := by
  have := InfinityCat.kanComplex_fibre_of_leftFibration hX b
  have := InfinityCat.kanComplex_fibre_of_leftFibration hU b
  have := InfinityCat.kanComplex_fibre_of_leftFibration hV b
  let Φ := pathFibreProduct.toFibreHoPullback f g b
  have h₁ : (HigherCat.hoPullback.fst _ _).app _ (Φ.app _ z) =
      (overFibreMap (pathFibreProduct.fst f g) b).app _ z :=
    toFibreHoPullback_fst_app z
  have h₂ : (HigherCat.hoPullback.snd _ _).app _ (Φ.app _ z) =
      (overFibreMap (pathFibreProduct.snd f g) b).app _ z :=
    toFibreHoPullback_snd_app z
  obtain ⟨a⟩ := π₀_mk_eq_iff_nonempty_hom.1 e₁
  obtain ⟨a'⟩ := π₀_mk_eq_iff_nonempty_hom.1 e₂
  have := HigherCat.isIso_of_kanComplex a
  have hp : hoVertex (sectionValue s b) = hoVertex ((overFibreMap f b).app _ (sectionValue t b)) :=
    congrArg hoVertex (overFibreMap_sectionValue f h).symm
  have hq : hoVertex ((overFibreMap g b).app _ (sectionValue t' b)) =
      hoVertex (sectionValue s b) :=
    congrArg hoVertex (overFibreMap_sectionValue g h')
  obtain ⟨l, hl⟩ := exists_loopAtSection_eq s (eqToHom hp ≫ imageHom (overFibreMap f b) (inv a) ≫
    pathClass (Φ.app _ z) h₁ h₂ ≫ imageHom (overFibreMap g b) a' ≫ eqToHom hq)
  refine ⟨l, ?_⟩
  obtain ⟨hx, hy, p, q, hc⟩ := exists_pathClass_gluingBoundary h h' hV l
  rw [← (HigherCat.isWeakEquivalence_of_isIso Φ).bijective_mapπ₀.1.eq_iff, SSet.mapπ₀_mk,
    SSet.mapπ₀_mk, HigherCat.π₀_mk_eq_iff_pathClass hx hy h₁ h₂]
  have := HigherCat.isIso_of_kanComplex a'
  refine ⟨inv a, inv a', ?_⟩
  rw [hc, hl]
  refine (congrArg (· ≫ _) (eqToHom_conj_cancel p hp q hq
    (imageHom (overFibreMap f b) (inv a)) (pathClass (Φ.app _ z) h₁ h₂)
    (imageHom (overFibreMap g b) a'))).trans ?_
  exact comp_comp_comp_eq ((((hoMap (overFibreMap g b)).map_comp a' (inv a')).symm.trans
    (congrArg (hoMap (overFibreMap g b)).map (IsIso.hom_inv_id a'))).trans
      ((hoMap (overFibreMap g b)).map_id _))

include hX hU hV in
/-- **Boundaries with one component differ by loops at the sections.** -/
theorem π₀_mk_gluingBoundary_eq_iff
    {l l' : (pullback (pathFibreProduct s s).hom (SSet.const (X := Δ[0]) b)) _⦋0⦌} :
    SSet.π₀.mk ((overFibreMap (gluingBoundary h h') b).app _ l) =
        SSet.π₀.mk ((overFibreMap (gluingBoundary h h') b).app _ l') ↔
      ∃ a a', loopAtSection s l ≫ loopAtSection s ((overFibreMap (pathFibreProduct.mapTerms
          (𝟙 _) (𝟙 _) g (h'.trans (Category.id_comp s).symm)
          (h'.trans (Category.id_comp s).symm)) b).app _ a') =
        loopAtSection s ((overFibreMap (pathFibreProduct.mapTerms (𝟙 _) (𝟙 _) f
          (h.trans (Category.id_comp s).symm) (h.trans (Category.id_comp s).symm)) b).app _ a) ≫
          loopAtSection s l' := by
  have := InfinityCat.kanComplex_fibre_of_leftFibration hX b
  have := InfinityCat.kanComplex_fibre_of_leftFibration hU b
  have := InfinityCat.kanComplex_fibre_of_leftFibration hV b
  obtain ⟨hx, hy, p, q, hc⟩ := exists_pathClass_gluingBoundary h h' hV l
  obtain ⟨hx', hy', _, _, hc'⟩ := exists_pathClass_gluingBoundary h h' hV l'
  have key : ∀ a a', pathClass _ hx hy ≫ imageHom (overFibreMap g b) (loopAtSection t' a') =
      imageHom (overFibreMap f b) (loopAtSection t a) ≫ pathClass _ hx' hy' ↔
      loopAtSection s l ≫ loopAtSection s ((overFibreMap (pathFibreProduct.mapTerms
          (𝟙 _) (𝟙 _) g (h'.trans (Category.id_comp s).symm)
          (h'.trans (Category.id_comp s).symm)) b).app _ a') =
        loopAtSection s ((overFibreMap (pathFibreProduct.mapTerms (𝟙 _) (𝟙 _) f
          (h.trans (Category.id_comp s).symm) (h.trans (Category.id_comp s).symm)) b).app _ a) ≫
          loopAtSection s l' := by
    intro a a'
    obtain ⟨pf, hf⟩ := loopAtSection_mapTerms t f (h.trans (Category.id_comp s).symm) a
    obtain ⟨pg, hg⟩ := loopAtSection_mapTerms t' g (h'.trans (Category.id_comp s).symm) a'
    rw [hf, hg, hc, hc']
    exact eqToHom_conj_comm_iff p q _ _ _ _
  rw [← (HigherCat.isWeakEquivalence_of_isIso
    (pathFibreProduct.toFibreHoPullback f g b)).bijective_mapπ₀.1.eq_iff, SSet.mapπ₀_mk,
    SSet.mapπ₀_mk, HigherCat.π₀_mk_eq_iff_pathClass hx hy hx' hy']
  constructor
  · rintro ⟨α, β, e⟩
    obtain ⟨a, rfl⟩ := exists_loopAtSection_eq t α
    obtain ⟨a', rfl⟩ := exists_loopAtSection_eq t' β
    exact ⟨a, a', (key a a').1 e⟩
  · rintro ⟨a, a', e⟩
    exact ⟨_, _, (key a a').2 e⟩

end LanglandsSpectral

end
