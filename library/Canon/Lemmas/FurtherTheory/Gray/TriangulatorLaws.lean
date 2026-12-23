import Canon.Lemmas.DefectTQFT.Gray.Builder.DualRealisation
import Canon.Lemmas.FurtherTheory.Gray.DualLaws

/-!
# Realised operations satisfy the written-out laws of triangulators

Operations that are, cell by cell, those of a linear Gray category with duals satisfy the equations
of `DefectTQFT.GrayDualOperations.HasTriangulatorLaws`. With the converse of the builder, they form
a linear Gray category with duals exactly when the written-out laws hold.

## Main results

* `FurtherTheory.GrayDuals.isLinearGrayCategoryWithDuals_iff`: the equivalence.
-/

universe w v u u₀ uk

open CategoryTheory Bicategory DefectTQFT FurtherTheory.GrayRealisation
  FurtherTheory.GrayComparison DefectTQFT.GrayOperations.IsCoherent
open scoped CategoryTheory.Prod

namespace FurtherTheory.GrayDuals

/-- Duals of equal 2-cells are equal. -/
theorem mate_congr {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] (P : StrictPivotal B)
    {x x' y y' : B} (hx : x = x') (hy : y = y') {f g : x ⟶ y} {f' g' : x' ⟶ y'} (hf : HEq f f')
    (hg : HEq g g') {η : f ⟶ g} {η' : f' ⟶ g'} (h : HEq η η') :
    HEq (P.toRightDuals.mate η) (P.toRightDuals.mate η') := by
  subst hx hy; cases hf; cases hg; cases h; rfl

section Cells

variable {k : Type uk} [Field k] {O : GrayOperations.{w, v, u, u₀} k False} (R : O.Realisation)
  [hO : Fact O.IsCoherent] {a b c : O.Obj}

omit hO in
/-- The image of an identification of 1-morphisms, at equal ends. -/
theorem e₂_id {f g : O.Hom₁ a b} (e : f = g) {p q : R.G.Hom (R.e₀ a) (R.e₀ b)} (hp : R.e₁ f = p)
    (hq : R.e₁ g = q) : HEq (R.e₂ (eqToHom e : f ⟶ g))
      (eqToHom (hp.symm.trans ((congrArg R.e₁ e).trans hq))) := by
  subst e hp hq
  exact heq_of_eq (R.map_id₂ f)

/-- The image of an inverse 3-morphism. -/
theorem e₃_inv {f g : O.Hom₁ a b} {X Y : f ⟶ g} (t : X ≅ Y) {p q : R.G.Hom (R.e₀ a) (R.e₀ b)}
    (hp : R.e₁ f = p) (hq : R.e₁ g = q) {x y : p ⟶ q} (hx : HEq (R.e₂ X) x) (hy : HEq (R.e₂ Y) y)
    (s : x ≅ y) (h : HEq (R.e₃ t.hom) s.hom) : HEq (R.e₃ t.inv) s.inv := by
  subst hp hq; cases hx; cases hy
  refine heq_of_eq ?_
  have h₁ : R.e₃ t.hom ≫ R.e₃ t.inv = 𝟙 _ := by
    rw [← R.map_comp₃]
    exact (congrArg R.e₃ t.hom_inv_id).trans (R.map_id₃ X)
  rw [eq_of_heq h] at h₁
  rw [← Category.id_comp (R.e₃ t.inv), ← s.inv_hom_id, Category.assoc, h₁, Category.comp_id]

omit hO in
/-- The image of a 3-morphism composed with a 1-morphism in front. -/
theorem e₃_left {f : O.Hom₁ a b} {g g' : O.Hom₁ b c} {Y Y' : O.Hom₂ g g'} {ψ : O.Hom₃ Y Y'}
    {p : R.G.Hom (R.e₀ a) (R.e₀ b)} {q q' : R.G.Hom (R.e₀ b) (R.e₀ c)} (hp : R.e₁ f = p)
    (hq : R.e₁ g = q) (hq' : R.e₁ g' = q') {y y' : q ⟶ q'} (hY : HEq (R.e₂ Y) y)
    (hY' : HEq (R.e₂ Y') y') {β : y ⟶ y'} (hψ : HEq (R.e₃ ψ) β) :
    HEq (R.e₃ (O.box₃ (O.id₃ (O.id₂ f)) ψ)) ((R.G.comp _ _ _).map₂
      (𝟙 (𝟙 p) ×ₘ β : (𝟙 p ×ₘ y) ⟶ (𝟙 p ×ₘ y'))) := by
  subst hp hq hq'; cases hY; cases hY'; cases hψ
  exact mapLeft₃ R f ψ

omit hO in
/-- The image of a 3-morphism composed with a 1-morphism behind. -/
theorem e₃_right {f f' : O.Hom₁ a b} {g : O.Hom₁ b c} {X X' : O.Hom₂ f f'} {φ : O.Hom₃ X X'}
    {p p' : R.G.Hom (R.e₀ a) (R.e₀ b)} {q : R.G.Hom (R.e₀ b) (R.e₀ c)} (hp : R.e₁ f = p)
    (hp' : R.e₁ f' = p') (hq : R.e₁ g = q) {x x' : p ⟶ p'} (hX : HEq (R.e₂ X) x)
    (hX' : HEq (R.e₂ X') x') {α : x ⟶ x'} (hφ : HEq (R.e₃ φ) α) :
    HEq (R.e₃ (O.box₃ φ (O.id₃ (O.id₂ g)))) ((R.G.comp _ _ _).map₂
      (α ×ₘ 𝟙 (𝟙 q) : (x ×ₘ 𝟙 q) ⟶ (x' ×ₘ 𝟙 q))) := by
  subst hp hp' hq; cases hX; cases hX'; cases hφ
  exact mapRight₃ R φ g

/-- The image of a tensorator. -/
theorem e₃_tens {f f' : O.Hom₁ a b} {g g' : O.Hom₁ b c} (X : f ⟶ f') (Y : g ⟶ g')
    {p p' : R.G.Hom (R.e₀ a) (R.e₀ b)} {q q' : R.G.Hom (R.e₀ b) (R.e₀ c)} (hp : R.e₁ f = p)
    (hp' : R.e₁ f' = p') (hq : R.e₁ g = q) (hq' : R.e₁ g' = q') {x : p ⟶ p'} {y : q ⟶ q'}
    (hX : HEq (R.e₂ X) x) (hY : HEq (R.e₂ Y) y) :
    HEq (R.e₃ ((grayData O).tens X Y).hom) (R.G.tensorator x y).hom ∧
      HEq (R.e₃ ((grayData O).tens X Y).inv) (R.G.tensorator x y).inv := by
  subst hp hp' hq hq'; cases hX; cases hY
  have h : HEq (R.e₃ ((grayData O).tens X Y).hom) (R.G.tensorator (R.e₂ X) (R.e₂ Y)).hom :=
    R.map_tensorator X Y
  exact ⟨h, e₃_inv R ((grayData O).tens X Y) (R.map_comp₁ f g) (R.map_comp₁ f' g')
    (tensoratorData R X Y).1 (tensoratorData R X Y).2 _ h⟩

omit hO in
/-- Equal 3-morphisms have equal images. -/
theorem e₃_congr {f g : O.Hom₁ a b} {X X' Y Y' : O.Hom₂ f g} (hX : X = X') (hY : Y = Y')
    {φ : O.Hom₃ X Y} {φ' : O.Hom₃ X' Y'} (h : HEq φ φ') : HEq (R.e₃ φ) (R.e₃ φ') := by
  subst hX hY; cases h; rfl

/-- The image of three 3-morphisms joined by identifications, the first two of which can be joined
in the Gray category as well. -/
theorem e₃_three {f g : O.Hom₁ a b} {X S₁ T₁ S₂ T₂ T₃ Y : f ⟶ g} {e₀ : X = S₁} {φ₁ : S₁ ⟶ T₁}
    {e₁ : T₁ = S₂} {φ₂ : S₂ ⟶ T₂} {φ₃ : T₂ ⟶ T₃} {e₂ : T₃ = Y} {p q : R.G.Hom (R.e₀ a) (R.e₀ b)}
    (hp : R.e₁ f = p) (hq : R.e₁ g = q) {s₁ t₁ s₂ t₂ t₃ : p ⟶ q} (hs₁ : HEq (R.e₂ S₁) s₁)
    (ht₁ : HEq (R.e₂ T₁) t₁) (hs₂ : HEq (R.e₂ S₂) s₂) (ht₂ : HEq (R.e₂ T₂) t₂)
    (ht₃ : HEq (R.e₂ T₃) t₃) {η₁ : s₁ ⟶ t₁} {η₂ : s₂ ⟶ t₂} {η₃ : t₂ ⟶ t₃} (h₁ : HEq (R.e₃ φ₁) η₁)
    (h₂ : HEq (R.e₃ φ₂) η₂) (h₃ : HEq (R.e₃ φ₃) η₃) (h : t₁ = s₂) :
    HEq (R.e₃ (eqToHom e₀ ≫ φ₁ ≫ eqToHom e₁ ≫ φ₂ ≫ φ₃ ≫ eqToHom e₂))
      (η₁ ≫ eqToHom h ≫ η₂ ≫ η₃) := by
  subst e₀ e₁ e₂ hp hq h
  cases hs₁; cases ht₁; cases ht₂; cases ht₃; cases h₁; cases h₂; cases h₃
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  refine heq_of_eq ((R.map_comp₃ φ₁ (φ₂ ≫ φ₃)).trans ?_)
  exact congrArg (R.e₃ φ₁ ≫ ·) (R.map_comp₃ φ₂ φ₃)

/-- The image of three 3-morphisms joined by identifications that are there in the Gray category as
well. -/
theorem e₃_loop {f g : O.Hom₁ a b} {X S₁ T₁ S₂ T₂ S₃ T₃ Y : f ⟶ g} {e₀ : X = S₁} {φ₁ : S₁ ⟶ T₁}
    {e₁ : T₁ = S₂} {φ₂ : S₂ ⟶ T₂} {e₂ : T₂ = S₃} {φ₃ : S₃ ⟶ T₃} {e₃ : T₃ = Y}
    {p q : R.G.Hom (R.e₀ a) (R.e₀ b)} (hp : R.e₁ f = p) (hq : R.e₁ g = q)
    {s₁ t₁ s₂ t₂ s₃ t₃ : p ⟶ q} (hs₁ : HEq (R.e₂ S₁) s₁) (ht₁ : HEq (R.e₂ T₁) t₁)
    (hs₂ : HEq (R.e₂ S₂) s₂) (ht₂ : HEq (R.e₂ T₂) t₂) (hs₃ : HEq (R.e₂ S₃) s₃)
    (ht₃ : HEq (R.e₂ T₃) t₃) {η₁ : s₁ ⟶ t₁} {η₂ : s₂ ⟶ t₂} {η₃ : s₃ ⟶ t₃} (h₁ : HEq (R.e₃ φ₁) η₁)
    (h₂ : HEq (R.e₃ φ₂) η₂) (h₃ : HEq (R.e₃ φ₃) η₃) (h : t₁ = s₂) (h' : t₂ = s₃) :
    HEq (R.e₃ (eqToHom e₀ ≫ φ₁ ≫ eqToHom e₁ ≫ φ₂ ≫ eqToHom e₂ ≫ φ₃ ≫ eqToHom e₃))
      (η₁ ≫ eqToHom h ≫ η₂ ≫ eqToHom h' ≫ η₃) := by
  subst e₀ e₁ e₂ e₃ hp hq h h'
  cases hs₁; cases ht₁; cases ht₂; cases ht₃; cases h₁; cases h₂; cases h₃
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  refine heq_of_eq ((R.map_comp₃ φ₁ (φ₂ ≫ φ₃)).trans ?_)
  exact congrArg (R.e₃ φ₁ ≫ ·) (R.map_comp₃ φ₂ φ₃)

end Cells

variable {k : Type uk} [Field k] {O : GrayDualOperations.{w, v, u, u₀} k False}
  (R : FurtherNotions.GrayDuals.Comparison O) [hO : Fact O.toGrayOperations.IsCoherent] {a b c : O.Obj}

/-- The folds of the written-out laws. -/
noncomputable abbrev folds : (grayData O.toGrayOperations).FoldData := (hasDualLaws R).foldData

/-- The image of the opposite fold. -/
theorem e₂_ev (f : O.Hom₁ a b) : HEq (R.e₂ ((folds R).ev f))
    (R.G.ev R.duals.pivotal R.duals.sharp R.duals.fold R.duals.sharp_sharp (R.e₁ f)) := by
  have hs : ∀ {a b : O.Obj} (f : O.Hom₁ a b), R.e₁ (O.comp₁ (O.sharp f) f) =
      (R.G.comp _ _ _).obj (R.duals.sharp (R.e₁ f), R.e₁ f) := fun f =>
    e₁_comp R.toRealisation (R.map_sharp f) rfl
  have h₁ : R.e₁ (O.comp₁ f (O.sharp f)) = (R.G.comp _ _ _).obj (R.e₁ f, R.duals.sharp (R.e₁ f)) :=
    e₁_comp R.toRealisation rfl (R.map_sharp f)
  have h₂ : R.e₁ (O.comp₁ (O.sharp (O.sharp f)) (O.sharp f)) = (R.G.comp _ _ _).obj
      (R.duals.sharp (R.duals.sharp (R.e₁ f)), R.duals.sharp (R.e₁ f)) := by
    rw [hs, R.map_sharp]
  refine e₂_comp R.toRealisation h₁ h₂ (R.map_id₁ a) (e₂_id R.toRealisation _ h₁ h₂) ?_
  refine (heq_of_eq (R.map_dagger _)).trans (dual_congr R.duals rfl rfl (heq_of_eq (R.map_id₁ a))
    (heq_of_eq h₂) ((R.map_fold _).trans (fold_congr R.duals rfl rfl (heq_of_eq (R.map_sharp f)))))

/-- The image of the Z of the written-out laws. -/
theorem e₂_zorro (f : O.Hom₁ a b) : HEq (R.e₂ ((folds R).zorro f))
    (R.G.zorro R.duals.pivotal R.duals.sharp R.duals.fold R.duals.sharp_sharp (R.e₁ f)) := by
  have hs : R.e₁ (O.comp₁ (O.sharp f) f) = (R.G.comp _ _ _).obj (R.duals.sharp (R.e₁ f), R.e₁ f) :=
    e₁_comp R.toRealisation (R.map_sharp f) rfl
  have hs' : R.e₁ (O.comp₁ f (O.sharp f)) = (R.G.comp _ _ _).obj (R.e₁ f, R.duals.sharp (R.e₁ f)) :=
    e₁_comp R.toRealisation rfl (R.map_sharp f)
  have h₁ := e₁_comp R.toRealisation (Eq.refl (R.e₁ f)) (R.map_id₁ b)
  have h₂ := e₁_comp R.toRealisation (Eq.refl (R.e₁ f)) hs
  have h₃ := e₁_comp R.toRealisation hs' (Eq.refl (R.e₁ f))
  have h₄ := e₁_comp R.toRealisation (R.map_id₁ a) (Eq.refl (R.e₁ f))
  exact e₂_comp R.toRealisation h₁ h₂ h₄
    (e₂_left R.toRealisation rfl (R.map_id₁ b) hs (R.map_fold f))
    (e₂_comp R.toRealisation h₂ h₃ h₄ (e₂_id R.toRealisation _ h₂ h₃)
      (e₂_right R.toRealisation hs' (R.map_id₁ a) rfl (e₂_ev R f)))

/-- The Z-shaped 2-morphism is that of the written-out laws. -/
theorem zorro_eq (f : O.Hom₁ a b) : O.zorro f = (folds R).zorro f :=
  R.e₂.injective (eq_of_heq ((R.map_zorro f).trans (e₂_zorro R f).symm))

/-- The target of the triangulators of the Gray category. -/
abbrev straightHom (f : O.Hom₁ a b) : (R.G.comp _ _ _).obj (R.e₁ f, R.G.id _) ⟶
    (R.G.comp _ _ _).obj (R.G.id _, R.e₁ f) :=
  eqToHom ((congrArg (fun F : R.G.Hom _ _ ⥤ᵖ R.G.Hom _ _ => F.obj (R.e₁ f))
    (R.G.comp_id _ _)).trans (congrArg (fun F : R.G.Hom _ _ ⥤ᵖ R.G.Hom _ _ => F.obj (R.e₁ f))
      (R.G.id_comp _ _)).symm)

/-- The image of the straight 2-morphism of the written-out laws. -/
theorem e₂_straight (f : O.Hom₁ a b) :
    HEq (R.e₂ (GrayData.straight (G := grayData O.toGrayOperations) f)) (straightHom R f) :=
  e₂_id R.toRealisation _ (e₁_comp R.toRealisation rfl (R.map_id₁ b))
    (e₁_comp R.toRealisation (R.map_id₁ a) rfl)

include R in
/-- The straight 2-morphism is that of the written-out laws. -/
theorem straight_eq (f : O.Hom₁ a b) :
    O.straight f = GrayData.straight (G := grayData O.toGrayOperations) f := by
  refine R.e₂.injective (eq_of_heq ((R.map_straight f).trans (HEq.trans ?_ (e₂_straight R f).symm)))
  exact ((eqToHom_heq_id_dom _ _ _).trans (Pasting.id_heq
    (congrArg (fun F : R.G.Hom _ _ ⥤ᵖ R.G.Hom _ _ => F.obj (R.e₁ f)) (R.G.comp_id _ _)))).symm

/-- The triangulators are invertible. -/
theorem exists_iso (f : O.Hom₁ a b) :
    ∃ t : (folds R).zorro f ≅ GrayData.straight (G := grayData O.toGrayOperations) f,
      HEq t.hom (O.triangulator f) := by
  have h₁ := e₁_comp R.toRealisation (Eq.refl (R.e₁ f)) (R.map_id₁ b)
  have h₂ := e₁_comp R.toRealisation (R.map_id₁ a) (Eq.refl (R.e₁ f))
  have hz := R.map_zorro f
  have hs : HEq (R.e₂ (O.straight f)) (straightHom R f) := by
    rw [straight_eq R]
    exact e₂_straight R f
  have : IsIso (R.e₃ (O.triangulator f)) :=
    isIso_of_heq h₁ h₂ hz hs (R.map_triangulator f) inferInstance
  let t : @Iso (O.comp₁ f (O.id₁ b) ⟶ O.comp₁ (O.id₁ a) f) _ (O.zorro f) (O.straight f) :=
    { hom := O.triangulator f
      inv := R.e₃.symm (CategoryTheory.inv (R.e₃ (O.triangulator f)))
      hom_inv_id := R.e₃.injective (by
        refine (R.map_comp₃ _ _).trans ?_
        rw [LinearEquiv.apply_symm_apply, IsIso.hom_inv_id]
        exact (R.map_id₃ _).symm)
      inv_hom_id := R.e₃.injective (by
        refine (R.map_comp₃ _ _).trans ?_
        rw [LinearEquiv.apply_symm_apply, IsIso.inv_hom_id]
        exact (R.map_id₃ _).symm) }
  exact ⟨eqToIso (zorro_eq R f).symm ≪≫ t ≪≫ eqToIso (straight_eq R f),
    Pasting.conj_eqToHom_heq (B := O.Hom₁ a b) (zorro_eq R f).symm (O.triangulator f)
      (straight_eq R f)⟩

include R in
/-- The triangulator of an identity. -/
theorem triangulator_id (a : O.Obj) :
    HEq (O.triangulator (O.id₁ a)) (O.id₃ (O.id₂ (O.id₁ a))) := by
  have hs : HEq (O.straight (O.id₁ a)) (O.id₂ (O.id₁ a)) :=
    (heq_of_eq (straight_eq R _)).trans (GrayData.straight_heq (grayData O.toGrayOperations) _)
  have hz : HEq (O.zorro (O.id₁ a)) (O.id₂ (O.id₁ a)) :=
    (heq_of_eq ((zorro_eq R _).trans (((folds R).zorro_id a).trans (straight_eq R _).symm))).trans hs
  refine heq₃ R.toRealisation (hO.out.comp₁_id _) (hO.out.id_comp₁ _) hz hs
    ((R.map_triangulator _).trans ((triangulator_congr R.duals rfl rfl
      (heq_of_eq (R.map_id₁ a))).trans ((R.duals.triangulator_id _).trans ?_)))
  rw [R.map_id₃, R.map_id₂, R.map_id₁]

omit hO in
/-- The image of a 1-morphism followed by its reversal in front of it. -/
theorem e₁_fold (f : O.Hom₁ a b) : R.e₁ (O.comp₁ (O.sharp f) f) =
    (R.G.comp _ _ _).obj (R.duals.sharp (R.e₁ f), R.e₁ f) :=
  e₁_comp R.toRealisation (R.map_sharp f) rfl

omit hO in
/-- The image of a 1-morphism followed by its reversal. -/
theorem e₁_ev (f : O.Hom₁ a b) : R.e₁ (O.comp₁ f (O.sharp f)) =
    (R.G.comp _ _ _).obj (R.e₁ f, R.duals.sharp (R.e₁ f)) :=
  e₁_comp R.toRealisation rfl (R.map_sharp f)

/-- The image of the dual of a 3-morphism. -/
theorem e₃_mate {f g : O.Hom₁ a b} {X Y : f ⟶ g} (φ : X ⟶ Y) :
    HEq (R.e₃ (((hasDualLaws R).pivotal a b).toRightDuals.mate φ))
      ((R.duals.pivotal _ _).toRightDuals.mate (R.e₃ φ)) := by
  let P := R.duals.pivotal (R.e₀ a) (R.e₀ b)
  let ψ : O.daggerHom Y ⟶ O.daggerHom X := ((hasDualLaws R).pivotal a b).toRightDuals.mate φ
  let ψ' : P.dual (R.e₂ Y) ⟶ P.dual (R.e₂ X) :=
    eqToHom (R.map_dagger Y).symm ≫ R.e₃ ψ ≫ eqToHom (R.map_dagger X)
  have hψ : HEq (R.e₃ ψ) ψ' := (Pasting.conj_eqToHom_heq _ _ _).symm
  have hd : ∀ {f g : O.Hom₁ a b} (X : f ⟶ g), HEq (R.e₂ (O.daggerHom X))
      ((R.duals.pivotal _ _).dual (R.e₂ X)) := fun X => heq_of_eq (R.map_dagger X)
  have h : O.coevHom X ≫ O.daggerHom X ◁ φ = O.coevHom Y ≫ ψ ▷ Y :=
    (unit_comp_eq_iff ((hasDualLaws R).adjunction X) ((hasDualLaws R).adjunction Y) ψ φ).2 rfl
  have hg := heq_of_eq (R.map_id₂ g)
  refine hψ.trans (heq_of_eq ((unit_comp_eq_iff (P.adj (R.e₂ X)) (P.adj (R.e₂ Y)) ψ'
    (R.e₃ φ)).1 (eq_of_heq ?_)).symm)
  exact ((mapComp₃ R.toRealisation _ _ rfl rfl hg (heq_of_eq (e₂_dagger_comp R X))
      (e₂_comp R.toRealisation rfl rfl rfl (hd X) HEq.rfl) (R.map_coev X)
      (e₃_whiskerLeft R.toRealisation rfl rfl rfl (hd X) HEq.rfl HEq.rfl HEq.rfl)).symm.trans
    (heq_of_eq (congrArg R.e₃ h))).trans
      (mapComp₃ R.toRealisation _ _ rfl rfl hg (heq_of_eq (e₂_dagger_comp R Y))
        (e₂_comp R.toRealisation rfl rfl rfl (hd X) HEq.rfl) (R.map_coev Y)
        (e₃_whiskerRight R.toRealisation rfl rfl rfl (hd Y) (hd X) HEq.rfl hψ))

section Comp

variable (t : ∀ {a b : O.Obj} (f : O.Hom₁ a b),
    (folds R).zorro f ≅ GrayData.straight (G := grayData O.toGrayOperations) f)
  (ht : ∀ {a b : O.Obj} (f : O.Hom₁ a b), HEq (t f).hom (O.triangulator f))
include ht

/-- The images of the triangulators. -/
theorem e₃_triangulator (f : O.Hom₁ a b) :
    HEq (R.e₃ (t f).hom) (R.duals.triangulator (R.e₁ f)).hom :=
  (e₃_congr R.toRealisation (zorro_eq R f).symm (straight_eq R f).symm (ht f)).trans
    (R.map_triangulator f)

/-- The triangulator of a composite. -/
theorem triangulator_comp (f : O.Hom₁ a b) (g : O.Hom₁ b c) :
    (t (O.comp₁ f g)).hom = (folds R).compTriangulator t f g := by
  obtain ⟨h, hc⟩ := R.duals.triangulator_comp (R.e₁ f) (R.e₁ g)
  refine R.e₃.injective (eq_of_heq ((e₃_triangulator R t ht (O.comp₁ f g)).trans
    ((triangulator_congr R.duals rfl rfl (heq_of_eq (R.map_comp₁ f g))).trans (hc.trans
      (HEq.symm ?_)))))
  let S := R.toRealisation
  have kf := Eq.refl (R.e₁ f)
  have kg := Eq.refl (R.e₁ g)
  have k₁ := e₁_comp S (R.map_comp₁ f g) (R.map_id₁ c)
  have k₂ := e₁_comp S kf (e₁_comp S kg (R.map_id₁ c))
  have k₃ := e₁_comp S kf (e₁_comp S kg (e₁_fold R g))
  have u := e₁_comp S kf (e₁_ev R g)
  have u' := e₁_comp S kf (R.map_id₁ b)
  have v := e₁_comp S (R.map_id₁ b) kg
  have v' := e₁_comp S (e₁_fold R f) kg
  have k₄ := e₁_comp S u v
  have k₅ := e₁_comp S u' v'
  have k₆ := e₁_comp S (e₁_ev R f) (R.map_comp₁ f g)
  have k₇ := e₁_comp S (R.map_id₁ a) (R.map_comp₁ f g)
  have hX := e₂_left S kf (e₁_ev R g) (R.map_id₁ b) (e₂_ev R g)
  have hY := e₂_right S (R.map_id₁ b) (e₁_fold R f) kg (R.map_fold f)
  have he := e₂_id S (hO.out.comp₁_assoc f g (O.id₁ c)) k₁ k₂
  have hP := e₂_comp S k₁ k₂ k₄ he
    (e₂_comp S k₂ k₃ k₄ (e₂_left S kf (e₁_comp S kg (R.map_id₁ c)) (e₁_comp S kg (e₁_fold R g))
      (e₂_left S kg (R.map_id₁ c) (e₁_fold R g) (R.map_fold g)))
      (e₂_id S (by rw [hO.out.comp₁_assoc, hO.out.comp₁_assoc, hO.out.id_comp₁]) k₃ k₄))
  have hQ := e₂_comp S k₅ k₆ k₇
    (e₂_id S (by rw [hO.out.comp₁_id, hO.out.comp₁_assoc, hO.out.comp₁_assoc]) k₅ k₆)
    (e₂_right S (e₁_ev R f) (R.map_id₁ a) (R.map_comp₁ f g) (e₂_ev R f))
  have hs := e₂_comp S k₄ (e₁_comp S u v') k₅ (e₂_left S u v v' hY) (e₂_right S u u' v' hX)
  have ht' := e₂_comp S k₄ (e₁_comp S u' v) k₅ (e₂_right S u u' v hX) (e₂_left S u' v v' hY)
  have m := e₁_comp S kf v
  have m' := e₁_comp S u' kg
  have m'' := e₁_comp S (e₁_comp S (R.map_id₁ a) kf) kg
  have hzg := e₂_left S kf (e₁_comp S kg (R.map_id₁ c)) v (e₂_zorro R g)
  have hsg := e₂_left S kf (e₁_comp S kg (R.map_id₁ c)) v (e₂_straight R g)
  have hzf := e₂_right S u' (e₁_comp S (R.map_id₁ a) kf) kg (e₂_zorro R f)
  have hsf := e₂_right S u' (e₁_comp S (R.map_id₁ a) kf) kg (e₂_straight R f)
  have he' := e₂_id S (hO.out.comp₁_assoc f (O.id₁ b) g).symm m m'
  have he'' := e₂_id S (hO.out.comp₁_assoc (O.id₁ a) f g) m'' k₇
  have zf := e₂_comp S m' m'' k₇ hzf he''
  have sf := e₂_comp S m' m'' k₇ hsf he''
  have zf' := e₂_comp S m m' k₇ he' zf
  have sf' := e₂_comp S m m' k₇ he' sf
  have zz := e₂_comp S k₂ m k₇ hzg zf'
  have sz := e₂_comp S k₂ m k₇ hsg zf'
  have ss := e₂_comp S k₂ m k₇ hsg sf'
  refine e₃_three S k₁ k₇ ?_ ?_ (e₂_comp S k₁ k₂ k₇ he zz) (e₂_comp S k₁ k₂ k₇ he sz)
    (e₂_comp S k₁ k₂ k₇ he ss) ?_ ?_ ?_ h
  · exact (e₂_comp S k₁ k₄ k₇ hP (e₂_comp S k₄ k₅ k₇ hs hQ)).trans
      (heq_of_eq (Category.assoc _ _ _).symm)
  · exact (e₂_comp S k₁ k₄ k₇ hP (e₂_comp S k₄ k₅ k₇ ht' hQ)).trans
      (heq_of_eq (Category.assoc _ _ _).symm)
  · refine (e₃_whiskerLeft S k₁ k₄ k₇ hP (e₂_comp S k₄ k₅ k₇ hs hQ) (e₂_comp S k₄ k₅ k₇ ht' hQ)
      (e₃_whiskerRight S k₄ k₅ k₇ hs ht' hQ (e₃_tens S _ _ u u' v v' hX hY).2)).trans ?_
    exact (GrayData.FoldData.whisker_both_heq rfl rfl rfl rfl HEq.rfl).symm
  · exact e₃_whiskerLeft S k₁ k₂ k₇ he zz sz (e₃_whiskerRight S k₂ m k₇ hzg hsg zf'
      (e₃_left S kf (e₁_comp S kg (R.map_id₁ c)) v (e₂_zorro R g) (e₂_straight R g)
        (e₃_triangulator R t ht g)))
  · exact e₃_whiskerLeft S k₁ k₂ k₇ he sz ss (e₃_whiskerLeft S k₂ m k₇ hsg zf' sf'
      (e₃_whiskerLeft S m m' k₇ he' zf sf (e₃_whiskerRight S m' m'' k₇ hzf hsf he''
        (e₃_right S u' (e₁_comp S (R.map_id₁ a) kf) kg (e₂_zorro R f) (e₂_straight R f)
          (e₃_triangulator R t ht f)))))

/-- The images of the inverse triangulators. -/
theorem e₃_triangulator_inv (f : O.Hom₁ a b) :
    HEq (R.e₃ (t f).inv) (R.duals.triangulator (R.e₁ f)).inv :=
  e₃_inv R.toRealisation (t f) (e₁_comp R.toRealisation rfl (R.map_id₁ b))
    (e₁_comp R.toRealisation (R.map_id₁ a) rfl) (e₂_zorro R f) (e₂_straight R f) _
    (e₃_triangulator R t ht f)

/-- The loop at a fold is trivial. -/
theorem untwist (f : O.Hom₁ a b) : (folds R).twistLoop t f = 𝟙 ((folds R).fold f) := by
  obtain ⟨h₁, h₂, hc⟩ := R.duals.untwist (R.e₁ f)
  refine R.e₃.injective (eq_of_heq (HEq.trans ?_ ((hc.symm.trans ?_))))
  · let S := R.toRealisation
    have kf := Eq.refl (R.e₁ f)
    have ks := R.map_sharp f
    have ia := R.map_id₁ a
    have ib := R.map_id₁ b
    have s := e₁_fold R f
    have l₁ := e₁_comp S ks (e₁_comp S kf ib)
    have l₂ := e₁_comp S ks (e₁_comp S ia kf)
    have m := e₁_comp S ks (e₁_comp S (e₁_ev R f) kf)
    have n₁ := e₁_comp S (e₁_comp S ib ks) kf
    have n₂ := e₁_comp S (e₁_comp S ks ia) kf
    have e₁ := e₂_id S (congrArg (O.comp₁ (O.sharp f)) (hO.out.comp₁_id f).symm) s l₁
    have e₂ := e₂_id S (congrArg (O.comp₁ (O.sharp f)) (hO.out.id_comp₁ f)) l₂ s
    have e₃ := e₂_id S (congrArg (O.comp₁ · f) (hO.out.id_comp₁ (O.sharp f)).symm) s n₁
    have e₄ := e₂_id S (congrArg (O.comp₁ · f) (hO.out.comp₁_id (O.sharp f))) n₂ s
    have hf := R.map_fold f
    have z := e₂_left S ks (e₁_comp S kf ib) (e₁_comp S ia kf) (e₂_zorro R f)
    have y := e₂_left S ks (e₁_comp S kf ib) (e₁_comp S ia kf) (e₂_straight R f)
    have hz := e₂_comp S s l₁ s e₁ (e₂_comp S l₁ l₂ s z e₂)
    have hy := e₂_comp S s l₁ s e₁ (e₂_comp S l₁ l₂ s y e₂)
    have m₀ := e₁_comp S ib ib
    have m₁ := e₁_comp S s s
    have e₀ := e₂_id S (hO.out.id_comp₁ (O.id₁ b)).symm ib m₀
    have D := e₂_comp S m₁ m s (e₂_id S (by simp only [hO.out.comp₁_assoc]) m₁ m)
      (e₂_comp S m l₂ s (e₂_left S ks (e₁_comp S (e₁_ev R f) kf) (e₁_comp S ia kf)
        (e₂_right S (e₁_ev R f) ia kf (e₂_ev R f))) e₂)
    have r := e₂_comp S m₀ (e₁_comp S s ib) m₁ (e₂_right S ib s ib hf) (e₂_left S s ib s hf)
    have l := e₂_comp S m₀ (e₁_comp S ib s) m₁ (e₂_left S ib ib s hf) (e₂_right S ib s s hf)
    have i₁ := e₁_comp S ks ia
    have i₂ := e₁_comp S ib ks
    have zs := (e₂_zorro R (O.sharp f)).trans (zorro_congr R.duals rfl rfl (heq_of_eq ks))
    have ys := e₂_id S ((hO.out.comp₁_id (O.sharp f)).trans (hO.out.id_comp₁ _).symm) i₁ i₂
    have dz := (heq_of_eq (R.map_dagger _)).trans
      (dual_congr R.duals rfl rfl (heq_of_eq i₁) (heq_of_eq i₂) zs)
    have dy := (heq_of_eq (R.map_dagger _)).trans
      (dual_congr R.duals rfl rfl (heq_of_eq i₁) (heq_of_eq i₂) ys)
    have z' := e₂_comp S n₁ n₂ s (e₂_right S i₂ i₁ kf dz) e₄
    have y' := e₂_comp S n₁ n₂ s (e₂_right S i₂ i₁ kf dy) e₄
    refine e₃_loop S ib s (e₂_comp S ib s s hf hy) (e₂_comp S ib s s hf hz)
      (e₂_comp S ib m₀ s e₀ (e₂_comp S m₀ m₁ s r D)) (e₂_comp S ib m₀ s e₀ (e₂_comp S m₀ m₁ s l D))
      (e₂_comp S ib s s hf (e₂_comp S s n₁ s e₃ z')) (e₂_comp S ib s s hf (e₂_comp S s n₁ s e₃ y'))
      ?_ ?_ ?_ h₁ h₂
    · exact e₃_whiskerLeft S ib s s hf hy hz (e₃_whiskerLeft S s l₁ s e₁ (e₂_comp S l₁ l₂ s y e₂)
        (e₂_comp S l₁ l₂ s z e₂) (e₃_whiskerRight S l₁ l₂ s y z e₂ (e₃_left S ks (e₁_comp S kf ib)
          (e₁_comp S ia kf) (e₂_straight R f) (e₂_zorro R f) (e₃_triangulator_inv R t ht f))))
    · exact e₃_whiskerLeft S ib m₀ s e₀ (e₂_comp S m₀ m₁ s r D) (e₂_comp S m₀ m₁ s l D)
        (e₃_whiskerRight S m₀ m₁ s r l D (e₃_tens S _ _ ib s ib s hf hf).1)
    · refine e₃_whiskerLeft S ib s s hf (e₂_comp S s n₁ s e₃ z') (e₂_comp S s n₁ s e₃ y')
        (e₃_whiskerLeft S s n₁ s e₃ z' y' (e₃_whiskerRight S n₁ n₂ s (e₂_right S i₂ i₁ kf dz)
          (e₂_right S i₂ i₁ kf dy) e₄ (e₃_right S i₂ i₁ kf dz dy ((e₃_mate R _).trans ?_))))
      refine mate_congr _ i₁ i₂ ys zs ((e₃_triangulator_inv R t ht (O.sharp f)).trans ?_)
      exact congr_arg_heq (fun x => (R.duals.triangulator x).inv) ks
  · exact (mapId₃ R.toRealisation (R.map_id₁ b) (e₁_fold R f) (R.map_fold f)).symm

end Comp

/-- The triangulators of a realisation satisfy the written-out laws. -/
theorem hasTriangulatorLaws :
    GrayDualOperations.HasTriangulatorLaws (O := O) (hasDualLaws R) where
  zorro_eq := zorro_eq R
  straight_eq := straight_eq R
  exists_iso := exists_iso R
  triangulator_id := triangulator_id R
  triangulator_comp t ht _ _ _ f g := triangulator_comp R t ht f g
  untwist t ht _ _ f := untwist R t ht f

omit R hO in
/-- Operations form a linear Gray category with duals exactly when they satisfy the written-out
axioms. -/
theorem isLinearGrayCategoryWithDuals_iff : O.IsLinearGrayCategoryWithDuals ↔
    ∃ (_ : Fact O.toGrayOperations.IsCoherent) (h : O.HasDualLaws),
      GrayDualOperations.HasTriangulatorLaws h :=
  ⟨fun h =>
    let ⟨R⟩ := FurtherNotions.GrayDuals.nonempty_comparison h
    let _ : Fact O.toGrayOperations.IsCoherent := ⟨isCoherent R.toRealisation⟩
    ⟨‹_›, hasDualLaws R, hasTriangulatorLaws R⟩, fun ⟨_, _, h⟩ => h.isLinearGrayCategoryWithDuals⟩

end FurtherTheory.GrayDuals
