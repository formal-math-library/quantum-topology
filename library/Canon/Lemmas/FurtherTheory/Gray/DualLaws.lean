import Canon.Lemmas.DefectTQFT.Gray.Builder.DualLaws
import Canon.Lemmas.FurtherTheory.Gray.ZorroLaws

/-!
# Realised operations satisfy the written-out laws of duals

Operations that are, cell by cell, those of a linear Gray category with duals satisfy the equations
of `DefectTQFT.GrayDualOperations.HasDualLaws`.

## Main results

* `FurtherTheory.GrayDuals.hasDualLaws`: the equations.
-/

universe w v u u₀ uk

open CategoryTheory Bicategory DefectTQFT FurtherTheory.GrayRealisation
  FurtherTheory.GrayComparison
open scoped CategoryTheory.Prod

namespace FurtherTheory.GrayDuals

section Adjunction

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] {x y z : B}

/-- In a strict 2-category the first zigzag of an adjunction is an identification. -/
theorem left_zigzag {l : x ⟶ y} {r : y ⟶ x} (A : l ⊣ r) :
    A.unit ▷ l ≫ eqToHom (Strict.assoc l r l) ≫ l ◁ A.counit = eqToHom (by simp) := by
  have h := A.left_triangle
  simpa [leftZigzag, bicategoricalComp, Strict.associator_eqToIso, Strict.leftUnitor_eqToIso,
    Strict.rightUnitor_eqToIso] using h

/-- In a strict 2-category the second zigzag of an adjunction is an identification. -/
theorem right_zigzag {l : x ⟶ y} {r : y ⟶ x} (A : l ⊣ r) :
    r ◁ A.unit ≫ eqToHom (Strict.assoc r l r).symm ≫ A.counit ▷ r = eqToHom (by simp) := by
  have h := A.right_triangle
  simpa [rightZigzag, bicategoricalComp, Strict.associator_eqToIso, Strict.leftUnitor_eqToIso,
    Strict.rightUnitor_eqToIso] using h

/-- In a strictly pivotal 2-category the coevaluation of a composite is nested. -/
theorem unit_comp_heq (P : StrictPivotal B) (f : x ⟶ y) (g : y ⟶ z) :
    HEq (P.adj (f ≫ g)).unit
      ((P.adj g).unit ≫ eqToHom (by simp) ≫ P.dual g ◁ (P.adj f).unit ▷ g) := by
  have h : (conjugateEquiv (P.adj (f ≫ g)) ((P.adj g).comp (P.adj f))).symm (𝟙 _) =
      eqToHom (P.dual_comp f g).symm := congrArg Iso.hom (P.dualCompIso_eq f g)
  rw [← unit_comp_eq_iff, whiskerLeft_id, Category.comp_id] at h
  rw [h, eqToHom_whiskerRight]
  exact (comp_eqToHom_heq _ _).trans
    (GrayDualOperations.HasDualLaws.comp_unit_heq (P.adj g) (P.adj f))

/-- In a strictly pivotal 2-category the coevaluation of an identity is an identity. -/
theorem unit_id_heq (P : StrictPivotal B) (x : B) : HEq (P.adj (𝟙 x)).unit (𝟙 (𝟙 x)) := by
  have h : (conjugateEquiv (P.adj (𝟙 x)) (Adjunction.id x)).symm (𝟙 _) =
      eqToHom (P.dual_id x).symm := congrArg Iso.hom (P.dualIdIso_eq x)
  rw [← unit_comp_eq_iff, whiskerLeft_id, eqToHom_whiskerRight] at h
  refine (heq_of_eq ((Category.comp_id _).symm.trans h)).trans ((comp_eqToHom_heq _ _).trans ?_)
  show HEq (ρ_ (𝟙 x)).inv _
  rw [Strict.rightUnitor_eqToIso]
  exact eqToHom_heq_id_dom _ _ (Strict.comp_id (𝟙 x)).symm

end Adjunction

section Cells

variable {k : Type uk} [Field k] {O : GrayOperations.{w, v, u, u₀} k False} (R : O.Realisation)
  [hO : Fact O.IsCoherent] {a b c : O.Obj} {f g h : O.Hom₁ a b}

omit hO in
/-- The image of an identification of 1-morphisms is one. -/
theorem e₂_eqToHom (e : f = g) : R.e₂ (eqToHom e : f ⟶ g) = eqToHom (congrArg R.e₁ e) := by
  subst e
  exact R.map_id₂ f

/-- The image of an identification of 2-morphisms is one. -/
theorem e₃_eqToHom {X Y : f ⟶ g} (e : X = Y) :
    R.e₃ (eqToHom e : X ⟶ Y) = eqToHom (congrArg R.e₂ e) := by
  subst e
  exact R.map_id₃ X

/-- The image of a 3-morphism does not depend on identifications of its ends. -/
theorem e₃_conj {X X' Y Y' : f ⟶ g} (e : X' = X) (φ : X ⟶ Y) (e' : Y = Y') :
    HEq (R.e₃ (eqToHom e ≫ φ ≫ eqToHom e')) (R.e₃ φ) := by
  subst e e'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

variable {p q r : R.G.Hom (R.e₀ a) (R.e₀ b)} (hp : R.e₁ f = p) (hq : R.e₁ g = q) (hr : R.e₁ h = r)

include hp hq in
/-- The image of two 3-morphisms joined by an identification. -/
theorem e₃_join {X Y Y' W : f ⟶ g} {φ : X ⟶ Y} {e : Y = Y'} {ψ : Y' ⟶ W} {x y y' z : p ⟶ q}
    (hx : HEq (R.e₂ X) x) (hy : HEq (R.e₂ Y) y) (hy' : HEq (R.e₂ Y') y') (hz : HEq (R.e₂ W) z)
    {α : x ⟶ y} {β : y' ⟶ z} (hα : HEq (R.e₃ φ) α) (hβ : HEq (R.e₃ ψ) β) (e' : y = y') :
    HEq (R.e₃ (φ ≫ eqToHom e ≫ ψ)) (α ≫ eqToHom e' ≫ β) := by
  subst e hp hq e'
  cases hx; cases hy; cases hz; cases hα; cases hβ
  simp only [eqToHom_refl, Category.id_comp]
  exact heq_of_eq (R.map_comp₃ φ ψ)

include hp hq hr

omit hO in
/-- The image of a horizontal composite. -/
theorem e₂_comp {X : f ⟶ g} {Y : g ⟶ h} {x : p ⟶ q} {y : q ⟶ r} (hx : HEq (R.e₂ X) x)
    (hy : HEq (R.e₂ Y) y) : HEq (R.e₂ (X ≫ Y)) (x ≫ y) :=
  (heq_of_eq (R.map_comp₂ X Y)).trans (Pasting.comp_heq hp hq hr hx hy)

/-- The image of a left whiskering. -/
theorem e₃_whiskerLeft {X : f ⟶ g} {Y Y' : g ⟶ h} {φ : Y ⟶ Y'} {x : p ⟶ q} {y y' : q ⟶ r}
    (hx : HEq (R.e₂ X) x) (hy : HEq (R.e₂ Y) y) (hy' : HEq (R.e₂ Y') y') {α : y ⟶ y'}
    (hα : HEq (R.e₃ φ) α) : HEq (R.e₃ (X ◁ φ)) (x ◁ α) :=
  (mapWhiskerLeft R X φ).trans (Pasting.whiskerLeft_heq hp hq hr hx hy hy' hα)

/-- The image of a right whiskering. -/
theorem e₃_whiskerRight {X X' : f ⟶ g} {Y : g ⟶ h} {φ : X ⟶ X'} {x x' : p ⟶ q} {y : q ⟶ r}
    (hx : HEq (R.e₂ X) x) (hx' : HEq (R.e₂ X') x') (hy : HEq (R.e₂ Y) y) {α : x ⟶ x'}
    (hα : HEq (R.e₃ φ) α) : HEq (R.e₃ (φ ▷ Y)) (α ▷ y) :=
  (mapWhiskerRight R φ Y).trans (Pasting.whiskerRight_heq hp hq hr hx hx' hα hy)

end Cells

section Products

variable {k : Type uk} [Field k] {O : GrayOperations.{w, v, u, u₀} k False} (R : O.Realisation)
  {a b c : O.Obj} {f f' : O.Hom₁ a b} {g g' : O.Hom₁ b c} {p p' : R.G.Hom (R.e₀ a) (R.e₀ b)}
  {q q' : R.G.Hom (R.e₀ b) (R.e₀ c)}

/-- The image of a composite of 1-morphisms. -/
theorem e₁_comp (hp : R.e₁ f = p) (hq : R.e₁ g = q) :
    R.e₁ (O.comp₁ f g) = (R.G.comp _ _ _).obj (p, q) := by
  rw [R.map_comp₁, hp, hq]

/-- The image of a 2-morphism composed with a 1-morphism in front. -/
theorem e₂_left (hp : R.e₁ f = p) (hq : R.e₁ g = q) (hq' : R.e₁ g' = q') {Y : O.Hom₂ g g'}
    {y : q ⟶ q'} (hY : HEq (R.e₂ Y) y) :
    HEq (R.e₂ (O.box₂ (O.id₂ f) Y)) ((R.G.comp _ _ _).map (𝟙 p ×ₘ y)) := by
  subst hp hq hq'; cases hY
  exact mapLeft R f Y

/-- The image of a 2-morphism composed with a 1-morphism behind. -/
theorem e₂_right (hp : R.e₁ f = p) (hp' : R.e₁ f' = p') (hq : R.e₁ g = q) {X : O.Hom₂ f f'}
    {x : p ⟶ p'} (hX : HEq (R.e₂ X) x) :
    HEq (R.e₂ (O.box₂ X (O.id₂ g))) ((R.G.comp _ _ _).map (x ×ₘ 𝟙 q)) := by
  subst hp hp' hq; cases hX
  exact mapRight R X g

end Products

variable {k : Type uk} [Field k] {O : GrayDualOperations.{w, v, u, u₀} k False}
  (R : FurtherNotions.GrayDuals.Comparison O) [hO : Fact O.toGrayOperations.IsCoherent] {a b c : O.Obj}
  {f g h : O.Hom₁ a b}

omit hO in
/-- The image of the source of the evaluation. -/
theorem e₂_comp_dagger (X : f ⟶ g) :
    R.e₂ (X ≫ O.daggerHom X) = R.e₂ X ≫ (R.duals.pivotal _ _).dual (R.e₂ X) :=
  (R.map_comp₂ X (O.dagger X)).trans (congrArg (R.e₂ X ≫ ·) (R.map_dagger X))

omit hO in
/-- The image of the target of the coevaluation. -/
theorem e₂_dagger_comp (X : f ⟶ g) :
    R.e₂ (O.daggerHom X ≫ X) = (R.duals.pivotal _ _).dual (R.e₂ X) ≫ R.e₂ X :=
  (R.map_comp₂ (O.dagger X) X).trans (congrArg (· ≫ R.e₂ X) (R.map_dagger X))

include R

/-- The first zigzag of the evaluation and the coevaluation. -/
theorem zigzag_dagger (X : f ⟶ g) :
    O.coevHom X ▷ O.daggerHom X ≫ eqToHom (Strict.assoc _ _ _) ≫
      O.daggerHom X ◁ O.evHom X = eqToHom (by simp) := by
  refine R.e₃.injective (eq_of_heq ?_)
  have hd : HEq (R.e₂ (O.daggerHom X)) ((R.duals.pivotal _ _).dual (R.e₂ X)) :=
    heq_of_eq (R.map_dagger X)
  have h₁ := heq_of_eq (e₂_comp_dagger R X)
  have h₂ := heq_of_eq (e₂_dagger_comp R X)
  have hf := heq_of_eq (R.map_id₂ f)
  have hg := heq_of_eq (R.map_id₂ g)
  refine (e₃_join R.toRealisation rfl rfl (e₂_comp R.toRealisation rfl rfl rfl hg hd)
    (e₂_comp R.toRealisation rfl rfl rfl h₂ hd) (e₂_comp R.toRealisation rfl rfl rfl hd h₁)
    (e₂_comp R.toRealisation rfl rfl rfl hd hf)
    (e₃_whiskerRight R.toRealisation rfl rfl rfl hg h₂ hd (R.map_coev X))
    (e₃_whiskerLeft R.toRealisation rfl rfl rfl hd h₁ hf (R.map_ev X))
    (Strict.assoc _ _ _)).trans ((heq_of_eq (left_zigzag _)).trans ?_)
  refine HEq.trans ?_ (heq_of_eq (e₃_eqToHom R.toRealisation _)).symm
  exact Pasting.eqToHom_heq rfl rfl _ _ (e₂_comp R.toRealisation rfl rfl rfl hg hd).symm

/-- The second zigzag of the evaluation and the coevaluation. -/
theorem zigzag (X : f ⟶ g) :
    X ◁ O.coevHom X ≫ eqToHom (Strict.assoc _ _ _).symm ≫ O.evHom X ▷ X = eqToHom (by simp) := by
  refine R.e₃.injective (eq_of_heq ?_)
  have h₁ := heq_of_eq (e₂_comp_dagger R X)
  have h₂ := heq_of_eq (e₂_dagger_comp R X)
  have hf := heq_of_eq (R.map_id₂ f)
  have hg := heq_of_eq (R.map_id₂ g)
  refine (e₃_join R.toRealisation rfl rfl (e₂_comp R.toRealisation rfl rfl rfl HEq.rfl hg)
    (e₂_comp R.toRealisation rfl rfl rfl HEq.rfl h₂)
    (e₂_comp R.toRealisation rfl rfl rfl h₁ HEq.rfl)
    (e₂_comp R.toRealisation rfl rfl rfl hf HEq.rfl)
    (e₃_whiskerLeft R.toRealisation rfl rfl rfl HEq.rfl hg h₂ (R.map_coev X))
    (e₃_whiskerRight R.toRealisation rfl rfl rfl h₁ hf HEq.rfl (R.map_ev X))
    (Strict.assoc _ _ _).symm).trans ((heq_of_eq (right_zigzag _)).trans ?_)
  refine HEq.trans ?_ (heq_of_eq (e₃_eqToHom R.toRealisation _)).symm
  exact Pasting.eqToHom_heq rfl rfl _ _ (e₂_comp R.toRealisation rfl rfl rfl HEq.rfl hg).symm

omit hO in
/-- The dagger of an identity. -/
theorem dagger_id (f : O.Hom₁ a b) : O.dagger (O.id₂ f) = O.id₂ f :=
  R.e₂.injective (by rw [R.map_dagger, R.map_id₂, (R.duals.pivotal _ _).dual_id])

omit hO in
/-- The dagger of a composite. -/
theorem dagger_comp (X : f ⟶ g) (Y : g ⟶ h) :
    O.daggerHom (X ≫ Y) = O.daggerHom Y ≫ O.daggerHom X := by
  refine R.e₂.injective ((R.map_dagger _).trans (Eq.trans ?_ (R.map_comp₂ _ _).symm))
  rw [R.map_dagger, R.map_dagger, ← (R.duals.pivotal _ _).dual_comp]
  exact congrArg _ (R.map_comp₂ X Y)

omit hO in
/-- The dagger is an involution. -/
theorem dagger_dagger (X : f ⟶ g) : O.daggerHom (O.daggerHom X) = X :=
  R.e₂.injective (by rw [R.map_dagger, R.map_dagger, (R.duals.pivotal _ _).dual_dual])

/-- The coevaluation of an identity. -/
theorem coev_id (f : O.Hom₁ a b) : HEq (O.coev (O.id₂ f)) (O.id₃ (O.id₂ f)) := by
  refine heq₃ R.toRealisation rfl rfl HEq.rfl (heq_of_eq ?_) ?_
  · rw [dagger_id R]
    exact hO.out.id_comp₂ _
  · refine (R.map_coev _).trans ((congr_arg_heq (fun x => ((R.duals.pivotal _ _).adj x).unit)
      (R.map_id₂ f)).trans ((unit_id_heq _ _).trans ?_))
    rw [R.map_id₃, R.map_id₂]

/-- The coevaluation of a composite. -/
theorem coev_comp (X : f ⟶ g) (Y : g ⟶ h) :
    HEq (O.coevHom (X ≫ Y))
      (O.coevHom Y ≫ eqToHom (by simp) ≫ O.daggerHom Y ◁ O.coevHom X ▷ Y) := by
  have hd : HEq (R.e₂ (O.daggerHom Y)) ((R.duals.pivotal _ _).dual (R.e₂ Y)) :=
    heq_of_eq (R.map_dagger Y)
  have hX := heq_of_eq (e₂_dagger_comp R X)
  have hY := heq_of_eq (e₂_dagger_comp R Y)
  have hg := heq_of_eq (R.map_id₂ g)
  have hh := heq_of_eq (R.map_id₂ h)
  have hXY := e₂_comp R.toRealisation rfl rfl rfl hX (HEq.refl (R.e₂ Y))
  have hgY := e₂_comp R.toRealisation rfl rfl rfl hg (HEq.refl (R.e₂ Y))
  refine heq₃ R.toRealisation rfl rfl HEq.rfl (heq_of_eq ?_) ((R.map_coev _).trans
    ((congr_arg_heq (fun x => ((R.duals.pivotal _ _).adj x).unit) (R.map_comp₂ X Y)).trans
      ((unit_comp_heq _ _ _).trans (e₃_join R.toRealisation rfl rfl hh hY
        (e₂_comp R.toRealisation rfl rfl rfl hd hgY) (e₂_comp R.toRealisation rfl rfl rfl hd hXY)
        (R.map_coev Y) (e₃_whiskerLeft R.toRealisation rfl rfl rfl hd hgY hXY
          (e₃_whiskerRight R.toRealisation rfl rfl rfl hg hX HEq.rfl (R.map_coev X))) _).symm)))
  rw [dagger_comp R, Category.assoc, Category.assoc]

/-- Every 3-morphism slides through the coevaluations as its mate, and so does the mate. -/
theorem slide {X Y : f ⟶ g} (φ : X ⟶ Y) :
    ∃ ψ : O.daggerHom Y ⟶ O.daggerHom X,
      O.coevHom X ≫ O.daggerHom X ◁ φ = O.coevHom Y ≫ ψ ▷ Y ∧
      O.coevHom (O.daggerHom Y) ≫ O.daggerHom (O.daggerHom Y) ◁ ψ =
        O.coevHom (O.daggerHom X) ≫ (eqToHom (dagger_dagger R X) ≫ φ ≫
          eqToHom (dagger_dagger R Y).symm) ▷ O.daggerHom X := by
  let P := R.duals.pivotal (R.e₀ a) (R.e₀ b)
  let m : P.dual (R.e₂ Y) ⟶ P.dual (R.e₂ X) := P.toRightDuals.mate (R.e₃ φ)
  let ψ : O.daggerHom Y ⟶ O.daggerHom X :=
    R.e₃.symm (eqToHom (R.map_dagger Y) ≫ m ≫ eqToHom (R.map_dagger X).symm)
  have hψ : HEq (R.e₃ ψ) m := (heq_of_eq (R.e₃.apply_symm_apply _)).trans
    (Pasting.conj_eqToHom_heq _ _ _)
  have hd : ∀ {f g : O.Hom₁ a b} (X : f ⟶ g), HEq (R.e₂ (O.daggerHom X))
      ((R.duals.pivotal _ _).dual (R.e₂ X)) := fun X => heq_of_eq (R.map_dagger X)
  have hf := heq_of_eq (R.map_id₂ f)
  have hg := heq_of_eq (R.map_id₂ g)
  refine ⟨ψ, R.e₃.injective (eq_of_heq ?_), R.e₃.injective (eq_of_heq ?_)⟩
  · refine (mapComp₃ R.toRealisation _ _ rfl rfl hg (heq_of_eq (e₂_dagger_comp R X))
      (e₂_comp R.toRealisation rfl rfl rfl (hd X) HEq.rfl) (R.map_coev X)
      (e₃_whiskerLeft R.toRealisation rfl rfl rfl (hd X) HEq.rfl HEq.rfl HEq.rfl)).trans
      ((heq_of_eq ((unit_comp_eq_iff (P.adj (R.e₂ X)) (P.adj (R.e₂ Y)) m (R.e₃ φ)).2 rfl)).trans
      (mapComp₃ R.toRealisation _ _ rfl rfl hg (heq_of_eq (e₂_dagger_comp R Y))
        (e₂_comp R.toRealisation rfl rfl rfl (hd X) HEq.rfl) (R.map_coev Y)
        (e₃_whiskerRight R.toRealisation rfl rfl rfl (hd Y) (hd X) HEq.rfl hψ)).symm)
  · have h : P.toRightDuals.mate m = _ := P.mate_mate (R.e₃ φ)
    have hdd : ∀ X : f ⟶ g, HEq (R.e₂ (O.daggerHom (O.daggerHom X))) (P.dual (P.dual (R.e₂ X))) :=
      fun X => (hd _).trans (heq_of_eq (congrArg P.dual (R.map_dagger X)))
    have hu : ∀ X : f ⟶ g, HEq (R.e₃ (O.coevHom (O.daggerHom X))) (P.adj (P.dual (R.e₂ X))).unit :=
      fun X => (R.map_coev _).trans (congr_arg_heq (fun x => (P.adj x).unit) (R.map_dagger X))
    refine (mapComp₃ R.toRealisation _ _ rfl rfl hf
      (e₂_comp R.toRealisation rfl rfl rfl (hdd Y) (hd Y))
      (e₂_comp R.toRealisation rfl rfl rfl (hdd Y) (hd X)) (hu Y)
      (e₃_whiskerLeft R.toRealisation rfl rfl rfl (hdd Y) (hd Y) (hd X) hψ)).trans
      ((heq_of_eq ((unit_comp_eq_iff (P.adj (P.dual (R.e₂ Y))) (P.adj (P.dual (R.e₂ X)))
        (P.toRightDuals.mate m) m).2 rfl)).trans
      (mapComp₃ R.toRealisation _ _ rfl rfl hf
        (e₂_comp R.toRealisation rfl rfl rfl (hdd X) (hd X))
        (e₂_comp R.toRealisation rfl rfl rfl (hdd Y) (hd X)) (hu X)
        (e₃_whiskerRight R.toRealisation rfl rfl rfl (hdd X) (hdd Y) (hd X) ?_)).symm)
    rw [h]
    exact (e₃_conj R.toRealisation _ φ _).trans (Pasting.conj_eqToHom_heq _ _ _).symm

omit hO in
/-- Whiskering with a 1-morphism behind commutes with the dagger. -/
theorem dagger_rmapHom {f f' : O.Hom₁ a b} (X : f ⟶ f') (g : O.Hom₁ b c) :
    O.daggerHom (O.rmapHom X g) = O.rmapHom (O.daggerHom X) g := by
  refine R.e₂.injective (eq_of_heq ((heq_of_eq (R.map_dagger _)).trans
    ((dual_congr R.duals rfl rfl (heq_of_eq (R.map_comp₁ f g)) (heq_of_eq (R.map_comp₁ f' g))
      (mapRight R.toRealisation X g)).trans (HEq.trans ?_
        (mapRight R.toRealisation (O.dagger X) g).symm))))
  rw [R.map_dagger]
  exact heq_of_eq (R.duals.compRight_pivotal _ (R.e₁ g) (R.e₂ X)).symm

omit hO in
/-- Whiskering with a 1-morphism in front commutes with the dagger. -/
theorem dagger_lmapHom (f : O.Hom₁ a b) {g g' : O.Hom₁ b c} (Y : g ⟶ g') :
    O.daggerHom (O.lmapHom f Y) = O.lmapHom f (O.daggerHom Y) := by
  refine R.e₂.injective (eq_of_heq ((heq_of_eq (R.map_dagger _)).trans
    ((dual_congr R.duals rfl rfl (heq_of_eq (R.map_comp₁ f g)) (heq_of_eq (R.map_comp₁ f g'))
      (mapLeft R.toRealisation f Y)).trans (HEq.trans ?_
        (mapLeft R.toRealisation f (O.dagger Y)).symm))))
  rw [R.map_dagger]
  exact heq_of_eq (R.duals.compLeft_pivotal _ (R.e₁ f) (R.e₂ Y)).symm

omit hO in
/-- The reversal of 1-morphisms is an involution. -/
theorem sharp_sharp (f : O.Hom₁ a b) : O.sharp (O.sharp f) = f :=
  R.e₁.injective (by rw [R.map_sharp, R.map_sharp, R.duals.sharp_sharp])

omit hO in
/-- The reversal of an identity. -/
theorem sharp_id (a : O.Obj) : O.sharp (O.id₁ a) = O.id₁ a :=
  R.e₁.injective (by rw [R.map_sharp, R.map_id₁, R.duals.sharp_id])

omit hO in
/-- The reversal of a composite. -/
theorem sharp_comp (f : O.Hom₁ a b) (g : O.Hom₁ b c) :
    O.sharp (O.comp₁ f g) = O.comp₁ (O.sharp g) (O.sharp f) :=
  R.e₁.injective (by
    rw [R.map_sharp, R.map_comp₁, R.map_comp₁, R.duals.sharp_comp, R.map_sharp, R.map_sharp])

/-- The fold of an identity. -/
theorem fold_id (a : O.Obj) : HEq (O.fold (O.id₁ a)) (O.id₂ (O.id₁ a)) := by
  refine heq₂ R.toRealisation rfl ?_ ((R.map_fold _).trans
    ((fold_congr R.duals rfl rfl (heq_of_eq (R.map_id₁ a))).trans
      ((R.duals.fold_id _).trans ?_)))
  · rw [sharp_id R]
    exact hO.out.id_comp₁ _
  · rw [R.map_id₂, R.map_id₁]

/-- The fold of a composite is that of the second factor, with that of the first inside. -/
theorem fold_comp (f : O.Hom₁ a b) (g : O.Hom₁ b c) :
    HEq (O.foldHom (O.comp₁ f g))
      (O.foldHom g ≫ eqToHom (congrArg (O.comp₁ (O.sharp g)) (hO.out.id_comp₁ g).symm) ≫
        O.lmapHom (O.sharp g) (O.rmapHom (O.foldHom f) g)) := by
  have hs : ∀ {a b : O.Obj} (f : O.Hom₁ a b), R.e₁ (O.comp₁ (O.sharp f) f) =
      (R.G.comp _ _ _).obj (R.duals.sharp (R.e₁ f), R.e₁ f) := fun f =>
    e₁_comp R.toRealisation (R.map_sharp f) rfl
  have h₁ := e₁_comp R.toRealisation (R.map_id₁ b) (Eq.refl (R.e₁ g))
  have h₂ := e₁_comp R.toRealisation (hs f) (Eq.refl (R.e₁ g))
  have h₃ := e₁_comp R.toRealisation (R.map_sharp g) h₁
  have h₄ := e₁_comp R.toRealisation (R.map_sharp g) h₂
  refine heq₂ R.toRealisation rfl ?_ ((R.map_fold _).trans
    ((fold_congr R.duals rfl rfl (heq_of_eq (R.map_comp₁ f g))).trans
      ((R.duals.fold_comp _ _).trans (HEq.symm ?_))))
  · rw [sharp_comp R, hO.out.comp₁_assoc, hO.out.comp₁_assoc]
  · exact e₂_comp R.toRealisation (R.map_id₁ c) (hs g) h₄ (R.map_fold g)
      (e₂_comp R.toRealisation (hs g) h₃ h₄ ((heq_of_eq (e₂_eqToHom R.toRealisation _)).trans
        (GrayData.eqToHom_heq_eqToHom (hs g) h₃ _ _)) (e₂_left R.toRealisation (R.map_sharp g) h₁ h₂
          (e₂_right R.toRealisation (R.map_id₁ b) (hs f) rfl (R.map_fold f))))

/-- The dual operations of a realisation satisfy the written-out laws. -/
theorem hasDualLaws : O.HasDualLaws where
  dagger_id := dagger_id R
  dagger_comp := dagger_comp R
  dagger_dagger := dagger_dagger R
  dagger_rmapHom := dagger_rmapHom R
  dagger_lmapHom := dagger_lmapHom R
  zigzag_dagger := zigzag_dagger R
  zigzag := zigzag R
  coev_id := coev_id R
  coev_comp := coev_comp R
  slide := slide R
  sharp_sharp := sharp_sharp R
  sharp_id := sharp_id R
  fold_id := fold_id R
  sharp_comp := sharp_comp R
  fold_comp := fold_comp R

end FurtherTheory.GrayDuals
