import Canon.Lemmas.InfinityCat.NerveLeftFibration
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.DeformationCategory

/-!
# Functoriality of the deformations of an object

A category cofibred in groupoids over algebras has deformations of an object cofibred in groupoids
over modules.  A functor over algebras that takes `A` to `A'` takes deformations to deformations,
and a homotopy of maps to the points of a prestack that is stationary at `A` makes this compatible
with the maps of deformations of points.

## Main definitions

* `LanglandsSpectral.ObjectDeformation.mapFunctor`: deformations along a functor.

## Main results

* `LanglandsSpectral.ObjectDeformation.leftFibrations_nerveMap_forget`.
* `LanglandsSpectral.ObjectDeformation.exists_classify_homotopy`.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  DerivedGeometry
open DerivedGeometry.Prestack (deformations)

namespace LanglandsSpectral.ObjectDeformation

variable {k : Type u} [CommRing k] {K : CommAlgCat.{u} k} {B : Type (u + 1)} [Category.{u} B]
  {r : B ⥤ CommAlgCat.{u} k} {A : B}

/-- The algebra of the object of a deformation. -/
theorem obj_algebra (x : ObjectDeformation K r A) :
    r.obj x.obj = (squareZeroOfModule K).obj x.module :=
  @IsHomLift.domain_eq _ _ _ _ r _ _ _ _ ((squareZeroFst K).app x.module) x.hom x.isHomLift

/-- The algebras along the arrow of a deformation. -/
theorem map_hom_eq (x : ObjectDeformation K r A) (hA : r.obj A = K) :
    r.map x.hom = eqToHom (obj_algebra x) ≫ (squareZeroFst K).app x.module ≫ eqToHom hA.symm :=
  @IsHomLift.fac' _ _ _ _ r _ _ _ _ ((squareZeroFst K).app x.module) x.hom x.isHomLift

/-- **Deformations are cofibred in groupoids over modules** when the objects are over algebras. -/
theorem leftFibrations_nerveMap_forget (hA : r.obj A = K)
    (hlift : ∀ (a : B) {S : CommAlgCat.{u} k} (f : r.obj a ⟶ S),
      ∃ (b : B) (φ : a ⟶ b), r.IsHomLift f φ)
    (hfac : ∀ {a b : B} (φ : a ⟶ b) ⦃c : B⦄ (g : a ⟶ c) (w : r.obj b ⟶ r.obj c),
      r.map φ ≫ w = r.map g → ∃! χ : b ⟶ c, r.map χ = w ∧ φ ≫ χ = g) :
    SSet.leftFibrations (nerveMap (forget K r A)) := by
  refine InfinityCat.leftFibrations_nerveMap_of_existsUnique _ (fun x S f => ?_)
    fun {x y} φ z g w hw => ?_
  · change x.module ⟶ S at f
    obtain ⟨b, φ, hφ⟩ := hlift x.obj (eqToHom (obj_algebra x) ≫ (squareZeroOfModule K).map f)
    have hb : r.obj b = (squareZeroOfModule K).obj S :=
      IsHomLift.codomain_eq r (eqToHom (obj_algebra x) ≫ (squareZeroOfModule K).map f) φ
    have hmap : r.map φ =
        eqToHom (obj_algebra x) ≫ (squareZeroOfModule K).map f ≫ eqToHom hb.symm := by
      simpa using IsHomLift.fac' r (eqToHom (obj_algebra x) ≫ (squareZeroOfModule K).map f) φ
    obtain ⟨h, ⟨hh, hφh⟩, -⟩ := hfac φ x.hom
      (eqToHom hb ≫ (squareZeroFst K).app S ≫ eqToHom hA.symm) (by
        rw [map_hom_eq x hA, hmap]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        rw [reassoc_of% ((squareZeroFst K).naturality f)]
        simp)
    let y : ObjectDeformation K r A := ⟨S, b, h, IsHomLift.of_fac' _ _ _ hb hA hh⟩
    refine ⟨y, ⟨f, φ, IsHomLift.of_fac' _ _ _ (obj_algebra x) hb hmap, hφh⟩, ?_⟩
    exact IsHomLift.of_fac' _ _ _ rfl rfl
      ((Category.comp_id _).symm.trans (Category.id_comp _).symm)
  · have hz := obj_algebra z
    have hy := obj_algebra y
    have hx := obj_algebra x
    have hφ : r.map φ.map = eqToHom hx ≫ (squareZeroOfModule K).map φ.linear ≫ eqToHom hy.symm :=
      @IsHomLift.fac' _ _ _ _ r _ _ _ _ ((squareZeroOfModule K).map φ.linear) φ.map φ.isHomLift
    have hg : r.map g.map = eqToHom hx ≫ (squareZeroOfModule K).map g.linear ≫ eqToHom hz.symm :=
      @IsHomLift.fac' _ _ _ _ r _ _ _ _ ((squareZeroOfModule K).map g.linear) g.map g.isHomLift
    change y.module ⟶ z.module at w
    replace hw : φ.linear ≫ w = g.linear := hw
    obtain ⟨χ, ⟨hχ, hφχ⟩, huniq⟩ := hfac φ.map g.map
      (eqToHom hy ≫ (squareZeroOfModule K).map w ≫ eqToHom hz.symm) (by
        rw [hφ, hg, ← hw, Functor.map_comp]
        simp)
    have hc : χ ≫ z.hom = y.hom := by
      refine (hfac φ.map x.hom (r.map y.hom) (by rw [← Functor.map_comp, φ.comm])).unique
        ⟨?_, by rw [reassoc_of% hφχ, g.comm]⟩ ⟨rfl, φ.comm⟩
      rw [Functor.map_comp, hχ, map_hom_eq z hA, map_hom_eq y hA]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [reassoc_of% ((squareZeroFst K).naturality w)]
      simp
    refine ⟨⟨w, χ, IsHomLift.of_fac' _ _ _ hy hz hχ, hc⟩, ⟨rfl, hom_ext hw hφχ⟩, ?_⟩
    rintro ψ ⟨h₁, h₂⟩
    refine hom_ext h₁ (huniq _ ⟨?_, congrArg Hom.map h₂⟩)
    rw [@IsHomLift.fac' _ _ _ _ r _ _ _ _ ((squareZeroOfModule K).map ψ.linear) ψ.map ψ.isHomLift]
    exact congrArg (fun v => eqToHom hy ≫ (squareZeroOfModule K).map v ≫ eqToHom hz.symm) h₁

variable {B' : Type (u + 1)} [Category.{u} B'] {r' : B' ⥤ CommAlgCat.{u} k} {A' : B'} (L : B ⥤ B')
  (hL : L ⋙ r' = r) (hLA : L.obj A = A')

include hL in
/-- A functor over algebras keeps the algebra of an arrow. -/
theorem isHomLift_map {a b : B} {R S : CommAlgCat.{u} k} (f : R ⟶ S) (φ : a ⟶ b)
    [r.IsHomLift f φ] : r'.IsHomLift f (L.map φ) := by
  subst hL
  exact IsHomLift.of_fac' _ _ _ (IsHomLift.domain_eq (L ⋙ r') f φ)
    (IsHomLift.codomain_eq (L ⋙ r') f φ) (IsHomLift.fac' (L ⋙ r') f φ)

variable (K)

/-- **Deformations along a functor over algebras.** -/
@[simps]
def mapFunctor : ObjectDeformation K r A ⥤ ObjectDeformation K r' A' where
  obj x :=
    { module := x.module
      obj := L.obj x.obj
      hom := L.map x.hom ≫ eqToHom hLA
      isHomLift := by
        have := x.isHomLift
        have := isHomLift_map L hL ((squareZeroFst K).app x.module) x.hom
        infer_instance }
  map f :=
    { linear := f.linear
      map := L.map f.map
      isHomLift := by
        have := f.isHomLift
        exact isHomLift_map L hL ((squareZeroOfModule K).map f.linear) f.map
      comm := by rw [← Category.assoc, ← L.map_comp, f.comm] }
  map_id _ := hom_ext rfl (L.map_id _)
  map_comp _ _ := hom_ext rfl (L.map_comp _ _)

/-- The modules are kept. -/
theorem mapFunctor_forget : mapFunctor K L hL hLA ⋙ forget K r' A' = forget K r A :=
  rfl

/-- The arrows are carried by the functor. -/
theorem mapFunctor_toBase :
    nerveMap (mapFunctor K L hL hLA) ▷ (Δ[1] : SSet.{u + 1}) ≫
        InfinityCat.nerveHomotopy (toBase K r' A') =
      InfinityCat.nerveHomotopy (toBase K r A) ≫ nerveMap L := by
  rw [InfinityCat.nerveMap_whiskerRight_nerveHomotopy, InfinityCat.nerveHomotopy_whiskerRight]
  subst hLA
  exact InfinityCat.nerveHomotopy_congr rfl
    (CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => by simp) fun x => by simp; exact HEq.rfl

variable {K} {Y Y' : Prestack k} {g : (nerve B : SSet.{u + 1}) ⟶ Y.points}
  {g' : (nerve B' : SSet.{u + 1}) ⟶ Y'.points}
  (hg : g ≫ Y.proj = nerveMap (r ⋙ Functor.const SimplexCategoryᵒᵖ) ≫
    animatedAlgebras.ofSimplicialAlgebraFunctor k)
  (hg' : g' ≫ Y'.proj = nerveMap (r' ⋙ Functor.const SimplexCategoryᵒᵖ) ≫
    animatedAlgebras.ofSimplicialAlgebraFunctor k)
  {σ : Y.points _⦋0⦌} (hσ : g.app (op ⦋0⦌) (nerveEquiv.symm A) = σ)
  {σ' : Y'.points _⦋0⦌} (hσ' : g'.app (op ⦋0⦌) (nerveEquiv.symm A') = σ')
  (m : Y.obj ⟶ Y'.obj) (hm : m.left.app _ σ = σ')
  (H : nerve B ⊗ (Δ[1] : SSet.{u + 1}) ⟶ Y'.points) (h₀ : SSet.ι₀ ≫ H = g ≫ m.left)
  (h₁ : SSet.ι₁ ≫ H = nerveMap L ≫ g')
  (hH : H ≫ Y'.proj = fst _ _ ≫ nerveMap (r ⋙ Functor.const SimplexCategoryᵒᵖ) ≫
    animatedAlgebras.ofSimplicialAlgebraFunctor k)
  (hstat : lift (SSet.const (nerveEquiv.symm A)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ H = SSet.const σ')

variable (K r A) in
/-- The arrows of deformations moved along a homotopy, as paths. -/
abbrev movedEdges : (nerve (ObjectDeformation K r A) : SSet.{u + 1}) ⊗ Δ[1] ⟶
    (ihom (Δ[1] : SSet.{u + 1})).obj Y'.points :=
  MonoidalClosed.curry (lift (lift (snd _ _ ≫ fst _ _) (fst _ _)) (snd _ _ ≫ snd _ _) ≫
    InfinityCat.nerveHomotopy (toBase K r A) ▷ Δ[1] ≫ H)

include hH in
/-- The moved paths lie over the augmentations. -/
theorem movedEdges_proj (hA : r.obj A = K) :
    movedEdges K r A H ≫ (ihom (Δ[1] : SSet.{u + 1})).map Y'.proj =
      (fst _ _ ≫ nerveMap (forget K r A) ≫ nerveMap (Functor.const SimplexCategoryᵒᵖ)) ≫
        augmentations K := by
  have h := classifyEdges_proj K r A (g := 𝟙 _ ≫ nerveMap (r ⋙ Functor.const SimplexCategoryᵒᵖ) ≫
    animatedAlgebras.ofSimplicialAlgebraFunctor k) (Y := Prestack.point k)
    ((Category.comp_id _).trans (Category.id_comp _)) hA
  rw [classifyEdges, ← MonoidalClosed.curry_natural_right] at h
  rw [Category.assoc, ← h, ← MonoidalClosed.curry_natural_left, movedEdges,
    ← MonoidalClosed.curry_natural_right]
  refine congrArg MonoidalClosed.curry ?_
  simp only [Category.assoc, hH, whiskerRight_fst_assoc, Category.id_comp]
  rw [lift_fst_assoc]
  erw [Category.comp_id]
  rw [← Category.assoc (_ ◁ fst _ _) (β_ _ _).hom]
  refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> simp

include hstat in
/-- The moved paths end at the point. -/
theorem movedEdges_end :
    movedEdges K r A H ≫ evalAt Y'.points (stdSimplex.obj₀Equiv.symm (Fin.last 1)) =
      SSet.const σ' := by
  rw [SSet.evalAt, ← Category.assoc, comp_lift, comp_const, Category.comp_id,
    ← Category.id_comp (movedEdges K r A H), ← comp_const (𝟙 _) (stdSimplex.obj₀Equiv.symm _),
    ← lift_whiskerLeft, Category.assoc, movedEdges]
  erw [MonoidalClosed.whiskerLeft_curry_ihom_ev_app]
  have h' : lift (const (stdSimplex.obj₀Equiv.symm (Fin.last 1)))
      (𝟙 ((nerve (ObjectDeformation K r A) : SSet.{u + 1}) ⊗ Δ[1])) ≫
        lift (lift (snd _ _ ≫ fst _ _) (fst _ _)) (snd _ _ ≫ snd _ _) =
      (ι₁ : (nerve (ObjectDeformation K r A) : SSet.{u + 1}) ⟶ _) ▷ Δ[1] := by
    ext n x <;> rfl
  rw [comp_const, reassoc_of% h', ← comp_whiskerRight_assoc, InfinityCat.ι₁_nerveHomotopy,
    InfinityCat.nerveMap_const]
  have h'' : (SSet.const (X := (nerve (ObjectDeformation K r A) : SSet.{u + 1}))
      (Y := (nerve B : SSet.{u + 1})) (nerveEquiv.symm A)) ▷ (Δ[1] : SSet.{u + 1}) =
      snd _ _ ≫ lift (SSet.const (nerveEquiv.symm A)) (𝟙 _) := by
    ext n x <;> rfl
  refine (congrArg (· ≫ H) h'').trans ((Category.assoc _ _ _).trans ?_)
  rw [hstat]
  exact SSet.comp_const _ _

include hH h₀ h₁ hstat in
/-- **The maps of deformations follow the functor**, up to a homotopy over simplicial modules. -/
theorem exists_classify_homotopy (hA : r.obj A = K) (hA' : r'.obj A' = K) :
    ∃ h : (nerve (ObjectDeformation K r A) : SSet.{u + 1}) ⊗ Δ[1] ⟶
        (deformationsOver K Y' σ').left,
      SSet.ι₀ ≫ h = classify K r A hg hσ hA ≫ (deformationsMap (K := K) m hm).left ∧
        SSet.ι₁ ≫ h = nerveMap (mapFunctor K L hL hLA) ≫ classify K r' A' hg' hσ' hA' ∧
        h ≫ (deformationsOver K Y' σ').hom =
          fst _ _ ≫ nerveMap (forget K r A) ≫ nerveMap (Functor.const SimplexCategoryᵒᵖ) := by
  let l := pullback.lift (movedEdges K r A H) _ (movedEdges_proj H hH hA)
  have hl : Subcomplex.range l ≤ deformations K Y' σ' := by
    rintro n _ ⟨z, rfl⟩
    refine ⟨(SimplexCategory.isTerminalZero.from _).op, ?_⟩
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app
      ((pullback.lift_fst_assoc _ _ (movedEdges_proj H hH hA) _).trans
        (movedEdges_end H hstat)) n) z).symm
  have hι : ∀ {Z : SSet.{u + 1}} (f : Z ⟶ (nerve (ObjectDeformation K r A) : SSet.{u + 1}) ⊗ Δ[1]),
      (f ≫ Subcomplex.lift l hl) ≫ (deformations K Y' σ').ι = f ≫ l := fun f => by
    rw [Category.assoc, Subcomplex.lift_ι]
  refine ⟨Subcomplex.lift l hl, (cancel_mono (deformations K Y' σ').ι).1 ?_,
    (cancel_mono (deformations K Y' σ').ι).1 ?_,
    (Subcomplex.lift_ι_assoc _ _ _).trans (pullback.lift_snd _ _ _)⟩
  · rw [hι, Category.assoc, deformationsMap_ι]
    refine pullback.hom_ext ?_ ?_
    · simp only [Category.assoc, l, pullback.lift_fst, augmentedEdgesMap]
      rw [reassoc_of% classify_fst, movedEdges, classifyEdges, ← MonoidalClosed.curry_natural_left,
        ← MonoidalClosed.curry_natural_right, Category.assoc, Category.assoc, ← h₀]
      refine congrArg MonoidalClosed.curry ?_
      simp only [← Category.assoc]
      refine congrArg (· ≫ H) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> simp
      exact congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))
    · simp only [Category.assoc, l, pullback.lift_snd, augmentedEdgesMap, Category.comp_id]
      rw [ι₀_fst_assoc]
      exact (classify_comp K r A hg hσ hA).symm
  · rw [hι, Category.assoc]
    refine pullback.hom_ext ?_ ?_
    · simp only [Category.assoc, l, pullback.lift_fst]
      rw [classify_fst, movedEdges, classifyEdges, ← MonoidalClosed.curry_natural_left,
        ← MonoidalClosed.curry_natural_left]
      refine congrArg MonoidalClosed.curry ?_
      rw [BraidedCategory.braiding_naturality_right_assoc,
        reassoc_of% (mapFunctor_toBase K L hL hLA), ← h₁]
      simp only [← Category.assoc]
      refine congrArg (· ≫ H) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> simp
      exact congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))
    · simp only [Category.assoc, l, pullback.lift_snd]
      rw [ι₁_fst_assoc]
      exact (congrArg (nerveMap (mapFunctor K L hL hLA) ≫ ·)
        (classify_comp K r' A' hg' hσ' hA')).symm

end LanglandsSpectral.ObjectDeformation

end
