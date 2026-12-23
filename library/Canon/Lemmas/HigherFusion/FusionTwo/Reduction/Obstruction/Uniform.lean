/-
The two sides of the pentagon as module modifications.
-/
import Canon.HigherFusion.FusionTwo.EndPentagonator
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Obstruction.Detection
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Obstruction.ModuleData

/-!
# The defect of the pentagon is constant

The two sides of the pentagon of a weak action by module 2-functors are components of module
modifications, so their ratio, a scalar at an object with simple identity, is the same scalar at
every object.

* `HigherFusion.Reduction.ModuleMergeData.leftIso`,
  `HigherFusion.Reduction.ModuleMergeData.rightIso`: the two module modifications.
* `HigherFusion.Reduction.ModuleMergeData.exists_defect`: the pentagon holds up to scalars.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace HigherFusion.Reduction

open ModuleTwoFunctor

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {A : ModuleTwoCategory MC M}

/-- The image of an invertible module modification under a module 2-functor. -/
def postIso {F F' : ModuleTwoFunctor A A} {θ θ' : F ⟶ F'} (Γ : θ ≅ θ')
    (G : ModuleTwoFunctor A A) : postTransformation θ G ≅ postTransformation θ' G where
  hom := postModification Γ.hom G
  inv := postModification Γ.inv G
  hom_inv_id := Subtype.ext (Pseudofunctor.StrongTrans.homCategory.ext fun m ↦ by
    change G.map₂ (Γ.hom.1.as.app m) ≫ G.map₂ (Γ.inv.1.as.app m) = 𝟙 _
    rw [← PrelaxFunctor.map₂_comp]
    exact (congrArg (fun Δ ↦ G.map₂ (Δ.1.as.app m)) Γ.hom_inv_id).trans (G.map₂_id _))
  inv_hom_id := Subtype.ext (Pseudofunctor.StrongTrans.homCategory.ext fun m ↦ by
    change G.map₂ (Γ.inv.1.as.app m) ≫ G.map₂ (Γ.hom.1.as.app m) = 𝟙 _
    rw [← PrelaxFunctor.map₂_comp]
    exact (congrArg (fun Δ ↦ G.map₂ (Δ.1.as.app m)) Γ.inv_hom_id).trans (G.map₂_id _))

/-- The restriction of an invertible module modification along a module 2-functor. -/
def preIso (F : ModuleTwoFunctor A A) {G G' : ModuleTwoFunctor A A} {θ θ' : G ⟶ G'}
    (Γ : θ ≅ θ') : preTransformation F θ ≅ preTransformation F θ' where
  hom := preModification F Γ.hom
  inv := preModification F Γ.inv
  hom_inv_id := Subtype.ext (Pseudofunctor.StrongTrans.homCategory.ext fun m ↦
    congrArg (fun Δ ↦ Δ.1.as.app (F.obj m)) Γ.hom_inv_id)
  inv_hom_id := Subtype.ext (Pseudofunctor.StrongTrans.homCategory.ext fun m ↦
    congrArg (fun Δ ↦ Δ.1.as.app (F.obj m)) Γ.inv_hom_id)

/-- The pentagon of the associativity transformations, written with images. -/
def pentagonIso (E F G H : ModuleTwoFunctor A A) :
    postTransformation
          (assocTransformation E F G : (E.comp F).comp G ⟶ E.comp (F.comp G)) H ≫
        (assocTransformation E (F.comp G) H :
          (E.comp (F.comp G)).comp H ⟶ E.comp ((F.comp G).comp H)) ≫
        preTransformation E
          (assocTransformation F G H : (F.comp G).comp H ⟶ F.comp (G.comp H)) ≅
      (assocTransformation (E.comp F) G H :
          ((E.comp F).comp G).comp H ⟶ (E.comp F).comp (G.comp H)) ≫
        (assocTransformation E F (G.comp H) :
          (E.comp F).comp (G.comp H) ⟶ E.comp (F.comp (G.comp H))) :=
  whiskerRightIso
      ((ρ_ _).symm ≪≫ whiskerLeftIso _ (preWhiskerIdIso (E.comp (F.comp G)) H).symm) _ ≪≫
    whiskerLeftIso _ (whiskerLeftIso _
      ((λ_ _).symm ≪≫ whiskerRightIso (postWhiskerIdIso E ((F.comp G).comp H)).symm _)) ≪≫
    ModuleTwoFunctor.isoMk _ (pentagon_mem E F G H)

/-- The coherence behind the component of the first side. -/
theorem left_coherence {B : Type u₂} [Bicategory.{w₂, v₂} B] {o o₁ o₂ o₃ o₄ o₅ n : B}
    {x : o ⟶ o₁} {y : o₁ ⟶ o₂} {z : o₂ ⟶ n} {u : o₁ ⟶ o₃} {v : o₃ ⟶ n}
    {u' : o ⟶ o₄} {x' : o₄ ⟶ o₃} {v' : o₄ ⟶ o₅} {w' : o₅ ⟶ n}
    (ψ : y ≫ z ⟶ 𝟙 o₁ ≫ u ≫ v) (N : x ≫ u ⟶ u' ≫ x')
    (ψ' : x' ≫ v ⟶ 𝟙 o₄ ≫ v' ≫ w') :
    x ◁ ψ ≫ (α_ x (𝟙 o₁) (u ≫ v)).inv ≫ ((ρ_ x).hom ≫ (λ_ x).inv) ▷ (u ≫ v) ≫
        (α_ (𝟙 o) x (u ≫ v)).hom ≫
        𝟙 o ◁ ((α_ x u v).inv ≫ N ▷ v ≫ (α_ u' x' v).hom ≫ u' ◁ ψ' ≫
          (α_ u' (𝟙 o₄) (v' ≫ w')).inv ≫ ((ρ_ u').hom ≫ (λ_ u').inv) ▷ (v' ≫ w') ≫
          (α_ (𝟙 o) u' (v' ≫ w')).hom) =
      (x ◁ (ψ ≫ (λ_ (u ≫ v)).hom) ≫ moveFst N v ≫ u' ◁ (ψ' ≫ (λ_ (v' ≫ w')).hom)) ≫
        (λ_ _).inv ≫ 𝟙 o ◁ (λ_ _).inv := by
  simp only [moveFst, whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  bicategory

/-- The coherence behind the component of the second side. -/
theorem right_coherence {Q B : Type u₂} [Bicategory.{w₂, v₂} Q] [Bicategory.{w₂, v₂} B]
    (P : Q ⥤ᵖ B) {e e₁ e₂ e₃ : Q} {o₄ o₅ n : B}
    {xa : e ⟶ e₁} {ya : e₁ ⟶ e₂} {ua : e ⟶ e₃} {va : e₃ ⟶ e₂}
    {z : P.obj e₂ ⟶ n} {s : P.obj e₃ ⟶ o₄} {t : o₄ ⟶ n}
    {s' : P.obj e ⟶ o₅} {t' : o₅ ⟶ o₄} {R : P.obj e ⟶ P.obj e}
    (ψ : xa ≫ ya ⟶ 𝟙 e ≫ ua ≫ va) (ψ₂ : P.map va ≫ z ⟶ 𝟙 (P.obj e₃) ≫ s ≫ t)
    (ψ₃ : P.map ua ≫ s ⟶ 𝟙 (P.obj e) ≫ s' ≫ t') (r : R ≅ 𝟙 (P.obj e)) :
    (α_ (P.map xa) (P.map ya) z).inv ≫
        ((P.mapComp xa ya).inv ≫ P.map₂ ψ ≫ (P.mapComp (𝟙 e) (ua ≫ va)).hom ≫
          P.map (𝟙 e) ◁ (P.mapComp ua va).hom) ▷ z ≫
        (α_ (P.map (𝟙 e)) (P.map ua ≫ P.map va) z).hom ≫
        P.map (𝟙 e) ◁ ((α_ (P.map ua) (P.map va) z).hom ≫ P.map ua ◁ ψ₂ ≫
          (α_ (P.map ua) (𝟙 _) (s ≫ t)).inv ≫
          ((ρ_ (P.map ua)).hom ≫ (λ_ (P.map ua)).inv) ▷ (s ≫ t) ≫
          (α_ (𝟙 _) (P.map ua) (s ≫ t)).hom ≫
          𝟙 _ ◁ ((α_ (P.map ua) s t).inv ≫
            (𝟙 _ ≫ ψ₃ ≫ 𝟙 _ ≫ 𝟙 (P.obj e) ◁ 𝟙 (s' ≫ t')) ▷ t ≫
            (α_ (𝟙 _) (s' ≫ t') t).hom ≫ 𝟙 (P.obj e) ◁ (α_ s' t' t).hom)) ≫
        P.map (𝟙 e) ◁ (α_ (𝟙 _) (𝟙 _) (s' ≫ t' ≫ t)).inv ≫
        (α_ (P.map (𝟙 e)) (𝟙 _ ≫ 𝟙 _) (s' ≫ t' ≫ t)).inv ≫
        (((ρ_ (P.map (𝟙 e))).inv ≫ P.map (𝟙 e) ◁ 𝟙 (𝟙 _)) ▷ (𝟙 (P.obj e) ≫ 𝟙 (P.obj e)) ≫
          (P.map (𝟙 e) ≫ 𝟙 (P.obj e)) ◁ 𝟙 (P.obj e) ◁
            ((λ_ (𝟙 (P.obj e))).inv ≫ r.inv ▷ 𝟙 (P.obj e)) ≫
          ((P.mapId e).hom ▷ 𝟙 (P.obj e) ≫ (λ_ (𝟙 (P.obj e))).hom) ▷
            (𝟙 (P.obj e) ≫ R ≫ 𝟙 (P.obj e)) ≫
          (λ_ _).hom ≫ (λ_ _).hom ≫ r.hom ▷ 𝟙 (P.obj e)) ▷ (s' ≫ t' ≫ t) ≫
        (α_ (𝟙 _) (𝟙 _) (s' ≫ t' ≫ t)).hom =
      (moveFst (mapTwo P (ψ ≫ (λ_ (ua ≫ va)).hom)) z ≫
          P.map ua ◁ (ψ₂ ≫ (λ_ (s ≫ t)).hom) ≫
          moveFst (ψ₃ ≫ (λ_ (s' ≫ t')).hom) t) ≫
        (λ_ _).inv ≫ 𝟙 _ ◁ (λ_ _).inv := by
  simp only [moveFst, mapTwo, P.map₂_comp, P.map₂_left_unitor, whiskerLeft_comp,
    comp_whiskerRight, Category.assoc, Category.id_comp, whiskerLeft_id, id_whiskerRight,
    Category.assoc]
  let φ : (P.map ua ≫ P.map va) ≫ z ⟶ s' ≫ t' ≫ t :=
    (α_ _ _ _).hom ≫ P.map ua ◁ ψ₂ ⊗≫ ψ₃ ▷ t ⊗≫ 𝟙 (s' ≫ t' ≫ t)
  have hr : r.inv ≫ r.hom = 𝟙 _ := r.inv_hom_id
  calc _ = 𝟙 _ ⊗≫ ((P.mapComp xa ya).inv ▷ z ≫ P.map₂ ψ ▷ z ≫
          (P.mapComp (𝟙 e) (ua ≫ va)).hom ▷ z) ⊗≫ P.map (𝟙 e) ◁ (P.mapComp ua va).hom ▷ z ⊗≫
          P.map (𝟙 e) ◁ φ ⊗≫
          (P.map (𝟙 e) ◁ r.inv ≫ (P.mapId e).hom ▷ R) ▷ (s' ≫ t' ≫ t) ⊗≫
          r.hom ▷ (s' ≫ t' ≫ t) ⊗≫ 𝟙 _ := by dsimp only [φ]; bicategory
    _ = 𝟙 _ ⊗≫ ((P.mapComp xa ya).inv ▷ z ≫ P.map₂ ψ ▷ z ≫
          (P.mapComp (𝟙 e) (ua ≫ va)).hom ▷ z) ⊗≫ P.map (𝟙 e) ◁ (P.mapComp ua va).hom ▷ z ⊗≫
          (P.map (𝟙 e) ◁ φ ≫ (P.mapId e).hom ▷ (s' ≫ t' ≫ t)) ⊗≫
          (r.inv ≫ r.hom) ▷ (s' ≫ t' ≫ t) ⊗≫ 𝟙 _ := by rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ ((P.mapComp xa ya).inv ▷ z ≫ P.map₂ ψ ▷ z ≫
          (P.mapComp (𝟙 e) (ua ≫ va)).hom ▷ z) ⊗≫
          (P.map (𝟙 e) ◁ ((P.mapComp ua va).hom ▷ z) ≫
            (P.mapId e).hom ▷ ((P.map ua ≫ P.map va) ≫ z)) ⊗≫ φ ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, hr]; bicategory
    _ = _ := by rw [whisker_exchange]; dsimp only [φ]; bicategory

namespace ModuleMergeData

variable {k : Type w} [Field k] [∀ a b : M, Preadditive (a ⟶ b)]
  [∀ a b : M, Linear k (a ⟶ b)] {K : Type} [Mul K] (D : ModuleMergeData k K A)
  {g h l p a b c d e n : K} (hgh : g * h = a) (hhl : h * l = b) (hlp : l * p = c)
  (hal : a * l = d) (hgb : g * b = d) (hbp : b * p = e) (hhc : h * c = e) (hdp : d * p = n)
  (hac : a * c = n) (hge : g * e = n)

/-- The side of the pentagon through the middle product, as a module modification. -/
def leftIso :=
  whiskerLeftIso (postTransformation (postTransformation (D.m hgh) (D.φ l)) (D.φ p))
      (D.α hal hlp hdp hac) ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso (postPostIso (D.m hgh) (D.φ l) (D.φ p)) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _
      ((α_ _ _ _).symm ≪≫ whiskerRightIso (interchangeIso (D.m hgh) (D.m hlp)) _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (D.α hgh hhc hac hge) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (prePreIso (D.φ g) (D.φ h) (D.m hlp)) _ ≪≫ α_ _ _ _)

/-- The side of the pentagon through three associativity cells, as a module modification. -/
def rightIso :=
  (α_ (postTransformation (postTransformation (D.m hgh) (D.φ l)) (D.φ p))
      (postTransformation (D.m hal) (D.φ p)) (D.m hdp)).symm ≪≫
    whiskerRightIso ((postWhiskerCompIso _ _ (D.φ p)).symm ≪≫
      postIso (D.α hgh hhl hal hgb) (D.φ p) ≪≫ postWhiskerCompIso _ _ (D.φ p) ≪≫
      whiskerLeftIso _ (postWhiskerCompIso _ _ (D.φ p))) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _
      (α_ _ _ _ ≪≫ whiskerLeftIso _ (D.α hgb hbp hdp hge) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (postPreIso (D.φ g) (D.m hhl) (D.φ p)) _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ ((α_ _ _ _).symm ≪≫
          whiskerRightIso ((preWhiskerCompIso (D.φ g) _ _).symm ≪≫
            preIso (D.φ g) (D.α hhl hlp hbp hhc) ≪≫ preWhiskerCompIso (D.φ g) _ _ ≪≫
            whiskerLeftIso _ (preWhiskerCompIso (D.φ g) _ _)) _ ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso _ (α_ _ _ _))) ≪≫
    whiskerLeftIso _ (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (pentagonIso (D.φ g) (D.φ h) (D.φ l) (D.φ p)) _ ≪≫ α_ _ _ _

/-- The component of the first side. -/
theorem leftIso_app (X : M) :
    (D.leftIso hgh hlp hal hhc hdp hac hge).hom.1.as.app X =
      D.toMergeData.pentLeft hgh hlp hal hhc hdp hac hge X ≫
        (λ_ _).inv ≫ _ ◁ (λ_ _).inv :=
  left_coherence (x := (D.φ p).map ((D.φ l).map ((D.m hgh).trans.app X)))
    ((D.α hal hlp hdp hac).hom.1.as.app X)
    ((D.m hlp).trans.naturality ((D.m hgh).trans.app X)).hom
    ((D.α hgh hhc hac hge).hom.1.as.app X)

/-- The component of the second side. -/
theorem rightIso_app (X : M) :
    (D.rightIso hgh hhl hlp hal hgb hbp hhc hdp hge).hom.1.as.app X =
      D.toMergeData.pentRight hgh hhl hlp hal hgb hbp hhc hdp hge X ≫
        (λ_ _).inv ≫ _ ◁ (λ_ _).inv :=
  right_coherence (D.φ p).toPseudofunctor ((D.α hgh hhl hal hgb).hom.1.as.app X)
    ((D.α hgb hbp hdp hge).hom.1.as.app X)
    ((D.α hhl hlp hbp hhc).hom.1.as.app ((D.φ g).obj X))
    ((((D.φ h).toPseudofunctor.comp (D.φ l).toPseudofunctor).comp
      (D.φ p).toPseudofunctor).mapId ((D.φ g).obj X))

variable [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)] [LocallyLinear k M]
  [IsAlgClosed k] (hM : IsFiniteSemisimpleTwoCategory M k) [A.IsLinear k] {J : M} [Simple (𝟙 J)]
  (hgen : ∀ m : M, ¬ Limits.IsZero (𝟙 m) →
    ∃ (c : C) (f : A.actObj c J ⟶ m), ¬ Limits.IsZero f)
  (hF : ∀ (g : K) {x y : M} (f : x ⟶ y), Limits.IsZero ((D.φ g).map f) → Limits.IsZero f)
  (hS : ∀ (g : K) (x : M), Simple (𝟙 x) → Simple (𝟙 ((D.φ g).obj x)))
  (hm : ∀ {g h u : K} (p : g * h = u) (X : M), IsEquivalence ((D.m p).trans.app X))

omit hgb hbp in
include hM hgen hF hS hm in
/-- **The pentagon of a weak action by module 2-functors holds up to one scalar.** -/
theorem exists_pentRight_eq_smul :
    ∃ t : k, ∀ (b : K) (hhl : h * l = b) (hgb : g * b = d) (e' : K) (hbp : b * p = e')
      (hhc : h * c = e') (hge : g * e' = n) (X : M),
      D.toMergeData.pentRight hgh hhl hlp hal hgb hbp hhc hdp hge X =
        t • D.toMergeData.pentLeft hgh hlp hal hhc hdp hac hge X := by
  let S := postTransformation (postTransformation (D.m hgh) (D.φ l)) (D.φ p) ≫
    postTransformation (D.m hal) (D.φ p) ≫ D.m hdp
  have hS' (X : M) : IsEquivalence (S.trans.app X) :=
    (IsEquivalence.map' (D.φ p).toPseudofunctor
        (IsEquivalence.map' (D.φ l).toPseudofunctor (hm hgh X))).comp
      ((IsEquivalence.map' (D.φ p).toPseudofunctor (hm hal X)).comp (hm hdp X))
  have := D.linear g; have := D.linear h; have := D.linear l; have := D.linear p
  have : Pseudofunctor.IsLinear k
      (((D.φ g).comp (D.φ h)).comp (D.φ l) |>.comp (D.φ p)).toPseudofunctor :=
    isLinear_comp k (isLinear_comp k (isLinear_comp k (D.linear g) (D.linear h)) (D.linear l))
      (D.linear p)
  have := isEquivalence_precomp (z := (D.φ n).obj J) (hS' J)
  have := hS n J inferInstance
  have hJ : Simple (S.trans.app J) :=
    @Simple.of_iso _ _ _ _ _
      (simple_obj (precomp ((D.φ n).obj J) (S.trans.app J)) (𝟙 ((D.φ n).obj J))) (ρ_ _).symm
  have hscalar := SemisimpleAbelian.exists_smul_id_of_division k
    (fun f : S.trans.app J ⟶ S.trans.app J => (eq_or_ne f 0).imp_right
      (hM.isFiniteSemisimple _ _).isIso_of_ne_zero) ((hM.isFiniteSemisimple _ _).2.1 _ _)
  by_cases hex : ∃ (b : K) (_ : h * l = b) (_ : g * b = d) (e' : K) (_ : b * p = e')
      (_ : h * c = e'), g * e' = n
  swap
  · exact ⟨0, fun b hhl hgb e' hbp hhc hge => absurd ⟨b, hhl, hgb, e', hbp, hhc, hge⟩ hex⟩
  obtain ⟨b₀, hhl₀, hgb₀, e₀, hbp₀, hhc₀, hge₀⟩ := hex
  let Γ : S ⟶ S := (D.rightIso hgh hhl₀ hlp hal hgb₀ hbp₀ hhc₀ hdp hge₀).hom ≫
    (D.leftIso hgh hlp hal hhc₀ hdp hac hge₀).inv
  obtain ⟨t, ht⟩ := hscalar (Γ.1.as.app J)
  refine ⟨t, fun b hhl hgb e' hbp hhc hge X => ?_⟩
  obtain rfl : b = b₀ := hhl.symm.trans hhl₀
  obtain rfl : e' = e₀ := hhc.symm.trans hhc₀
  have hΔ := eq_zero_of_app_eq_zero hM hgen
    (fun f hf => hF g f (hF h _ (hF l _ (hF p _ hf)))) (hS n) hS' hS'
    (addModification k Γ (smulModification k (-t) (𝟙 S))) (by
      change Γ.1.as.app J + (-t) • 𝟙 (S.trans.app J) = 0
      rw [ht, neg_smul, add_neg_cancel]) X
  have hX : Γ.1.as.app X = t • 𝟙 (S.trans.app X) := by
    change Γ.1.as.app X + (-t) • 𝟙 (S.trans.app X) = 0 at hΔ
    rwa [neg_smul, add_neg_eq_zero] at hΔ
  have hB : (D.rightIso hgh hhl hlp hal hgb hbp hhc hdp hge).hom.1.as.app X =
      Γ.1.as.app X ≫ (D.leftIso hgh hlp hal hhc hdp hac hge).hom.1.as.app X :=
    congrArg (fun Δ => Δ.1.as.app X) (show _ = Γ ≫ _ from
      ((Category.assoc _ _ _).trans ((congrArg _ (Iso.inv_hom_id _)).trans
        (Category.comp_id _))).symm)
  rw [hX, Linear.smul_comp, Category.id_comp, D.leftIso_app, D.rightIso_app] at hB
  exact (cancel_mono _).1 (hB.trans (Linear.smul_comp _ _ _ _ _ _).symm)

end ModuleMergeData

/-- **The pentagon of a weak action by module 2-functors holds up to scalars.** -/
theorem ModuleMergeData.exists_defect {k : Type w} [Field k] [IsAlgClosed k]
    [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)]
    [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] [LocallyLinear k M]
    {K : Type} [Semigroup K] (D : ModuleMergeData k K A)
    (hM : IsFiniteSemisimpleTwoCategory M k) [A.IsLinear k] {J : M} [Simple (𝟙 J)]
    (hgen : ∀ m : M, ¬ Limits.IsZero (𝟙 m) →
      ∃ (c : C) (f : A.actObj c J ⟶ m), ¬ Limits.IsZero f)
    (hF : ∀ (g : K) {x y : M} (f : x ⟶ y), Limits.IsZero ((D.φ g).map f) → Limits.IsZero f)
    (hS : ∀ (g : K) (x : M), Simple (𝟙 x) → Simple (𝟙 ((D.φ g).obj x)))
    (hm : ∀ {g h u : K} (p : g * h = u) (X : M), IsEquivalence ((D.m p).trans.app X)) :
    ∃ z : K → K → K → K → k, D.toMergeData.Defect z := by
  choose z hz using fun g h l p : K => D.exists_pentRight_eq_smul (g := g) (h := h) (l := l)
    (p := p) (a := g * h) (c := l * p) (d := g * h * l) (n := g * h * l * p) rfl rfl rfl rfl
    (mul_assoc (g * h) l p).symm hM hgen hF hS hm
  refine ⟨z, ?_⟩
  intro g h l p a b c d e n hgh hhl hlp hal hgb hbp hhc hdp hac hge X
  subst hgh hlp hal hdp
  exact hz g h l p b hhl hgb e hbp hhc hge X

end HigherFusion.Reduction
