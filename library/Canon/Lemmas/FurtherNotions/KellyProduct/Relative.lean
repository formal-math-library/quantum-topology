/-
Existence of the relative Deligne–Kelly product of module categories.
-/
import Canon.Lemmas.BraidedDualizability.MopDual.BalancedExtension
import Canon.Lemmas.BraidedDualizability.MopDual.BalancedIso
import Canon.Lemmas.FurtherNotions.KellyProduct.Bifunctor
import Canon.Lemmas.FurtherNotions.KellyProduct.Classifying
import Canon.Lemmas.FurtherNotions.KellyProduct.Generators
import Canon.Lemmas.FurtherNotions.KellyProduct.Presentation
import Canon.Lemmas.FurtherNotions.KellyProduct.Subaction

/-!
# The relative Deligne–Kelly product exists

Let `A` be a locally presentable linear monoidal category that acts on locally presentable linear
categories, on `M` from the right and on `N` from the left, cocontinuously and linearly in each
variable.  Then `M` and `N` have a relative Deligne–Kelly product over `A`
(`FurtherNotions.KellyProduct.exists_isRelativeDeligneKellyProduct`).

On small generating subcategories that are closed under the actions, the balanced functors are the
functors on a small category.  The product consists of the presheaves on that category that are
represented in each variable.
-/

universe u v₁ u₁ v₂ u₂

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite PrTensor TensorCat
  BraidedDualizability.TensDual

open scoped MonoidalLeftAction MonoidalRightAction

namespace FurtherNotions.KellyProduct

variable {k : Type u} [Field k]

section Generators

variable {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]

/-- A functor is dense when it is so after an essentially surjective functor. -/
theorem isCocontDense_of_essSurj {D : Type u₁} [Category.{v₁} D] {D' : Type u₂} [Category.{v₂} D']
    (E : D' ⥤ D) [E.EssSurj] {t : D ⥤ P} (h : IsCocontDense k (E ⋙ t)) : IsCocontDense k t := by
  intro L _ _ _ _ F G hF hG
  refine ⟨fun γ γ' e => (h L F G hF hG).1 (congrArg (Functor.whiskerLeft E) e), fun τ => ?_⟩
  obtain ⟨γ, hγ⟩ := (h L F G hF hG).2 (Functor.whiskerLeft E τ)
  refine ⟨γ, NatTrans.ext (funext fun d => ?_)⟩
  have e := congrArg (fun s => s.app (E.objPreimage d)) hγ
  have i := E.objObjPreimageIso d
  rw [← cancel_epi ((t ⋙ F).map i.hom), NatTrans.naturality, NatTrans.naturality]
  exact congrArg (· ≫ _) e

variable (k P) in
/-- In a locally presentable linear category the inclusion of a small full subcategory has a fully
faithful nerve as soon as the subcategory is large enough. -/
theorem exists_small_forall_le [IsLocallyPresentable.{u} P] :
    ∃ S : ObjectProperty P, ObjectProperty.Small.{u} S ∧ ∀ (Q : ObjectProperty P)
      [EssentiallySmall.{u} Q.FullSubcategory], S ≤ Q →
        (nerve k ((equivSmallModel.{u} Q.FullSubcategory).inverse ⋙ Q.ι)).Full ∧
          (nerve k ((equivSmallModel.{u} Q.FullSubcategory).inverse ⋙ Q.ι)).Faithful := by
  obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{u} P
  obtain ⟨S, hS, hS'⟩ := HasCardinalFilteredGenerator.exists_small_generator P κ
  exact ⟨S, hS, fun Q _ h => full_faithful_nerve hS' _ fun X hX =>
    ⟨(equivSmallModel _).functor.obj ⟨X, h _ hX⟩,
      ⟨Q.ι.mapIso ((equivSmallModel _).unitIso.symm.app _)⟩⟩⟩

end Generators

/-- A square that commutes still commutes after the objects are replaced by isomorphic ones. -/
theorem conj_naturality {C D : Type*} [Category C] [Category D] {K K' : C ⥤ D} {p₁ p₂ q₁ q₂ : C}
    {a : p₁ ⟶ p₂} {b : q₁ ⟶ q₂} {i₁ : q₁ ≅ p₁} {i₂ : q₂ ≅ p₂} (hi : b ≫ i₂.hom = i₁.hom ≫ a)
    {t₁ : K.obj q₁ ⟶ K'.obj q₁} {t₂ : K.obj q₂ ⟶ K'.obj q₂} (ht : K.map b ≫ t₂ = t₁ ≫ K'.map b) :
    K.map a ≫ K.map i₂.inv ≫ t₂ ≫ K'.map i₂.hom =
      (K.map i₁.inv ≫ t₁ ≫ K'.map i₁.hom) ≫ K'.map a := by
  have h : a ≫ i₂.inv = i₁.inv ≫ b := by
    rw [Iso.comp_inv_eq, Category.assoc, hi, Iso.inv_hom_id_assoc]
  rw [← K.map_comp_assoc, h, K.map_comp_assoc, reassoc_of% ht, ← K'.map_comp, hi, K'.map_comp]
  simp only [Category.assoc]

/-- Two commutative squares, one of them in the image of a functor, paste to a commutative one. -/
theorem comp_naturality {C D : Type*} [Category C] [Category D] {K : C ⥤ D} {p₁ p₂ q₁ q₂ : C}
    {a : p₁ ⟶ p₂} {b : q₁ ⟶ q₂} {i₁ : q₁ ⟶ p₁} {i₂ : q₂ ⟶ p₂} (hi : b ≫ i₂ = i₁ ≫ a) {l₁ l₂ : D}
    {c : l₁ ⟶ l₂} {t₁ : K.obj p₁ ⟶ l₁} {t₂ : K.obj p₂ ⟶ l₂} (ht : K.map a ≫ t₂ = t₁ ≫ c) :
    K.map b ≫ K.map i₂ ≫ t₂ = (K.map i₁ ≫ t₁) ≫ c := by
  rw [← K.map_comp_assoc, hi, K.map_comp_assoc, ht, Category.assoc]

section Universal

variable {X : Type (u + 1)} [Category.{u} X] [MonoidalCategory X]
  {A : Type (u + 1)} [Category.{u} A] [MonoidalCategory A] [Preadditive A] [Linear k A]
  {Y : Type (u + 1)} [Category.{u} Y] [MonoidalRightAction X Y]
  {Y' : Type (u + 1)} [Category.{u} Y'] [MonoidalLeftAction X Y']
  {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M] [MonoidalRightAction A M]
  {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N] [MonoidalLeftAction A N]
  {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]
  {U : X ⥤ A} [U.Monoidal] {V : Y ⥤ M} {V' : Y' ⥤ N}

/-- A balanced functor that restricts to the universal one on generators, followed by a dense
functor through which the restrictions of balanced functors factor, is universal. -/
theorem isRelativeDeligneKellyProduct_of_classifying [hP : IsLocallyPresentable.{u} P]
    (hM : IsCocontinuousBilinear k (MonoidalRightAction.curriedAction A M))
    (hN : IsCocontinuousBilinear k (MonoidalLeftAction.curriedAction A N))
    (hU : IsCocontDense k U) (hV : IsCocontDense k V) (hV' : IsCocontDense k V')
    (r : RightLinearOver U V) (l : LeftLinearOver U V') {T : Classifying X Y Y' ⥤ P}
    (hT : IsCocontDense k T) {B : TensorCat.BalancedFunctor k A M N P}
    (hB : IsCocontinuousBilinear k B.functor)
    (e : (B.restrictData r l).Iso ((universal X Y Y').postcomp T))
    (h : ∀ (L : Type (u + 1)) [Category.{u} L] [Preadditive L] [Linear k L]
      [IsLocallyPresentable.{u} L] (G : TensorCat.BalancedFunctor k A M N L),
      IsCocontinuousBilinear k G.functor → ∃ K : P ⥤ L, IsCocontinuousLinear k K ∧
        Nonempty (T ⋙ K ≅ lift (G.restrictData r l))) :
    IsRelativeDeligneKellyProduct k B := by
  refine ⟨hP, hB, fun L _ _ _ _ => ?_⟩
  have hext {K K' : P ⥤ L} (γ : K ⟶ K') (y : Y) (y' : Y') :
      γ.app (T.obj (((universal X Y Y').functor.obj y).obj y')) =
        K.map (e.iso y y').inv ≫ γ.app ((B.functor.obj (V.obj y)).obj (V'.obj y')) ≫
          K'.map (e.iso y y').hom :=
    (Iso.eq_inv_comp (K.mapIso (e.iso y y'))).2 (γ.naturality (e.iso y y').hom)
  refine
    { faithful := ⟨fun {K K'} γ γ' hγ => ?_⟩
      full := ⟨fun {K K'} τ => ?_⟩
      essSurj := ⟨fun G => ?_⟩ }
  · refine ObjectProperty.hom_ext _ (hT.natTrans_ext K.property K'.property fun x => ?_)
    have h' := congrArg (fun t => (t.hom.natTrans.app (V.obj x.as.pair.1)).app
      (V'.obj x.as.pair.2)) hγ
    exact (hext γ.hom _ _).trans ((congrArg (fun t => K.obj.map (e.iso _ _).inv ≫ t ≫
      K'.obj.map (e.iso _ _).hom) h').trans (hext γ'.hom _ _).symm)
  · let t (m : M) (n : N) : K.obj.obj ((B.functor.obj m).obj n) ⟶
        K'.obj.obj ((B.functor.obj m).obj n) := (τ.hom.natTrans.app m).app n
    have ht (y : Y) (x : X) (y' : Y') :
        K.obj.map ((B.restrictData r l).balancing y x y').hom ≫ t (V.obj y) (V'.obj (x ⊙ₗ y')) =
          t (V.obj (y ⊙ᵣ x)) (V'.obj y') ≫
            K'.obj.map ((B.restrictData r l).balancing y x y').hom := by
      have h₁ : K.obj.map ((B.functor.map (r.iso y x).hom).app (V'.obj y')) ≫ t _ _ =
          t _ _ ≫ K'.obj.map ((B.functor.map (r.iso y x).hom).app (V'.obj y')) :=
        congrArg (fun s => s.app (V'.obj y')) (τ.hom.natTrans.naturality (r.iso y x).hom)
      have h₂ : K.obj.map (B.balancing (V.obj y) (U.obj x) (V'.obj y')).hom ≫ t _ _ =
          t _ _ ≫ K'.obj.map (B.balancing (V.obj y) (U.obj x) (V'.obj y')).hom :=
        τ.hom.comm (V.obj y) (U.obj x) (V'.obj y')
      have h₃ : K.obj.map ((B.functor.obj (V.obj y)).map (l.iso x y').inv) ≫ t _ _ =
          t _ _ ≫ K'.obj.map ((B.functor.obj (V.obj y)).map (l.iso x y').inv) :=
        (τ.hom.natTrans.app (V.obj y)).naturality (l.iso x y').inv
      have h₄ : K.obj.map ((B.functor.map (r.iso y x).hom).app (V'.obj y') ≫
            (B.balancing (V.obj y) (U.obj x) (V'.obj y')).hom ≫
              (B.functor.obj (V.obj y)).map (l.iso x y').inv) ≫ t _ _ =
          t _ _ ≫ K'.obj.map ((B.functor.map (r.iso y x).hom).app (V'.obj y') ≫
            (B.balancing (V.obj y) (U.obj x) (V'.obj y')).hom ≫
              (B.functor.obj (V.obj y)).map (l.iso x y').inv) := by
        simp only [Functor.map_comp, Category.assoc]
        rw [h₃, reassoc_of% h₂, reassoc_of% h₁]
      exact h₄
    obtain ⟨σ, hσ⟩ := exists_natTrans (H := T ⋙ K.obj) (H' := T ⋙ K'.obj)
      (fun y y' => K.obj.map (e.iso y y').inv ≫ t (V.obj y) (V'.obj y') ≫
        K'.obj.map (e.iso y y').hom)
      (fun f y' => conj_naturality (e.naturality_left f y')
        (congrArg (fun s => s.app (V'.obj y')) (τ.hom.natTrans.naturality (V.map f))))
      (fun y _ _ g => conj_naturality (e.naturality_right y g)
        ((τ.hom.natTrans.app (V.obj y)).naturality (V'.map g)))
      (fun y x y' => conj_naturality (e.comm y x y') (ht y x y'))
    obtain ⟨γ, hγ⟩ := (hT L K.obj K'.obj K.property K'.property).2 σ
    refine ⟨ObjectProperty.homMk γ, ObjectProperty.hom_ext _ (BalancedFunctor.Hom.ext
      (hV.natTrans_ext₂ hV' ((postcompBalanced k L B hB).obj K).property
        ((postcompBalanced k L B hB).obj K').property fun y y' => ?_))⟩
    have h₁ : γ.app (T.obj (((universal X Y Y').functor.obj y).obj y')) =
        K.obj.map (e.iso y y').inv ≫ t (V.obj y) (V'.obj y') ≫ K'.obj.map (e.iso y y').hom :=
      (congrArg (fun s => s.app (((universal X Y Y').functor.obj y).obj y')) hγ).trans (hσ y y')
    exact (cancel_mono (K'.obj.map (e.iso y y').hom)).1
      ((cancel_epi (K.obj.map (e.iso y y').inv)).1 ((hext γ y y').symm.trans h₁))
  · obtain ⟨K, hK, ⟨α⟩⟩ := h L G.obj G.property
    let K₀ : (cocontinuousLinear k P L).FullSubcategory := ⟨K, hK⟩
    let i : (((postcompBalanced k L B hB).obj K₀).obj.restrictData r l).Iso
        (G.obj.restrictData r l) :=
      { iso := fun y y' => K.mapIso (e.iso y y') ≪≫
          α.app (((universal X Y Y').functor.obj y).obj y')
        naturality_left := fun f y' => comp_naturality (e.naturality_left f y')
          ((α.hom.naturality _).trans (congrArg (_ ≫ ·) (lift_map_left _ f y')))
        naturality_right := fun y _ _ g => comp_naturality (e.naturality_right y g)
          ((α.hom.naturality _).trans (congrArg (_ ≫ ·) (lift_map_right _ y g)))
        comm := fun y x y' => (congrArg (· ≫ _) ((K.map_comp _ _).trans
          (congrArg (_ ≫ ·) (K.map_comp _ _))).symm).trans (comp_naturality (e.comm y x y')
            ((α.hom.naturality _).trans (congrArg (_ ≫ ·) (lift_map_balancing _ y x y')))) }
    obtain ⟨φ, -⟩ := exists_iso_of_restrictData hM hN hU hV hV' r l _ _
      ((postcompBalanced k L B hB).obj K₀).property G.property i
    exact ⟨K₀, ⟨(cocontinuousBalanced k A M N L).isoMk φ⟩⟩

end Universal

/-- A right and a left module category over a locally presentable linear monoidal category have a
relative Deligne–Kelly product. -/
theorem exists_isRelativeDeligneKellyProduct {A : Type (u + 1)} [Category.{u} A]
    [MonoidalCategory A] [Preadditive A] [Linear k A] [IsLocallyPresentable.{u} A]
    {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M] [MonoidalRightAction A M]
    [IsLocallyPresentable.{u} M]
    {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N] [MonoidalLeftAction A N]
    [IsLocallyPresentable.{u} N]
    (hM : IsCocontinuousBilinear k (MonoidalRightAction.curriedAction A M))
    (hN : IsCocontinuousBilinear k (MonoidalLeftAction.curriedAction A N)) :
    ∃ (P : Type (u + 1)) (_ : Category.{u} P) (_ : Preadditive P) (_ : Linear k P)
      (B : TensorCat.BalancedFunctor k A M N P), IsRelativeDeligneKellyProduct k B := by
  obtain ⟨SA, _, hSA⟩ := exists_small_forall_le k A
  obtain ⟨SM, _, hSM⟩ := exists_small_forall_le k M
  obtain ⟨SN, _, hSN⟩ := exists_small_forall_le k N
  obtain ⟨QA, _, _, hA⟩ := exists_small_isMonoidal SA
  obtain ⟨QM, _, hM', hQM⟩ := exists_small_closed QA SM fun a m => m ⊙ᵣ a
  obtain ⟨QN, _, hN', hQN⟩ := exists_small_closed QA SN fun a n => a ⊙ₗ n
  have hQM' (m : M) (a : A) (hm : QM m) (ha : QA a) : QM (m ⊙ᵣ a) := hQM a m ha hm
  let := rightAction hQM'
  let := leftAction hQN
  let r : RightLinearOver QA.ι QM.ι := rightLinearOver hQM'
  let l : LeftLinearOver QA.ι QN.ι := leftLinearOver hQN
  obtain ⟨_, _⟩ := hSA QA hA
  obtain ⟨_, _⟩ := hSM QM hM'
  obtain ⟨_, _⟩ := hSN QN hN'
  let Ω := universal QA.FullSubcategory QM.FullSubcategory QN.FullSubcategory
  let eA := equivSmallModel.{u} QA.FullSubcategory
  let eM := equivSmallModel.{u} QM.FullSubcategory
  let eN := equivSmallModel.{u} QN.FullSubcategory
  let eD := equivSmallModel.{u}
    (Classifying QA.FullSubcategory QM.FullSubcategory QN.FullSubcategory)
  have hU : IsCocontDense k QA.ι := isCocontDense_of_essSurj eA.inverse (isCocontDense _)
  have hV : IsCocontDense k QM.ι := isCocontDense_of_essSurj eM.inverse (isCocontDense _)
  have hV' : IsCocontDense k QN.ι := isCocontDense_of_essSurj eN.inverse (isCocontDense _)
  let V₀ := eM.inverse ⋙ QM.ι
  let V₀' := eN.inverse ⋙ QN.ι
  let ι := eM.inverse ⋙ (Ω.functor ⋙ (Functor.whiskeringRight _ _ _).obj eD.functor) ⋙
    (Functor.whiskeringLeft _ _ _).obj eN.inverse
  obtain ⟨P, _, _, _, t, hP, _, _, ht⟩ := exists_presentation (k := k) V₀ V₀' ι
  let T := eD.functor ⋙ t
  have hT : IsCocontDense k T := isCocontDense_of_essSurj eD.inverse
    ((isCocontDense (k := k) t).of_iso (Functor.isoWhiskerRight eD.counitIso.symm t))
  obtain ⟨F, hF, ⟨f⟩⟩ := exists_bifunctor V₀ V₀' (ι ⋙ (Functor.whiskeringRight _ _ P).obj t)
    (fun y' l => ((ht _).1 ⟨l, ⟨Iso.refl _⟩⟩).1 y') (fun y l => ((ht _).1 ⟨l, ⟨Iso.refl _⟩⟩).2 y)
  let R := (Functor.whiskeringLeft _ _ (QN.FullSubcategory ⥤ P)).obj eM.inverse ⋙
    (Functor.whiskeringRight _ _ _).obj ((Functor.whiskeringLeft _ _ P).obj eN.inverse)
  let g : QM.ι ⋙ F ⋙ (Functor.whiskeringLeft _ _ P).obj QN.ι ≅
    Ω.functor ⋙ (Functor.whiskeringRight _ _ _).obj T := R.preimageIso f
  obtain ⟨B, rfl, ⟨e⟩⟩ := exists_balancedFunctor_functor_eq hM hN hU hV hV' r l (Ω.postcomp T) F hF
    (fun y y' => (g.app y).app y') (fun a y' => congrArg (fun s => s.app y') (g.hom.naturality a))
    (fun y _ _ b => (g.hom.app y).naturality b)
  refine ⟨P, _, _, _, B, isRelativeDeligneKellyProduct_of_classifying hM hN hU hV hV' r l hT hF e
    fun L _ _ _ _ G hG => ?_⟩
  let H := lift (G.restrictData r l)
  have h (x : L) : (nerve k t).essImage ((nerve k (eD.inverse ⋙ H)).obj x) := by
    refine (ht _).2 ⟨fun y' => ?_, fun y => ?_⟩
    · let j : V₀ ⋙ G.functor.flip.obj (V₀'.obj y') ≅ ι.flip.obj y' ⋙ eD.inverse ⋙ H :=
        NatIso.ofComponents (fun y => H.mapIso (eD.unitIso.app
            ((Ω.functor.obj (eM.inverse.obj y)).obj (eN.inverse.obj y')))) (fun a =>
          (congrArg (· ≫ _) (lift_map_left _ _ _).symm).trans ((H.map_comp _ _).symm.trans
            ((congrArg H.map (eD.unitIso.hom.naturality _)).trans (H.map_comp _ _))))
      exact (essImage_nerve_comp V₀ (hG.2 (V₀'.obj y')) x).ofIso
        (Functor.isoWhiskerRight (NatIso.op j.symm) ((linearYoneda k L).obj x))
    · let j : V₀' ⋙ G.functor.obj (V₀.obj y) ≅ ι.obj y ⋙ eD.inverse ⋙ H :=
        NatIso.ofComponents (fun y' => H.mapIso (eD.unitIso.app
            ((Ω.functor.obj (eM.inverse.obj y)).obj (eN.inverse.obj y')))) (fun a =>
          (congrArg (· ≫ _) (lift_map_right _ _ _).symm).trans ((H.map_comp _ _).symm.trans
            ((congrArg H.map (eD.unitIso.hom.naturality _)).trans (H.map_comp _ _))))
      exact (essImage_nerve_comp V₀' (hG.1 (V₀.obj y)) x).ofIso
        (Functor.isoWhiskerRight (NatIso.op j.symm) ((linearYoneda k L).obj x))
  obtain ⟨⟨K, hK⟩, ⟨α⟩⟩ := essImage_restrictAlong t h
  exact ⟨K, hK, ⟨Functor.isoWhiskerLeft eD.functor α ≪≫
    Functor.isoWhiskerRight eD.unitIso.symm H⟩⟩

end FurtherNotions.KellyProduct
