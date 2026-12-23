/-
Relative products and external products with module categories that are free of rank one.
-/
import Canon.Lemmas.FusionFieldTheory.Converse.UniversalObject
import Canon.Lemmas.TensorCat.Dual.BilinearLifting
import Canon.Lemmas.TensorCat.Dual.ExternalProduct
import Canon.Lemmas.TensorCat.Finite.DeligneExistence

/-!
# Module categories that are free of rank one

A left module category `N` over `B` is free of rank one on an object `x` when `b ↦ b ⊙ₗ x` is an
equivalence from `B` to `N`.  A balanced transformation of balanced functors on `M × N` is then
given by its components at `x`, and so a relative Deligne tensor product of a semisimple `M` with
`N` is semisimple, whether `N` is semisimple or not.  An external product of two bimodule
categories that are free of rank one as left module categories is again free of rank one.

* `FusionFieldTheory.isSemisimple_of_isRelativeDeligneProduct_free`,
  `FusionFieldTheory.isSemisimple_composite_of_free`: semisimplicity of the relative product.
* `FusionFieldTheory.isEquivalence_actionRight_externalProduct`: external products.
* `FusionFieldTheory.isEquivalence_actionRight_regular`,
  `FusionFieldTheory.isEquivalence_actionRight_regularVect`: the regular examples.
* `FusionFieldTheory.isSemisimple_composite_regular_regularVect`: a composite of a semisimple
  bimodule category with an external product of two regular ones is semisimple.
-/

namespace FusionFieldTheory

open CategoryTheory MonoidalCategory TensorCat TensorCat.FinBimodCat

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

section Extend

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
  {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
  {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]

/-- When `N` is free of rank one on `x`, balanced transformations with equal components at `x`
are equal. -/
theorem balanced_hom_ext_of_free {F G : BalancedFunctor k C M N L} (x : N)
    [(MonoidalLeftAction.actionRight C x).IsEquivalence] {θ θ' : F ⟶ G}
    (h : ∀ m, (θ.natTrans.app m).app x = (θ'.natTrans.app m).app x) : θ = θ' := by
  refine BalancedFunctor.Hom.ext (NatTrans.ext (funext fun m => NatTrans.ext (funext fun n => ?_)))
  let Φ := MonoidalLeftAction.actionRight C x
  let φ : Φ.objPreimage n ⊙ₗ x ≅ n := Φ.objObjPreimageIso n
  have e : (θ.natTrans.app m).app (Φ.objPreimage n ⊙ₗ x) =
      (θ'.natTrans.app m).app (Φ.objPreimage n ⊙ₗ x) := by
    rw [← cancel_epi (F.balancing m (Φ.objPreimage n) x).hom, θ.comm, θ'.comm, h]
  rw [← cancel_epi ((F.functor.obj m).map φ.hom), NatTrans.naturality, NatTrans.naturality, e]

/-- When `N` is free of rank one on `x`, every natural transformation between the restrictions
of two balanced functors to `x` extends to a balanced transformation. -/
theorem exists_balanced_hom_of_free (F G : BalancedFunctor k C M N L) (x : N)
    [(MonoidalLeftAction.actionRight C x).IsEquivalence]
    (τ : F.functor.flip.obj x ⟶ G.functor.flip.obj x) :
    ∃ θ : F ⟶ G, ∀ m, (θ.natTrans.app m).app x = τ.app m := by
  let Φ := MonoidalLeftAction.actionRight C x
  -- the component at `(m, c ⊙ₗ x)`
  let T : ∀ (m : M) (c : C), (F.functor.obj m).obj (c ⊙ₗ x) ⟶ (G.functor.obj m).obj (c ⊙ₗ x) :=
    fun m c => (F.balancing m c x).inv ≫ τ.app (m ⊙ᵣ c) ≫ (G.balancing m c x).hom
  have hT : ∀ {m m' : M} {c c' : C} (f : m ⟶ m') (g : c ⟶ c'),
      (F.functor.map f).app (c ⊙ₗ x) ≫ (F.functor.obj m').map (g ⊵ₗ x) ≫ T m' c' =
        T m c ≫ (G.functor.map f).app (c ⊙ₗ x) ≫ (G.functor.obj m').map (g ⊵ₗ x) := by
    intro m m' c c' f g
    have hF := F.balancing_naturality f g (𝟙 x)
    have hG := G.balancing_naturality f g (𝟙 x)
    have hτ := τ.naturality (f ⊙ᵣₘ g)
    simp only [CategoryTheory.Functor.map_id, Category.id_comp,
      MonoidalLeftAction.actionHom_id] at hF hG
    simp only [Functor.flip_obj_map] at hτ
    rw [← cancel_epi (F.balancing m c x).hom, ← reassoc_of% hF]
    simp only [T, Iso.hom_inv_id_assoc, Category.assoc]
    rw [reassoc_of% hτ, hG]
  -- the component at any object
  let φ : ∀ n : N, Φ.objPreimage n ⊙ₗ x ≅ n := fun n => Φ.objObjPreimageIso n
  let t : ∀ (m : M) (n : N), (F.functor.obj m).obj n ⟶ (G.functor.obj m).obj n := fun m n =>
    (F.functor.obj m).map (φ n).inv ≫ T m (Φ.objPreimage n) ≫ (G.functor.obj m).map (φ n).hom
  have ht : ∀ {m m' : M} {c : C} {n : N} (f : m ⟶ m') (g : c ⊙ₗ x ⟶ n),
      (F.functor.map f).app (c ⊙ₗ x) ≫ (F.functor.obj m').map g ≫ t m' n =
        T m c ≫ (G.functor.map f).app (c ⊙ₗ x) ≫ (G.functor.obj m').map g := by
    intro m m' c n f g
    obtain ⟨g₀, hg₀⟩ := Φ.map_surjective (g ≫ (φ n).inv)
    have e : g = g₀ ⊵ₗ x ≫ (φ n).hom := (Iso.comp_inv_eq _).1 hg₀.symm
    subst e
    simp only [t, Functor.map_comp, Category.assoc, Iso.map_hom_inv_id_assoc]
    rw [reassoc_of% (hT f g₀)]
  have ht' : ∀ (m : M) {c : C} {n : N} (g : c ⊙ₗ x ⟶ n),
      (F.functor.obj m).map g ≫ t m n = T m c ≫ (G.functor.obj m).map g := by
    intro m c n g
    simpa using ht (𝟙 m) g
  have hnat : ∀ {m m' : M} {n n' : N} (f : m ⟶ m') (g : n ⟶ n'),
      (F.functor.map f).app n ≫ (F.functor.obj m').map g ≫ t m' n' =
        t m n ≫ (G.functor.map f).app n ≫ (G.functor.obj m').map g := by
    intro m m' n n' f g
    rw [← cancel_epi ((F.functor.obj m).map (φ n).hom), reassoc_of% (ht' m (φ n).hom),
      NatTrans.naturality_assoc, ← Functor.map_comp_assoc, ht f ((φ n).hom ≫ g),
      NatTrans.naturality_assoc, ← Functor.map_comp]
  refine ⟨{
    natTrans :=
      { app := fun m =>
          { app := t m
            naturality := fun n n' g => by simpa using hnat (𝟙 m) g }
        naturality := fun m m' f => by
          ext n
          simpa using hnat f (𝟙 n) }
    comm := fun m c n => ?_ }, fun m => ?_⟩
  · -- compatibility with the balancings, by the pentagon
    have hFn := F.balancing_naturality (𝟙 m) (𝟙 c) (φ n).hom
    have hGn := G.balancing_naturality (𝟙 m) (𝟙 c) (φ n).hom
    simp only [MonoidalRightAction.actionHom_id, MonoidalLeftAction.id_actionHom,
      CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp,
      MonoidalRightAction.id_actionHomLeft] at hFn hGn
    have h₁ := ht' (m ⊙ᵣ c) (φ n).hom
    have h₂ := ht' m ((αₗ c (Φ.objPreimage n) x).hom ≫ c ⊴ₗ (φ n).hom)
    have hτ := τ.naturality (αᵣ m c (Φ.objPreimage n)).hom
    simp only [Functor.flip_obj_map] at hτ
    dsimp only
    rw [← cancel_epi ((F.functor.obj (m ⊙ᵣ c)).map (φ n).hom), ← Category.assoc, hFn,
      Category.assoc, reassoc_of% h₁, hGn,
      ← cancel_epi (F.balancing (m ⊙ᵣ c) (Φ.objPreimage n) x).hom,
      ← cancel_epi ((F.functor.map (αᵣ m c (Φ.objPreimage n)).hom).app x),
      reassoc_of% (F.pentagon m c (Φ.objPreimage n) x), ← Functor.map_comp_assoc, h₂]
    simp only [T, Functor.map_comp, Category.assoc, Iso.hom_inv_id_assoc]
    have hp := G.pentagon m c (Φ.objPreimage n) x
    rw [reassoc_of% hτ, reassoc_of% hp]
  · -- the component at `x`
    have h := ht' m (λₗ x : 𝟙_ C ⊙ₗ x ≅ x).hom
    have hτ := τ.naturality (ρᵣ m : m ⊙ᵣ 𝟙_ C ≅ m).hom
    simp only [Functor.flip_obj_map] at hτ
    dsimp only
    rw [← cancel_epi ((F.functor.obj m).map (λₗ x : 𝟙_ C ⊙ₗ x ≅ x).hom), h,
      ← cancel_epi (F.balancing m (𝟙_ C) x).hom, reassoc_of% (F.triangle m x)]
    simp only [T, Category.assoc, Iso.hom_inv_id_assoc]
    rw [hτ, G.triangle]

end Extend

section Semisimple

variable {k : Type w} [Field k] {B : Type (w + 1)} [Category.{w} B] [MonoidalCategory B]
  {M : Type (w + 1)} [Category.{w} M] [Preadditive M] [Linear k M] [MonoidalRightAction B M]
  {N : Type (w + 1)} [Category.{w} N] [Preadditive N] [Linear k N] [MonoidalLeftAction B N]
  {P : Type (w + 1)} [Category.{w} P] [Preadditive P] [Linear k P]

/-- A relative Deligne tensor product of a finite semisimple category with a module category
that is free of rank one is semisimple. -/
theorem isSemisimple_of_isRelativeDeligneProduct_free [IsFiniteAbelian k M] [IsSemisimple M]
    [IsLocallyFinite k P] {T : BalancedFunctor k B M N P} (hT : IsRelativeDeligneProduct k T)
    (x : N) [(MonoidalLeftAction.actionRight B x).IsEquivalence] : IsSemisimple P := by
  refine IsRelativeDeligneProduct.isSemisimple_of_lifting k hT fun F G H θ φ hθ => ?_
  obtain ⟨τ, hτ⟩ := IsFiniteAbelian.exists_natTrans_lift_of_isSemisimple k
    (F.isRightExactBilinear.2 x) (G.isRightExactBilinear.2 x)
    (((flipFunctor _ _ _).map θ.natTrans).app x) (((flipFunctor _ _ _).map φ.natTrans).app x)
    (fun m => hθ m x)
  obtain ⟨ψ, hψ⟩ := exists_balanced_hom_of_free H F x τ
  refine ⟨ψ, balanced_hom_ext_of_free x fun m => ?_⟩
  change (ψ.natTrans.app m).app x ≫ (θ.natTrans.app m).app x = _
  rw [hψ]
  exact congrArg (fun t => t.app m) hτ

end Semisimple

variable {k : Type w} [Field k]

/-- A composite of a semisimple bimodule category with one that is free of rank one as a left
module category is semisimple. -/
theorem isSemisimple_composite_of_free {A B C : FinTensorCat.{w, w, w + 1} k}
    {M : FinBimodCat k A B} {N : FinBimodCat k B C} {P : FinBimodCat k A C}
    (c : Composite M N P) [IsSemisimple M.carrier] (x : N.carrier)
    [(MonoidalLeftAction.actionRight B.carrier x).IsEquivalence] : IsSemisimple P.carrier :=
  isSemisimple_of_isRelativeDeligneProduct_free c.isRelativeDeligneProduct x

/-- The regular bimodule category is free of rank one on the unit object. -/
theorem isEquivalence_actionRight_regular (C : FinTensorCat.{w, w, w + 1} k) :
    (MonoidalLeftAction.actionRight C.carrier 
      (show (regular C).carrier from 𝟙_ C.carrier)).IsEquivalence :=
  @Functor.isEquivalence_of_iso _ _ _ _ _ _ (rightUnitorNatIso C.carrier).symm
    (Functor.isEquivalence_refl (C := C.carrier))

/-- The regular bimodule category to vector spaces is free of rank one on the unit object. -/
theorem isEquivalence_actionRight_regularVect (C : FinTensorCat.{w, w, w + 1} k) :
    (MonoidalLeftAction.actionRight C.carrier 
      (show (regularVect C).carrier from 𝟙_ C.carrier)).IsEquivalence :=
  @Functor.isEquivalence_of_iso _ _ _ _ _ _ (rightUnitorNatIso C.carrier).symm
    (Functor.isEquivalence_refl (C := C.carrier))

variable {A₁ A₂ A B₁ B₂ B : FinTensorCat.{w, w, w + 1} k}

/-- An external product of two bimodule categories that are free of rank one as left module
categories, on `m` and `n`, is free of rank one on `m ⊠ n`. -/
theorem isEquivalence_actionRight_externalProduct {M : FinBimodCat k A₁ B₁}
    {N : FinBimodCat k A₂ B₂} {TA : FinTensorCat.Product A₁ A₂ A}
    {TB : FinTensorCat.Product B₁ B₂ B} {P : FinBimodCat k A B}
    (e : ExternalProduct M N TA TB P) (m : M.carrier) (n : N.carrier)
    [(MonoidalLeftAction.actionRight A₁.carrier m).IsEquivalence]
    [(MonoidalLeftAction.actionRight A₂.carrier n).IsEquivalence] :
    (MonoidalLeftAction.actionRight A.carrier ((e.functor.obj m).obj n)).IsEquivalence := by
  let Φ := MonoidalLeftAction.actionRight A.carrier ((e.functor.obj m).obj n)
  let E₁ := MonoidalLeftAction.actionRight A₁.carrier m
  let E₂ := MonoidalLeftAction.actionRight A₂.carrier n
  have h := e.isDeligneTensorProduct.precomp_of_isEquivalence E₁ (M.leftAction_bilinear.2 m) E₂
    (N.leftAction_bilinear.2 n)
  refine TA.isDeligneTensorProduct.isEquivalence_of_postcomp Φ (P.leftAction_bilinear.2 _)
    (IsDeligneTensorProduct.of_iso (NatIso.ofComponents
      (fun a₁ => NatIso.ofComponents (fun a₂ => e.leftIso a₁ a₂ m n) ?_) ?_) h)
  · intro a₂ a₂' g
    have := e.leftIso_naturality (𝟙 a₁) g (𝟙 m) (𝟙 n)
    simpa [Φ, E₁, E₂, MonoidalLeftAction.curriedAction] using this
  · intro a₁ a₁' f
    ext a₂
    have := e.leftIso_naturality f (𝟙 a₂) (𝟙 m) (𝟙 n)
    simpa [Φ, E₁, E₂, MonoidalLeftAction.curriedAction, NatIso.ofComponents] using this

/-- A composite of a semisimple bimodule category to `E = D ⊠ C` with an external product of
the regular bimodule category of `D` and the regular one of `C` to vector spaces is
semisimple. -/
theorem isSemisimple_composite_regular_regularVect {A C D E F : FinTensorCat.{w, w, w + 1} k}
    {P : FinTensorCat.Product D C E} {U : FinTensorCat.Product D (FinTensorCat.vect k) F}
    {coev : FinBimodCat k A E} [IsSemisimple coev.carrier] {K : FinBimodCat k E F}
    (eK : ExternalProduct (regular D) (regularVect C) P U K) {Z : FinBimodCat k A F}
    (c : Composite coev K Z) : IsSemisimple Z.carrier := by
  let d : (regular D).carrier := 𝟙_ D.carrier
  let x : (regularVect C).carrier := 𝟙_ C.carrier
  have : (MonoidalLeftAction.actionRight D.carrier d).IsEquivalence :=
    isEquivalence_actionRight_regular D
  have : (MonoidalLeftAction.actionRight C.carrier x).IsEquivalence :=
    isEquivalence_actionRight_regularVect C
  have := isEquivalence_actionRight_externalProduct eK d x
  exact isSemisimple_composite_of_free c ((eK.functor.obj d).obj x)

end FusionFieldTheory
