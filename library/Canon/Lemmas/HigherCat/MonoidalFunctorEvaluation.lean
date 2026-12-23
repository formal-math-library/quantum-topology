import Canon.HigherCat.Pointed
import Canon.Lemmas.Checks.Localization.Restriction
import Canon.Lemmas.HigherCat.MonoidalFunctorCategory

/-!
# The evaluation functor of the symmetric monoidal functors

Let `A` and `B` be symmetric monoidal `(∞, n)`-categories.  A functor from an `(∞, n)`-category `E`
to the `(∞, n)`-category of symmetric monoidal functors from `A` to `B` is a functor from `E × A` to
`B` that is symmetric monoidal in `A`.  Followed by evaluation at an object `p` of `A` it is the
restriction of this functor to `E × {p}`.

## Main results

* `HigherCat.symmMonoidalFun.exists_equiv_eval`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open Checks.DiagramLocalization (restriction restriction_eq)
open FurtherTheorems.TangleHypothesis (evaluationFamily evaluationFamily_apply
  exists_equiv_coherentHom_id isReplete_toSpaces toSpaces)
open Published3.VogtTheorem (levelwise)

namespace HigherCat

variable {n : ℕ} {J : Type} [SmallCategory J]

/-- A diagram of `(∞, n)`-categories at one object of the shape, written as a restriction. -/
def InftyNCat.flattenSectR (m : J) : (evaluation J (InftyNCat.{u} n)).obj m ⋙ toSpaces n ≅
    InftyNCat.flatten n J ⋙ (Functor.whiskeringLeft _ _ SSet.{u}).obj (Prod.sectR m _) :=
  NatIso.ofComponents (fun W => NatIso.ofComponents (fun _ => Iso.refl _) fun {k k'} f => by
    change (W.obj m).obj.map f ≫ 𝟙 _ = 𝟙 _ ≫ (W.map (𝟙 m)).hom.app k ≫ (W.obj m).obj.map f
    rw [W.map_id]
    rfl) fun f => NatTrans.ext (funext fun k => rfl)

/-- The functor from an `(∞, n)`-category to its product with another one that is constant at an
object in the second factor. -/
def InftyNCat.sliceAt (E : InftyNCat.{u} n) {A : InftyNCat.{u} n} (p : A.obj.Obj) : E ⟶ E ⊗ A :=
  lift (𝟙 E) ⟨E.obj.constAt p⟩

/-- It is natural. -/
theorem InftyNCat.sliceAt_naturality {E E' A : InftyNCat.{u} n} (f : E ⟶ E') (p : A.obj.Obj) :
    E.sliceAt p ≫ f ▷ A = f ≫ E'.sliceAt p := by
  refine CartesianMonoidalCategory.hom_ext _ _ (by simp [sliceAt]) ?_
  rw [Category.assoc, whiskerRight_snd, Category.assoc, sliceAt, sliceAt, lift_snd, lift_snd]
  exact InducedCategory.Hom.ext (NUpleSimplicialSpace.comp_constAt f.hom p).symm

/-- The evaluation at an object is the restriction of the evaluation of coherent transformations. -/
theorem symmMonoidalFun.eval_eq (A B : SegalGamma ⥤ InftyNCat.{u} n)
    (hX : IsCompleteNFoldSegal
      (symmMonoidalFun (A ⋙ ObjectProperty.ι _) (B ⋙ ObjectProperty.ι _)))
    (p : (A.obj (1 : ℕ)).obj.Obj) :
    (coherentNat.precomp (InftyNCat.sliceAt ⟨_, hX⟩ p).hom (B.obj (1 : ℕ)).obj).app (op ⦋0⦌)
      ((restriction (Prod.sectR (C := SegalGamma) (1 : ℕ) _)
        ((InftyNCat.flattenSectR (J := SegalGamma) (1 : ℕ)).app ((Functor.const _).obj ⟨_, hX⟩ ⊗ A))
          ((InftyNCat.flattenSectR (J := SegalGamma) (1 : ℕ)).app B)).app (op ⦋0⦌)
        ((coherentNat.precomp ((InftyNCat.flattenProdIso A).hom.app ⟨_, hX⟩) _).app (op ⦋0⦌)
          (evaluationFamily (CategoryTheory.Prod.snd SegalGamma _)
            ((InftyNCat.flatten n SegalGamma).obj A) ((InftyNCat.flatten n SegalGamma).obj B)))) =
      symmMonoidalFun.eval (B ⋙ ObjectProperty.ι _) p := by
  refine Subtype.ext (funext fun m => funext fun σ => SSet.hom_ext fun Δ =>
    ConcreteCategory.hom_ext _ _ fun ⟨Z, t, v⟩ => ?_)
  exact evaluationFamily_apply (CategoryTheory.Prod.snd SegalGamma _)
    ((InftyNCat.flatten n SegalGamma).obj A) ((InftyNCat.flatten n SegalGamma).obj B)
      (σ ⋙ Prod.sectR (C := SegalGamma) (1 : ℕ) _) _ Z t v

/-- **The evaluation functor restricts to an object.**  The isomorphism classes of functors `F` from
an `(∞, n)`-category `E` to the symmetric monoidal functors from `A` to `B` are those of functors
`e F` from `E × A` to `B` that are symmetric monoidal in `A`, and `F` followed by evaluation at an
object `p` of `A` is the restriction of `e F` to `E × {p}`.  Here `c` identifies the morphisms of
the homotopy category with the classes of coherent transformations, and `R` takes the underlying
`(∞, n)`-category. -/
theorem symmMonoidalFun.exists_equiv_eval {H H' : Type*} [Category* H] [Category* H']
    (L : InftyNCat.{u} n ⥤ H) [L.IsLocalization fun _ _ f => ∀ k, IsWeakEquivalence (f.hom.app k)]
    (L' : (SegalGamma ⥤ InftyNCat.{u} n) ⥤ H')
    [L'.IsLocalization fun _ _ f => ∀ m k, IsWeakEquivalence ((f.app m).hom.app k)]
    {R : H' ⥤ H} (q : L' ⋙ R ≅ (evaluation _ _).obj (1 : ℕ) ⋙ L)
    (A B : SegalGamma ⥤ InftyNCat.{u} n) :
    ∃ (hX : IsCompleteNFoldSegal
        (symmMonoidalFun (A ⋙ ObjectProperty.ι _) (B ⋙ ObjectProperty.ι _)))
      (e : ∀ E, (L.obj E ⟶ L.obj ⟨_, hX⟩) ≃ (L'.obj ((Functor.const _).obj E ⊗ A) ⟶ L'.obj B))
      (c : ∀ E, (L.obj E ⟶ L.obj (B.obj (1 : ℕ))) ≃
        SSet.π₀ (coherentNat E.obj (B.obj (1 : ℕ)).obj)),
      (∀ {E E' : InftyNCat.{u} n} (f : E ⟶ E') (F : L.obj E' ⟶ L.obj ⟨_, hX⟩),
        e E (L.map f ≫ F) = L'.map ((Functor.const _).map f ▷ A) ≫ e E' F) ∧
      (∀ {E : InftyNCat.{u} n} (f : E ⟶ B.obj (1 : ℕ)),
        c E (L.map f) = SSet.π₀.mk (coherentNat.ofNatTrans f.hom)) ∧
      (∀ {E E' : InftyNCat.{u} n} (f : E ⟶ E') (F : L.obj E' ⟶ L.obj (B.obj (1 : ℕ))),
        c E (L.map f ≫ F) = SSet.mapπ₀ (coherentNat.precomp f.hom _) (c E' F)) ∧
      ∀ (p : (A.obj (1 : ℕ)).obj.Obj) (E : InftyNCat.{u} n) (F : L.obj E ⟶ L.obj ⟨_, hX⟩),
        F ≫ (c _).symm (SSet.π₀.mk (symmMonoidalFun.eval (B ⋙ ObjectProperty.ι _) p)) =
          L.map (E.sliceAt p) ≫ q.inv.app ((Functor.const _).obj E ⊗ A) ≫ R.map (e E F) ≫
            q.hom.app B := by
  have : L.IsLocalization ((levelwise _).inverseImage (toSpaces n)) := ‹L.IsLocalization _›
  have : L'.IsLocalization ((levelwise _).inverseImage (InftyNCat.flatten n SegalGamma)) := by
    rwa [InftyNCat.inverseImage_flatten]
  have hX := Checks.FunctorSpace.isCompleteNFoldSegal_symmMonoidalFun (A ⋙ toSpaces n)
    (B := B ⋙ toSpaces n) fun m => (B.obj m).property
  obtain ⟨e₂, he₂, he₂'⟩ :=
    Checks.DiagramLocalization.exists_equiv InftyNCat.isReplete_flatten L' B
  obtain ⟨e, he, he'⟩ := exists_equiv_coherentHom_id L L'
    (InftyNCat.isReplete_flatten.kanComplex B) e₂ he₂' hX (InftyNCat.flattenProdIso A)
  obtain ⟨c, hc, hc'⟩ :=
    Checks.DiagramLocalization.exists_equiv isReplete_toSpaces L (B.obj (1 : ℕ))
  refine ⟨hX, e, c, he, hc, hc', fun p E F => ?_⟩
  let ψ (E : InftyNCat.{u} n) (F : L.obj E ⟶ L.obj ⟨_, hX⟩) : L.obj E ⟶ L.obj (B.obj (1 : ℕ)) :=
    L.map (E.sliceAt p) ≫ q.inv.app ((Functor.const _).obj E ⊗ A) ≫ R.map (e E F) ≫ q.hom.app B
  have hψ : c ⟨_, hX⟩ (ψ ⟨_, hX⟩ (𝟙 _)) = SSet.π₀.mk
      (symmMonoidalFun.eval (A := A ⋙ ObjectProperty.ι _) (B ⋙ ObjectProperty.ι _) p) := by
    refine (hc' (InftyNCat.sliceAt ⟨_, hX⟩ p) _).trans ?_
    have h := restriction_eq (InftyNCat.flattenSectR (J := SegalGamma) (1 : ℕ)) L'
      ((levelwise _).inverseImage (InftyNCat.flatten n SegalGamma)) L q (fun a => e₂ a)
      ((congrArg (e₂ B) (L'.map_id B).symm).trans (he₂ (𝟙 B))) he₂' c
      ((congrArg (c _) (L.map_id _).symm).trans (hc (𝟙 _))) hc' (e ⟨_, hX⟩ (𝟙 _))
    refine (congrArg (SSet.mapπ₀ (coherentNat.precomp (InftyNCat.sliceAt ⟨_, hX⟩ p).hom _))
      (h.trans (congrArg (SSet.mapπ₀ _) he'))).trans ?_
    exact congrArg SSet.π₀.mk (symmMonoidalFun.eval_eq A B hX p)
  have hn {E E' : InftyNCat.{u} n} (f : E ⟶ E') (F : L.obj E' ⟶ L.obj ⟨_, hX⟩) :
      ψ E (L.map f ≫ F) = L.map f ≫ ψ E' F := by
    let g := (Functor.const SegalGamma).map f ▷ A
    let i (E : InftyNCat.{u} n) := q.inv.app ((Functor.const SegalGamma).obj E ⊗ A)
    have h₁ : R.map (e E (L.map f ≫ F)) = R.map (L'.map g) ≫ R.map (e E' F) :=
      (congrArg R.map (he f F)).trans (R.map_comp _ _)
    have h₂ : L.map (E.sliceAt p) ≫ i E ≫ R.map (L'.map g) =
        L.map f ≫ L.map (E'.sliceAt p) ≫ i E' := by
      refine (congrArg (L.map (E.sliceAt p) ≫ ·) (q.inv.naturality g).symm).trans ?_
      refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
      refine congrArg (· ≫ i E') ((L.map_comp _ _).symm.trans (Eq.trans ?_ (L.map_comp _ _)))
      exact congrArg L.map (InftyNCat.sliceAt_naturality f p)
    refine (congrArg (fun t => L.map (E.sliceAt p) ≫ i E ≫ t ≫ q.hom.app B) h₁).trans ?_
    have h₃ {a b c d a' b' z : H} {k₁ : a ⟶ b} {k₂ : b ⟶ c} {k₃ : c ⟶ d} {l₁ : a ⟶ a'}
        {l₂ : a' ⟶ b'} {l₃ : b' ⟶ d} (hk : k₁ ≫ k₂ ≫ k₃ = l₁ ≫ l₂ ≫ l₃) (r : d ⟶ z) :
        k₁ ≫ k₂ ≫ k₃ ≫ r = l₁ ≫ l₂ ≫ l₃ ≫ r := by
      simpa using congrArg (· ≫ r) hk
    refine (congrArg (L.map (E.sliceAt p) ≫ i E ≫ ·) (Category.assoc _ _ _)).trans ?_
    exact h₃ h₂ _
  have h := Checks.LocalizedHom.app_map_eq L ((levelwise _).inverseImage (toSpaces n))
    (F := yoneda.obj (L.obj ⟨_, hX⟩)) (G := yoneda.obj (L.obj (B.obj (1 : ℕ)))) ψ hn F (𝟙 _)
  refine (congrArg (F ≫ ·) ((Equiv.symm_apply_eq _).2 hψ.symm)).trans (h.symm.trans ?_)
  exact congrArg (ψ E) (Category.comp_id F)

end HigherCat
