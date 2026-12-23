import Canon.HigherFusion.FusionTwo.ModuleCells
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricComposite

/-!
# The modifications `ω` and `γ` of a composite of module 2-functors

The cells `compω` and `compγ` of a composite of two module 2-functors satisfy the laws of
modifications. Both proofs use the calculus of natural 2-cells between pasted squares of
`Canon.CategoryTheory.Bicategory.Monoidal.SymmetricComposite`.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃ w₄ v₄ u₄

open CategoryTheory Bicategory SymBicatComp
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace HigherFusion.ModuleTwoFunctor

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {P : Type u₄} [Bicategory.{w₄, v₄} P]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} {D : ModuleTwoCategory MC P}
  (F : ModuleTwoFunctor A B) (G : ModuleTwoFunctor B D)

/-- The action at a pair of natural 2-cells is natural. -/
theorem actNat_natural (D : ActionData MC P) {a b a' b' : C} {x y x' y' : P} {u : a ⟶ a'}
    {v : b ⟶ b'} {p q : a ⟶ b} {p' q' : a' ⟶ b'} {u₂ : x ⟶ x'} {v₂ : y ⟶ y'} {r s : x ⟶ y}
    {r' s' : x' ⟶ y'} {n₁ : u ≫ p' ≅ p ≫ v} {m₁ : u ≫ q' ≅ q ≫ v} {e₁ : p ⟶ q} {e₁' : p' ⟶ q'}
    {n₂ : u₂ ≫ r' ≅ r ≫ v₂} {m₂ : u₂ ≫ s' ≅ s ≫ v₂} {e₂ : r ⟶ s} {e₂' : r' ⟶ s'}
    (h₁ : aux2_IsoNat n₁ m₁ e₁ e₁') (h₂ : aux2_IsoNat n₂ m₂ e₂ e₂') :
    aux2_IsoNat (D.actNat n₁ n₂) (D.actNat m₁ m₂) (D.act.map₂ (e₁ ×ₘ e₂))
      (D.act.map₂ (e₁' ×ₘ e₂')) := by
  have h : aux2_IsoNat (u := u ×ₘ u₂) (v := v ×ₘ v₂) (Iso.prod n₁ n₂) (Iso.prod m₁ m₂)
      (e₁ ×ₘ e₂) (e₁' ×ₘ e₂') := Prod.ext h₁ h₂
  exact aux2_map₂ D.act h

/-- The composition comparison of an action is natural. -/
theorem actComp_natural (D : ActionData MC P) {a b c a' b' c' : C} {x y z x' y' z' : P}
    {u : a ⟶ a'} {v : b ⟶ b'} {w : c ⟶ c'} {p₁ : a ⟶ b} {p₁' : a' ⟶ b'} {p₂ : b ⟶ c}
    {p₂' : b' ⟶ c'} {u₂ : x ⟶ x'} {v₂ : y ⟶ y'} {w₂ : z ⟶ z'} {q₁ : x ⟶ y} {q₁' : x' ⟶ y'}
    {q₂ : y ⟶ z} {q₂' : y' ⟶ z'} (σ₁ : u ≫ p₁' ≅ p₁ ≫ v) (σ₂ : v ≫ p₂' ≅ p₂ ≫ w)
    (τ₁ : u₂ ≫ q₁' ≅ q₁ ≫ v₂) (τ₂ : v₂ ≫ q₂' ≅ q₂ ≫ w₂) :
    aux2_IsoNat (D.actNat (pasteNat σ₁ σ₂) (pasteNat τ₁ τ₂))
      (pasteNat (D.actNat σ₁ τ₁) (D.actNat σ₂ τ₂))
      (D.act.mapComp (p₁ ×ₘ q₁) (p₂ ×ₘ q₂)).hom
      (D.act.mapComp (p₁' ×ₘ q₁') (p₂' ×ₘ q₂')).hom :=
  aux2_mapComp D.act (u := u ×ₘ u₂) (v := v ×ₘ v₂) (w := w ×ₘ w₂)
    (x₁ := p₁ ×ₘ q₁) (x₁' := p₁' ×ₘ q₁') (x₂ := p₂ ×ₘ q₂) (x₂' := p₂' ×ₘ q₂')
    (Iso.prod σ₁ τ₁) (Iso.prod σ₂ τ₂)

omit [Bicategory.{w₂, v₂} M] in
/-- The squares of `χ^G` are natural between the two pastings with a square of `N` whose side in
`C` is an identity square. -/
theorem χNat_move {a a' : C} (f : a ⟶ a') {y y' z z' : N} {p : y ⟶ y'} {q : z ⟶ z'}
    {t : y ⟶ z} {t' : y' ⟶ z'} (n : p ≫ t' ≅ t ≫ q) :
    aux2_IsoNat (pasteNat (D.actNat (idNat f) (G.toPseudofunctor.mapSquare n)) (G.χNat f q))
      (pasteNat (G.χNat f p) (G.toPseudofunctor.mapSquare (B.actNat (idNat f) n)))
      (G.χNat (𝟙 a) t).hom (G.χNat (𝟙 a') t').hom := by
  have h := aux2_strongNat G.χ (p := f ×ₘ p) (x' := 𝟙 a' ×ₘ t') (x := 𝟙 a ×ₘ t)
    (q := f ×ₘ q) (Iso.prod (idNat f) n)
  rw [comp_mapSquare, comp_mapSquare] at h
  have e : ((Pseudofunctor.id C).prod G.toPseudofunctor).mapSquare
      (p := f ×ₘ p) (x' := 𝟙 a' ×ₘ t') (x := 𝟙 a ×ₘ t) (q := f ×ₘ q) (Iso.prod (idNat f) n) =
      Iso.prod (idNat f) (G.toPseudofunctor.mapSquare n) := by
    refine Iso.ext (Prod.ext ?_ rfl)
    change 𝟙 _ ≫ (idNat f).hom ≫ 𝟙 _ = (idNat f).hom
    simp
  rw [e] at h
  exact h

/-- `γ` of a composite of module 2-functors is a modification. -/
theorem compγ_naturality {m m' : M} (x : m ⟶ m') :
    D.actHom (𝟙 MC.tensorUnit.unit) (G.map (F.map x)) ◁ (compγ F G m').hom ≫
        (pasteNat (compχNat F G (𝟙 MC.tensorUnit.unit) x)
          ((F.toPseudofunctor.comp G.toPseudofunctor).mapSquare (A.unitNat x))).hom =
      (D.unitNat (G.map (F.map x))).hom ≫ (compγ F G m).hom ▷ G.map (F.map x) := by
  have key : aux2_IsoNat (D.unitNat (G.map (F.map x)))
      (pasteNat (compχNat F G (𝟙 MC.tensorUnit.unit) x)
        ((F.toPseudofunctor.comp G.toPseudofunctor).mapSquare (A.unitNat x)))
      (compγ F G m).hom (compγ F G m').hom := by
    refine aux2_comp (G.γ_naturality (F.map x) : aux2_IsoNat _ _ _ _) (aux2_comp
      (aux2_whiskerLeft _ (aux2_comp (aux2_map₂ G.toPseudofunctor
        (F.γ_naturality x : aux2_IsoNat _ _ _ _)) (aux2_mapComp G.toPseudofunctor _ _))) ?_)
    refine aux2_congr rfl ?_ (aux2_inv (aux2_assoc _ _ _))
    rw [comp_mapSquare]
    rfl
  exact key

/-- `ω` of a composite of module 2-functors is a modification. -/
theorem compω_naturality {a b a' b' : C} {m m' : M} (f : a ⟶ a') (g : b ⟶ b') (x : m ⟶ m') :
    D.actHom (MC.tensorHom f g) (G.map (F.map x)) ◁ (compω F G a' b' m').hom ≫
        (pasteNat (D.assocNat f g (G.map (F.map x)))
          (pasteNat (D.actNat (idNat f) (compχNat F G g x))
            (compχNat F G f (A.actHom g x)))).hom =
      (pasteNat (compχNat F G (MC.tensorHom f g) x)
          ((F.toPseudofunctor.comp G.toPseudofunctor).mapSquare (A.assocNat f g x))).hom ≫
        (compω F G a b m).hom ▷ G.map (F.map (A.actHom f (A.actHom g x))) := by
  have key : aux2_IsoNat
      (pasteNat (compχNat F G (MC.tensorHom f g) x)
        ((F.toPseudofunctor.comp G.toPseudofunctor).mapSquare (A.assocNat f g x)))
      (pasteNat (D.assocNat f g (G.map (F.map x)))
        (pasteNat (D.actNat (idNat f) (compχNat F G g x)) (compχNat F G f (A.actHom g x))))
      (compω F G a b m).hom (compω F G a' b' m').hom := by
    have move := χNat_move G f (F.χNat g x)
    have mc3 := fun {a b c d a' b' c' d' : N} {u : a ⟶ a'} {v : b ⟶ b'} {w : c ⟶ c'}
        {z : d ⟶ d'} {x₁ : a ⟶ b} {x₂ : b ⟶ c} {x₃ : c ⟶ d} {x₁' : a' ⟶ b'} {x₂' : b' ⟶ c'}
        {x₃' : c' ⟶ d'} (n₁ : u ≫ x₁' ≅ x₁ ≫ v) (n₂ : v ≫ x₂' ≅ x₂ ≫ w)
        (n₃ : w ≫ x₃' ≅ x₃ ≫ z) =>
      (aux2_comp (aux2_mapComp G.toPseudofunctor n₁ (pasteNat n₂ n₃))
        (aux2_whiskerLeft _ (aux2_mapComp G.toPseudofunctor n₂ n₃)) :
        aux2_IsoNat _ _ (G.toPseudofunctor.mapComp₃ x₁ x₂ x₃).hom
          (G.toPseudofunctor.mapComp₃ x₁' x₂' x₃').hom)
    refine aux2_comp (aux2_assoc _ _ _) ?_
    refine aux2_comp (aux2_whiskerLeft _ (aux2_comp
      (aux2_congr (by rw [comp_mapSquare]; rfl) rfl (aux2_inv (aux2_mapComp G.toPseudofunctor _ _)))
      (aux2_comp (aux2_map₂ G.toPseudofunctor (F.ω_naturality f g x : aux2_IsoNat _ _ _ _))
        (mc3 _ _ _)))) ?_
    refine aux2_comp (aux2_inv (aux2_assoc _ _ _)) ?_
    refine aux2_comp (aux2_whiskerRight _
      (G.ω_naturality f g (F.map x) : aux2_IsoNat _ _ _ _)) ?_
    refine aux2_comp (aux2_assoc _ _ _) ?_
    refine aux2_whiskerLeft _ (aux2_comp (aux2_assoc _ _ _) ?_)
    refine aux2_comp (aux2_whiskerLeft _ (aux2_comp (aux2_inv (aux2_assoc _ _ _)) (aux2_comp
      (aux2_whiskerRight _ (aux2_inv (e := G.χNat (𝟙 a) (F.χApp b m))
        (e' := G.χNat (𝟙 a') (F.χApp b' m')) move)) (aux2_assoc _ _ _)))) ?_
    refine aux2_comp (aux2_inv (aux2_assoc _ _ _)) (aux2_whiskerRight _ ?_)
    exact aux2_comp (aux2_inv (e := D.act.mapComp _ _) (e' := D.act.mapComp _ _)
        (actComp_natural D.toActionData _ _ _ _))
      (actNat_natural D.toActionData (aux2_inv (e := (λ_ _).symm) (e' := (λ_ _).symm)
        (aux2_unitor _)) (aux2_id _))
  exact key

end HigherFusion.ModuleTwoFunctor
