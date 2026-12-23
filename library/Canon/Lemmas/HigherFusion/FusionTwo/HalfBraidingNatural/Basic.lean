/-
Squares of composite half-braidings.
-/
import Canon.HigherFusion.FusionTwo.HalfBraiding
import Canon.Lemmas.Bicategory.TensorSquares

/-!
# Squares of composite half-braidings

`tensorSquare σ τ` is the naturality square of a composite half-braiding `tensorFamily h k`, from
squares `σ` of `h` and `τ` of `k` over 1-morphisms `p`, `q` of the braided objects and `g` of the
object they pass.  At identities `p`, `q` it is `tensorFamilySquares` up to the unit comparison of
the legs (`legsComm_tensorFamilySquares`), and the square in which `p ⊗ 1` passes `g` is the
interchange (`legsComm_interchange`).

The composition comparisons `leftComp` and `rightComp` satisfy the modification law between
tensored squares.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion

variable {M : Type u} [Bicategory.{w, v} M] {S : TensorAssociator M}

section Comparisons

variable {x x' a b c a' b' c' : M} {p : x ⟶ x'} {u : a ⟶ a'} {v : b ⟶ b'} {w' : c ⟶ c'}
  {f : a ⟶ b} {g : b ⟶ c} {f' : a' ⟶ b'} {g' : b' ⟶ c'} (m₁ : u ≫ f' ≅ f ≫ v)
  (m₂ : v ≫ g' ≅ g ≫ w')

/-- `leftComp` is the unit comparison of the fixed factor followed by the inverse tensorator. -/
theorem leftComp_eq : leftComp (S := S) x f g =
    S.tensorHomIso (ρ_ (𝟙 x)).symm (Iso.refl (f ≫ g)) ≪≫
      (tensorator S.tensor (𝟙 x) (𝟙 x) f g).symm :=
  rfl

/-- `rightComp` is the unit comparison of the fixed factor followed by the inverse tensorator. -/
theorem rightComp_eq : rightComp (S := S) f g x =
    S.tensorHomIso (Iso.refl (f ≫ g)) (λ_ (𝟙 x)).symm ≪≫
      (tensorator S.tensor f g (𝟙 x) (𝟙 x)).symm :=
  rfl

/-- `leftComp` satisfies the modification law. -/
theorem leftComp_squareComm :
    SquareComm (S.tensorNat (idNat p) (pasteNat m₁ m₂))
      (pasteNat (S.tensorNat (idNat p) m₁) (S.tensorNat (idNat p) m₂))
      (leftComp x f g).hom (leftComp x' f' g').hom := by
  rw [leftComp_eq, leftComp_eq]
  refine (S.tensorHomIso_squareComm ?_ (SquareComm.refl _)).comp
    (S.tensorator_inv_squareComm _ _ _ _)
  exact (SquareComm.rightUnitor_hom _).inv (ρ_ _) (ρ_ _)

/-- `leftComp` inverted satisfies the modification law. -/
theorem leftComp_inv_squareComm :
    SquareComm (pasteNat (S.tensorNat (idNat p) m₁) (S.tensorNat (idNat p) m₂))
      (S.tensorNat (idNat p) (pasteNat m₁ m₂)) (leftComp x f g).inv (leftComp x' f' g').inv :=
  (leftComp_squareComm m₁ m₂).inv _ _

/-- `rightComp` satisfies the modification law. -/
theorem rightComp_squareComm :
    SquareComm (S.tensorNat (pasteNat m₁ m₂) (idNat p))
      (pasteNat (S.tensorNat m₁ (idNat p)) (S.tensorNat m₂ (idNat p)))
      (rightComp f g x).hom (rightComp f' g' x').hom := by
  rw [rightComp_eq, rightComp_eq]
  exact (S.tensorHomIso_squareComm (SquareComm.refl _)
    (SquareComm.leftUnitor_inv (idNat p))).comp (S.tensorator_inv_squareComm _ _ _ _)

/-- `rightComp` inverted satisfies the modification law. -/
theorem rightComp_inv_squareComm :
    SquareComm (pasteNat (S.tensorNat m₁ (idNat p)) (S.tensorNat m₂ (idNat p)))
      (S.tensorNat (pasteNat m₁ m₂) (idNat p)) (rightComp f g x).inv (rightComp f' g' x').inv :=
  (rightComp_squareComm m₁ m₂).inv _ _

end Comparisons

section Sections

variable {b c b' c' : M} {u : b ⟶ b'} {v : c ⟶ c'} {f : b ⟶ c} {f' : b' ⟶ c'}

/-- The image of a square under `a ⊗ −`. -/
theorem tensorLeftBy_mapSquare (a : M) (σ : u ≫ f' ≅ f ≫ v) :
    (tensorLeftBy S a).mapSquare σ = S.tensorNat (idNat (𝟙 a)) σ := by
  ext
  show ((S.tensor.mapComp (𝟙 a ×ₘ u) (𝟙 a ×ₘ f')).inv ≫
      S.tensor.map₂ ((ρ_ (𝟙 a)).hom ×ₘ 𝟙 (u ≫ f'))) ≫ S.tensor.map₂ (𝟙 (𝟙 a) ×ₘ σ.hom) ≫
      S.tensor.map₂ ((ρ_ (𝟙 a)).inv ×ₘ 𝟙 (f ≫ v)) ≫
      (S.tensor.mapComp (𝟙 a ×ₘ f) (𝟙 a ×ₘ v)).hom = _
  rw [Category.assoc, ← PrelaxFunctor.map₂_comp_assoc, ← PrelaxFunctor.map₂_comp_assoc]
  exact congrArg (fun t => _ ≫ S.tensor.map₂ t ≫ _)
    (Prod.ext (by simp [idNat, unitors_inv_equal]) (by simp [idNat]))

/-- The image of a square under `− ⊗ a`. -/
theorem tensorRightBy_mapSquare (a : M) (σ : u ≫ f' ≅ f ≫ v) :
    (tensorRightBy S a).mapSquare σ = S.tensorNat σ (idNat (𝟙 a)) := by
  ext
  show ((S.tensor.mapComp (u ×ₘ 𝟙 a) (f' ×ₘ 𝟙 a)).inv ≫
      S.tensor.map₂ (𝟙 (u ≫ f') ×ₘ (λ_ (𝟙 a)).hom)) ≫ S.tensor.map₂ (σ.hom ×ₘ 𝟙 (𝟙 a)) ≫
      S.tensor.map₂ (𝟙 (f ≫ v) ×ₘ (λ_ (𝟙 a)).inv) ≫
      (S.tensor.mapComp (f ×ₘ 𝟙 a) (v ×ₘ 𝟙 a)).hom = _
  rw [Category.assoc, ← PrelaxFunctor.map₂_comp_assoc, ← PrelaxFunctor.map₂_comp_assoc]
  exact congrArg (fun t => _ ≫ S.tensor.map₂ t ≫ _)
    (Prod.ext (by simp [idNat]) (by simp [idNat, unitors_equal, unitors_inv_equal]))

/-- The cells of a pseudonatural family `a ⊗ x ⟶ x ⊗ a`, inverted, satisfy the modification
law. -/
theorem naturality_inv_squareComm {a : M} (η : tensorLeftBy S a ⟶ tensorRightBy S a)
    (σ : u ≫ f' ≅ f ≫ v) :
    SquareComm (pasteNat (η.naturality u) (S.tensorNat σ (idNat (𝟙 a))))
      (pasteNat (S.tensorNat (idNat (𝟙 a)) σ) (η.naturality v))
      (η.naturality f).inv (η.naturality f').inv := by
  rw [← tensorLeftBy_mapSquare, ← tensorRightBy_mapSquare]
  exact Pseudofunctor.StrongTrans.naturality_inv_squareComm η σ

end Sections

section Square

variable {a b a' b' x x' : M} {hx : S.tensorObj a x ⟶ S.tensorObj x a}
  {kx : S.tensorObj b x ⟶ S.tensorObj x b} {hx' : S.tensorObj a' x' ⟶ S.tensorObj x' a'}
  {kx' : S.tensorObj b' x' ⟶ S.tensorObj x' b'} {p : a ⟶ a'} {q : b ⟶ b'} {g : x ⟶ x'}

/-- The square of a composite half-braiding over `p ⊗ q` and `g`, from squares of the factors
over `p` and `g` and over `q` and `g`. -/
abbrev tensorSquare (σ : S.tensorHom p g ≫ hx' ≅ hx ≫ S.tensorHom g p)
    (τ : S.tensorHom q g ≫ kx' ≅ kx ≫ S.tensorHom g q) :
    S.tensorHom (S.tensorHom p q) g ≫
        (S.assocApp a' b' x' ≫ S.tensorHom (𝟙 a') kx' ≫ S.assocInvApp a' x' b' ≫
          S.tensorHom hx' (𝟙 b') ≫ S.assocApp x' a' b') ≅
      (S.assocApp a b x ≫ S.tensorHom (𝟙 a) kx ≫ S.assocInvApp a x b ≫
          S.tensorHom hx (𝟙 b) ≫ S.assocApp x a b) ≫ S.tensorHom g (S.tensorHom p q) :=
  pasteNat (S.assocNat p q g)
    (pasteNat (S.tensorNat (idNat p) τ)
      (pasteNat (S.assocInvNat p g q)
        (pasteNat (S.tensorNat σ (idNat q)) (S.assocNat g p q))))

/-- A square respects the identity 2-morphisms of its tensored legs. -/
theorem legsComm_id (σ : S.tensorHom p g ≫ hx' ≅ hx ≫ S.tensorHom g p) :
    LegsComm σ σ (S.tensor.map₂ (𝟙 p ×ₘ 𝟙 g)) (S.tensor.map₂ (𝟙 g ×ₘ 𝟙 p)) := by
  have h : LegsComm σ σ (S.tensor.map₂ (𝟙 (p ×ₘ g))) (S.tensor.map₂ (𝟙 (g ×ₘ p))) := by
    rw [PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]
    exact LegsComm.refl σ
  exact h

/-- The square of a composite half-braiding respects 2-morphisms between the legs. -/
theorem legsComm_tensorSquare {p₂ : a ⟶ a'} {q₂ : b ⟶ b'} {g₂ : x ⟶ x'} (s : p ⟶ p₂)
    (t : q ⟶ q₂) (r : g ⟶ g₂) {σ : S.tensorHom p g ≫ hx' ≅ hx ≫ S.tensorHom g p}
    {σ₂ : S.tensorHom p₂ g₂ ≫ hx' ≅ hx ≫ S.tensorHom g₂ p₂}
    {τ : S.tensorHom q g ≫ kx' ≅ kx ≫ S.tensorHom g q}
    {τ₂ : S.tensorHom q₂ g₂ ≫ kx' ≅ kx ≫ S.tensorHom g₂ q₂}
    (hσ : LegsComm σ σ₂ (S.tensor.map₂ (s ×ₘ r)) (S.tensor.map₂ (r ×ₘ s)))
    (hτ : LegsComm τ τ₂ (S.tensor.map₂ (t ×ₘ r)) (S.tensor.map₂ (r ×ₘ t))) :
    LegsComm (tensorSquare σ τ) (tensorSquare σ₂ τ₂)
      (S.tensor.map₂ (S.tensor.map₂ (s ×ₘ t) ×ₘ r))
      (S.tensor.map₂ (r ×ₘ S.tensor.map₂ (s ×ₘ t))) :=
  LegsComm.pasteNat (S.assocNat_legsComm s t r) <|
    LegsComm.pasteNat (S.tensorNat_legs (LegsComm.idNat s) hτ) <|
    LegsComm.pasteNat (S.assocInvNat_legsComm s r t) <|
    LegsComm.pasteNat (S.tensorNat_legs hσ (LegsComm.idNat t))
      (S.assocNat_legsComm r s t)

/-- At identity 1-morphisms of the braided objects the square of a composite half-braiding is its
naturality square, up to the unit comparison of the legs. -/
theorem legsComm_tensorFamilySquares {h : BraidFamily S a} {k : BraidFamily S b}
    (n : FamilySquares S h) (m : FamilySquares S k)
    (g : x ⟶ x') :
    LegsComm (tensorSquare (n g) (m g)) (tensorFamilySquares n m g)
      (S.tensor.map₂ ((S.tensorIdIso a b).hom ×ₘ 𝟙 g))
      (S.tensor.map₂ (𝟙 g ×ₘ (S.tensorIdIso a b).hom)) := by
  show (S.tensorHomIso (S.tensorIdIso a b) (Iso.refl g)).hom ▷ _ ≫
      ((S.tensorHomIso (S.tensorIdIso a b) (Iso.refl g)).inv ▷ _ ≫ (tensorSquare (n g) (m g)).hom ≫
        _ ◁ (S.tensorHomIso (Iso.refl g) (S.tensorIdIso a b)).hom) = _
  rw [← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight, Category.id_comp]
  rfl

/-- The square in which a tensored 1-morphism passes `g` is the interchange. -/
theorem legsComm_interchange {u : a ⟶ a} {v : a' ⟶ a'} (f : a ⟶ a') (g : x ⟶ x')
    {σ : u ≫ f ≅ f ≫ v} (s : u ≅ 𝟙 a) (t : v ≅ 𝟙 a')
    (hσ : LegsComm σ (idNat f).symm s.hom t.hom) :
    LegsComm (S.tensorNat σ (idNat g)) (S.tensorInterchange f g).symm
      (S.tensor.map₂ (s.hom ×ₘ 𝟙 g)) (S.tensor.map₂ (t.hom ×ₘ 𝟙 g)) := by
  have e : (S.tensorInterchange f g).symm = S.tensorNat (idNat f).symm (idNat g) := by
    ext
    simp [TensorAssociator.tensorInterchange, TensorAssociator.tensorNat,
      TensorAssociator.tensorHomIso, idNat]
  rw [e]
  exact S.tensorNat_legs hσ (LegsComm.idNat _ |>.trans rfl)

/-- The square in which `g` passes a tensored 1-morphism is the interchange. -/
theorem legsComm_interchange' {u : a ⟶ a} {v : a' ⟶ a'} (f : a ⟶ a') (g : x ⟶ x')
    {σ : u ≫ f ≅ f ≫ v} (s : u ≅ 𝟙 a) (t : v ≅ 𝟙 a')
    (hσ : LegsComm σ (idNat f).symm s.hom t.hom) :
    LegsComm (S.tensorNat (idNat g) σ) (S.tensorInterchange g f)
      (S.tensor.map₂ (𝟙 g ×ₘ s.hom)) (S.tensor.map₂ (𝟙 g ×ₘ t.hom)) := by
  have e : S.tensorInterchange g f = S.tensorNat (idNat g) (idNat f).symm := by
    ext
    simp [TensorAssociator.tensorInterchange, TensorAssociator.tensorNat,
      TensorAssociator.tensorHomIso, idNat]
  rw [e]
  exact S.tensorNat_legs (LegsComm.idNat _) hσ

end Square

/-- A square is determined by the 2-morphisms that carry another one to it. -/
theorem _root_.CategoryTheory.Bicategory.LegsComm.unique {a b a' b' : M}
    {x : a ⟶ b} {x' : a' ⟶ b'} {u u₂ : a ⟶ a'}
    {v v₂ : b ⟶ b'} {n : u ≫ x' ≅ x ≫ v} {m m' : u₂ ≫ x' ≅ x ≫ v₂} (s : u ≅ u₂) (t : v ≅ v₂)
    (h : LegsComm n m s.hom t.hom) (h' : LegsComm n m' s.hom t.hom) : m = m' := by
  ext
  exact (cancel_epi (s.hom ▷ x')).1 (Eq.trans h h'.symm)

/-- `cellAtTensor` is the cell at `x ⊗ y`, up to the unit comparison of the legs. -/
theorem legsComm_cellAtTensor {a a' : M} {h : BraidFamily S a} {h' : BraidFamily S a'}
    {f : a ⟶ a'} (γ : CellOver S h h' f) (x y : M) :
    LegsComm (γ (S.tensorObj x y)) (cellAtTensor γ x y)
      (S.tensor.map₂ (𝟙 f ×ₘ (S.tensorIdIso x y).inv))
      (S.tensor.map₂ ((S.tensorIdIso x y).inv ×ₘ 𝟙 f)) := by
  show (S.tensorHomIso (Iso.refl f) (S.tensorIdIso x y)).inv ▷ _ ≫
      ((S.tensorHomIso (Iso.refl f) (S.tensorIdIso x y)).hom ▷ _ ≫ (γ (S.tensorObj x y)).hom ≫
        _ ◁ (S.tensorHomIso (S.tensorIdIso x y).symm (Iso.refl f)).hom) = _
  rw [← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
  rfl

/-- The square of a strong transformation at an identity is the identity square, up to the unit
comparisons of the legs. -/
theorem legsComm_naturality_id {B : Type*} [Bicategory B] {F G : B ⥤ᵖ M}
    (η : Pseudofunctor.StrongTrans F G) (X : B) :
    LegsComm (η.naturality (𝟙 X)) (idNat (η.app X)).symm (F.mapId X).hom (G.mapId X).hom := by
  unfold LegsComm
  rw [η.naturality_id X]
  simp [idNat]

end HigherFusion

end
