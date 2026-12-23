/-
The good caps at the regular boundary are those with non-zero value.
-/
import Canon.Lemmas.FusionFieldTheory.Boundary.CentralTranslation
import Canon.Lemmas.FusionFieldTheory.Boundary.EvaluationEndo
import Canon.Lemmas.FusionFieldTheory.Boundary.RegularCap

/-!
# Caps with non-zero value at the regular boundary

Let squares of the regular boundary of `Vec_G^ω` have trivial zigzag. The unit of an adjunction
of the duality is that of a given one moved by an invertible object of the centre, which lies
over a line. So its composite with the squares is the identity as soon as it is not zero,
whatever half-braiding moves it.

* `FusionFieldTheory.Boundary.unit_comp_eq_id_of_regular_snake`: non-zero values are identities.
-/

open CategoryTheory MonoidalCategory Module TensorCat TensorCat.FinBimodCat TensorCat.VecG
open scoped Bicategory

namespace FusionFieldTheory.Boundary

open TensorCat.FinTensorCat (vect)

universe w₁ v₁ u₁ v₂ v₃ u₂ u₃

variable {k : Type} [Field k] {G : Type} [Group G] [Finite G]
  {ω : groupCohomology.mulCocycles₃ G kˣ} {B : Type u₁} [Bicategory.{w₁, v₁} B]
  (R : Dualizable.TCReading k B) {E : FinTensorCat.{0, 0, 1} k}
  (P : FinTensorCat.Product (VecG.finTensorCat k ω) (VecG.finTensorCat k ω).mop E)
  {c : FinBimodCat k (vect k) E} {U : Type u₂} [Category.{v₂} U] {V : Type u₃}
  [Category.{v₃} V] {u : U} {v : V}

/-- **Non-zero values are identities.** An adjunction of the duality whose unit composed with
squares of the regular boundary with trivial zigzag is not the class of a functor with zero value
has composite the identity. -/
theorem unit_comp_eq_id_of_regular_snake (adj : R.one c ⊣ R.one P.evaluation)
    (F : SnakeFrame U V (R.one c) (𝟙 (R.pt (vect k))))
    (i : F.pairing.obj (v, u) ≅ R.one (vectRegular E))
    (κ : F.pairing.obj (v, u) ≫ R.one P.evaluation ≅ F.closing.obj (u, v))
    (hκ : ∀ (φ : u ⟶ u) (ψ : v ⟶ v), F.pairing.map (Prod.mkHom ψ φ) ▷ R.one P.evaluation ≫
      κ.hom = κ.hom ≫ F.closing.map (Prod.mkHom φ ψ))
    (Φu : VecG k ω → (u ⟶ u)) (Φv : VecG k ω → (v ⟶ v))
    (hiff : ∀ A A', Φu A = Φu A' ↔ Nonempty (A ≅ A')) (hsurj : Function.Surjective Φu)
    (hu : Φu (𝟙_ (VecG k ω)) = 𝟙 u) (hv : Φv (𝟙_ (VecG k ω)) = 𝟙 v)
    (hmul : ∀ A A', Φu A ≫ Φu A' = Φu (A' ⊗ A))
    (hpair : ∀ a b : VecG k ω, ∃ h : vectRegular E ⟶ vectRegular E,
      F.pairing.map (Prod.mkHom (Φv b) (Φu a)) ≫ i.hom = i.hom ≫ R.two h ∧
        Nonempty (h.toFunctor.obj (𝟙_ E.carrier) ≅
          P.functor.obj (a, MonoidalOpposite.mop b)))
    (β : R.one c ⟶ F.pairing.obj (v, u)) (ε : F.closing.obj (u, v) ⟶ 𝟙 (R.pt (vect k)))
    (hsnake : F.snake β ε = 𝟙 u) (adj' : R.one c ⊣ R.one P.evaluation)
    (hne : ∀ f : FinBimodCat.regular (vect k) ⟶ FinBimodCat.regular (vect k),
      adj'.unit ≫ β ▷ R.one P.evaluation ≫ κ.hom ≫ ε =
          (R.unit (vect k)).inv ≫ R.two f ≫ (R.unit (vect k)).hom →
        finrank k ((show FGModuleCat.{0} k from f.toFunctor.obj (𝟙_ (FGModuleCat.{0} k)))) ≠ 0) :
    adj'.unit ≫ β ▷ R.one P.evaluation ≫ κ.hom ≫ ε = 𝟙 _ := by
  obtain ⟨z, -, h⟩ := exists_central_value_of_regular_snake R P adj F i κ hκ Φu Φv hiff hsurj hu
    hv hmul hpair β ε hsnake
  obtain ⟨Z, y, hunit, ⟨e₁⟩, -⟩ := exists_unit_eq_actCenter_centerLift P R adj adj'
  obtain ⟨l⟩ := nonempty_unit_iso_single (k := k) (G := G) (ω := ω)
  obtain ⟨x, -, ⟨eZ⟩, -, -⟩ := exists_iso_single_of_tensor_iso_single (e₁ ≪≫ l)
  obtain ⟨θ⟩ := nonempty_actCenter_centerLift_iso P Z
  obtain ⟨f, hf, hone, hzero⟩ := h (P.evaluation.actCenter.obj (P.centerLift.obj Z)) x
    fun m => ⟨(θ.app m).symm ≪≫ whiskerRightIso eZ m⟩
  rw [← hunit] at hf
  by_cases hx : x = z
  · rw [hf, R.two_eq_iff.2 (hone hx), R.two_id, Category.id_comp, Iso.inv_hom_id]
  · exact absurd (hzero hx) (hne f hf)

end FusionFieldTheory.Boundary
