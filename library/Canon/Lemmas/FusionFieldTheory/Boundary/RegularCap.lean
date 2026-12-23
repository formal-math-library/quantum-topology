/-
The values of moved caps at the regular boundary of graded vector spaces.
-/
import Canon.Lemmas.FusionFieldTheory.Boundary.RegularHalves
import Canon.Lemmas.TensorCat.Dual.CompositeExistence

/-!
# The values of moved caps at the regular boundary

Let `β` and `ε` be squares of the regular boundary of `Vec_G^ω` with trivial zigzag. Around the
closed boundary they are a half with value the line of a degree `a` and a half supported at the
line of degree `a z` for a central `z`. So an endofunctor of the evaluation that translates by the
line of degree `z` moves the unit of the duality to a 2-morphism whose composite with `β` and `ε`
has one-dimensional value: it is the identity.

* `FusionFieldTheory.Boundary.exists_central_value_of_regular_snake`: the values at all degrees.
-/

open CategoryTheory MonoidalCategory Module TensorCat TensorCat.FinBimodCat TensorCat.VecG
open scoped Bicategory

namespace FusionFieldTheory.Boundary

open TensorCat.FinTensorCat (vect)

universe w₁ v₁ u₁ v₂ v₃ u₂ u₃

/-- A functor between vector spaces with one-dimensional value at the unit is the identity. -/
theorem nonempty_iso_id_of_finrank {k : Type} [Field k]
    (f : FinBimodCat.regular (vect k) ⟶ FinBimodCat.regular (vect k))
    (h : finrank k ((show FGModuleCat.{0} k from
      f.toFunctor.obj (𝟙_ (FGModuleCat.{0} k)))) = 1) : Nonempty (f ≅ 𝟙 _) := by
  have := isEquivalence_evalUnit_vect (FinBimodCat.regular (vect k))
  obtain ⟨i⟩ := (fgModuleCat_nonempty_iso_iff_finrank_eq
    (show FGModuleCat.{0} k from f.toFunctor.obj (𝟙_ (FGModuleCat.{0} k)))
    (𝟙_ (FGModuleCat.{0} k))).2 (h.trans (Module.finrank_self k).symm)
  exact ⟨(evalUnit (FinBimodCat.regular (vect k))).preimageIso i⟩

variable {k : Type} [Field k] {G : Type} [Group G] [Finite G]
  {ω : groupCohomology.mulCocycles₃ G kˣ} {B : Type u₁} [Bicategory.{w₁, v₁} B]
  (R : Dualizable.TCReading k B) {E : FinTensorCat.{0, 0, 1} k}
  (P : FinTensorCat.Product (VecG.finTensorCat k ω) (VecG.finTensorCat k ω).mop E)
  {c : FinBimodCat k (vect k) E} {U : Type u₂} [Category.{v₂} U] {V : Type u₃}
  [Category.{v₃} V] {u : U} {v : V}

variable (adj : R.one c ⊣ R.one P.evaluation)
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
  (hsnake : F.snake β ε = 𝟙 u)

include hκ hiff hsurj hu hv hmul hpair hsnake

/-- **The values of the moved units.** If squares `β` and `ε` of the regular boundary have
trivial zigzag, there is a central degree `z` such that the unit of the duality, moved by an
endofunctor of the evaluation translating by the line of degree `x`, composes with them to a
functor which is the identity for `x = z` and has value zero otherwise. -/
theorem exists_central_value_of_regular_snake :
    ∃ z ∈ Subgroup.center G, ∀ (g : P.evaluation ⟶ P.evaluation) (x : G),
      (∀ y : VecG k ω, Nonempty (g.toFunctor.obj y ≅ (single k ω x ⊗ y : VecG k ω))) →
        ∃ f : FinBimodCat.regular (vect k) ⟶ FinBimodCat.regular (vect k),
          (adj.unit ≫ R.one c ◁ R.two g) ≫ β ▷ R.one P.evaluation ≫ κ.hom ≫ ε =
              (R.unit (vect k)).inv ≫ R.two f ≫ (R.unit (vect k)).hom ∧
            (x = z → Nonempty (f ≅ 𝟙 _)) ∧
            (x ≠ z → finrank k ((show FGModuleCat.{0} k from
              f.toFunctor.obj (𝟙_ (FGModuleCat.{0} k)))) = 0) := by
  obtain ⟨Q, ⟨cQ⟩⟩ := FinBimodCat.exists_composite (vectRegular E) P.evaluation
  obtain ⟨a, z, hz, t, L, ht, hL, ⟨et⟩, hsupp, hzero⟩ := exists_halves_of_regular_snake_eq_id R P cQ
    adj F i κ hκ Φu Φv hiff hsurj hu hv hmul hpair β ε hsnake
  have hza : z * a = a * z := (Subgroup.mem_center_iff.1 hz a).symm
  refine ⟨z, hz, fun g x hg => ?_⟩
  obtain ⟨Hg, eg, hHg⟩ := Dualizable.exists_isInduced cQ cQ (𝟙 (vectRegular E)) g
  have ng := R.comp_natural ⟨eg, hHg⟩
  rw [R.two_id, Bicategory.id_whiskerRight, Category.id_comp] at ng
  -- the value of the composite on the one-dimensional space
  obtain ⟨jg⟩ := hg (single k ω a)
  obtain ⟨l⟩ := nonempty_single_tensor_single_iso (k := k) (ω := ω) x a
  have hval := (fgModuleCat_nonempty_iso_iff_finrank_eq _ _).1
    ⟨L.toFunctor.mapIso (Hg.toFunctor.mapIso et ≪≫ (rightFactorIso eg hHg).app (single k ω a) ≪≫
      (unitTensor cQ).mapIso (jg ≪≫ l))⟩
  refine ⟨t ≫ Hg ≫ L, ?_,
    fun h => nonempty_iso_id_of_finrank _ (hval.trans ((hsupp (x * a)).2 (h ▸ hza))),
    fun h => hval.trans (hzero (x * a) fun h' => h (mul_right_cancel (h'.trans hza.symm)))⟩
  have hex : R.one c ◁ R.two g ≫ (β ≫ i.hom) ▷ R.one P.evaluation =
      (β ≫ i.hom) ▷ R.one P.evaluation ≫ R.one (vectRegular E) ◁ R.two g :=
    Bicategory.whisker_exchange _ _
  calc
    _ = adj.unit ≫ (R.one c ◁ R.two g ≫ (β ≫ i.hom) ▷ R.one P.evaluation) ≫
          (R.comp cQ).hom ≫ R.two L ≫ (R.unit _).hom := by
      rw [hL]
      simp
    _ = _ := by
      rw [hex, Category.assoc, reassoc_of% ng, reassoc_of% ht]
      simp [R.two_comp]

end FusionFieldTheory.Boundary
