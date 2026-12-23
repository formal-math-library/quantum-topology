/-
The grading of the bimodules over the algebra of a boson.
-/
import Canon.Lemmas.Bimod.FPdimCat
import Canon.Lemmas.Bimod.Frobenius
import Canon.Lemmas.Bimod.Fusion
import Canon.Lemmas.Bimod.UnitEnd
import Canon.Lemmas.FurtherProofs.StrongFrobenius.BosonOrder
import Canon.Lemmas.TensorCat.GradingOfTwist
import Canon.Lemmas.TensorCat.InvertibleIso

/-!
# The grading of the bimodules over the algebra of a boson by a group of its order

Let `g` be an invertible object of prime order `l` of the Drinfeld centre of a fusion category
`C` whose braiding with itself is the identity and that does not lie over the unit object.  The
sum `A` of the `l` powers of the object under `g` is an algebra.  The twist of its bimodules is
an `l`-th root of unity on every simple bimodule (`pow_eq_one_of_halfBraiding`), so that it gives
a faithful grading of the bimodules by a group of order `l`.

* `exists_grading_of_twist_pow_eq_one`: a natural family of automorphisms compatible with the
  tensor product whose scalars are `l`-th roots of unity.
* `exists_grading_of_boson_card_eq`: the algebra and the grading.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj TensorCat

namespace FurtherProofs.StrongFrobenius

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]

include k in
/-- A natural family of automorphisms of the objects of a fusion category that is compatible with
the tensor product, is not the identity, and is an `l`-th root of unity on every simple object,
for a prime number `l`, gives a faithful grading by a group of order `l`. -/
theorem exists_grading_of_twist_pow_eq_one {E : Type u} [Category.{v} E] [Preadditive E]
    [Linear k E] [MonoidalCategory E] [IsFusion k E] (T : ∀ U : E, U ⟶ U)
    (hnat : ∀ {U V : E} (f : U ⟶ V), T U ≫ f = f ≫ T V)
    (htens : ∀ U V : E, T (U ⊗ V) = T U ▷ V ≫ U ◁ T V) (hne : ∃ U : E, T U ≠ 𝟙 U)
    {l : ℕ} (hl : l.Prime)
    (hT : ∀ X : E, Simple X → ∀ c : k, T X = c • 𝟙 X → c ^ l = 1) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (γ : Grading G E), γ.IsFaithful ∧ Nat.card G = l := by
  have hadd := IsMultitensor.monoidalPreadditiveB k (C := E)
  have hlin := IsMultitensor.monoidalLinear (k := k) (C := E)
  have : NeZero l := ⟨hl.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k l
  let e : Multiplicative (ZMod l) →* k := (AddChar.zmodChar l hζ.pow_eq_one).toMonoidHom
  have he_apply : ∀ j : Multiplicative (ZMod l), e j = ζ ^ (Multiplicative.toAdd j).val :=
    fun j => AddChar.zmodChar_apply hζ.pow_eq_one _
  have he : Function.Injective e := by
    intro i j hij
    rw [he_apply, he_apply] at hij
    exact Multiplicative.toAdd.injective (ZMod.val_injective l
      (hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) hij))
  have hsimple : ∀ X : E, Simple X → ∃ j : Multiplicative (ZMod l), T X = e j • 𝟙 X := by
    intro X hX
    obtain ⟨c, hc⟩ := IsLocallyFinite.exists_eq_smul_id_of_simple k X hX (T X)
    obtain ⟨i, hi, hic⟩ := hζ.eq_pow_of_pow_eq_one (hT X hX c hc)
    refine ⟨Multiplicative.ofAdd (i : ZMod l), ?_⟩
    rw [he_apply, toAdd_ofAdd, ZMod.val_cast_of_lt hi, hic, hc]
  let γ : Grading (Multiplicative (ZMod l)) E := Grading.ofTwist k e he T hnat htens hsimple
  -- on some simple object the family is not the identity
  have hex : ∃ X : E, Simple X ∧ T X ≠ 𝟙 X := by
    by_contra hall
    push Not at hall
    obtain ⟨U, hU⟩ := hne
    apply hU
    obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨i⟩⟩ := exists_bicone_simple k U
    have h1 : T b.pt = (1 : k) • 𝟙 b.pt :=
      eq_smul_id_of_isBilimit T hnat 1 b hb fun j => by rw [hall (S j) (hS j), one_smul]
    have h2 := eq_smul_id_of_retract T hnat i.hom i.inv i.hom_inv_id h1
    rw [h2, one_smul]
  obtain ⟨X, hX, hX1⟩ := hex
  obtain ⟨j, hj⟩ := hsimple X hX
  have hj1 : j ≠ 1 := by
    rintro rfl
    exact hX1 (by rw [hj, map_one, one_smul])
  have hcard : Nat.card (Multiplicative (ZMod l)) = l :=
    (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod l)
  exact ⟨Multiplicative (ZMod l), inferInstance, inferInstance, γ,
    Grading.isFaithful_of_prime_card k hl hcard γ hj1 hj (Simple.not_isZero X), hcard⟩

section Boson

variable {C : Type (max u v)} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [IsFusion k C] [MonoidalPreadditive C] [MonoidalLinear k C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

open CyclicAlgebra BraidRep in
/-- An invertible object `g` of prime order `l` of the Drinfeld centre of a fusion category `C`
whose braiding with itself is the identity and that does not lie over the unit object gives a
separable connected algebra `A` of `C`, the sum of the `l` powers of the object under `g`, whose
bimodules form a fusion category with a faithful grading by a group of order `l`. -/
theorem exists_grading_of_boson_card_eq (g : DrinfeldCenter C) (l : ℕ) (hl : l.Prime)
    (hg : IsInvertible g)
    (hgl : Nonempty (BraidRep.tensorPow g l ≅ 𝟙_ (DrinfeldCenter C)))
    (hβ : (β_ g g).hom = 𝟙 (g ⊗ g))
    (hF : IsEmpty ((DrinfeldCenter.forget C).obj g ≅ 𝟙_ C)) :
    ∃ (A : Mon C) (S : Fin l → C) (b : Bicone S), (∀ i, IsInvertible (S i)) ∧
      Nonempty b.IsBilimit ∧ Nonempty (A.X ≅ b.pt) ∧ IsSeparableAlgebra A.X ∧
      Module.finrank k (𝟙_ C ⟶ A.X) = 1 ∧
      ∃ (_ : IsFusion k (BimodCatB A)) (G : Type) (_ : Group G) (_ : Finite G)
        (γ : Grading G (BimodCatB A)), γ.IsFaithful ∧ Nat.card G = l := by
  obtain ⟨ψ⟩ := hgl
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 2 := ⟨l - 2, by have := hl.two_le; omega⟩
  have hbi : HasFiniteBiproducts C := IsLocallyFinite.hasFiniteBiproducts k C
  -- the object under `g`, its half-braiding, and the trivialisation of its power
  let z : C := (DrinfeldCenter.forget C).obj g
  let c : HalfBraiding z := (show Center C from g).2
  have hcc : (c.β z).hom = 𝟙 (z ⊗ z) := congrArg (fun f => (DrinfeldCenter.forget C).map f) hβ
  have hzi : IsInvertible z := DrinfeldCenter.isInvertible_forget_obj hg
  have hz : ¬ IsZero z :=
    have := hzi.simple k
    Simple.not_isZero z
  let φ : tensorPow z (m + 2) ≅ 𝟙_ C :=
    tensorPowIso (DrinfeldCenter.forget C) g (m + 2) ≪≫ (DrinfeldCenter.forget C).mapIso ψ ≪≫
      (Functor.Monoidal.εIso (DrinfeldCenter.forget C)).symm
  have hφ : φ.hom ▷ z ≫ (λ_ z).hom =
      (FrobeniusSchur.tensorPowShift z (m + 2)).hom ≫ z ◁ φ.hom ≫ (ρ_ z).hom :=
    whiskerRight_comp_leftUnitor_hom_of_monoidal (DrinfeldCenter.forget C) g hβ (m + 2) ψ.hom
  -- the algebra
  let A : Mon C := mon z (m + 1) φ.hom hφ
  let ι : z ⟶ A.X := gen z (m + 1) φ.hom
  have hpow : ∀ n, pow z (m + 1) φ.hom n = BimodCatB.powHom ι n :=
    BimodCatB.eq_powHom ι (pow z (m + 1) φ.hom) rfl
      (pow_succ_eq_tensorHom_mul z (m + 1) φ.hom hφ)
  -- the generator is central and acts invertibly
  have hι : ι ▷ A.X ≫ μ[A.X] = (c.β A.X).hom ≫ A.X ◁ ι ≫ μ[A.X] :=
    BimodCatB.central_of_powHom hcc fun f g h =>
      hom_ext_whiskerLeft z (m + 1) fun i => by
        rw [← pow_val z (m + 1) φ.hom i, hpow]
        exact h i
  have hlast : pow z (m + 1) φ.hom (m + 1 + 1) = φ.hom ≫ η[A.X] := pow_last z (m + 1) φ.hom
  have hinv : ∀ M : BimodCatB A, IsIso (BimodCatB.zActLeft ι M) := fun M =>
    Bimod.isIso_generator_actLeft M ι (pow z (m + 1) φ.hom) rfl
      (pow_succ_eq_tensorHom_mul z (m + 1) φ.hom hφ) (m + 1) φ.hom hlast
  have hne : ι ⊗ₘ η[A.X] ≠ (ρ_ z).hom ≫ (λ_ z).inv ≫ (η[A.X] ⊗ₘ ι) := fun h =>
    rightUnitor_inv_gen_tensorHom_one_ne z m φ.hom hφ hz ((Iso.inv_comp_eq (ρ_ z)).2 h)
  have hsep : IsSeparableAlgebra A.X :=
    isSeparableAlgebra z (m + 1) φ.hom k hφ (Nat.cast_ne_zero.2 (by omega))
  have hconn : Module.finrank k (𝟙_ C ⟶ A.X) = 1 :=
    finrank_unit_hom_obj k z (m + 1) hl φ hF
  have hfus : IsFusion k (BimodCatB A) :=
    BimodCatB.isFusion k A (isSpecialFrobenius_of_isSeparableAlgebra k A hsep hconn)
      (BimodCatB.bijective_algebraMap_end_unit k A hconn)
  -- the powers of `z` are invertible
  have hS : ∀ n, IsInvertible (tensorPow z n) := by
    intro n
    induction n with
    | zero => exact IsInvertible.unit
    | succ n ih => exact hzi.tensor ih
  -- the scalars of the twist
  have hT : ∀ M : BimodCatB A, Simple M → ∀ a : k,
      BimodCatB.twist hinv hι M = a • 𝟙 M → a ^ (m + 2) = 1 := by
    intro M hM a ha
    have hMX : ¬ IsZero M.X := fun h => Simple.not_isZero M (Bimod.isZero_of_isZero_X M h)
    have h1 : BimodCatB.twistHom c ι hinv M = a • 𝟙 M.X :=
      (BimodCatB.twist_hom hinv hι M).symm.trans (congrArg Bimod.Hom.hom ha)
    have h2 : (c.β M.X).hom ≫ BimodCatB.zActRight ι M = a • BimodCatB.zActLeft ι M := by
      rw [← BimodCatB.zActLeft_twistHom c ι hinv M, h1, Linear.comp_smul, Category.comp_id]
    exact pow_eq_one_of_tensorPow_iso g ι M hMX a h2 (pow z (m + 1) φ.hom) rfl
      (pow_succ_eq_tensorHom_mul z (m + 1) φ.hom hφ) (m + 2) ψ hlast
  refine ⟨A, fun i => tensorPow z i, biproduct.bicone _, fun i => hS i, ⟨biproduct.isBilimit _⟩,
    ⟨Iso.refl _⟩, hsep, hconn, hfus, ?_⟩
  exact exists_grading_of_twist_pow_eq_one k (BimodCatB.twist hinv hι)
    (fun f => BimodCatB.twist_naturality hinv hι f) (BimodCatB.twist_tensorObj hinv hι)
    ⟨BimodCatB.freeUnitObj A,
      fun h => hne (BimodCatB.tensorHom_one_eq_of_twist_free_eq_id hinv hι h)⟩ hl hT

end Boson

end FurtherProofs.StrongFrobenius
