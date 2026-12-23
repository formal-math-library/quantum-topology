/-
Categories with two simple objects and an invertible generator: the quotient or its twist.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.Model
import Canon.Lemmas.KazhdanWenzl.BCD.Kauffman.Orthogonal
import Canon.Lemmas.KazhdanWenzl.BCD.Kauffman.RankOne
import Canon.Lemmas.KazhdanWenzl.BCD.Kauffman.TwistBack

/-!
# The two models of rank one

A semisimple braided tensor category with the simple objects `𝟙` and `X`, `X ⊗ X ≅ 𝟙`, has a
scalar braiding `c` of `X` with `c ^ 4 = 1`. For each sign `s` either it or its twist along the
parity by a square root of `-1` has `c ^ 2 = s`, and it is then the quotient of the Kauffman
category with kink value `c` and loop value `s`.

* `TubaWenzl.exists_rankOne_model`: this statement, with the category given back by the model or
  by its twist.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat KazhdanWenzl groupCohomology

namespace TubaWenzl

universe v u

/-- **The model of rank one with a given sign.** There are a category `D` with the Grothendieck
ring of `C` and a scalar `c` with `c ^ 2 = s` such that `D` is the quotient of the Kauffman
category for `c`, and `C` is tensor equivalent to `D` or to its twist along the parity. -/
theorem exists_rankOne_model {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C]
    [IsSemisimple C] [IsTensor ℂ C] {X : C} (h : Nonempty (X ⊗ X ≅ 𝟙_ C))
    (hX : IsEmpty (𝟙_ C ≅ X)) (hall : ∀ Y : C, Simple Y → Nonempty (Y ≅ 𝟙_ C) ∨ Nonempty (Y ≅ X))
    {s : ℂ} (hs : s ^ 2 = 1) :
    ∃ (D : Type u) (_ : Category.{v} D) (_ : Abelian D) (_ : Linear ℂ D) (_ : MonoidalCategory D)
      (_ : MonoidalPreadditive D) (_ : MonoidalLinear ℂ D) (_ : BraidedCategory D)
      (_ : IsSemisimple D) (V : D) (c : ℂ),
      c ^ 2 = s ∧ (GrothendieckRing.simpleClasses D).Finite ∧
      (∀ z : ℂ, z * (1 - s) = c - c⁻¹ → IsKauffmanQuotient ℂ V z c⁻¹ s) ∧
      (∃ i : GrothendieckRing D ≃+* GrothendieckRing C,
        i '' GrothendieckRing.simpleClasses D = GrothendieckRing.simpleClasses C) ∧
      (IsTensorEquivalent ℂ C D ∨
        ∃ (γ : Grading (Multiplicative (ZMod 2)) D) (ξ : ℂˣ) (hξ : ξ ^ 4 = 1),
          (∀ (W : D) (n : ℕ), Simple W → Nontrivial (W ⟶ BraidRep.tensorPow V n) →
            γ.component (Multiplicative.ofAdd (n : ZMod 2)) W) ∧
          (ξ : ℂ) ^ 2 = -1 ∧ IsTensorEquivalent ℂ C (ParityTwist γ ξ hξ).1) := by
  classical
  obtain ⟨p, c, hc4, hc, -, -⟩ := exists_rankOne_scalars (k := ℂ) h
  have hfin : (GrothendieckRing.simpleClasses C).Finite := by
    refine Set.Finite.subset (Set.toFinite
      {(GrothendieckRing.mk (𝟙_ C) : GrothendieckRing C), GrothendieckRing.mk X}) ?_
    rintro _ ⟨Y, hY, rfl⟩
    rcases hall Y hY with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
    · exact Or.inl (GrothendieckRing.mk_eq_of_iso e)
    · exact Or.inr (GrothendieckRing.mk_eq_of_iso e)
  by_cases hcs : c ^ 2 = s
  · exact ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, X, c, hcs, hfin,
      fun z hz => hcs ▸ isKauffmanQuotient_rankOne (k := ℂ) h hX hall hc (hcs ▸ hz),
      ⟨RingEquiv.refl _, Set.image_id _⟩,
      Or.inl ⟨𝟭 C, inferInstance, ⟨inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance⟩, inferInstance⟩⟩
  -- the parity
  obtain ⟨L, h0, h1⟩ : ∃ L : YoungDiagram → C, L ⊥ = 𝟙_ C ∧ L oneBox = X :=
    ⟨fun μ => if μ = oneBox then X else 𝟙_ C, if_neg fun e => by
      have := congrArg YoungDiagram.card e
      rw [YoungDiagram.card_bot] at this
      exact absurd this (by decide), if_pos rfl⟩
  have hL := isBoxRuleLabelling_rankOne (k := ℂ) h hX hall L h0 h1
  have hS : IsConnectedBelow ({⊥, oneBox} : Set YoungDiagram) := by
    rintro μ (rfl | rfl) hμ
    · exact absurd YoungDiagram.card_bot hμ
    · exact ⟨⊥, Or.inl rfl, bot_le, by rw [YoungDiagram.card_bot]; decide⟩
  let 𝒞 : BraidedCategorification.{0, u, v, u} ℂ (GrothendieckRing.simpleClasses C) :=
    BraidedCategorification.self ℂ C
  obtain ⟨γ, hγX, hγ⟩ : ∃ γ : Grading (Multiplicative (ZMod 2)) C,
      γ.component (Multiplicative.ofAdd 1) (L oneBox) ∧
      ∀ (Y : C) (n : ℕ), Simple Y → Nontrivial (Y ⟶ BraidRep.tensorPow (L oneBox) n) →
        γ.component (Multiplicative.ofAdd (n : ZMod 2)) Y :=
    (exists_parityGrading_tensorPow 𝒞 (L := L) hL hS).2
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ℂ) two_pos
  have hz0 : z ≠ 0 := fun e => by simp [e] at hz
  let ξ : ℂˣ := Units.mk0 z hz0
  have hξ : ξ ^ 4 = 1 := Units.ext (by
    rw [Units.val_pow_eq_pow_val, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Units.val_mk0, hz]
    norm_num)
  have hω := (isAbelianMulCocycle₃_cyclic (n := 2) ξ hξ hξ).1
  let : Abelian (ParityTwist γ ξ hξ).1 := inferInstanceAs (Abelian C)
  have hT : IsTensor ℂ (ParityTwist γ ξ hξ).1 :=
    Grading.Twist.isTensor γ (cyclicAssoc (n := 2) ξ) hω
  have hSS : IsSemisimple (ParityTwist γ ξ hξ).1 :=
    Grading.Twist.isSemisimple γ (cyclicAssoc (n := 2) ξ) hω
  subst h1
  have hX1 : γ.component (Multiplicative.ofAdd 1) (L oneBox) := hγX
  have hβ : (γ.twistBraiding (cyclicBraid ξ) (L oneBox) (L oneBox)).hom =
      ((ξ : ℂ) * c) • 𝟙 (L oneBox ⊗ L oneBox) := by
    rw [Grading.twistBraiding_hom_of_mem γ _ hX1 hX1, hc, smul_smul]
    congr 2
    exact congrArg Units.val (pow_one ξ)
  have hc2 : ((ξ : ℂ) * c) ^ 2 = s := by
    rw [mul_pow, Units.val_mk0, hz]
    rcases sq_eq_one_iff.1 (show (c ^ 2) ^ 2 = 1 by rw [← pow_mul]; exact hc4) with e | e <;>
      rcases sq_eq_one_iff.1 hs with e' | e' <;> subst e' <;> first
        | exact absurd e hcs
        | (rw [e]; ring)
  have hpow : ∀ n, BraidRep.tensorPow (C := (ParityTwist γ ξ hξ).1) (L oneBox) n =
      BraidRep.tensorPow (C := C) (L oneBox) n := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg (fun Y : C => L oneBox ⊗ Y) ih
  let V : (ParityTwist γ ξ hξ).1 := L oneBox
  have hβ' : (β_ V V).hom = ((ξ : ℂ) * c) • 𝟙 (V ⊗ V) := hβ
  have h' : Nonempty (V ⊗ V ≅ 𝟙_ (ParityTwist γ ξ hξ).1) := h
  have hX' : IsEmpty (𝟙_ (ParityTwist γ ξ hξ).1 ≅ V) := hX
  have hall' : ∀ Y : (ParityTwist γ ξ hξ).1, Simple Y →
      Nonempty (Y ≅ 𝟙_ (ParityTwist γ ξ hξ).1) ∨ Nonempty (Y ≅ V) := hall
  have hQ : ∀ z : ℂ, z * (1 - ((ξ : ℂ) * c) ^ 2) = (ξ : ℂ) * c - ((ξ : ℂ) * c)⁻¹ →
      IsKauffmanQuotient ℂ V z ((ξ : ℂ) * c)⁻¹ (((ξ : ℂ) * c) ^ 2) := fun z hz' =>
    isKauffmanQuotient_rankOne h' hX' hall' hβ' hz'
  refine ⟨(ParityTwist γ ξ hξ).1, ParityTwist.instCategory γ ξ hξ,
    (inferInstanceAs (Abelian C) : Abelian (ParityTwist γ ξ hξ).1),
    ParityTwist.instLinear γ ξ hξ, ParityTwist.instMonoidalCategory γ ξ hξ,
    ParityTwist.instMonoidalPreadditive γ ξ hξ, ParityTwist.instMonoidalLinear γ ξ hξ,
    ParityTwist.instBraidedCategory γ ξ hξ, hSS, L oneBox, (ξ : ℂ) * c, hc2, hfin,
    fun z hz' => ?_,
    ⟨(Grading.Twist.grothendieckRingEquiv γ (cyclicAssoc (n := 2) ξ) hω).symm, ?_⟩,
    Or.inr ⟨ParityTwist.grading γ ξ hξ, ξ, hξ, fun W n hW hne => ?_, hz,
      ParityTwist.isTensorEquivalent_twist γ ξ hξ⟩⟩
  · exact hc2 ▸ hQ z (hc2.symm ▸ hz')
  · exact Set.image_id _
  · rw [hpow n] at hne
    exact hγ W n hW hne

end TubaWenzl
