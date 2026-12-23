/-
Models with two given bounds of a braided category with given fusion rules.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Kauffman.RankOneCases
import Canon.Lemmas.KazhdanWenzl.BCD.Kauffman.SecondBound

/-!
# Models with given bounds

* `TubaWenzl.HasBoundModel`: a category is, up to the twist along a parity, a quotient of the
  Kauffman category whose parameters satisfy two given bounds.
* `TubaWenzl.HasBoundModel.transpose`: the two bounds can be exchanged.
* `TubaWenzl.HasBoundModel.of_quotient`: a quotient is its own model.
* `TubaWenzl.HasBoundModel.of_twist`: a category whose twist is a quotient has a model.
-/

open CategoryTheory MonoidalCategory TensorCat groupCohomology

namespace TubaWenzl

universe v u

variable (C : Type u) [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C]

/-- Some quotient of the Kauffman category at parameters with the bounds `(o, N)` and `(o', M)` has
the Grothendieck semiring of `C`, and `C` is tensor equivalent to it or to its twist. -/
def HasBoundModel (o o' : Bool) (N M : ℕ) : Prop :=
  ∃ (D : Type u) (_ : Category.{v} D) (_ : Abelian D) (_ : Linear ℂ D) (_ : MonoidalCategory D)
    (_ : MonoidalPreadditive D) (_ : MonoidalLinear ℂ D) (_ : BraidedCategory D)
    (_ : IsSemisimple D) (V : D) (q r : ℂ) (l : ℕ),
    IsPrimitiveRoot (q ^ 2) l ∧ Bound o l N q r ∧ Bound o' l M q (-r⁻¹) ∧
    1 + (r - r⁻¹) / (q - q⁻¹) ≠ 0 ∧
    IsKauffmanQuotient ℂ V (q - q⁻¹) r (1 + (r - r⁻¹) / (q - q⁻¹)) ∧
    (∃ i : GrothendieckRing D ≃+* GrothendieckRing C,
      i '' GrothendieckRing.simpleClasses D = GrothendieckRing.simpleClasses C) ∧
    (IsTensorEquivalent ℂ C D ∨
      ∃ (γ : Grading (Multiplicative (ZMod 2)) D) (ξ : ℂˣ) (hξ : ξ ^ 4 = 1),
        (∀ (W : D) (n : ℕ), Simple W → Nontrivial (W ⟶ BraidRep.tensorPow V n) →
          γ.component (Multiplicative.ofAdd (n : ZMod 2)) W) ∧
        (ξ : ℂ) ^ 2 = -1 ∧ IsTensorEquivalent ℂ C (ParityTwist γ ξ hξ).1)

variable {C} {o o' : Bool} {N M : ℕ}

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] in
/-- Replacing `q` by `-q⁻¹` exchanges the two bounds and keeps the quotient. -/
theorem HasBoundModel.transpose (h : HasBoundModel C o o' N M) :
    HasBoundModel C o' o M N := by
  obtain ⟨D, i₁, i₂, i₃, i₄, i₅, i₆, i₇, i₈, V, q, r, l, hl, hb, hb', hd, hK, hiso, heq⟩ := h
  have hz : -q⁻¹ - (-q⁻¹)⁻¹ = q - q⁻¹ := by rw [inv_neg, inv_inv]; ring
  obtain ⟨h₁, h₂, -⟩ := isFusionParameter_transpose hl (by rwa [add_comm]) hb hb'
  refine ⟨D, i₁, i₂, i₃, i₄, i₅, i₆, i₇, i₈, V, -q⁻¹, r, l, isPrimitiveRoot_neg_inv_sq hl, h₁, h₂,
    ?_, ?_, hiso, heq⟩
  · rwa [hz]
  · rwa [hz]

/-- A quotient with the two bounds is its own model. -/
theorem HasBoundModel.of_quotient [IsSemisimple C] {V : C} {q r : ℂ} {l : ℕ}
    (hl : IsPrimitiveRoot (q ^ 2) l) (hb : Bound o l N q r) (hb' : Bound o' l M q (-r⁻¹))
    (hd : 1 + (r - r⁻¹) / (q - q⁻¹) ≠ 0)
    (hK : IsKauffmanQuotient ℂ V (q - q⁻¹) r (1 + (r - r⁻¹) / (q - q⁻¹))) :
    HasBoundModel C o o' N M :=
  ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, V, q, r, l, hl, hb, hb', hd, hK,
    ⟨RingEquiv.refl _, Set.image_id _⟩,
    Or.inl ⟨𝟭 C, inferInstance, ⟨inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance⟩, inferInstance⟩⟩

/-- The powers of an object do not change under a twist. -/
theorem tensorPow_parityTwist (γ : Grading (Multiplicative (ZMod 2)) C) (ξ : ℂˣ) (hξ : ξ ^ 4 = 1)
    (V : C) : ∀ n, BraidRep.tensorPow (C := (ParityTwist γ ξ hξ).1) V n =
      BraidRep.tensorPow (C := C) V n
  | 0 => rfl
  | n + 1 => congrArg (fun Y : C => V ⊗ Y) (tensorPow_parityTwist γ ξ hξ V n)

/-- A category whose twist along the parity of `V` is a quotient with the two bounds has a
model. -/
theorem HasBoundModel.of_twist [IsSemisimple C] [IsTensor ℂ C] {V : C}
    (γ : Grading (Multiplicative (ZMod 2)) C)
    (hγ : ∀ (W : C) (n : ℕ), Simple W → Nontrivial (W ⟶ BraidRep.tensorPow V n) →
      γ.component (Multiplicative.ofAdd (n : ZMod 2)) W)
    (ξ : ℂˣ) (hξ : ξ ^ 4 = 1) (hξ2 : (ξ : ℂ) ^ 2 = -1) {q r : ℂ} {l : ℕ}
    (hl : IsPrimitiveRoot (q ^ 2) l) (hb : Bound o l N q r) (hb' : Bound o' l M q (-r⁻¹))
    (hd : 1 + (r - r⁻¹) / (q - q⁻¹) ≠ 0)
    (hK : IsKauffmanQuotient ℂ (D := (ParityTwist γ ξ hξ).1) V (q - q⁻¹) r
      (1 + (r - r⁻¹) / (q - q⁻¹))) :
    HasBoundModel C o o' N M := by
  have hω := (isAbelianMulCocycle₃_cyclic (n := 2) ξ hξ hξ).1
  let : Abelian (ParityTwist γ ξ hξ).1 := inferInstanceAs (Abelian C)
  have hSS : IsSemisimple (ParityTwist γ ξ hξ).1 :=
    Grading.Twist.isSemisimple γ (cyclicAssoc (n := 2) ξ) hω
  refine ⟨(ParityTwist γ ξ hξ).1, ParityTwist.instCategory γ ξ hξ,
    (inferInstanceAs (Abelian C) : Abelian (ParityTwist γ ξ hξ).1),
    ParityTwist.instLinear γ ξ hξ, ParityTwist.instMonoidalCategory γ ξ hξ,
    ParityTwist.instMonoidalPreadditive γ ξ hξ, ParityTwist.instMonoidalLinear γ ξ hξ,
    ParityTwist.instBraidedCategory γ ξ hξ, hSS, V, q, r, l, hl, hb, hb', hd, hK,
    ⟨(Grading.Twist.grothendieckRingEquiv γ (cyclicAssoc (n := 2) ξ) hω).symm, ?_⟩,
    Or.inr ⟨ParityTwist.grading γ ξ hξ, ξ, hξ, fun W n hW hne => ?_, hξ2,
      ParityTwist.isTensorEquivalent_twist γ ξ hξ⟩⟩
  · exact Set.image_id _
  · rw [tensorPow_parityTwist γ ξ hξ V n] at hne
    exact hγ W n hW hne

end TubaWenzl
