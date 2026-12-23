import Canon.Lemmas.DrinfeldCenter.Factorization
import Canon.Lemmas.DrinfeldCenter.Regular
import Canon.Lemmas.TensorCat.CentralizerGeneration

/-!
# Half-braided objects that pass the Müger centre by the braiding

The objects of a braided fusion category `P`, half-braided by the braiding and by its inverse, form
two fusion subcategories of the Drinfeld centre of `P`, each the centralizer of the other. They meet
in the Müger centre of `P`, so an object of the Drinfeld centre that passes the Müger centre by the
braiding lies in the subcategory that they generate.

## Main results

* `FurtherProofs.EmergentFermions.exists_pair_of_transparent`: a nonzero object of this kind
  receives a nonzero morphism from a product of two objects, one of each subcategory.
-/

universe w v u

open CategoryTheory Limits MonoidalCategory TensorCat

namespace FurtherProofs.EmergentFermions

/-- An object half-braided with a braided fusion category that passes the Müger centre by the
braiding is met by a product of two objects, the first half-braided by the inverse braiding
and the second by the braiding. -/
theorem exists_pair_of_transparent {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {P : Type u}
    [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalCategory P] [BraidedCategory P]
    [IsFusion k P] {A : P} (σ : ∀ n : P, n ⊗ A ≅ A ⊗ n)
    (σ_naturality : ∀ {n n' : P} (f : n ⟶ n'), f ▷ A ≫ (σ n').hom = (σ n).hom ≫ A ◁ f)
    (σ_tensor : ∀ n n' : P, (σ (n ⊗ n')).hom = (α_ n n' A).hom ≫ n ◁ (σ n').hom ≫
      (α_ n A n').inv ≫ (σ n).hom ▷ n' ≫ (α_ A n n').hom)
    (hσ : ∀ n : P, mugerCenter P n → (σ n).hom = (β_ n A).hom) (hA : ¬ IsZero A) :
    ∃ (a b : P) (κ : a ⊗ b ⟶ A), κ ≠ 0 ∧ ∀ n : P, n ◁ κ ≫ (σ n).hom =
      (α_ n a b).inv ≫ (β_ a n).inv ▷ b ≫ (α_ a n b).hom ≫ a ◁ (β_ n b).hom ≫
        (α_ a b n).inv ≫ κ ▷ n := by
  have : MonoidalPreadditive P := IsMultitensor.monoidalPreadditiveB k
  have : MonoidalLinear k P := IsMultitensor.monoidalLinear
  have hF : IsFusion k (DrinfeldCenter P) := DrinfeldCenter.isFusion_of_isFusion_of_charZero k
  have := IsLocallyFinite.hasFiniteBiproducts k P
  have : HasBinaryBiproducts P := hasBinaryBiproducts_of_finite_biproducts P
  have : IsIdempotentComplete P :=
    let := IsLocallyFinite.toAbelian k P
    Idempotents.isIdempotentComplete_of_abelian P
  have := DrinfeldCenter.faithful_ofBraided (C := P)
  have := DrinfeldCenter.full_ofBraided (C := P)
  have := DrinfeldCenter.additive_ofBraided (C := P)
  let F := DrinfeldCenter.forget P
  let s : HalfBraiding A :=
    { β n := (σ n).symm
      monoidal n n' := by
        rw [← cancel_epi (σ (n ⊗ n')).hom, Iso.symm_hom, Iso.hom_inv_id, σ_tensor]
        simp
      naturality f := by simp [Iso.comp_inv_eq, σ_naturality] }
  let B := DrinfeldCenter.mk A s
  -- a simple summand of the half-braided object
  obtain ⟨m, S, c, hS, ⟨hc⟩, ⟨e⟩⟩ := IsSemisimple.isSemisimpleObject B
  obtain ⟨j⟩ : Nonempty (Fin m) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h₁ : 𝟙 c.pt = 0 := by simpa using (IsBilimit.total hc).symm
    have h₂ : 𝟙 B = 0 := by rw [← e.hom_inv_id, ← Category.id_comp e.inv, h₁]; simp
    exact hA ((IsZero.iff_id_eq_zero A).2 ((congrArg F.map h₂).trans (F.map_zero _ _)))
  have := hS j
  let K := (DrinfeldCenter.ofBraided P).essImage
  have : IsThickMonoidal K := isThickMonoidal_essImage _
  -- it centralizes the intersection of the two subcategories
  have hB (X : DrinfeldCenter P) (hX : K X) (hX' : centralizer K X) : Centralize B X := by
    obtain ⟨n, ⟨i⟩⟩ := hX
    refine Centralize.of_iso_right i ((DrinfeldCenter.centralize_obj_ofBraided_iff B n).2 ?_)
    have hn : mugerCenter P n := fun U _ => (Iso.comp_hom_eq_id _).2 <|
      (DrinfeldCenter.centralizer_essImage_ofBraided_iff _).1 (centralizer_of_iso i.symm hX') U
    exact congrArg Iso.inv (Iso.ext (hσ n hn))
  obtain ⟨a, b, f, -, -, ⟨a', ⟨i⟩⟩, hb, hf⟩ := exists_hom_tensor_ne_zero_of_centralizer k K (S j)
    fun X hX hX' => (hB X hX hX').of_retract ⟨c.ι j ≫ e.inv, e.hom ≫ c.π j, by simp⟩
  rw [DrinfeldCenter.centralizer_essImage_ofBraided] at hb
  obtain ⟨b', ⟨i'⟩⟩ := hb
  let g := (i ⊗ᵢ i').hom ≫ f ≫ c.ι j ≫ e.inv
  have hg : g ≠ 0 := fun h => hf (by
    have h₁ : f = (i ⊗ᵢ i').inv ≫ g ≫ e.hom ≫ c.π j := by simp [g]
    rw [h₁, h, zero_comp, comp_zero])
  let κ : a' ⊗ b' ⟶ A := F.map g
  refine ⟨a', b', κ, fun h => hg (F.map_eq_zero_iff.1 h), fun n => ?_⟩
  have h : κ ▷ n ≫ (σ n).inv = ((α_ a' b' n).hom ≫ a' ◁ (β_ n b').inv ≫
    (α_ a' n b').inv ≫ (β_ a' n).hom ▷ b' ≫ (α_ n a' b').hom) ≫ n ◁ κ :=
    DrinfeldCenter.halfBraiding_comm g n
  rw [Iso.comp_inv_eq] at h
  rw [h]
  simp

end FurtherProofs.EmergentFermions
