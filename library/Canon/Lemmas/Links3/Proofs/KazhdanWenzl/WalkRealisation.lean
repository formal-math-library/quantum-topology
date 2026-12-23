/-
Realisations of a walk rule are quotients of the Kauffman tangle category.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Constancy.Realisation
import Canon.Lemmas.KazhdanWenzl.BCD.Kauffman.QuotientModel
import Canon.Lemmas.KazhdanWenzl.BCD.Kauffman.QuotientUnique
import Canon.Lemmas.KazhdanWenzl.DihedralPlane

/-!
# Realisations of a walk rule

A realisation of a walk rule is a semisimple braided category with a self-dual generator whose
powers carry a generated tower, with the braiding up to a scalar. When this scalar is `1` or `-1`,
and only then, it is the official semisimple quotient of the Kauffman tangle category, with the
parameters of the tower.

## Main results

* `Published3.Links.WalkRealisation.isKauffmanQuotient_iff`: which realisations are official
  quotients.
* `Published3.Links.WalkRealisation.exists_braided_equivalence`: they are the only ones with their
  parameters, up to braided equivalence.
-/

open CategoryTheory MonoidalCategory TensorCat TubaWenzl

universe z w v u v' u'

namespace Published3.Links.WalkRealisation

variable {k : Type w} [Field k] [TopologicalSpace k] {G : Type z} [TopologicalSpace G]
  {F : ParamFamily k G} {W : WalkFamily F} {t : G} (R : W.Realisation.{z, w, v, u} t)

/-- The category of a realisation is a tensor category. -/
theorem isTensor : IsTensor k R.C :=
  { R.multitensor with unit_end := R.isNondegenerate.1 }

/-- The endomorphisms of the generating object are scalar. -/
theorem exists_eq_smul_id (f : R.X ⟶ R.X) : ∃ c : k, f = c • 𝟙 R.X := by
  obtain ⟨y, hy⟩ := R.generated 1 ((λ_ R.X).hom ≫ f ≫ (λ_ R.X).inv : 𝟙_ R.C ⊗ R.X ⟶ 𝟙_ R.C ⊗ R.X)
  obtain ⟨c, rfl⟩ : ∃ c : k, y = algebraMap k _ c := by
    clear hy
    induction y using BWMAlgebra.induction with
    | halg c => exact ⟨c, rfl⟩
    | hg i | hginv i | he i => exact i.elim0
    | hadd x y hx hy =>
      obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro hx hy
      exact ⟨a + b, (map_add _ a b).symm⟩
    | hmul x y hx hy =>
      obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro hx hy
      exact ⟨a * b, (map_mul _ a b).symm⟩
  rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one] at hy
  have h : (λ_ R.X).inv ≫ (c • 𝟙 (𝟙_ R.C ⊗ R.X)) ≫ (λ_ R.X).hom = f := by
    rw [show c • 𝟙 (𝟙_ R.C ⊗ R.X) = _ from hy]
    simp
  exact ⟨c, by rw [← h]; simp⟩

variable [IsAlgClosed k]

/-- **Realisations and Kauffman quotients.** A realisation is a semisimple quotient of the Kauffman
tangle category with the parameters of its tower exactly when its scalar is `1` or `-1`. -/
theorem isKauffmanQuotient_iff :
    IsKauffmanQuotient k R.X (R.γ * (F.par t).eta) (R.γ * (F.par t).r) (F.par t).d ↔
      R.γ ^ 2 = 1 := by
  have := isTensor R
  refine ⟨fun h => ?_, fun hγ => R.isPowerTower.isKauffmanQuotient_of_retract R.exists_retract
    (fun _ _ h f => R.hom_eq_zero h f) hγ R.generated⟩
  obtain ⟨p, -, -, -, hp, -⟩ := h.exists_pairing
  rw [exactPairing_scalar_unique (exists_eq_smul_id R) p R.pairing, R.isPowerTower.loop] at hp
  have := TensorCat.simple_unit k (C := R.C)
  have hd := smul_left_injective k (id_nonzero (𝟙_ R.C)) hp
  exact mul_left_cancel₀ (F.par t).d_ne
    (((div_eq_iff (pow_ne_zero 2 R.γ_ne)).1 hd).symm.trans (mul_one _).symm)

/-- A quotient of the Kauffman tangle category with the parameters of a realisation whose scalar is
`1` or `-1` is braided equivalent to the realisation, by an equivalence that takes generator to
generator. -/
theorem exists_braided_equivalence [CharZero k] (hγ : R.γ ^ 2 = 1) {D : Type u'} [Category.{v'} D]
    [Abelian D] [Linear k D] [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D]
    [BraidedCategory D] [IsSemisimple D] {V : D}
    (hV : IsKauffmanQuotient k V (R.γ * (F.par t).eta) (R.γ * (F.par t).r) (F.par t).d) :
    ∃ (E : R.C ⥤ D) (_ : E.Braided), IsBraidedEquivalence k E ∧ Nonempty (E.obj R.X ≅ V) :=
  have := isTensor R
  let := IsLocallyFinite.toAbelian k R.C
  ((isKauffmanQuotient_iff R).2 hγ).exists_braided_equivalence hV (F.par t).d_ne

end Published3.Links.WalkRealisation
