/-
Partial traces in a semisimple tensor category.
-/
import Canon.Lemmas.KazhdanWenzl.PartialTraceNondeg
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.FusionMultiplicity
import Canon.Lemmas.TensorCat.LeftRightDual
import Canon.Lemmas.TensorCat.LocallyFinite
import Canon.Lemmas.TensorCat.SemisimpleDirectSum

/-!
# Partial traces over a simple object of a semisimple tensor category

Let `C` be a semisimple tensor category over an algebraically closed field `k` and `X` a simple
object. A right dual `D` of `X` is also a left dual of `X`, and the coevaluation `𝟙 ⟶ X ⊗ D` of
the first duality and the evaluation `X ⊗ D ⟶ 𝟙` of the second close the last strand of an
endomorphism of `Y ⊗ X`. No pivotal structure is used, and the two dualities need not be
related.

* `KazhdanWenzl.coevaluation_comp_evaluation_ne_zero`: the composite `𝟙 ⟶ X ⊗ D ⟶ 𝟙` is not
  zero.
* `KazhdanWenzl.exists_partialTrace_of_decomposition`: when `X ⊗ X` is the direct sum of two
  objects, each occurring once, the partial traces and the scalars `d`, `η` of the projection
  `e` onto the first summand satisfy `d ≠ 0`, `η ≠ 0`, `η ≠ d`, in the form used by
  `KazhdanWenzl.powerTower`, and no partial trace kills a nonzero right ideal.
-/

namespace KazhdanWenzl

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

universe w v u

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C]

omit [IsAlgClosed k] in
/-- In a semisimple tensor category a right dual of a simple object is also a left dual. -/
theorem nonempty_exactPairing_symm [IsTensor k C] [IsSemisimple C] (X D : C) [Simple X]
    [ExactPairing X D] : Nonempty (ExactPairing D X) := by
  obtain ⟨_⟩ := IsMultitensor.rigid (k := k) (C := C)
  obtain ⟨e⟩ := IsMultitensor.nonempty_iso_of_exactPairing k X D (ᘁX)
  exact ⟨exactPairingCongrLeft e⟩

/-- In a semisimple tensor category, for a simple object `X` with right dual `D` and any
duality with `D` as left dual of `X`, the composite of the coevaluation `𝟙 ⟶ X ⊗ D` and the
evaluation `X ⊗ D ⟶ 𝟙` is not zero. -/
theorem coevaluation_comp_evaluation_ne_zero [IsTensor k C] [IsSemisimple C] (X D : C)
    [Simple X] [ExactPairing X D] [ExactPairing D X] : η_ X D ≫ ε_ D X ≠ 0 := by
  let := IsLocallyFinite.toAbelian k C
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have h1 : Simple (𝟙_ C) := simple_unit k
  have hX := IsLocallyFinite.bijective_algebraMap_end k X
  -- the identity of `𝟙 ⊗ X` through `X`
  have key := partialTrace_comp_ne_zero k X D (Y := 𝟙_ C) (S := X)
    (exists_bicone_simple k (X ⊗ D)) (λ_ X).hom (λ_ X).inv
    (fun h => by
      have : (λ_ X).inv ≫ (λ_ X).hom = 0 := by rw [h, comp_zero]
      rw [Iso.inv_hom_id] at this
      exact id_nonzero X this)
    (fun i' => by
      obtain ⟨c, hc⟩ := exists_smul_id_eq hX (i' ≫ (λ_ X).hom)
      refine ⟨c, ?_⟩
      rw [← cancel_mono (λ_ X).hom, ← hc, Linear.smul_comp, Iso.inv_hom_id])
  intro h0
  apply key
  rw [Iso.hom_inv_id]
  have h0' : η_ X D ≫ ε_ D X = (0 : k) • 𝟙 (𝟙_ C) := by rw [h0, zero_smul]
  rw [partialTrace_id k (η_ X D) (ε_ D X) (𝟙_ C) h0', zero_smul]

/-- **The partial traces of the two summands of `X ⊗ X`.** Let `X` be a simple object of a
semisimple tensor category and suppose that `X ⊗ X` is the direct sum of two objects `S` and
`S'`, with inclusions `i`, `i'` and projections `r`, `r'`, such that every morphism
`S ⟶ X ⊗ X` is a multiple of `i` and every morphism `S' ⟶ X ⊗ X` a multiple of `i'`, and the
projections are not zero. Then there are linear maps `E Y : End (Y ⊗ X) →ₗ[k] End Y` and scalars
`d`, `η` with `d ≠ 0`, `η ≠ 0` and `η ≠ d` such that `E Y` is a map of bimodules over `End Y`,
`E Y 1 = d`, `E (Y ⊗ X)` sends the idempotent `r ≫ i` placed on the last two factors of
`(Y ⊗ X) ⊗ X` to `η`, and for every nonzero endomorphism `a` of `Y ⊗ X` some `E Y (a * w)` is
not zero. -/
theorem exists_partialTrace_of_decomposition [IsTensor k C] [IsSemisimple C]
    [MonoidalPreadditive C] [MonoidalLinear k C] (X : C) [Simple X]
    {S S' : C} (i : S ⟶ X ⊗ X) (r : X ⊗ X ⟶ S) (i' : S' ⟶ X ⊗ X) (r' : X ⊗ X ⟶ S')
    (hsum : r ≫ i + r' ≫ i' = 𝟙 (X ⊗ X)) (hr : r ≠ 0) (hr' : r' ≠ 0)
    (hi : ∀ f : S ⟶ X ⊗ X, ∃ c : k, f = c • i) (hi' : ∀ f : S' ⟶ X ⊗ X, ∃ c : k, f = c • i') :
    ∃ (E : ∀ Y : C, End (Y ⊗ X) →ₗ[k] End Y) (d η : k), d ≠ 0 ∧ η ≠ 0 ∧ η ≠ d ∧
      (∀ (Y : C) (a c : End Y) (f : End (Y ⊗ X)),
        E Y (whiskerRightAlgHom k Y X a * f * whiskerRightAlgHom k Y X c) = a * E Y f * c) ∧
      (∀ Y : C, E Y 1 = d • (1 : End Y)) ∧
      (∀ Y : C, E (Y ⊗ X) (lastTwo (r ≫ i) Y) = η • (1 : End (Y ⊗ X))) ∧
      ∀ (Y : C) (a : End (Y ⊗ X)), a ≠ 0 → ∃ w : End (Y ⊗ X), E Y (a * w) ≠ 0 := by
  let := IsLocallyFinite.toAbelian k C
  obtain ⟨_⟩ := IsMultitensor.rigid (k := k) (C := C)
  obtain ⟨_⟩ := nonempty_exactPairing_symm k X (Xᘁ)
  have hX := IsLocallyFinite.bijective_algebraMap_end k X
  obtain ⟨d, hd⟩ := exists_smul_id_eq (IsTensor.unit_end (k := k) (C := C)) (η_ X Xᘁ ≫ ε_ Xᘁ X)
  have hd0 : d ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hd
    exact coevaluation_comp_evaluation_ne_zero k X (Xᘁ) hd.symm
  obtain ⟨η, hη⟩ := exists_smul_id_eq hX (partialTrace k (η_ X Xᘁ) (ε_ Xᘁ X) X (r ≫ i))
  have hη0 : η ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hη
    exact partialTrace_comp_ne_zero k X (Xᘁ) (exists_bicone_simple k (S ⊗ Xᘁ)) r i hr hi hη.symm
  have hηd : η ≠ d := by
    rintro rfl
    have h1 : partialTrace k (η_ X Xᘁ) (ε_ Xᘁ X) X (r ≫ i) +
        partialTrace k (η_ X Xᘁ) (ε_ Xᘁ X) X (r' ≫ i') = η • 𝟙 X := by
      have h2 := partialTrace_id k (η_ X Xᘁ) (ε_ Xᘁ X) X hd.symm
      rw [← hsum] at h2
      rw [← h2]
      exact (map_add (partialTrace k (η_ X Xᘁ) (ε_ Xᘁ X) X) (r ≫ i : End (X ⊗ X))
        (r' ≫ i' : End (X ⊗ X))).symm
    rw [← hη, add_eq_left] at h1
    exact partialTrace_comp_ne_zero k X (Xᘁ) (exists_bicone_simple k (S' ⊗ Xᘁ)) r' i' hr' hi' h1
  refine ⟨fun Y => partialTrace k (η_ X Xᘁ) (ε_ Xᘁ X) Y, d, η, hd0, hη0, hηd, ?_, ?_, ?_, ?_⟩
  · exact fun Y a c f => partialTrace_mul k _ _ Y a c f
  · exact fun Y => partialTrace_one k _ _ Y hd.symm
  · exact fun Y => partialTrace_lastTwo_of_eq_smul k _ _ Y (r ≫ i) hη.symm
  · exact fun Y a ha => exists_partialTrace_comp_ne_zero k X (Xᘁ) Y ha

end KazhdanWenzl
