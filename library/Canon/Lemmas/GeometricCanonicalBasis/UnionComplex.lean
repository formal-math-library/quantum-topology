import Canon.Lemmas.GeometricCanonicalBasis.ExteriorProduct
import Canon.Lemmas.GeometricCanonicalBasis.FlagComplex
import Canon.Lemmas.GeometricCanonicalBasis.FlagDisjointUnion
import Canon.Lemmas.GeometricCanonicalBasis.FlagGood

/-!
# Exterior products of direct images of constant sheaves

Let a quiver be the disjoint union of two quivers. The exterior product of the complexes `L_ν` and
`L_ν'` for the two parts is the complex of the sequence that consists of `ν` and `ν'`.

## Main results

* `isTensorProduct_flagComplex_union`
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {I J Ω Ω' : Type u} [Finite I] [Finite J] [Finite Ω] [Finite Ω'] {out inn : Ω → I}
  {out' inn' : Ω' → J} {m m' : ℕ}

/-- The dimension of the scheme of stable flags for a disjoint union of quivers. -/
theorem card_chartIndex_unionType (ν : Fin m → I → ℕ) (ν' : Fin m' → J → ℕ) :
    Nat.card (ChartIndex (Sum.map out out') (Sum.map inn inn') (unionType ν ν')) =
      Nat.card (ChartIndex out inn ν) + Nat.card (ChartIndex out' inn' ν') := by
  have := Fintype.ofFinite I
  have := Fintype.ofFinite J
  have := Fintype.ofFinite Ω
  have := Fintype.ofFinite Ω'
  simp only [card_chartIndex, Fintype.sum_sum_type, unionType, Fin.sum_univ_add, Fin.append_left,
    Fin.append_right, Sum.elim_inl, Sum.elim_inr, Sum.map_inl, Sum.map_inr, Pi.zero_apply, mul_zero,
    zero_mul, ite_self, Finset.sum_const_zero, add_zero, zero_add, Fin.lt_def, Fin.le_def,
    Fin.val_castAdd, Fin.val_natAdd, add_lt_add_iff_left, add_le_add_iff_left]
  ring

omit [Finite I] [Finite J] in
/-- The flag type of two sequences on a disjoint union is the union of their flag types. -/
theorem flagType_union (ν : Fin m → I × ℕ) (ν' : Fin m' → J × ℕ) :
    flagType (Fin.append (Prod.map Sum.inl id ∘ ν) (Prod.map Sum.inr id ∘ ν')) =
      unionType (flagType ν) (flagType ν') := by
  classical
  funext r
  induction r using Fin.addCases <;> ext (i | j) <;> simp [flagType, unionType, Pi.single_apply]

variable {k : Type u} [Field k] [IsAlgClosed k] {ℓ : ℕ} [Fact ℓ.Prime] {t : I → ℕ} {w : J → ℕ}

/-- A change of coordinates between affine spaces of finite dimension is locally of finite type. -/
theorem locallyOfFiniteType_reindex {S : Scheme.{u}} {A B : Type u} [Finite A] (f : B → A) :
    LocallyOfFiniteType (AffineSpace.reindex f S) := by
  have : LocallyOfFiniteType (AffineSpace.reindex f S ≫ 𝔸(B; S) ↘ S) := by
    rw [AffineSpace.reindex_over]
    infer_instance
  exact locallyOfFiniteType_of_comp _ (𝔸(B; S) ↘ S)

/-- The exterior product of `L_ν` and `L_ν'` is the complex of the sequence `ν, ν'`. -/
theorem isTensorProduct_flagComplex_union (hℓ : (ℓ : k) ≠ 0) {ν : Fin m → I × ℕ}
    {ν' : Fin m' → J × ℕ} (h : ∑ r, flagType ν r = t) (h' : ∑ r, flagType ν' r = w) :
    AdicComplex.IsTensorProduct
      ((AdicComplex.pullback ℓ (restrictLeft out inn out' inn' k t w)).obj
        (flagComplex out inn k ℓ t ν))
      ((AdicComplex.pullback ℓ (restrictRight out inn out' inn' k t w)).obj
        (flagComplex out' inn' k ℓ w ν'))
      (flagComplex (Sum.map out out') (Sum.map inn inn') k ℓ (Sum.elim t w)
        (Fin.append (Prod.map Sum.inl id ∘ ν) (Prod.map Sum.inr id ∘ ν'))) := by
  obtain ⟨e⟩ := nonempty_iso_flagComplex out inn k ℓ t ν h rfl
  obtain ⟨e'⟩ := nonempty_iso_flagComplex out' inn' k ℓ w ν' h' rfl
  obtain ⟨e''⟩ := nonempty_iso_flagComplex (Sum.map out out') (Sum.map inn inn') k ℓ (Sum.elim t w)
    (Fin.append (Prod.map Sum.inl id ∘ ν) (Prod.map Sum.inr id ∘ ν'))
      (by rw [flagType_union, sum_unionType, h, h'])
      (flagType_union ν ν').symm
  obtain ⟨a, b, ha, hb, hab⟩ := exists_hom_flagScheme_union (out := out) (inn := inn) (out' := out')
    (inn' := inn') (k := k) (t := t) (w := w) (ν := flagType ν) (ν' := flagType ν')
  rw [card_chartIndex_unionType, Nat.cast_add] at e''
  have : LocallyOfFiniteType (restrictLeft out inn out' inn' k t w) := locallyOfFiniteType_reindex _
  have : LocallyOfFiniteType (restrictRight out inn out' inn' k t w) :=
    locallyOfFiniteType_reindex _
  exact ((isGood_flagMap hℓ _).isTensorProduct_pullback (isGood_flagMap hℓ _)
    (repSpace out inn k t ↘ Spec (.of k)) (repSpace out' inn' k w ↘ Spec (.of k)) ha hb hab e
    e').of_iso (Iso.refl _) (Iso.refl _) e''.symm

end ComparisonTheorems.GeometricCanonicalBasis
