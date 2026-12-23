/-
The homological order of a complex and contractibility in the high degrees.
-/
import Canon.Lemmas.Homology.ContractibleRange
import Canon.FurtherTheorems.SequenceLimit
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated

/-!
# The homological order of a complex

A complex of order at least `m` is contractible in the degrees above `-m`.  The order only depends
on the homotopy type, and the order of a cone only on the map up to homotopy equivalences.
-/

open CategoryTheory Limits

namespace FurtherTheorems.SequenceLimit

variable {V : Type*} [Category* V] [Preadditive V]

/-- The order is at least `m` exactly when the complex is equivalent to one that ends in the degree
`-m`. -/
theorem le_homologicalOrder_iff {A : CochainComplex V ℤ} {m : ℤ} :
    m ≤ homologicalOrder A ↔ ∃ B : CochainComplex V ℤ,
      (∀ i, -m < i → IsZero (B.X i)) ∧ Nonempty (HomotopyEquiv A B) := by
  refine ⟨fun h => ?_, fun h => le_iSup₂ (f := fun (m : ℤ) (_ : ∃ B : CochainComplex V ℤ,
    (∀ i, -m < i → IsZero (B.X i)) ∧ Nonempty (HomotopyEquiv A B)) =>
      (m : WithBot (WithTop ℤ))) m h⟩
  by_contra hm
  have hlt : homologicalOrder A ≤ ((m - 1 : ℤ) : WithBot (WithTop ℤ)) := by
    refine iSup₂_le fun k hk => ?_
    have : k ≤ m - 1 := by
      by_contra hk'
      obtain ⟨B, hB, e⟩ := hk
      exact hm ⟨B, fun i hi => hB i (by omega), e⟩
    exact_mod_cast this
  have := h.trans hlt
  have h' : m ≤ m - 1 := by exact_mod_cast this
  omega

/-- A complex of order at least `m` is contractible in the degrees above `-m`. -/
theorem isContractibleOn_of_le_homologicalOrder {A : CochainComplex V ℤ} {m : ℤ}
    (h : m ≤ homologicalOrder A) : A.IsContractibleOn (Set.Ioi (-m)) := by
  obtain ⟨B, hB, ⟨e⟩⟩ := le_homologicalOrder_iff.1 h
  exact (HomologicalComplex.IsContractibleOn.of_isZero fun i hi => hB i hi).of_homotopyEquiv e.symm

/-- The order only depends on the homotopy type. -/
theorem homologicalOrder_eq_of_homotopyEquiv {A B : CochainComplex V ℤ} (e : HomotopyEquiv A B) :
    homologicalOrder A = homologicalOrder B := by
  have key : ∀ {A B : CochainComplex V ℤ}, HomotopyEquiv A B →
      homologicalOrder A ≤ homologicalOrder B := fun {A B} e =>
    iSup₂_le fun m hm => le_homologicalOrder_iff.2 <| by
      obtain ⟨C, hC, ⟨e'⟩⟩ := hm
      exact ⟨C, hC, ⟨e.symm.trans e'⟩⟩
  exact le_antisymm (key e) (key e.symm)

variable [HasBinaryBiproducts V]

/-- The cone of a map that is an isomorphism in the degrees from `m` on is contractible there. -/
theorem isContractibleOn_mappingCone {A L : CochainComplex V ℤ} (g : A ⟶ L) {m : ℤ}
    (h : ∀ i, m ≤ i → IsIso (g.f i)) :
    (CochainComplex.mappingCone g).IsContractibleOn (Set.Ici m) := by
  refine ⟨fun i j => if hi : m ≤ i ∧ j + 1 = i then
    (CochainComplex.mappingCone.snd g).v i i (add_zero i) ≫ (haveI := h i hi.1; inv (g.f i)) ≫
      (CochainComplex.mappingCone.inl g).v i j (by omega) else 0, fun i (hi : m ≤ i) => ?_⟩
  have := h i hi
  have := h (i + 1) (by omega)
  rw [Homotopy.nullHomotopicMap_f (k₂ := i - 1) (k₀ := i + 1) (by simp) rfl,
    dif_pos ⟨by omega, rfl⟩, dif_pos ⟨hi, by omega⟩]
  have comm : inv (g.f i) ≫ A.d i (i + 1) = L.d i (i + 1) ≫ inv (g.f (i + 1)) := by
    rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv, g.comm]
  refine CochainComplex.mappingCone.ext_from g (i + 1) i rfl ?_ ?_
  · simp [CochainComplex.mappingCone.inl_v_d_assoc g (i + 1) i (i + 2) (by omega) (by omega)]
  · simp [CochainComplex.mappingCone.inl_v_d g i (i - 1) (i + 1) (by omega) (by omega),
      reassoc_of% comm]

variable [HasZeroObject V]

/-- Maps that agree up to homotopy equivalences have cones of the same order. -/
theorem homologicalOrder_mappingCone_eq {A A' L L' : CochainComplex V ℤ} {g : A ⟶ L} {g' : A' ⟶ L'}
    (a : HomotopyEquiv A A') (b : HomotopyEquiv L L') (h : Homotopy (g ≫ b.hom) (a.hom ≫ g')) :
    homologicalOrder (CochainComplex.mappingCone g) =
      homologicalOrder (CochainComplex.mappingCone g') := by
  have : IsIso (CochainComplex.mappingCone.trianglehMapOfHomotopy h).hom₃ :=
    Pretriangulated.isIso₃_of_isIso₁₂ _ (HomotopyCategory.mappingCone_triangleh_distinguished g)
      (HomotopyCategory.mappingCone_triangleh_distinguished g')
      (HomotopyCategory.isoOfHomotopyEquiv a).isIso_hom
      (HomotopyCategory.isoOfHomotopyEquiv b).isIso_hom
  exact homologicalOrder_eq_of_homotopyEquiv
    (HomotopyCategory.homotopyEquivOfIso (@asIso _ _ _ _ _ this))

end FurtherTheorems.SequenceLimit
