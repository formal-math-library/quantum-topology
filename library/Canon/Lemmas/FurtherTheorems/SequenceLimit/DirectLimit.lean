/-
Limits of sequences of complexes are direct limits in the homotopy category.
-/
import Canon.Lemmas.FurtherTheorems.SequenceLimit.Limit

/-!
# Limits of sequences of complexes are direct limits

A limit of a sequence of complexes, as defined by the homological orders of cones, has the universal
property of the direct limit in the homotopy category: compatible chain maps to a complex factor
through it.  If that complex is bounded below, then the factor is unique up to homotopy.

## Main results

* `FurtherTheorems.SequenceLimit.IsSequenceLimit.exists_desc`
-/

open CategoryTheory Limits Pretriangulated HomologicalComplex CochainComplex

namespace FurtherTheorems.SequenceLimit

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  {A : ℕ → CochainComplex C ℤ} {f : ∀ k, A k ⟶ A (k + 1)} {K L M : CochainComplex C ℤ}

omit [HasZeroObject C] [HasBinaryBiproducts C] in
/-- Chain maps from a complex whose homological order is large to one that is bounded below are
homotopic to zero. -/
theorem nonempty_homotopy_zero {b m : ℤ} (hK : ∀ i < b, IsZero (K.X i)) (hm : -m < b)
    (hM : m ≤ homologicalOrder M) (u : M ⟶ K) : Nonempty (Homotopy u 0) := by
  obtain ⟨N, hN, ⟨e⟩⟩ := le_homologicalOrder_iff.1 hM
  have h0 : e.inv ≫ u = 0 := by
    ext i
    rcases lt_or_ge i b with h | h
    · exact (hK i h).eq_of_tgt _ _
    · exact (hN i (by omega)).eq_of_src _ _
  exact ⟨(Homotopy.ofEq (Category.id_comp u).symm).trans
    ((e.homotopyHomInvId.symm.compRight u).trans
      (.ofEq (by rw [Category.assoc, h0, comp_zero])))⟩

/-- **A limit of a sequence of complexes is its direct limit in the homotopy category.**  Chain maps
`A i ⟶ K` that are compatible up to homotopy factor through the limit `L`, up to homotopy, and the
factor is unique up to homotopy if `K` is bounded below. -/
theorem IsSequenceLimit.exists_desc (h : IsSequenceLimit A f L) :
    ∃ g : ∀ i, A i ⟶ L, (∀ i, Nonempty (Homotopy (f i ≫ g (i + 1)) (g i))) ∧
      ∀ (K : CochainComplex C ℤ) (k : ∀ i, A i ⟶ K),
        (∀ i, Nonempty (Homotopy (f i ≫ k (i + 1)) (k i))) →
        ∃ u : L ⟶ K, (∀ i, Nonempty (Homotopy (g i ≫ u) (k i))) ∧
          ∀ b : ℤ, (∀ i < b, IsZero (K.X i)) → ∀ v : L ⟶ K,
            (∀ i, Nonempty (Homotopy (g i ≫ v) (k i))) → Nonempty (Homotopy v u) := by
  obtain ⟨L₀, t, -, ht, hL₀⟩ := exists_limit f h.exists_isContractibleOn
  obtain ⟨g, hg, hm⟩ := h
  have hm' := forall_le_homologicalOrder_iff.1 hm
  obtain ⟨a, ha⟩ := hL₀ L g hg
  obtain ⟨e, rfl⟩ := homotopyEquivalences_of_forall a fun m => by
    obtain ⟨N, hN⟩ := ht (m + 1)
    obtain ⟨N', hN'⟩ := hm' m
    obtain ⟨H⟩ := ha (max N N')
    exact isContractibleOn_cone_right _ a H (hN _ (le_max_left _ _)) (hN' _ (le_max_right _ _))
  refine ⟨g, hg, fun K k hk => ?_⟩
  obtain ⟨u, hu⟩ := hL₀ K k hk
  let Q := HomotopyCategory.quotient C (ComplexShape.up ℤ)
  have hQ : ∀ {M M' : CochainComplex C ℤ} {a b : M ⟶ M'}, Nonempty (Homotopy a b) ↔
      Q.map a = Q.map b := ⟨fun ⟨H⟩ => HomotopyCategory.eq_of_homotopy _ _ H,
    fun h => ⟨HomotopyCategory.homotopyOfEq _ _ h⟩⟩
  have he : Q.map e.hom ≫ Q.map e.inv = 𝟙 _ :=
    (HomotopyCategory.isoOfHomotopyEquiv e).hom_inv_id
  refine ⟨e.inv ≫ u, fun i => ?_, fun b hb v hv => ?_⟩
  · simp only [hQ, Functor.map_comp] at ha hu ⊢
    rw [← ha, ← hu, Category.assoc, reassoc_of% he]
  · obtain ⟨i, hi⟩ := (hm (1 - b)).exists
    simp only [hQ, Functor.map_comp] at ha hu hv ⊢
    rw [← sub_eq_zero]
    obtain ⟨w, hw⟩ := Triangle.yoneda_exact₂ _
      (HomotopyCategory.mappingCone_triangleh_distinguished (g i))
      (Q.map v - Q.map e.inv ≫ Q.map u) (by
        change Q.map (g i) ≫ _ = 0
        rw [Preadditive.comp_sub, hv, ← ha, Category.assoc, reassoc_of% he, hu, sub_self])
    obtain ⟨w, rfl⟩ : ∃ w' : mappingCone (g i) ⟶ K, Q.map w' = w := Q.map_surjective w
    have h0 : Q.map w = 0 :=
      (hQ.1 (nonempty_homotopy_zero hb (by omega) hi w)).trans (Q.map_zero _ _)
    exact hw.trans ((congrArg _ h0).trans comp_zero)

end FurtherTheorems.SequenceLimit
