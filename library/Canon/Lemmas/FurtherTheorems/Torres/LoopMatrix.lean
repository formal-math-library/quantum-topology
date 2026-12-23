/-
The square matrix of a closed braid with the parallels of some components killed.
-/
import Canon.Lemmas.Burau.TrivialComponentOrder
import Canon.Lemmas.Lescop.CycleRowsClosed

/-!
# The matrix of a closed braid with some parallels killed

Let a group be presented by the Artin relators of a braid word `w` and the loop words at some
slots `f i` in different cycles, as the group of a link in a manifold obtained by surgery on other
components of the closed braid.  The rows of the relators at the slots may be replaced by the free
differentials of the loop words, which gives a square matrix with the span of all relations
(`FurtherTheorems.Torres.loopMatrix`).

## Main results

* `FurtherTheorems.Torres.multiRel_eq_span_loopMatrix`: the rows span the relations.
* `FurtherTheorems.Torres.exists_vecMul_loopMatrix_eq_zero`: the row of a strand of another component
  follows from the other rows.
* `FurtherTheorems.Torres.adjugate_loopMatrix_of_trivial`: a principal cofactor at a component of
  colour one.
-/

open AddMonoidAlgebra Alexander Burau
open scoped BigOperators Matrix

namespace FurtherTheorems.Torres

section Permutation

variable {α M : Type*} [Fintype α] [DecidableEq α] [CommMonoid M]

/-- A product over a cycle of a permutation, read along the cycle. -/
theorem prod_filter_sameCycle (σ : Equiv.Perm α) (b : α) (g : α → M) :
    ∏ k with σ.SameCycle b k, g k =
      ∏ i ∈ Finset.range (Function.minimalPeriod σ b), g (σ^[i] b) := by
  have hpos : 0 < Function.minimalPeriod σ b :=
    Function.minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts b)
  refine (Finset.prod_nbij (fun i => σ^[i] b) (fun i _ => ?_) (fun i hi i' hi' h => ?_)
    (fun k hk => ?_) fun _ _ => rfl).symm
  · rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, i, by rw [zpow_natCast, Equiv.Perm.coe_pow]⟩
  · exact Function.iterate_injOn_Iio_minimalPeriod (Finset.mem_range.1 hi)
      (Finset.mem_range.1 hi') h
  · obtain ⟨i, hi⟩ := (Finset.mem_filter.1 hk).2.exists_nat_pow_eq
    refine ⟨i % Function.minimalPeriod σ b, Finset.mem_coe.2 (Finset.mem_range.2
      (Nat.mod_lt i hpos)), ?_⟩
    rw [← hi, Equiv.Perm.coe_pow]
    exact Function.iterate_mod_minimalPeriod_eq

end Permutation

section Matrix

variable {R α : Type*} [CommRing R] [Fintype α] [DecidableEq α]

/-- A row that lies in the span of the other rows gives a left null vector. -/
theorem exists_vecMul_eq_zero_of_mem_span {Q : Matrix α α R} {a : α}
    (h : Q a ∈ Submodule.span R (Set.range (Q.updateRow a 0))) :
    ∃ l : α → R, l ᵥ* Q = 0 ∧ IsUnit (l a) := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun R |>.1 h
  refine ⟨Function.update c a (-1), ?_, by simp⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), Matrix.updateRow_self, smul_zero,
    zero_add] at hc
  rw [Matrix.vecMul_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ a), Function.update_self,
    neg_smul, one_smul, ← sub_eq_neg_add, sub_eq_zero]
  refine Eq.trans (Finset.sum_congr rfl fun i hi => ?_) hc
  rw [Function.update_of_ne (Finset.mem_erase.1 hi).1,
    Matrix.updateRow_ne (Finset.mem_erase.1 hi).1]

end Matrix

variable {n k : ℕ} {A : Type*} [AddCommGroup A]

/-- The matrix of a closed braid with some parallels killed: one minus the matrix of the braid
word, with the rows at the slots `f i` replaced by the free differentials of the loop words. -/
noncomputable def loopMatrix (w : List (Fin (n - 1) × Bool)) (f : Fin k → Fin n)
    (χ : FreeGroup (Fin n) →* Multiplicative A) : Matrix (Fin n) (Fin n) (AddMonoidAlgebra ℤ A) :=
  Lescop.replaceRows (1 - foxMatrix w χ) f fun i => multiRow χ (Dichromatic.loopWord w (f i))


variable {w : List (Fin (n - 1) × Bool)} {f : Fin k → Fin n}
  {χ : FreeGroup (Fin n) →* Multiplicative A}

/-- The row at a slot. -/
theorem loopMatrix_slot (hf : Function.Injective f) (i : Fin k) :
    loopMatrix w f χ (f i) = multiRow χ (Dichromatic.loopWord w (f i)) :=
  hf.extend_apply (fun i => multiRow χ (Dichromatic.loopWord w (f i)))
    (1 - foxMatrix w χ : Matrix (Fin n) (Fin n) (AddMonoidAlgebra ℤ A)) i

/-- The row at a strand that is not a slot. -/
theorem loopMatrix_of_ne {r : Fin n} (hr : ∀ i, f i ≠ r) :
    loopMatrix w f χ r = (1 - foxMatrix w χ) r :=
  Function.extend_apply' (fun i => multiRow χ (Dichromatic.loopWord w (f i)))
    (1 - foxMatrix w χ : Matrix (Fin n) (Fin n) (AddMonoidAlgebra ℤ A)) r fun ⟨i, hi⟩ => hr i hi

/-- The matrix is natural in the group of the colours. -/
theorem loopMatrix_comp {B : Type*} [AddCommGroup B] (F : A →+ B) (hf : Function.Injective f) :
    loopMatrix w f ((AddMonoidHom.toMultiplicative F).comp χ) =
      (mapDomainRingHom ℤ F).mapMatrix (loopMatrix w f χ) := by
  refine Matrix.ext fun r c => ?_
  rw [RingHom.mapMatrix_apply, Matrix.map_apply]
  by_cases h : ∃ i, f i = r
  · obtain ⟨i, rfl⟩ := h
    rw [loopMatrix_slot hf, loopMatrix_slot hf, multiRow_comp]
  · rw [loopMatrix_of_ne fun i hi => h ⟨i, hi⟩, loopMatrix_of_ne fun i hi => h ⟨i, hi⟩,
      foxMatrix_comp, ← map_one (mapDomainRingHom ℤ F).mapMatrix, ← map_sub]
    rfl

/-- The row of an Artin relator is a row of one minus the matrix of the word, times a unit. -/
theorem multiRow_artinRelator (r : Fin n) :
    multiRow χ (Braid.artinRelator w r) =
      (-single (-(χ (FreeGroup.of r)).toAdd) (1 : ℤ) : AddMonoidAlgebra ℤ A) •
        (1 - foxMatrix w χ) r := by
  funext c
  have h := congrFun (congrFun (multiMatrix_artinRelator w χ) r) c
  rwa [Matrix.diagonal_mul] at h

section Slots

variable (hf : ∀ i i', (Braid.strandPerm w).SameCycle (f i) (f i') → i = i')
  (hχ : ∀ r, χ (Braid.artinRelator w r) = 1)
  (hB : ∀ i, χ (Dichromatic.loopWord w (f i)) = 1)

/-- The coefficients of the rows of one minus the matrix of the word in a multiple of the
differential of a loop word. -/
noncomputable def slotCoeff (w : List (Fin (n - 1) × Bool)) (f : Fin k → Fin n)
    (χ : FreeGroup (Fin n) →* Multiplicative A) (i : Fin k) (r : Fin n) : AddMonoidAlgebra ℤ A :=
  Lescop.loopCoeff w χ (f i) r * -single (-(χ (FreeGroup.of r)).toAdd) 1

include hχ hB in
theorem smul_multiRow_loopWord (i : Fin k) :
    (1 - single (χ (FreeGroup.of (f i))).toAdd (1 : ℤ) : AddMonoidAlgebra ℤ A) •
        multiRow χ (Dichromatic.loopWord w (f i)) =
      ∑ r, slotCoeff w f χ i r • (1 - foxMatrix w χ) r := by
  rw [Lescop.smul_multiRow_loopWord hχ (f i) (hB i)]
  exact Finset.sum_congr rfl fun r _ => by rw [multiRow_artinRelator, smul_smul, slotCoeff]

theorem isUnit_slotCoeff_self (i : Fin k) : IsUnit (slotCoeff w f χ i (f i)) := by
  rw [slotCoeff, Lescop.loopCoeff_self]
  exact (isUnit_single_one _).mul (isUnit_single_one _).neg

theorem slotCoeff_eq_zero {i : Fin k} {r : Fin n}
    (h : ¬ (Braid.strandPerm w).SameCycle (f i) r) : slotCoeff w f χ i r = 0 := by
  rw [slotCoeff, Lescop.loopCoeff_eq_zero h, zero_mul]

include hf hχ hB

/-- **The rows of the matrix span all relations.** -/
theorem multiRel_eq_span_loopMatrix :
    multiRel (Sum.elim (Braid.artinRelator w) fun i => Dichromatic.loopWord w (f i)) χ =
      Submodule.span (AddMonoidAlgebra ℤ A) (Set.range (loopMatrix w f χ)) := by
  have hinj : Function.Injective f := fun i i' h => hf i i' (h ▸ Equiv.Perm.SameCycle.refl _ _)
  rw [loopMatrix, Lescop.span_range_replaceRows hinj (smul_multiRow_loopWord hχ hB)
    isUnit_slotCoeff_self fun i i' h => slotCoeff_eq_zero fun h' => h (hf i i' h'),
    Submodule.span_union]
  refine Eq.trans ?_ (congrArg (· ⊔ _) (span_range_multiMatrix_artinRelator w χ))
  rw [← Submodule.span_union]
  unfold multiRel
  congr 1
  ext x
  constructor
  · rintro ⟨(r | i), rfl⟩
    · exact Or.inl ⟨r, rfl⟩
    · exact Or.inr ⟨i, rfl⟩
  · rintro (⟨r, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨Sum.inl r, rfl⟩
    · exact ⟨Sum.inr i, rfl⟩

/-- **The row of a strand in a cycle without a slot follows from the others.** -/
theorem exists_vecMul_loopMatrix_eq_zero {a : Fin n}
    (ha : ∀ i, ¬ (Braid.strandPerm w).SameCycle (f i) a) :
    ∃ l : Fin n → AddMonoidAlgebra ℤ A, l ᵥ* loopMatrix w f χ = 0 ∧ IsUnit (l a) := by
  have hinj : Function.Injective f := fun i i' h => hf i i' (h ▸ Equiv.Perm.SameCycle.refl _ _)
  have huf : ∀ i i', i ≠ i' → slotCoeff w f χ i (f i') = 0 := fun i i' h =>
    slotCoeff_eq_zero fun h' => h (hf i i' h')
  refine exists_vecMul_eq_zero_of_mem_span ?_
  rw [loopMatrix, Lescop.span_replaceRows hinj
      (fun i h => ha i (h ▸ Equiv.Perm.SameCycle.refl _ _)) (smul_multiRow_loopWord hχ hB)
      isUnit_slotCoeff_self huf (fun i => slotCoeff_eq_zero (ha i))
      (multiRow_initialProd_vecMul_one_sub_foxMatrix w χ hχ)
      ((multiRow_initialProd χ n a).1 a.isLt) 0,
    ← Lescop.span_range_replaceRows hinj (smul_multiRow_loopWord hχ hB) isUnit_slotCoeff_self huf]
  exact Submodule.mem_sup_right (Submodule.subset_span ⟨a, rfl⟩)

end Slots

/-- The strands off the cycle of `b`. -/
abbrev OffCycle (w : List (Fin (n - 1) × Bool)) (b : Fin n) : Type :=
  {r : Fin n // ¬ (Braid.strandPerm w).SameCycle b r}

section Trivial

variable {b : Fin n} (hχ : ∀ r, χ (Braid.artinRelator w r) = 1)
  (hb : ∀ i, ¬ (Braid.strandPerm w).SameCycle (f i) b) (h1 : χ (FreeGroup.of b) = 1)

include hχ hb h1

/-- The row at a strand of a component of colour one without a slot. -/
theorem loopMatrix_apply_of_sameCycle {r : Fin n} (hr : (Braid.strandPerm w).SameCycle b r)
    (c : Fin n) :
    loopMatrix w f χ r c = (1 : Matrix (Fin n) (Fin n) (AddMonoidAlgebra ℤ A)) r c -
      if c = Braid.strandPerm w r then
        single (χ (Braid.strandConjugator w r)).toAdd (1 : ℤ) else 0 := by
  have h2 : χ (FreeGroup.of (Braid.strandPerm w r)) = 1 := by
    obtain ⟨i, hi⟩ := hr.exists_nat_pow_eq
    rw [Lescop.apply_strandPerm hχ, ← hi, Equiv.Perm.coe_pow, Lescop.apply_iterate_strandPerm hχ,
      h1]
  rw [loopMatrix_of_ne fun i hi => hb i (by rw [hi]; exact hr.symm), Matrix.sub_apply]
  congr 1
  change multiRow χ (Braid.artinWordEquiv w (FreeGroup.of r)) c = _
  rw [Braid.artinWordEquiv_of_eq_strandConjugator, multiRow_conj χ _ _ h2, multiRow_of]
  simp [Pi.single_apply]

/-- The rows of such a component vanish at the other strands. -/
theorem loopMatrix_apply_eq_zero {r c : Fin n} (hr : (Braid.strandPerm w).SameCycle b r)
    (hc : ¬ (Braid.strandPerm w).SameCycle b c) : loopMatrix w f χ r c = 0 := by
  rw [loopMatrix_apply_of_sameCycle hχ hb h1 hr, Matrix.one_apply_ne (by rintro rfl; exact hc hr),
    if_neg (by rintro rfl; exact hc (Equiv.Perm.sameCycle_apply_right.2 hr)), sub_zero]

/-- **A principal cofactor at a component of colour one.**  The component splits off as one minus
the value of its loop word. -/
theorem adjugate_loopMatrix_of_trivial (a : OffCycle w b) :
    (loopMatrix w f χ).adjugate a a =
      (1 - single (χ (Dichromatic.loopWord w b)).toAdd (1 : ℤ)) *
        ((loopMatrix w f χ).submatrix Subtype.val Subtype.val).adjugate a a := by
  classical
  have hcyc : ∀ r, r ∉ Set.range (Subtype.val : OffCycle w b → Fin n) ↔
      (Braid.strandPerm w).SameCycle b r := fun r => by
    rw [Subtype.range_val_subtype, Set.mem_ofPred_eq, not_not]
  rw [Matrix.adjugate_apply_of_monomial_cycle (loopMatrix w f χ) Subtype.val_injective
    (Braid.strandPerm w) hcyc (fun r => AddMonoidAlgebra.of ℤ A (χ (Braid.strandConjugator w r)))
    fun r hr => loopMatrix_apply_of_sameCycle hχ hb h1 ((hcyc r).1 hr),
    Finset.filter_congr fun r _ => hcyc r, prod_filter_sameCycle, ← AddMonoidAlgebra.of_apply,
    Dichromatic.loopWord, map_list_prod, map_list_prod, List.map_map, List.map_map]
  rfl

/-- A left null vector restricts to the strands off the component. -/
theorem vecMul_submatrix_loopMatrix {l : Fin n → AddMonoidAlgebra ℤ A}
    (hl : l ᵥ* loopMatrix w f χ = 0) :
    (fun r : OffCycle w b => l r) ᵥ*
      (loopMatrix w f χ).submatrix Subtype.val (Subtype.val : OffCycle w b → Fin n) = 0 := by
  funext c
  have h := Fintype.sum_subtype_add_sum_subtype (fun r => (Braid.strandPerm w).SameCycle b r)
    fun r => l r * loopMatrix w f χ r c
  rw [Fintype.sum_eq_zero _ fun r => by rw [loopMatrix_apply_eq_zero hχ hb h1 r.2 c.2, mul_zero],
    zero_add] at h
  exact h.trans (congrFun hl c)

/-- **The relations without the component.**  The rows of the block of the other strands span the
relations with the generators of the component set to one. -/
theorem multiRel_keepGen_eq_span
    (hf : ∀ i i', (Braid.strandPerm w).SameCycle (f i) (f i') → i = i')
    (hB : ∀ i, χ (Dichromatic.loopWord w (f i)) = 1)
    {χ' : FreeGroup (OffCycle w b) →* Multiplicative A}
    (hcomp : χ'.comp (keepGen Subtype.val) = χ) :
    multiRel (fun i => keepGen Subtype.val
        (Sum.elim (Braid.artinRelator w) (fun i => Dichromatic.loopWord w (f i)) i)) χ' =
      Submodule.span (AddMonoidAlgebra ℤ A)
        (Set.range ((loopMatrix w f χ).submatrix
          (Subtype.val : OffCycle w b → Fin n) (Subtype.val : OffCycle w b → Fin n))) := by
  set p := LinearMap.funLeft (AddMonoidAlgebra ℤ A) (AddMonoidAlgebra ℤ A)
    (Subtype.val : OffCycle w b → Fin n)
  have h := congrArg (Submodule.map p) (multiRel_eq_span_loopMatrix hf hχ hB)
  rw [multiRel, Submodule.map_span, Submodule.map_span] at h
  have h2 : multiRel (fun i => keepGen Subtype.val
      (Sum.elim (Braid.artinRelator w) (fun i => Dichromatic.loopWord w (f i)) i)) χ' =
    Submodule.span (AddMonoidAlgebra ℤ A) (p '' Set.range
      (multiMatrix (Sum.elim (Braid.artinRelator w) fun i => Dichromatic.loopWord w (f i)) χ)) := by
    unfold multiRel
    congr 1
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨_, ⟨i, rfl⟩, ?_⟩
      funext c
      refine Eq.trans ?_ (multiRow_keepGen Subtype.val_injective χ' _ c).symm
      rw [hcomp]
      rfl
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      refine ⟨i, ?_⟩
      funext c
      refine (multiRow_keepGen Subtype.val_injective χ' _ c).trans ?_
      rw [hcomp]
      rfl
  rw [h2, h]
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
  · rintro _ ⟨_, ⟨r, rfl⟩, rfl⟩
    by_cases hr : (Braid.strandPerm w).SameCycle b r
    · rw [show p (loopMatrix w f χ r) = 0 from
        funext fun c => loopMatrix_apply_eq_zero hχ hb h1 hr c.2]
      exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨⟨r, hr⟩, rfl⟩
  · rintro _ ⟨r, rfl⟩
    exact ⟨_, ⟨r, rfl⟩, rfl⟩

end Trivial

end FurtherTheorems.Torres
