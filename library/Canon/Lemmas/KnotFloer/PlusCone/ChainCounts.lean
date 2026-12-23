/-
Counts of chains, boundaries and classes in the complexes `A⁺ₛ` and `B⁺` of a knot complex.
-/
import Canon.Lemmas.KnotFloer.PlusCone.GradedCount
import Canon.Lemmas.KnotFloer.PlusCone.TowerLift
import Mathlib.Algebra.BigOperators.Finprod

/-!
# Counts in `A⁺ₛ` and `B⁺`

Above a bound on the degree the map `vₛ` is bijective on chains, so the boundaries there agree,
while below it `A⁺ₛ` has the additional basis elements `[x, i]` with `i < 0`.  Counted with sign
these are the torsion sum `Tₛ = ∑ x, (-1) ^ M x * max 0 (A x - s)`, which is `Vₛ` plus the Euler
characteristic of the reduced part of `A⁺ₛ`.

## Main definitions

* `KnotFloer.PlusCone.torsionSum C s`: the number `Tₛ`.

## Main results

* `KnotFloer.PlusCone.gradedBetti_column`: `B⁺` has one class in each even degree `≥ 0`.
* `KnotFloer.PlusCone.sum_chains_aTower`, `sum_chains_column`: the two counts up to a high
  degree.
-/

noncomputable section

open Finsupp Module HeegaardFloer

namespace KnotFloer.PlusCone

open SurgeryFormula

variable {G : Type*} (C : KnotComplex G)

/-- The torsion sum `Tₛ = ∑ x, (-1) ^ M x * max 0 (A x - s)` of a knot complex. -/
def torsionSum (s : ℤ) : ℤ :=
  ∑ᶠ x, ((C.maslov x).negOnePow : ℤ) * max 0 (C.alexander x - s)

variable {C}

/-- A degree of a complex `A⁺ₛ` or `B⁺` has finitely many basis elements. -/
theorem finite_setOf_infinityGrading (S : Set (G × ℤ)) (k : ℤ) :
    {p : S | infinityGrading C.maslov p.1 = k}.Finite := by
  have := C.finite_generator
  refine ((Set.finite_range fun x : G => (x, (k - C.maslov x) / 2)).preimage
    Subtype.val_injective.injOn).subset ?_
  rintro ⟨⟨x, i⟩, hp⟩ (h : C.maslov x + 2 * i = k)
  exact ⟨x, Prod.ext rfl (show (k - C.maslov x) / 2 = i by omega)⟩

/-- One generator over the levels at least `lo`, counted with sign up to the degree `m`. -/
theorem sum_negOnePow_level (M lo L m : ℤ) (hL : L ≤ M + 2 * lo) :
    ∑ j ∈ Finset.Icc L m, (j.negOnePow : ℤ) *
        (if Even (j - M) ∧ M + 2 * lo ≤ j then 1 else 0) =
      (M.negOnePow : ℤ) * max 0 ((m - M) / 2 - lo + 1) := by
  rw [Finset.sum_congr rfl fun j _ => mul_ite _ _ _ _]
  simp only [mul_one, mul_zero]
  rw [← Finset.sum_filter,
    show (Finset.Icc L m).filter (fun j => Even (j - M) ∧ M + 2 * lo ≤ j) =
      (Finset.Icc lo ((m - M) / 2)).image (fun i => M + 2 * i) by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨h, ⟨i, hi⟩, h'⟩
      exact ⟨i, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨by omega, ⟨i, by ring⟩, by omega⟩,
    Finset.sum_image fun a _ b _ h => by simpa using h]
  simp only [Int.negOnePow_add, Int.negOnePow_two_mul, mul_one, Finset.sum_const, nsmul_eq_mul,
    Int.card_Icc]
  rw [mul_comm]
  congr 1
  omega

/-- The basis elements of a set given by a least level over each generator, counted with sign up
to the degree `m`. -/
theorem sum_chains [Fintype G] {S : Set (G × ℤ)} {lo : G → ℤ}
    (hS : ∀ x i, (x, i) ∈ S ↔ lo x ≤ i) {L : ℤ} (hL : ∀ x, L ≤ C.maslov x + 2 * lo x) (m : ℤ) :
    ∑ j ∈ Finset.Icc L m,
        (j.negOnePow : ℤ) * {p : S | infinityGrading C.maslov p.1 = j}.ncard =
      ∑ x, ((C.maslov x).negOnePow : ℤ) * max 0 ((m - C.maslov x) / 2 - lo x + 1) := by
  classical
  have hcard : ∀ j, ({p : S | infinityGrading C.maslov p.1 = j}.ncard : ℤ) =
      ∑ x, if Even (j - C.maslov x) ∧ C.maslov x + 2 * lo x ≤ j then 1 else 0 := fun j => by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
      ← Set.InjOn.ncard_image (f := fun p : S => p.1.1) ?_, ← Set.ncard_coe_finset]
    · congr 2
      ext x
      simp only [Set.mem_image, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨⟨y, i⟩, hp⟩, (h : C.maslov y + 2 * i = j), rfl⟩
        have := (hS y i).1 hp
        exact ⟨⟨i, by simp only; omega⟩, by simp only; omega⟩
      · rintro ⟨⟨i, hi⟩, h⟩
        exact ⟨⟨(x, i), (hS x i).2 (by omega)⟩, show C.maslov x + 2 * i = j by omega, rfl⟩
    · rintro ⟨⟨x, i⟩, _⟩ (hi : C.maslov x + 2 * i = j) ⟨⟨y, i'⟩, _⟩ (hi' : C.maslov y + 2 * i' = j)
        (hxy : x = y)
      exact Subtype.ext (Prod.ext hxy (show i = i' by subst hxy; omega))
  simp only [hcard, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => sum_negOnePow_level _ _ _ _ (hL x)

/-- A bound below for the degrees of `A⁺ₛ` and of `B⁺`. -/
theorem exists_chainBound (s : ℤ) : ∃ L ≤ 0,
    (∀ p, L ≤ (aTower C s).gr p) ∧ (∀ p, L ≤ (columnTower C).gr p) ∧
      (∀ x, L ≤ C.maslov x + 2 * min 0 (s - C.alexander x)) ∧ ∀ x, L ≤ C.maslov x + 2 * 0 := by
  have := C.finite_generator
  obtain ⟨L, hL⟩ := (Set.finite_range fun x =>
    C.maslov x + 2 * min 0 (s - C.alexander x)).bddBelow
  have hL' : ∀ x, L ≤ C.maslov x + 2 * min 0 (s - C.alexander x) := fun x => hL ⟨x, rfl⟩
  refine ⟨min L 0, min_le_right _ _, fun p => ?_, fun p => ?_, fun x => ?_, fun x => ?_⟩
  · rcases p with ⟨⟨x, i⟩, hp⟩
    have h1 := hL' x
    simp only [regionBasis, aRegion, Set.mem_ofPred_eq, le_max_iff] at hp
    show min L 0 ≤ C.maslov x + 2 * i
    omega
  · rcases p with ⟨⟨x, i⟩, hp⟩
    have h1 := hL' x
    have h2 : (0 : ℤ) ≤ i := hp
    show min L 0 ≤ C.maslov x + 2 * i
    omega
  all_goals
    have h1 := hL' x
    omega

/-- The chains of `B⁺` up to a degree, counted with sign. -/
theorem sum_chains_column [Fintype G] {L : ℤ} (hL : ∀ x, L ≤ C.maslov x + 2 * 0) (m : ℤ) :
    ∑ j ∈ Finset.Icc L m, (j.negOnePow : ℤ) * {p | (columnTower C).gr p = j}.ncard =
      ∑ x, ((C.maslov x).negOnePow : ℤ) * max 0 ((m - C.maslov x) / 2 - 0 + 1) :=
  sum_chains (S := (bComplex C).basis) (lo := fun _ => 0) (fun _ _ => Iff.rfl) hL m

/-- **The chains of `A⁺ₛ` up to a high degree exceed those of `B⁺` by `Tₛ`.** -/
theorem sum_chains_aTower {K L m s : ℤ} (hK : IsDegreeBound C K)
    (hL : ∀ x, L ≤ C.maslov x + 2 * min 0 (s - C.alexander x))
    (hL' : ∀ x, L ≤ C.maslov x + 2 * 0) (hm : K + 2 * max 0 s ≤ m) :
    ∑ j ∈ Finset.Icc L m, (j.negOnePow : ℤ) * {p | (aTower C s).gr p = j}.ncard =
      ∑ j ∈ Finset.Icc L m, (j.negOnePow : ℤ) * {p | (columnTower C).gr p = j}.ncard +
        torsionSum C s := by
  classical
  have := C.finite_generator
  let := Fintype.ofFinite G
  rw [sum_chains_column hL']
  refine (sum_chains (S := (aComplex C s).basis) (lo := fun x => min 0 (s - C.alexander x))
    (fun x i => ?_) hL m).trans ?_
  · show ((i, i + C.alexander x) ∈ aRegion s) ↔ _
    simp only [aRegion, Set.mem_ofPred_eq, le_max_iff]
    omega
  rw [torsionSum, finsum_eq_sum_of_fintype, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← mul_add]
  congr 1
  obtain ⟨i, hi⟩ : ∃ i, (m - C.maslov x) / 2 = i := ⟨_, rfl⟩
  have h := hK.2 (x, i + 1) s (show K + 2 * max 0 s ≤ C.maslov x + 2 * (i + 1) by omega)
  omega

/-- `B⁺` has one class in each even degree at least zero and none in the others. -/
theorem gradedBetti_column {b : ℤ → (bComplex C).Chain} (hb : (columnTower C).IsSphereSeq b)
    (e : ℤ) :
    gradedBetti (columnTower C).d (columnTower C).gr e = if Even e ∧ 0 ≤ e then 1 else 0 := by
  set T := columnTower C
  have hfin : {p | T.gr p = e}.Finite := finite_setOf_infinityGrading _ e
  have := finite_gradedChains hfin
  have : Module.Finite (ZMod 2) (gradedCycles T.d T.gr e) :=
    Submodule.finiteDimensional_of_le (inf_le_left : _ ≤ gradedChains T.gr e)
  have hle := gradedBoundaries_le (δ := T.d) T.d_sq T.d_hom e
  have hbd : ∀ v ∈ T.deg e, v ∈ LinearMap.range T.d → v ∈ gradedBoundaries T.d T.gr e :=
    fun v hv h => by
      obtain ⟨w, hw, rfl⟩ := T.exists_preimage_deg hv h
      exact ⟨w, hw, rfl⟩
  by_cases he : Even e ∧ 0 ≤ e
  · obtain ⟨⟨k, rfl⟩, hk⟩ := he
    rw [if_pos ⟨⟨k, rfl⟩, hk⟩]
    have hbk : b k ∉ gradedBoundaries T.d T.gr (k + k) := fun ⟨w, _, hw⟩ =>
      hb.notMem_range k (by omega) ⟨w, hw⟩
    have hbm : b k ∈ gradedCycles T.d T.gr (k + k) :=
      ⟨by rw [← two_mul]; exact hb.mem_deg k, hb.d_eq k⟩
    have heq : gradedCycles T.d T.gr (k + k) =
        gradedBoundaries T.d T.gr (k + k) ⊔ (ZMod 2) ∙ b k := by
      refine le_antisymm (fun v hv => ?_) (sup_le hle ?_)
      · rcases hb.span _ v hv.1 hv.2 with h | ⟨j, hj, h⟩
        · exact Submodule.mem_sup_left (hbd v hv.1 h)
        · obtain rfl : j = k := by omega
          rw [← sub_add_cancel v (b j)]
          exact add_mem (Submodule.mem_sup_left (hbd _ (sub_mem hv.1 hbm.1) h))
            (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
      · rw [Submodule.span_singleton_le_iff_mem]
        exact hbm
    have : Module.Finite (ZMod 2) (gradedBoundaries T.d T.gr (k + k)) :=
      Submodule.finiteDimensional_of_le hle
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (gradedBoundaries T.d T.gr (k + k))
      ((ZMod 2) ∙ b k)
    rw [← heq, finrank_span_singleton (fun h0 => hbk (by rw [h0]; exact zero_mem _))] at h1
    have h2 : gradedBoundaries T.d T.gr (k + k) ⊓ (ZMod 2) ∙ b k = ⊥ := by
      rw [← _root_.disjoint_iff, Submodule.disjoint_span_singleton]
      exact fun h => absurd h hbk
    rw [h2, finrank_bot] at h1
    rw [gradedBetti]
    omega
  · rw [if_neg he, gradedBetti, sub_eq_zero]
    refine congrArg (fun S : Submodule (ZMod 2) (bComplex C).Chain => (finrank (ZMod 2) S : ℤ))
      (le_antisymm (fun v hv => ?_) hle)
    rcases hb.span _ v hv.1 hv.2 with h | ⟨j, hj, h⟩
    · exact hbd v hv.1 h
    · refine hbd v hv.1 ?_
      rw [hb.eq_zero j (lt_of_not_ge fun hj' => he ⟨⟨j, by omega⟩, by omega⟩), sub_zero] at h
      exact h

/-- The classes of `B⁺` up to an odd degree. -/
theorem sum_gradedBetti_column {b : ℤ → (bComplex C).Chain}
    (hb : (columnTower C).IsSphereSeq b) {L Q : ℤ} (hL : L ≤ 0) (hQ : 0 ≤ Q) :
    ∑ j ∈ Finset.Icc L (2 * Q + 1),
        (j.negOnePow : ℤ) * gradedBetti (columnTower C).d (columnTower C).gr j = Q + 1 := by
  rw [Finset.sum_congr rfl fun j _ => by rw [gradedBetti_column hb j]]
  have h := sum_negOnePow_level 0 0 L (2 * Q + 1) (by omega)
  simp only [sub_zero, mul_zero, add_zero, Int.negOnePow_zero, Units.val_one, one_mul] at h
  rw [h]
  omega

/-- In high degree `vₛ` identifies the boundaries of `A⁺ₛ` with those of `B⁺`. -/
theorem finrank_gradedBoundaries_aTower {K e s : ℤ} (hK : IsDegreeBound C K)
    (he : K + 2 * max 0 s ≤ e) :
    finrank (ZMod 2) (gradedBoundaries (aTower C s).d (aTower C s).gr e) =
      finrank (ZMod 2) (gradedBoundaries (columnTower C).d (columnTower C).gr e) := by
  have hA : ∀ v ∈ gradedBoundaries (aTower C s).d (aTower C s).gr e, v ∈ (aTower C s).deg e :=
    fun v hv => (gradedBoundaries_le (δ := (aTower C s).d) (aTower C s).d_sq
      (aTower C s).d_hom e hv).1
  let φ := ((verticalMap C s).1.domRestrict (gradedBoundaries (aTower C s).d (aTower C s).gr e))
  have hinj : Function.Injective φ := fun v w h => Subtype.ext (sub_eq_zero.1
    (eq_zero_of_vertical hK he (sub_mem (hA _ v.2) (hA _ w.2))
      ((map_sub _ _ _).trans (sub_eq_zero.2 h))))
  rw [← LinearMap.finrank_range_of_inj hinj]
  refine congrArg (fun S : Submodule (ZMod 2) (bComplex C).Chain => finrank (ZMod 2) S) ?_
  ext y
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨_, w, hw, rfl⟩, rfl⟩
    exact ⟨(verticalMap C s).1 w, by simpa using apply_mem_supported isChainMap_vertical.hom hw,
      (isChainMap_vertical.map_d w).symm⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨w', hw', rfl⟩ := exists_vertical_preimage (s := s) hw
    exact ⟨⟨_, w', hw', rfl⟩, isChainMap_vertical.map_d w'⟩

/-- **The classes of `A⁺ₛ` up to a high even degree `2 Q`, with sign, are `Q + 1 + Tₛ`.** -/
theorem sum_gradedBetti_aTower {b : ℤ → (bComplex C).Chain}
    (hb : (columnTower C).IsSphereSeq b) {K L Q s : ℤ} (hK : IsDegreeBound C K) (hL0 : L ≤ 0)
    (hLA : ∀ p, L ≤ (aTower C s).gr p) (hLB : ∀ p, L ≤ (columnTower C).gr p)
    (hL : ∀ x, L ≤ C.maslov x + 2 * min 0 (s - C.alexander x))
    (hL' : ∀ x, L ≤ C.maslov x + 2 * 0) (hQ : K + 2 * max 0 s ≤ 2 * Q) :
    ∑ j ∈ Finset.Icc L (2 * Q),
        (j.negOnePow : ℤ) * gradedBetti (aTower C s).d (aTower C s).gr j =
      Q + 1 + torsionSum C s := by
  have h0 := hK.1
  rw [sum_gradedBetti (aTower C s).d_hom (finite_setOf_infinityGrading _) hLA (by omega),
    sum_chains_aTower hK hL hL' hQ, finrank_gradedBoundaries_aTower hK hQ]
  have h := sum_gradedBetti (δ := (columnTower C).d) (columnTower C).d_hom
    (finite_setOf_infinityGrading _) hLB (m := 2 * Q) (by omega)
  have h' := sum_gradedBetti_column hb hL0 (show 0 ≤ Q by omega)
  rw [show Finset.Icc L (2 * Q + 1) = insert (2 * Q + 1) (Finset.Icc L (2 * Q)) by
      ext i; simp only [Finset.mem_insert, Finset.mem_Icc]; omega,
    Finset.sum_insert (by simp), gradedBetti_column hb,
    if_neg (by simp [parity_simps])] at h'
  linarith

end KnotFloer.PlusCone
