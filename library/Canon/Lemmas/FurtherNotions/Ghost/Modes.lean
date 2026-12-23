/-
The relations of the smeared modes of the ghosts.
-/
import Canon.TopologicalTheories.ConformalBlocks.FlatSections.GhostModes
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Connection.Duality

/-!
# Relations of the ghost modes

Linear families of operators on tuples of Laurent series which kill each vector from some degree on
are determined by their values on monomials.  So the anticommutators of the actions of functions and
one-forms on the Fock space of the ghosts, and their commutators with the energy-momentum operators,
follow from those of single modes.

## Main definitions

* `FurtherNotions.Ghost.IsSmoothFamily`: such families of operators.

## Main results

* `FurtherNotions.Ghost.functionMode_mul_formMode_add`: the anticommutator is the sum of residues.
* `FurtherNotions.Ghost.energyMomentum_mul_functionMode_sub`,
  `FurtherNotions.Ghost.energyMomentum_mul_formMode_sub`: vector fields act as derivations.
* `FurtherNotions.Ghost.energyMomentum_vacuum`: the energy-momentum operator on the vacuum.
-/

noncomputable section

open FreeFermion HahnSeries LaurentSeries
open FarTopology.ConformalBlocks.Connection (monomialAt residueSum differential)
open CFT.InsertionData (powerTuples)

namespace FurtherNotions.Ghost

variable {ι : Type*} {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- A linear family of operators on tuples of series is **smooth** when tuples without terms below a
bound, which depends on the vector, kill each vector. -/
def IsSmoothFamily (A : (ι → LaurentSeries ℂ) →ₗ[ℂ] Module.End ℂ V) : Prop :=
  ∀ v, ∃ N : ℤ, ∀ f : ι → LaurentSeries ℂ, (∀ i, ∀ k < N, (f i).coeff k = 0) → A f v = 0

namespace IsSmoothFamily

variable {A B : (ι → LaurentSeries ℂ) →ₗ[ℂ] Module.End ℂ V}

/-- Sums of smooth families are smooth. -/
theorem add (hA : IsSmoothFamily A) (hB : IsSmoothFamily B) : IsSmoothFamily (A + B) := fun v => by
  obtain ⟨N, hN⟩ := hA v
  obtain ⟨M, hM⟩ := hB v
  refine ⟨max N M, fun f hf => ?_⟩
  rw [LinearMap.add_apply, LinearMap.add_apply,
    hN f fun i k hk => hf i k (hk.trans_le (le_max_left _ _)),
    hM f fun i k hk => hf i k (hk.trans_le (le_max_right _ _)), add_zero]

/-- Negatives of smooth families are smooth. -/
theorem neg (hA : IsSmoothFamily A) : IsSmoothFamily (-A) := fun v => by
  obtain ⟨N, hN⟩ := hA v
  exact ⟨N, fun f hf => by rw [LinearMap.neg_apply, LinearMap.neg_apply, hN f hf, neg_zero]⟩

/-- Differences of smooth families are smooth. -/
theorem sub (hA : IsSmoothFamily A) (hB : IsSmoothFamily B) : IsSmoothFamily (A - B) := by
  rw [sub_eq_add_neg]
  exact hA.add hB.neg

/-- A smooth family after an operator. -/
theorem mulRight (hA : IsSmoothFamily A) (X : Module.End ℂ V) :
    IsSmoothFamily (LinearMap.mulRight ℂ X ∘ₗ A) := fun v => hA (X v)

/-- An operator after a smooth family. -/
theorem mulLeft (hA : IsSmoothFamily A) (X : Module.End ℂ V) :
    IsSmoothFamily (LinearMap.mulLeft ℂ X ∘ₗ A) := fun v => by
  obtain ⟨N, hN⟩ := hA v
  refine ⟨N, fun f hf => ?_⟩
  change X (A f v) = 0
  rw [hN f hf, map_zero]

/-- A smooth family of a linear map of tuples which lowers the degrees by a bounded number. -/
theorem comp (hA : IsSmoothFamily A) {L : (ι → LaurentSeries ℂ) →ₗ[ℂ] ι → LaurentSeries ℂ} {d : ℤ}
    (hL : ∀ (N : ℤ) (f : ι → LaurentSeries ℂ), (∀ i, ∀ k < N, (f i).coeff k = 0) →
      ∀ i, ∀ k < N - d, (L f i).coeff k = 0) : IsSmoothFamily (A ∘ₗ L) := fun v => by
  obtain ⟨N, hN⟩ := hA v
  exact ⟨N + d, fun f hf => hN _ fun i k hk => hL _ f hf i k (by omega)⟩

variable [Fintype ι] [DecidableEq ι]

/-- **Smooth families are determined by their values on monomials.** -/
theorem ext (hA : IsSmoothFamily A) (hB : IsSmoothFamily B)
    (h : ∀ i n, A (monomialAt i n) = B (monomialAt i n)) : A = B := by
  refine LinearMap.ext fun f => LinearMap.ext fun v => ?_
  obtain ⟨N, hN⟩ := hA v
  obtain ⟨M, hM⟩ := hB v
  set hi := max N M with hhi
  set g : ι → LaurentSeries ℂ := ∑ i, ∑ k ∈ Finset.Icc (f i).order hi,
    (f i).coeff k • monomialAt i k with hg
  have hgi : ∀ i, g i = truncation (f i) (f i).order hi := fun i => by
    simp only [hg, Finset.sum_apply, Pi.smul_apply, monomialAt, truncation]
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne (Ne.symm hj)]) (by simp)]
    simp
  have hfg : ∀ i, ∀ k < hi + 1, ((f - g) i).coeff k = 0 := fun i k hk => by
    rw [Pi.sub_apply, hgi]
    exact coeff_sub_truncation (fun k hk => coeff_eq_zero_of_lt_order hk) hk
  have h1 := hN (f - g) fun i k hk => hfg i k (by omega)
  have h2 := hM (f - g) fun i k hk => hfg i k (by omega)
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at h1 h2
  rw [h1, h2, hg]
  simp only [map_sum, map_smul, h]

end IsSmoothFamily

variable [Fintype ι]

/-- The action of functions on the Fock space is linear in the expansions. -/
def functionModes : (ι → LaurentSeries ℂ) →ₗ[ℂ] Module.End ℂ (Fock ι) where
  toFun := functionMode
  map_add' f g := by simp [functionMode, Finset.sum_add_distrib]
  map_smul' a f := by simp [functionMode, Finset.smul_sum]

/-- The action of one-forms on the Fock space is linear in the expansions. -/
def formModes : (ι → LaurentSeries ℂ) →ₗ[ℂ] Module.End ℂ (Fock ι) where
  toFun := formMode
  map_add' f g := by simp [formMode, mul_add, Finset.sum_add_distrib]
  map_smul' a f := by
    simp [formMode, FarTopology.ConformalBlocks.Connection.series_mul_smul, Finset.smul_sum]

/-- The action of vector fields on the Fock space is linear in the expansions. -/
def energyMomenta : (ι → LaurentSeries ℂ) →ₗ[ℂ] Module.End ℂ (Fock ι) where
  toFun := energyMomentum
  map_add' f g := by simp [energyMomentum, mul_add, Finset.sum_add_distrib]
  map_smul' a f := by
    simp [energyMomentum, FarTopology.ConformalBlocks.Connection.series_mul_smul, Finset.smul_sum]

@[simp]
theorem functionModes_apply (f : ι → LaurentSeries ℂ) : functionModes f = functionMode f := rfl

@[simp]
theorem formModes_apply (f : ι → LaurentSeries ℂ) : formModes f = formMode f := rfl

@[simp]
theorem energyMomenta_apply (f : ι → LaurentSeries ℂ) : energyMomenta f = energyMomentum f := rfl

/-- A sum of operators of series with bounds for each vector is smooth. -/
theorem isSmoothFamily_sum {L : ι → ℤ → Module.End ℂ V}
    (hL : ∀ i v, ∃ N : ℤ, ∀ n, N < n → L i n v = 0)
    {A : (ι → LaurentSeries ℂ) →ₗ[ℂ] Module.End ℂ V} (d : ℤ)
    (hA : ∀ f, A f = ∑ i, seriesOperator (hL i) (single d 1 * f i)) :
    IsSmoothFamily A := fun v => by
  choose N hN using fun i => hL i v
  obtain ⟨M, hM⟩ := (Finset.univ.image N).exists_le
  refine ⟨M + 1 - d, fun f hf => ?_⟩
  rw [hA, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun i _ => seriesOperator_apply_eq_zero _ (hN i) fun n hn => ?_
  have h := coeff_single_mul_add (r := (1 : ℂ)) (b := d) (a := n - d) (x := f i)
  rw [sub_add_cancel, one_mul] at h
  rw [h]
  exact hf i _ (by have := hM (N i) (by simp); omega)

theorem isSmoothFamily_functionModes : IsSmoothFamily (functionModes (ι := ι)) :=
  isSmoothFamily_sum exists_bMode_apply_eq_zero 0 fun f => by
    rw [functionModes_apply, functionMode]
    exact Finset.sum_congr rfl fun i _ => by
      rw [show single (0 : ℤ) (1 : ℂ) = 1 from rfl, one_mul]

theorem isSmoothFamily_formModes : IsSmoothFamily (formModes (ι := ι)) :=
  isSmoothFamily_sum exists_cMode_apply_eq_zero 1 fun _ => rfl

theorem isSmoothFamily_energyMomenta : IsSmoothFamily (energyMomenta (ι := ι)) :=
  isSmoothFamily_sum exists_virasoro_apply_eq_zero (-1) fun _ => rfl

variable [DecidableEq ι]

/-- An operator of a monomial at one point, for a sum of operators of series. -/
theorem sum_seriesOperator_monomialAt {L : ι → ℤ → Module.End ℂ V}
    (hL : ∀ i v, ∃ N : ℤ, ∀ n, N < n → L i n v = 0) (d : ℤ) (i : ι) (n : ℤ) :
    ∑ j, seriesOperator (hL j) (single d 1 * monomialAt i n j) = L i (d + n) := by
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [monomialAt, Pi.single_eq_of_ne hj]) (by simp),
    monomialAt, Pi.single_eq_same, single_mul_single, one_mul, seriesOperator_single]

/-- A monomial function acts by a mode of the field `b`. -/
theorem functionMode_monomialAt (i : ι) (n : ℤ) : functionMode (monomialAt i n) = bMode i n := by
  have h := sum_seriesOperator_monomialAt exists_bMode_apply_eq_zero 0 i n
  rw [zero_add] at h
  rw [← h, functionMode]
  exact Finset.sum_congr rfl fun i _ => by rw [show single (0 : ℤ) (1 : ℂ) = 1 from rfl, one_mul]

/-- A monomial form acts by a mode of the field `c`. -/
theorem formMode_monomialAt (i : ι) (n : ℤ) : formMode (monomialAt i n) = cMode i (n + 1) := by
  rw [add_comm]
  exact sum_seriesOperator_monomialAt exists_cMode_apply_eq_zero 1 i n

/-- A monomial vector field acts by a Virasoro operator. -/
theorem energyMomentum_monomialAt (i : ι) (n : ℤ) :
    energyMomentum (monomialAt i n) = virasoro i (n - 1) := by
  rw [sub_eq_neg_add]
  exact sum_seriesOperator_monomialAt exists_virasoro_apply_eq_zero (-1) i n

omit [DecidableEq ι] in
/-- The sum of residues against a fixed tuple is continuous. -/
theorem isSmoothFamily_residueSum (w : ι → LaurentSeries ℂ) :
    IsSmoothFamily (LinearMap.toSpanSingleton ℂ (Module.End ℂ V) 1 ∘ₗ residueSum w) := fun v => by
  obtain ⟨M, hM⟩ := (Finset.univ.image fun i => -(w i).order).exists_le
  refine ⟨M, fun f hf => ?_⟩
  change residueSum w f • v = 0
  rw [FarTopology.ConformalBlocks.Connection.residueSum_apply, Finset.sum_eq_zero fun i _ => ?_,
    zero_smul]
  have := hM (-(w i).order) (by simp)
  exact coeff_mul_eq_zero_of_lt (fun k hk => coeff_eq_zero_of_lt_order hk) (hf i) (by omega)

omit [DecidableEq ι] in
/-- The sum of residues does not depend on the order of the two tuples. -/
theorem residueSum_comm (f w : ι → LaurentSeries ℂ) : residueSum f w = residueSum w f :=
  Finset.sum_congr rfl fun i _ => by rw [mul_comm]

/-- Two smooth families whose values on monomials have the anticommutators `z (f, w)` have these
anticommutators everywhere. -/
theorem IsSmoothFamily.mul_add_mul {A B : (ι → LaurentSeries ℂ) →ₗ[ℂ] Module.End ℂ V}
    (hA : IsSmoothFamily A) (hB : IsSmoothFamily B) (z : ℂ)
    (h : ∀ i m j n,
      A (monomialAt i m) * B (monomialAt j n) + B (monomialAt j n) * A (monomialAt i m) =
        (z * residueSum (monomialAt i m) (monomialAt j n)) • 1) (f w : ι → LaurentSeries ℂ) :
    A f * B w + B w * A f = (z * residueSum f w) • 1 := by
  have h1 : ∀ j n f, A f * B (monomialAt j n) + B (monomialAt j n) * A f =
      (z * residueSum f (monomialAt j n)) • 1 := fun j n f => by
    have := IsSmoothFamily.ext ((hA.mulRight (B (monomialAt j n))).add
      (hA.mulLeft (B (monomialAt j n))))
      (isSmoothFamily_residueSum (V := V) (z • monomialAt j n)) fun i m => by
        change A (monomialAt i m) * B (monomialAt j n) + B (monomialAt j n) * A (monomialAt i m) =
          residueSum (z • monomialAt j n) (monomialAt i m) • 1
        rw [h, map_smul, LinearMap.smul_apply, residueSum_comm, smul_eq_mul]
    have h2 := LinearMap.congr_fun this f
    change A f * B (monomialAt j n) + B (monomialAt j n) * A f =
      residueSum (z • monomialAt j n) f • 1 at h2
    rw [h2, map_smul, LinearMap.smul_apply, residueSum_comm, smul_eq_mul]
  have := IsSmoothFamily.ext ((hB.mulLeft (A f)).add (hB.mulRight (A f)))
    (isSmoothFamily_residueSum (V := V) (z • f)) fun j n => by
      change A f * B (monomialAt j n) + B (monomialAt j n) * A f =
        residueSum (z • f) (monomialAt j n) • 1
      rw [h1, map_smul, LinearMap.smul_apply, smul_eq_mul]
  have h2 := LinearMap.congr_fun this w
  change A f * B w + B w * A f = residueSum (z • f) w • 1 at h2
  rw [h2, map_smul, LinearMap.smul_apply, smul_eq_mul]

omit [Fintype ι] [DecidableEq ι] in
/-- Two modes of the field `b` anticommute. -/
theorem bMode_mul_bMode_add (i j : ι) (m n : ℤ) :
    bMode i m * bMode j n + bMode j n * bMode i m = 0 := by
  rw [bMode, bMode, ← map_mul, ← map_mul, ← map_add, psiStar, psiStar,
    CliffordAlgebra.ι_mul_ι_add_swap]
  have : QuadraticMap.polar (quadraticForm ℂ ι) (0, Finsupp.single (i, m) 1)
      (0, Finsupp.single (j, n) 1) = 0 := by
    simp [quadraticForm, LinearMap.BilinMap.polar_toQuadraticMap]
  rw [this, map_zero, map_zero]

omit [Fintype ι] [DecidableEq ι] in
/-- Two modes of the field `c` anticommute. -/
theorem cMode_mul_cMode_add (i j : ι) (m n : ℤ) :
    cMode i m * cMode j n + cMode j n * cMode i m = 0 := by
  rw [cMode, cMode, ← map_mul, ← map_mul, ← map_add, psi, psi,
    CliffordAlgebra.ι_mul_ι_add_swap]
  have : QuadraticMap.polar (quadraticForm ℂ ι) (Finsupp.single (i, m) 1, 0)
      (Finsupp.single (j, n) 1, 0) = 0 := by
    simp [quadraticForm, LinearMap.BilinMap.polar_toQuadraticMap]
  rw [this, map_zero, map_zero]

omit [DecidableEq ι] in
/-- The actions of two functions anticommute. -/
theorem functionMode_mul_functionMode_add (f g : ι → LaurentSeries ℂ) :
    functionMode f * functionMode g + functionMode g * functionMode f = 0 := by
  classical
  have h := isSmoothFamily_functionModes.mul_add_mul isSmoothFamily_functionModes 0
    (fun i m j n => by
      rw [functionModes_apply, functionModes_apply, functionMode_monomialAt,
        functionMode_monomialAt, bMode_mul_bMode_add, zero_mul, zero_smul]) f g
  rwa [zero_mul, zero_smul] at h

omit [DecidableEq ι] in
/-- The actions of two one-forms anticommute. -/
theorem formMode_mul_formMode_add (f g : ι → LaurentSeries ℂ) :
    formMode f * formMode g + formMode g * formMode f = 0 := by
  classical
  have h := isSmoothFamily_formModes.mul_add_mul isSmoothFamily_formModes 0
    (fun i m j n => by
      rw [formModes_apply, formModes_apply, formMode_monomialAt,
        formMode_monomialAt, cMode_mul_cMode_add, zero_mul, zero_smul]) f g
  rwa [zero_mul, zero_smul] at h

omit [DecidableEq ι] in
/-- **The anticommutator of a function and a one-form** is the sum of the residues of their
product. -/
theorem functionMode_mul_formMode_add (f w : ι → LaurentSeries ℂ) :
    functionMode f * formMode w + formMode w * functionMode f = residueSum f w • 1 := by
  classical
  have h := isSmoothFamily_functionModes.mul_add_mul isSmoothFamily_formModes 1
    (fun i m j n => by
      rw [functionModes_apply, formModes_apply, functionMode_monomialAt,
        formMode_monomialAt, bMode_mul_cMode_add, one_mul,
        FarTopology.ConformalBlocks.Connection.residueSum_monomialAt, monomialAt]
      rcases eq_or_ne i j with rfl | hij
      · rw [Pi.single_eq_same, coeff_single]
        by_cases hmn : m + (n + 1) = 0
        · rw [if_pos ⟨rfl, hmn⟩, if_pos (by omega), one_smul]
        · rw [if_neg fun h => hmn h.2, if_neg (by omega), zero_smul]
      · rw [if_neg fun h => hij h.1, Pi.single_eq_of_ne hij, coeff_zero, zero_smul]) f w
  rwa [one_mul] at h

omit [DecidableEq ι] in
/-- The actions of two functions, exchanged. -/
theorem functionMode_functionMode (f g : ι → LaurentSeries ℂ) (v : Fock ι) :
    functionMode f (functionMode g v) = -functionMode g (functionMode f v) :=
  eq_neg_of_add_eq_zero_left (LinearMap.congr_fun (functionMode_mul_functionMode_add f g) v)

omit [DecidableEq ι] in
/-- The actions of two one-forms, exchanged. -/
theorem formMode_formMode (f g : ι → LaurentSeries ℂ) (v : Fock ι) :
    formMode f (formMode g v) = -formMode g (formMode f v) :=
  eq_neg_of_add_eq_zero_left (LinearMap.congr_fun (formMode_mul_formMode_add f g) v)

omit [DecidableEq ι] in
/-- The actions of a function and a one-form, exchanged. -/
theorem functionMode_formMode (f w : ι → LaurentSeries ℂ) (v : Fock ι) :
    functionMode f (formMode w v) = residueSum f w • v - formMode w (functionMode f v) :=
  eq_sub_of_add_eq (LinearMap.congr_fun (functionMode_mul_formMode_add f w) v)

omit [Fintype ι] in
/-- The commutator of a normally ordered pair and a mode of the field `b`. -/
theorem orderedPair_mul_bMode_sub (i j : ι) (a k m : ℤ) :
    orderedPair i a k * bMode j m - bMode j m * orderedPair i a k =
      (if i = j ∧ k = -m then (1 : ℂ) else 0) • bMode i a := by
  have h1 := bMode_mul_bMode_add i j a m
  have h2 := bMode_mul_cMode_add j i m k
  have h3 : (if j = i ∧ m + k = 0 then (1 : Module.End ℂ (Fock ι)) else 0) =
      (if i = j ∧ k = -m then (1 : ℂ) else 0) • 1 := by
    by_cases h : i = j ∧ k = -m
    · rw [if_pos h, if_pos ⟨h.1.symm, by omega⟩, one_smul]
    · rw [if_neg h, if_neg fun h' => h ⟨h'.1.symm, by omega⟩, zero_smul]
  rw [h3] at h2
  have h4 := congrArg (bMode i a * ·) h2
  have h5 := congrArg (· * bMode i a) h2
  simp only [mul_smul_comm, smul_mul_assoc, one_mul, mul_one] at h4 h5
  by_cases ha : a < 0
  · rw [orderedPair, if_pos ha, ← h4]
    linear_combination (norm := noncomm_ring) -h1 * cMode i k
  · rw [orderedPair, if_neg ha, ← h5]
    linear_combination (norm := noncomm_ring) -cMode i k * h1

omit [Fintype ι] in
/-- The commutator of a normally ordered pair and a mode of the field `c`. -/
theorem orderedPair_mul_cMode_sub (i j : ι) (a k m : ℤ) :
    orderedPair i a k * cMode j m - cMode j m * orderedPair i a k =
      -(if i = j ∧ a = -m then (1 : ℂ) else 0) • cMode i k := by
  have h1 := cMode_mul_cMode_add i j k m
  have h2 := bMode_mul_cMode_add i j a m
  have h3 : (if i = j ∧ a + m = 0 then (1 : Module.End ℂ (Fock ι)) else 0) =
      (if i = j ∧ a = -m then (1 : ℂ) else 0) • 1 := by
    by_cases h : i = j ∧ a = -m
    · rw [if_pos h, if_pos ⟨h.1, by omega⟩, one_smul]
    · rw [if_neg h, if_neg fun h' => h ⟨h'.1, by omega⟩, zero_smul]
  rw [h3] at h2
  have h4 := congrArg (cMode i k * ·) h2
  have h5 := congrArg (· * cMode i k) h2
  simp only [mul_smul_comm, smul_mul_assoc, one_mul, mul_one] at h4 h5
  by_cases ha : a < 0
  · rw [orderedPair, if_pos ha, neg_smul, ← h5]
    linear_combination (norm := noncomm_ring) bMode i a * h1
  · rw [orderedPair, if_neg ha, neg_smul, ← h4]
    linear_combination (norm := noncomm_ring) h1 * bMode i a

omit [Fintype ι] [DecidableEq ι] in
/-- The commutator of a Virasoro operator and an operator, from those of the pairs. -/
theorem virasoro_commutator_apply (i : ι) (n : ℤ) (X : Module.End ℂ (Fock ι)) (v : Fock ι) :
    virasoro i n (X v) - X (virasoro i n v) =
      ∑ᶠ k : ℤ, (k : ℂ) • (orderedPair i (n - k) k * X - X * orderedPair i (n - k) k) v := by
  change (∑ᶠ k : ℤ, (k : ℂ) • orderedPair i (n - k) k (X v)) -
    X (∑ᶠ k : ℤ, (k : ℂ) • orderedPair i (n - k) k v) = _
  rw [show X (∑ᶠ k : ℤ, (k : ℂ) • orderedPair i (n - k) k v) =
      ∑ᶠ k : ℤ, X ((k : ℂ) • orderedPair i (n - k) k v) from
    X.toAddMonoidHom.map_finsum (finite_support_orderedPair i n v),
    ← finsum_sub_distrib (finite_support_orderedPair i n (X v))
      ((finite_support_orderedPair i n v).subset fun k hk h =>
        hk ((congrArg X h).trans (map_zero X)))]
  refine finsum_congr fun k => ?_
  rw [map_smul, ← smul_sub]
  rfl

omit [Fintype ι] in
/-- The commutator of a Virasoro operator and a mode of the field `b`. -/
theorem virasoro_mul_bMode_sub (i j : ι) (n m : ℤ) :
    virasoro i n * bMode j m - bMode j m * virasoro i n =
      (if i = j then -(m : ℂ) else 0) • bMode i (n + m) := by
  refine LinearMap.ext fun v => ?_
  rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, virasoro_commutator_apply,
    finsum_eq_single _ (-m) fun k hk => by
      rw [orderedPair_mul_bMode_sub, if_neg fun h => hk h.2, zero_smul, LinearMap.zero_apply,
        smul_zero], orderedPair_mul_bMode_sub, sub_neg_eq_add]
  split_ifs with h h' h'
  · simp
  · exact absurd h.1 h'
  · exact absurd ⟨h', rfl⟩ h
  · simp

omit [Fintype ι] in
/-- The commutator of a Virasoro operator and a mode of the field `c`. -/
theorem virasoro_mul_cMode_sub (i j : ι) (n m : ℤ) :
    virasoro i n * cMode j m - cMode j m * virasoro i n =
      (if i = j then -((n : ℂ) + m) else 0) • cMode i (n + m) := by
  refine LinearMap.ext fun v => ?_
  rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, virasoro_commutator_apply,
    finsum_eq_single _ (n + m) fun k hk => by
      rw [orderedPair_mul_cMode_sub, if_neg fun h => hk (by omega), neg_zero, zero_smul,
        LinearMap.zero_apply, smul_zero], orderedPair_mul_cMode_sub]
  split_ifs with h h' h'
  · simp
    module
  · exact absurd h.1 h'
  · exact absurd ⟨h', by ring⟩ h
  · simp

omit [Fintype ι] [DecidableEq ι] in
/-- Products with a fixed tuple, as a linear map. -/
def mulTuple (w : ι → LaurentSeries ℂ) : (ι → LaurentSeries ℂ) →ₗ[ℂ] ι → LaurentSeries ℂ where
  toFun f := f * w
  map_add' f g := add_mul f g w
  map_smul' a f := funext fun i =>
    FarTopology.ConformalBlocks.Connection.series_smul_mul a (f i) (w i)

omit [Fintype ι] [DecidableEq ι] in
@[simp]
theorem mulTuple_apply (w f : ι → LaurentSeries ℂ) : mulTuple w f = f * w := rfl

omit [DecidableEq ι] in
/-- A smooth family of the products with a fixed tuple is smooth. -/
theorem IsSmoothFamily.comp_mulTuple {A : (ι → LaurentSeries ℂ) →ₗ[ℂ] Module.End ℂ V}
    (hA : IsSmoothFamily A) (w : ι → LaurentSeries ℂ) : IsSmoothFamily (A ∘ₗ mulTuple w) := by
  obtain ⟨M, hM⟩ := (Finset.univ.image fun i => -(w i).order).exists_le
  refine hA.comp (d := M) fun N f hf i k hk => ?_
  have := hM (-(w i).order) (by simp)
  exact coeff_mul_eq_zero_of_lt (hf i) (fun k hk => coeff_eq_zero_of_lt_order hk) (by omega)

omit [Fintype ι] [DecidableEq ι] in
/-- The coefficients of a derivative. -/
theorem coeff_differential (f : ι → LaurentSeries ℂ) (i : ι) (k : ℤ) :
    (differential f i).coeff k = ((k + 1 : ℤ) : ℂ) * (f i).coeff (k + 1) := by
  have h := coeff_single_mul_add (r := (1 : ℂ)) (b := (-1 : ℤ)) (a := k + 1)
    (x := eulerDerivation ℂ (f i))
  rw [add_neg_cancel_right, one_mul, coeff_eulerDerivation] at h
  exact h

omit [Fintype ι] [DecidableEq ι] in
/-- A smooth family of derivatives is smooth. -/
theorem IsSmoothFamily.comp_differential {A : (ι → LaurentSeries ℂ) →ₗ[ℂ] Module.End ℂ V}
    (hA : IsSmoothFamily A) : IsSmoothFamily (A ∘ₗ differential) :=
  hA.comp (d := 1) fun N f hf i k hk => by rw [coeff_differential, hf i _ (by omega), mul_zero]

omit [Fintype ι] in
/-- The derivative of a monomial. -/
theorem differential_monomialAt (i : ι) (n : ℤ) :
    differential (monomialAt i n) = (n : ℂ) • monomialAt i (n - 1) := by
  funext j
  ext k
  rw [coeff_differential, Pi.smul_apply, HahnSeries.coeff_smul, smul_eq_mul, monomialAt, monomialAt]
  rcases eq_or_ne j i with rfl | hj
  · rw [Pi.single_eq_same, Pi.single_eq_same, coeff_single, coeff_single]
    by_cases hk : k + 1 = n
    · rw [if_pos hk, if_pos (by omega), hk]
    · rw [if_neg hk, if_neg (by omega), mul_zero, mul_zero]
  · simp [Pi.single_eq_of_ne hj]

omit [Fintype ι] in
/-- The product of two monomials. -/
theorem monomialAt_mul_monomialAt (i j : ι) (m n : ℤ) :
    monomialAt i m * monomialAt j n = if i = j then monomialAt i (m + n) else 0 := by
  funext k
  rw [Pi.mul_apply]
  split_ifs with h
  · subst h
    rcases eq_or_ne k i with rfl | hk
    · simp [monomialAt]
    · simp [monomialAt, hk]
  · rcases eq_or_ne k i with rfl | hk
    · simp [monomialAt, h]
    · simp [monomialAt, hk]

omit [DecidableEq ι] in
/-- **Vector fields act on functions as derivations.** -/
theorem energyMomentum_mul_functionMode_sub (ℓ f : ι → LaurentSeries ℂ) :
    energyMomentum ℓ * functionMode f - functionMode f * energyMomentum ℓ =
      -functionMode (ℓ * differential f) := by
  classical
  have h1 : ∀ j m (ℓ : ι → LaurentSeries ℂ), energyMomentum ℓ * functionMode (monomialAt j m) -
      functionMode (monomialAt j m) * energyMomentum ℓ =
        -functionMode (ℓ * differential (monomialAt j m)) := fun j m ℓ => by
    refine LinearMap.congr_fun (IsSmoothFamily.ext
      ((isSmoothFamily_energyMomenta.mulRight (functionMode (monomialAt j m))).sub
        (isSmoothFamily_energyMomenta.mulLeft (functionMode (monomialAt j m))))
      (isSmoothFamily_functionModes.comp_mulTuple (differential (monomialAt j m))).neg
      fun i n => ?_) ℓ
    change energyMomentum (monomialAt i n) * functionMode (monomialAt j m) -
      functionMode (monomialAt j m) * energyMomentum (monomialAt i n) =
        -functionModes (monomialAt i n * differential (monomialAt j m))
    rw [energyMomentum_monomialAt, functionMode_monomialAt, virasoro_mul_bMode_sub,
      differential_monomialAt, mul_comm, ← mulTuple_apply, map_smul, mulTuple_apply,
      monomialAt_mul_monomialAt, map_smul]
    split_ifs with h h' h'
    · rw [functionModes_apply, functionMode_monomialAt, h, neg_smul]
      congr 3
      ring
    · exact absurd h.symm h'
    · exact absurd h'.symm h
    · rw [zero_smul, map_zero, smul_zero, neg_zero]
  refine LinearMap.congr_fun (IsSmoothFamily.ext
    ((isSmoothFamily_functionModes.mulLeft (energyMomentum ℓ)).sub
      (isSmoothFamily_functionModes.mulRight (energyMomentum ℓ)))
    ((isSmoothFamily_functionModes.comp_mulTuple ℓ).comp_differential).neg
    fun j m => ?_) f |>.trans ?_
  · change energyMomentum ℓ * functionMode (monomialAt j m) -
      functionMode (monomialAt j m) * energyMomentum ℓ =
        -functionMode (differential (monomialAt j m) * ℓ)
    rw [h1, mul_comm]
  · change -functionMode (differential f * ℓ) = _
    rw [mul_comm]

omit [DecidableEq ι] in
/-- **Vector fields act on one-forms by the Lie derivative.** -/
theorem energyMomentum_mul_formMode_sub (ℓ w : ι → LaurentSeries ℂ) :
    energyMomentum ℓ * formMode w - formMode w * energyMomentum ℓ =
      -formMode (differential (ℓ * w)) := by
  classical
  have h1 : ∀ j m (ℓ : ι → LaurentSeries ℂ), energyMomentum ℓ * formMode (monomialAt j m) -
      formMode (monomialAt j m) * energyMomentum ℓ =
        -formMode (differential (ℓ * monomialAt j m)) := fun j m ℓ => by
    refine LinearMap.congr_fun (IsSmoothFamily.ext
      ((isSmoothFamily_energyMomenta.mulRight (formMode (monomialAt j m))).sub
        (isSmoothFamily_energyMomenta.mulLeft (formMode (monomialAt j m))))
      ((isSmoothFamily_formModes.comp_differential).comp_mulTuple (monomialAt j m)).neg
      fun i n => ?_) ℓ
    change energyMomentum (monomialAt i n) * formMode (monomialAt j m) -
      formMode (monomialAt j m) * energyMomentum (monomialAt i n) =
        -formModes (differential (monomialAt i n * monomialAt j m))
    rw [energyMomentum_monomialAt, formMode_monomialAt, virasoro_mul_cMode_sub,
      monomialAt_mul_monomialAt]
    split_ifs with h
    · rw [differential_monomialAt, map_smul, formModes_apply, formMode_monomialAt, neg_smul,
        show n - 1 + (m + 1) = n + m - 1 + 1 by ring]
      congr 2
      push_cast
      ring
    · rw [zero_smul, map_zero, map_zero, neg_zero]
  refine LinearMap.congr_fun (IsSmoothFamily.ext
    ((isSmoothFamily_formModes.mulLeft (energyMomentum ℓ)).sub
      (isSmoothFamily_formModes.mulRight (energyMomentum ℓ)))
    ((isSmoothFamily_formModes.comp_differential).comp_mulTuple ℓ).neg
    fun j m => ?_) w |>.trans ?_
  · change energyMomentum ℓ * formMode (monomialAt j m) -
      formMode (monomialAt j m) * energyMomentum ℓ =
        -formMode (differential (monomialAt j m * ℓ))
    rw [h1, mul_comm]
  · change -formMode (differential (w * ℓ)) = _
    rw [mul_comm]

omit [DecidableEq ι] in
/-- The actions of a vector field and a function, exchanged. -/
theorem energyMomentum_functionMode (ℓ f : ι → LaurentSeries ℂ) (v : Fock ι) :
    energyMomentum ℓ (functionMode f v) =
      functionMode f (energyMomentum ℓ v) - functionMode (ℓ * differential f) v := by
  have h := LinearMap.congr_fun (energyMomentum_mul_functionMode_sub ℓ f) v
  rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, LinearMap.neg_apply,
    sub_eq_iff_eq_add] at h
  rw [h, neg_add_eq_sub]

omit [DecidableEq ι] in
/-- The actions of a vector field and a one-form, exchanged. -/
theorem energyMomentum_formMode (ℓ w : ι → LaurentSeries ℂ) (v : Fock ι) :
    energyMomentum ℓ (formMode w v) =
      formMode w (energyMomentum ℓ v) - formMode (differential (ℓ * w)) v := by
  have h := LinearMap.congr_fun (energyMomentum_mul_formMode_sub ℓ w) v
  rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, LinearMap.neg_apply,
    sub_eq_iff_eq_add] at h
  rw [h, neg_add_eq_sub]

omit [Fintype ι] [DecidableEq ι] in
/-- The modes `bₙ` with `n ≥ 0` kill the vacuum. -/
theorem bMode_vacuum {n : ℤ} (hn : 0 ≤ n) (i : ι) : bMode i n (vacuum ι) = 0 :=
  smul_vacuum_eq_zero (Or.inr ⟨i, n, hn, rfl⟩)

omit [Fintype ι] [DecidableEq ι] in
/-- The modes `cₙ` with `n > 0` kill the vacuum. -/
theorem cMode_vacuum {n : ℤ} (hn : 0 < n) (i : ι) : cMode i n (vacuum ι) = 0 :=
  smul_vacuum_eq_zero (Or.inl ⟨i, n, hn, rfl⟩)

omit [DecidableEq ι] in
/-- Power series, as expansions of functions, kill the vacuum. -/
theorem functionMode_vacuum {f : ι → LaurentSeries ℂ} (hf : f ∈ powerTuples ι) :
    functionMode f (vacuum ι) = 0 := by
  rw [functionMode, LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun i _ => seriesOperator_apply_eq_zero _ (N := -1)
    (fun n hn => bMode_vacuum (by omega) i) fun n hn => hf i n (by omega)

omit [DecidableEq ι] in
/-- Power series, as expansions of one-forms, kill the vacuum. -/
theorem formMode_vacuum {w : ι → LaurentSeries ℂ} (hw : w ∈ powerTuples ι) :
    formMode w (vacuum ι) = 0 := by
  rw [formMode, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun i _ => seriesOperator_apply_eq_zero _ (N := 0)
    (fun n hn => cMode_vacuum hn i) fun n hn => ?_
  have h := coeff_single_mul_add (r := (1 : ℂ)) (b := (1 : ℤ)) (a := n - 1) (x := w i)
  rw [sub_add_cancel, one_mul] at h
  rw [h]
  exact hw i _ (by omega)

omit [Fintype ι] [DecidableEq ι] in
/-- The Virasoro operators on the vacuum. -/
theorem virasoro_vacuum (i : ι) (n : ℤ) : virasoro i n (vacuum ι) =
    -∑ r ∈ Finset.range (-n - 1).toNat,
      ((r : ℂ) + 1) • bMode i (n + r + 1) (cMode i (-r - 1) (vacuum ι)) := by
  change ∑ᶠ k : ℤ, (k : ℂ) • orderedPair i (n - k) k (vacuum ι) = _
  rw [finsum_eq_sum_of_support_subset (s := (Finset.range (-n - 1).toNat).image
    fun r : ℕ => -(r : ℤ) - 1) _ fun k hk => ?_, Finset.sum_image fun r _ r' _ h => ?_,
    ← Finset.sum_neg_distrib]
  · refine Finset.sum_congr rfl fun r hr => ?_
    have hr := Finset.mem_range.1 hr
    rw [orderedPair, if_pos (by omega), Module.End.mul_apply, ← neg_smul,
      show n - (-(r : ℤ) - 1) = n + r + 1 by ring]
    congr 1
    push_cast
    ring
  · omega
  · by_contra hmem
    refine hk ?_
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_range, not_exists,
      not_and] at hmem
    change (k : ℂ) • orderedPair i (n - k) k (vacuum ι) = 0
    rw [orderedPair]
    split_ifs with h
    · rcases lt_trichotomy k 0 with hk0 | rfl | hk0
      · exact absurd (by omega) (hmem (-k - 1).toNat (by omega))
      · simp
      · rw [Module.End.mul_apply, cMode_vacuum hk0, map_zero, smul_zero]
    · rw [LinearMap.neg_apply, Module.End.mul_apply, bMode_vacuum (by omega), map_zero, neg_zero,
        smul_zero]

omit [DecidableEq ι] in
/-- **The energy-momentum operator on the vacuum.** -/
theorem energyMomentum_vacuum {ℓ : ι → LaurentSeries ℂ} {M : ℕ}
    (hM : ∀ i, ∀ k < -(M : ℤ), (ℓ i).coeff k = 0) :
    energyMomentum ℓ (vacuum ι) = -∑ i, ∑ r ∈ Finset.range M, ∑ k ∈ Finset.range M,
      (((r : ℂ) + 1) * (ℓ i).coeff (-((k : ℤ) + r + 1))) •
        bMode i (-k - 1) (cMode i (-r - 1) (vacuum ι)) := by
  have hcoeff : ∀ i (k : ℤ), (single (-1 : ℤ) (1 : ℂ) * ℓ i).coeff k = (ℓ i).coeff (k + 1) :=
    fun i k => by
      have h := coeff_single_mul_add (r := (1 : ℂ)) (b := (-1 : ℤ)) (a := k + 1) (x := ℓ i)
      rwa [add_neg_cancel_right, one_mul] at h
  rw [energyMomentum, LinearMap.sum_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [seriesOperator_apply_eq_sum _ (lo := -(M : ℤ) - 1) (hi := -2)
    (fun k hk => by rw [hcoeff]; exact hM i _ (by omega)) fun n hn => by
      rw [virasoro_vacuum, show (-n - 1).toNat = 0 by omega, Finset.range_zero, Finset.sum_empty,
        neg_zero]]
  simp only [virasoro_vacuum, hcoeff, smul_neg, Finset.sum_neg_distrib, Finset.smul_sum, smul_smul]
  rw [neg_inj, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij_ne_zero (fun q _ _ => ⟨q.2, (-q.1 - 2 - q.2).toNat⟩) ?_ ?_ ?_ ?_
  · rintro ⟨n, r⟩ hq -
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hq ⊢
    omega
  · rintro ⟨n, r⟩ hq - ⟨n', r'⟩ hq' - h
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hq hq'
    simp only [Sigma.mk.injEq, heq_eq_eq] at h ⊢
    omega
  · rintro ⟨r, k⟩ hq hne
    have hlt : k + r < M := by
      by_contra hc
      refine hne ?_
      dsimp only
      rw [hM i _ (by omega), mul_zero, zero_smul]
    refine ⟨⟨-((k : ℤ) + r + 2), r⟩, ?_, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range]
      omega
    · intro h0
      refine hne ?_
      rw [← h0]
      dsimp only
      rw [mul_comm, show -((k : ℤ) + r + 2) + 1 = -((k : ℤ) + r + 1) by ring,
        show -((k : ℤ) + r + 2) + r + 1 = -(k : ℤ) - 1 by ring]
    · simp only [Sigma.mk.injEq, heq_eq_eq, true_and]
      omega
  · rintro ⟨n, r⟩ hq -
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hq
    dsimp only
    rw [mul_comm, show (((-n - 2 - r).toNat : ℕ) : ℤ) = -n - 2 - r by omega,
      show -(-n - 2 - (r : ℤ) + r + 1) = n + 1 by ring,
      show -(-n - 2 - (r : ℤ)) - 1 = n + r + 1 by ring]

end FurtherNotions.Ghost
