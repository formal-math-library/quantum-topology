/-
Semilinear automorphisms of a bundle on a projective scheme after a base change.
-/
import Canon.Lemmas.FurtherNotions.TorusCentre.FunctionRing
import Canon.Lemmas.StatementNotions.GenusOne.ChartRing
import Mathlib.Tactic.LinearCombination

/-!
# Semilinear automorphisms of bundles

A bundle on a projective scheme over a ring `R` is given by its sections `C i` on the charts
`x i ≠ 0`, which are lattices in a vector space over a field `K`.  After a base change `R → S` they
are lattices of vectors over a larger ring `F` of functions.  A semilinear automorphism of these
vectors is one of the bundle, if it keeps the global sections of all twists up to a factor.  This is
true if it keeps a lattice that generates the bundle.

## Main definitions

* `FurtherNotions.TorusCentre.extendLattice`: the extension of a lattice.
* `FurtherNotions.TorusCentre.twistedSections`: the global sections of a twist.
* `FurtherNotions.TorusCentre.IsBundleAut`: the semilinear automorphisms of a bundle.
* `FurtherNotions.TorusCentre.IsLinearAut`: the linear automorphisms of a projective scheme.

## Main results

* `FurtherNotions.TorusCentre.IsLinearAut.isBundleAut`: automorphisms of a generating lattice.
-/

open StatementNotions.GenusOne TensorProduct

namespace FurtherNotions.TorusCentre

variable {R : Type*} (K : Type*) [CommRing R] [Field K] [Algebra R K] {ι : Type*} {x : ι → K}
  {V : Type*} [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
  (S F : Type*) [CommRing S] [Algebra R S] [CommRing F] [Algebra R F] [Algebra S F]
  [IsScalarTower R S F] [Algebra K F] [IsScalarTower R K F]

section Lattices

/-- The extension of a lattice, as a set of vectors over `F`. -/
def extendLattice (P : Submodule R V) : AddSubgroup (F ⊗[K] V) :=
  ((vectorMap R K S F V).comp (Extend.baseMap S P.subtype).toAddMonoidHom).range

variable {S} {P : Submodule R V}

theorem tmul_mem_extendLattice (s : S) {v : V} (hv : v ∈ P) :
    algebraMap S F s ⊗ₜ[K] v ∈ extendLattice K S F P := ⟨Extend.tmul R S s (⟨v, hv⟩ : P), rfl⟩

variable {K F}

theorem extendLattice_le {H : AddSubgroup (F ⊗[K] V)} :
    extendLattice K S F P ≤ H ↔ ∀ (s : S), ∀ v ∈ P, algebraMap S F s ⊗ₜ[K] v ∈ H := by
  refine ⟨fun h s v hv => h (tmul_mem_extendLattice K F s hv), ?_⟩
  rintro h _ ⟨z, rfl⟩
  induction z using Extend.induction_on with
  | zero => simp
  | add y z hy hz =>
    rw [map_add]
    exact add_mem hy hz
  | tmul s v => exact h s v v.2

variable (K S F P) in
/-- The functions that keep the extension of a lattice. -/
def latticeScalars : Subalgebra S F where
  carrier := {c | ∀ v ∈ extendLattice K S F P, c • v ∈ extendLattice K S F P}
  mul_mem' {a b} ha hb v hv := mul_smul a b v ▸ ha _ (hb v hv)
  add_mem' {a b} ha hb v hv := add_smul a b v ▸ add_mem (ha v hv) (hb v hv)
  algebraMap_mem' s v hv := by
    refine (extendLattice_le (H := (extendLattice K S F P).comap
      (DistribSMul.toAddMonoidHom _ (algebraMap S F s)))).2 (fun t v hv => ?_) hv
    change algebraMap S F s • algebraMap S F t ⊗ₜ[K] v ∈ extendLattice K S F P
    rw [smul_tmul', smul_eq_mul, ← map_mul]
    exact tmul_mem_extendLattice K F _ hv

/-- A scalar that keeps a lattice keeps its extension. -/
theorem algebraMap_mem_latticeScalars {c : K} (hc : ∀ v ∈ P, c • v ∈ P) :
    algebraMap K F c ∈ latticeScalars K S F P := by
  intro v hv
  refine (extendLattice_le (H := (extendLattice K S F P).comap
    (DistribSMul.toAddMonoidHom _ (algebraMap K F c)))).2 (fun t v hv => ?_) hv
  change algebraMap K F c • algebraMap S F t ⊗ₜ[K] v ∈ extendLattice K S F P
  rw [smul_tmul', smul_eq_mul, ← Algebra.smul_def, smul_tmul]
  exact tmul_mem_extendLattice K F _ (hc v hv)

variable (K S F P) in
/-- The extension of a lattice, as a module over these functions. -/
def scalarLattice : Submodule (latticeScalars K S F P) (F ⊗[K] V) where
  __ := extendLattice K S F P
  smul_mem' c v hv := c.2 v hv

end Lattices

variable {K} in
/-- The global sections of the `n`-th twist of a bundle, after a base change. -/
def twistedSections (C : ∀ i, Submodule (chartRing R x i) V) (n : ℕ) : AddSubgroup (F ⊗[K] V) where
  carrier := {v | ∀ i, algebraMap K F (x i ^ n)⁻¹ • v ∈
    extendLattice K S F ((C i).restrictScalars R)}
  add_mem' hv hw i := by
    rw [smul_add]
    exact add_mem (hv i) (hw i)
  zero_mem' i := by simp
  neg_mem' hv i := by
    rw [smul_neg]
    exact neg_mem (hv i)

variable {K S F} {ψ : S ≃+* S} {κ : F ≃+* F} {u : Fˣ} {C : ∀ i, Submodule (chartRing R x i) V}
  {σ : F ⊗[K] V ≃+ F ⊗[K] V}

theorem mem_twistedSections {n : ℕ} {v : F ⊗[K] V} : v ∈ twistedSections S F C n ↔
    ∀ i, algebraMap K F (x i ^ n)⁻¹ • v ∈ extendLattice K S F ((C i).restrictScalars R) := .rfl

variable (S) in
/-- The automorphism `σ` of the vectors over `F` is one of the bundle `C`: it is semilinear, and
keeps the global sections of the twists, up to the powers of a factor `u`. -/
structure IsBundleAut (C : ∀ i, Submodule (chartRing R x i) V) (κ : F ≃+* F) (u : Fˣ)
    (σ : F ⊗[K] V ≃+ F ⊗[K] V) : Prop where
  map_smul : ∀ (c : F) v, σ (c • v) = κ c • σ v
  mem_iff : ∀ n v, v ∈ twistedSections S F C n ↔ (↑u⁻¹ : F) ^ n • σ v ∈ twistedSections S F C n

theorem IsBundleAut.symm (h : IsBundleAut S C κ u σ) :
    IsBundleAut S C κ.symm (Units.map (κ.symm : F →* F) u⁻¹) σ.symm where
  map_smul c v := σ.symm_apply_eq.2 (by simp [h.map_smul])
  mem_iff n v := by
    rw [h.mem_iff n (_ • _), h.map_smul]
    simp [smul_smul, ← mul_pow]

/-- The automorphism `κ` of the functions is semilinear and takes linear forms in the coordinates
`x i` to linear forms, up to the common factor `u`. -/
structure IsLinearAut (x : ι → K) (ψ : S ≃+* S) (κ : F ≃+* F) (u : Fˣ) : Prop where
  map_algebraMap : ∀ s, κ (algebraMap S F s) = algebraMap S F (ψ s)
  mem_iff : ∀ z, z ∈ Submodule.span S (Set.range fun i => algebraMap K F (x i)) ↔
    ↑u⁻¹ * κ z ∈ Submodule.span S (Set.range fun i => algebraMap K F (x i))

theorem IsLinearAut.symm (h : IsLinearAut x ψ κ u) :
    IsLinearAut x ψ.symm κ.symm (Units.map (κ.symm : F →* F) u⁻¹) where
  map_algebraMap s := κ.symm_apply_eq.2 (by simp [h.map_algebraMap])
  mem_iff z := by simp [h.mem_iff (_ * _)]

/-- The functions on the chart `x i ≠ 0` become regular on a chart of the image after multiplication
by a power of the image of `x i`. -/
theorem IsLinearAut.exists_pow_mul_mem (hκ : IsLinearAut x ψ κ u) (hx : ∀ i, x i ≠ 0)
    {O : Subalgebra S F} {t : F}
    (hO : ∀ z ∈ Submodule.span S (Set.range fun i => algebraMap K F (x i)), z * t ∈ O) (i : ι)
    {b : K} (hb : b ∈ chartRing R x i) :
    ∃ k : ℕ, (↑u⁻¹ * κ (algebraMap K F (x i)) * t) ^ k * κ (algebraMap K F b) ∈ O := by
  have ha (i : ι) : ↑u⁻¹ * κ (algebraMap K F (x i)) * t ∈ O :=
    hO _ ((hκ.mem_iff _).1 (Submodule.subset_span ⟨i, rfl⟩))
  induction hb using Algebra.adjoin_induction with
  | mem b hb =>
    obtain ⟨l, rfl⟩ := hb
    refine ⟨1, ?_⟩
    rw [pow_one, mul_right_comm, mul_assoc _ (κ _) (κ _), ← map_mul, ← map_mul,
      mul_div_cancel₀ _ (hx i)]
    exact ha l
  | algebraMap r =>
    refine ⟨0, ?_⟩
    rw [pow_zero, one_mul, ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply R S F,
      hκ.map_algebraMap]
    exact O.algebraMap_mem _
  | add b c _ _ hb hc =>
    obtain ⟨k, hk⟩ := hb
    obtain ⟨l, hl⟩ := hc
    refine ⟨k + l, ?_⟩
    have h := add_mem (mul_mem (pow_mem (ha i) l) hk) (mul_mem (pow_mem (ha i) k) hl)
    rwa [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add, add_comm l, ← mul_add, ← map_add,
      ← map_add] at h
  | mul b c _ _ hb hc =>
    obtain ⟨k, hk⟩ := hb
    obtain ⟨l, hl⟩ := hc
    refine ⟨k + l, ?_⟩
    rw [map_mul, map_mul, pow_add, mul_mul_mul_comm]
    exact mul_mem hk hl

/-- The charts of the image cover each chart. -/
theorem IsLinearAut.mem_of_forall_pow_smul_mem (hκ : IsLinearAut x ψ κ u) {O : Subalgebra S F}
    {t : F} (hO : ∀ z ∈ Submodule.span S (Set.range fun i => algebraMap K F (x i)), z * t ∈ O)
    (ht : ∃ z ∈ Submodule.span S (Set.range fun i => algebraMap K F (x i)), z * t = 1) {M : Type*}
    [AddCommGroup M] [Module F M] (P : Submodule O M) {m : M}
    (hm : ∀ i, ∃ k : ℕ, (↑u⁻¹ * κ (algebraMap K F (x i)) * t) ^ k • m ∈ P) : m ∈ P := by
  have ha (i : ι) : ↑u⁻¹ * κ (algebraMap K F (x i)) * t ∈ O :=
    hO _ ((hκ.mem_iff _).1 (Submodule.subset_span ⟨i, rfl⟩))
  refine P.mem_of_span_eq_top_of_smul_pow_mem (Set.range fun i => (⟨_, ha i⟩ : O)) ?_ m ?_
  · have h (z : F) (hz : z ∈ Submodule.span S (Set.range fun i => algebraMap K F (x i))) :
        ∃ b ∈ Ideal.span (Set.range fun i => (⟨_, ha i⟩ : O)), (b : F) = ↑u⁻¹ * κ z * t := by
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨i, rfl⟩ := hz
        exact ⟨_, Ideal.subset_span ⟨i, rfl⟩, rfl⟩
      | zero => exact ⟨0, zero_mem _, by simp⟩
      | add y z _ _ hy hz =>
        obtain ⟨b, hb, hb'⟩ := hy
        obtain ⟨c, hc, hc'⟩ := hz
        exact ⟨b + c, add_mem hb hc, by rw [map_add, mul_add, add_mul, ← hb', ← hc']; rfl⟩
      | smul s z _ hz =>
        obtain ⟨b, hb, hb'⟩ := hz
        refine ⟨algebraMap S O (ψ s) * b, Ideal.mul_mem_left _ _ hb, ?_⟩
        rw [Algebra.smul_def, map_mul, hκ.map_algebraMap, mul_left_comm, mul_assoc, ← hb']
        rfl
    obtain ⟨z, hz, hzt⟩ := ht
    obtain ⟨b, hb, hb'⟩ := h (κ.symm (↑u * z)) ((hκ.mem_iff _).2 (by simpa using hz))
    rw [κ.apply_symm_apply, Units.inv_mul_cancel_left, hzt] at hb'
    exact (Ideal.eq_top_iff_one _).2 ((Subtype.ext hb' : b = 1) ▸ hb)
  · rintro ⟨_, i, rfl⟩
    exact hm i

/-- A semilinear endomorphism of a generating lattice takes sections of the twists of the bundle to
such sections. -/
theorem IsLinearAut.smul_mem_twistedSections (hκ : IsLinearAut x ψ κ u) (hx : ∀ i, x i ≠ 0)
    {N : Submodule R V} (hC : ∀ i, C i = Submodule.span (chartRing R x i) (N : Set V))
    (hσ : ∀ (c : F) v, σ (c • v) = κ c • σ v)
    (hN : ∀ v ∈ extendLattice K S F N, σ v ∈ extendLattice K S F N) {n : ℕ} {v : F ⊗[K] V}
    (hv : v ∈ twistedSections S F C n) : (↑u⁻¹ : F) ^ n • σ v ∈ twistedSections S F C n := by
  intro j
  let t : F := algebraMap K F (x j)⁻¹
  have hO (z : F) (hz : z ∈ Submodule.span S (Set.range fun i => algebraMap K F (x i))) :
      z * t ∈ latticeScalars K S F ((C j).restrictScalars R) := by
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      rw [← map_mul, ← div_eq_mul_inv]
      exact algebraMap_mem_latticeScalars fun v hv =>
        (C j).smul_mem (⟨x i / x j, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : chartRing R x j) hv
    | zero => rw [zero_mul]; exact zero_mem _
    | add y z _ _ hy hz => exact add_mul y z _ ▸ add_mem hy hz
    | smul s z _ hz => exact smul_mul_assoc s z _ ▸ Subalgebra.smul_mem _ hz s
  have ha (i : ι) :
      ↑u⁻¹ * κ (algebraMap K F (x i)) * t ∈ latticeScalars K S F ((C j).restrictScalars R) :=
    hO _ ((hκ.mem_iff _).1 (Submodule.subset_span ⟨i, rfl⟩))
  have h2 (i : ι) (v : F ⊗[K] V) (hv : v ∈ extendLattice K S F ((C i).restrictScalars R)) :
      ∃ k : ℕ, (↑u⁻¹ * κ (algebraMap K F (x i)) * t) ^ k • σ v ∈
        extendLattice K S F ((C j).restrictScalars R) := by
    have hadd {v w : F ⊗[K] V}
        (hv : ∃ k : ℕ, (↑u⁻¹ * κ (algebraMap K F (x i)) * t) ^ k • σ v ∈
          extendLattice K S F ((C j).restrictScalars R))
        (hw : ∃ k : ℕ, (↑u⁻¹ * κ (algebraMap K F (x i)) * t) ^ k • σ w ∈
          extendLattice K S F ((C j).restrictScalars R)) :
        ∃ k : ℕ, (↑u⁻¹ * κ (algebraMap K F (x i)) * t) ^ k • σ (v + w) ∈
          extendLattice K S F ((C j).restrictScalars R) := by
      obtain ⟨k, hk⟩ := hv
      obtain ⟨l, hl⟩ := hw
      refine ⟨l + k, ?_⟩
      have h := add_mem (pow_mem (ha i) l _ hk) (pow_mem (ha i) k _ hl)
      rwa [smul_smul, smul_smul, ← pow_add, ← pow_add, add_comm k, ← smul_add, ← map_add] at h
    obtain ⟨z, rfl⟩ := hv
    induction z using Extend.induction_on with
    | zero => exact ⟨0, by simp⟩
    | add y z hy hz =>
      rw [map_add]
      exact hadd hy hz
    | tmul s v =>
      obtain ⟨v, hv⟩ := v
      change v ∈ C i at hv
      change ∃ k : ℕ, _ • σ (algebraMap S F s ⊗ₜ v) ∈ _
      rw [hC] at hv
      induction hv using Submodule.span_induction with
      | mem v hv =>
        refine ⟨0, ?_⟩
        rw [pow_zero, one_smul]
        have hNC (v) (hv : v ∈ N) : v ∈ C j := by
          rw [hC]
          exact Submodule.subset_span hv
        have h : extendLattice K S F N ≤ extendLattice K S F ((C j).restrictScalars R) :=
          extendLattice_le.2 fun s v hv => tmul_mem_extendLattice K F s (hNC v hv)
        exact h (hN _ (tmul_mem_extendLattice K F s hv))
      | zero => exact ⟨0, by simp⟩
      | add v w _ _ hv hw =>
        rw [tmul_add]
        exact hadd hv hw
      | smul b v _ hv =>
        obtain ⟨k, hk⟩ := hv
        obtain ⟨l, hl⟩ := hκ.exists_pow_mul_mem hx hO i b.2
        refine ⟨l + k, ?_⟩
        have h1 : algebraMap S F s ⊗ₜ[K] (b • v) =
            algebraMap K F (b : K) • algebraMap S F s ⊗ₜ[K] v := by
          rw [smul_tmul', smul_eq_mul, ← Algebra.smul_def, smul_tmul]
          rfl
        have h := hl _ hk
        rwa [smul_smul, mul_right_comm, ← pow_add, mul_smul, ← hσ, ← h1] at h
  have h0 (i : ι) : algebraMap K F (x i) * algebraMap K F (x i)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ (hx i), map_one]
  refine hκ.mem_of_forall_pow_smul_mem hO ⟨_, Submodule.subset_span ⟨j, rfl⟩, h0 j⟩
    (scalarLattice K S F ((C j).restrictScalars R)) fun i => ?_
  obtain ⟨k, hk⟩ := h2 i _ (hv i)
  refine ⟨k, ?_⟩
  have h3 := pow_mem (ha i) n _ hk
  have h4 (i : ι) (n : ℕ) : algebraMap K F (x i ^ n)⁻¹ = algebraMap K F (x i)⁻¹ ^ n := by
    rw [← map_pow, inv_pow]
  have h5 : κ (algebraMap K F (x i)) ^ n * κ (algebraMap K F (x i)⁻¹) ^ n = 1 := by
    rw [← mul_pow, ← map_mul, h0, map_one, one_pow]
  rw [hσ, smul_smul, smul_smul, h4, map_pow] at h3
  rw [smul_smul, smul_smul, h4]
  have h6 (c : F) : c * t ^ n * (↑u⁻¹ : F) ^ n =
      ((↑u⁻¹ : F) * κ (algebraMap K F (x i)) * t) ^ n * c * κ (algebraMap K F (x i)⁻¹) ^ n := by
    linear_combination (-c * t ^ n * (↑u⁻¹ : F) ^ n) * h5
  exact h6 _ ▸ h3

/-- **Automorphisms of a generating lattice** are automorphisms of the bundle. -/
theorem IsLinearAut.isBundleAut (hκ : IsLinearAut x ψ κ u) (hx : ∀ i, x i ≠ 0)
    {N : Submodule R V} (hC : ∀ i, C i = Submodule.span (chartRing R x i) (N : Set V))
    (hσ : ∀ (c : F) v, σ (c • v) = κ c • σ v)
    (hN : ∀ v, v ∈ extendLattice K S F N ↔ σ v ∈ extendLattice K S F N) :
    IsBundleAut S C κ u σ where
  map_smul := hσ
  mem_iff n v := by
    refine ⟨hκ.smul_mem_twistedSections hx hC hσ fun v => (hN v).1, fun h => ?_⟩
    have h1 := hκ.symm.smul_mem_twistedSections hx hC (σ := σ.symm)
      (fun c v => σ.symm_apply_eq.2 (by simp [hσ])) (fun v hv => (hN _).2 (by simpa using hv)) h
    have h2 (c : F) (v) : σ.symm (c • v) = κ.symm c • σ.symm v :=
      σ.symm_apply_eq.2 (by simp [hσ])
    rw [h2, σ.symm_apply_apply, smul_smul] at h1
    simpa [← mul_pow, ← map_mul] using h1

end FurtherNotions.TorusCentre
