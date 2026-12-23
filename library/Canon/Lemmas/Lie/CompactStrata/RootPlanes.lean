/-
The planes of the positive roots in the Lie algebra of a compact form.
-/
import Canon.Lemmas.Lie.CompactStrata.Weights

/-!
# The planes of the positive roots

For each positive root a normalised root vector `e` gives the plane of the fixed points
`z • e + τ (z • e)` of the conjugation.  The fixed points are the sum of the directions of the
torus and these planes, the sum is orthogonal for the trace form of the matrices, and a point of
the torus turns the plane of a root by the value of the root.  A multiplicative function on the
group is one on the torus.

## Main definitions and results

* `LieStrata.positiveRootSet`: the positive roots.
* `LieStrata.IsCompactFrame.exists_rootVectors`: the normalised vectors.
* `LieStrata.IsCompactFrame.planeVector`: the fixed point with given coordinates.
* `LieStrata.IsCompactFrame.map_torusPoint_eq_one`: characters are trivial on the torus.
-/

open NormedSpace Module LieAlgebra
open scoped Matrix Matrix.Norms.L2Operator

noncomputable section

namespace LieStrata

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L}
  (b : LieAlgebra.Basis ι H) {n : Type*} [Fintype n] [DecidableEq n]

/-- The positive roots, by their coefficients in the simple roots. -/
def positiveRootSet : Set (ι → ℤ) :=
  {β | 0 ≤ β ∧ β ≠ 0 ∧ b.weightSpace β ≠ ⊥}

/-- There are finitely many positive roots. -/
theorem finite_positiveRootSet [FiniteDimensional ℂ L] : (positiveRootSet b).Finite :=
  (WellFoundedGT.finite_ne_bot_of_iSupIndep b.iSupIndep_weightSpace).subset fun _ hβ => hβ.2.2

variable {b} in
/-- Two positive roots do not sum to zero. -/
theorem add_ne_zero_of_mem_positiveRootSet {β γ : ι → ℤ} (hβ : β ∈ positiveRootSet b)
    (hγ : γ ∈ positiveRootSet b) : β + γ ≠ 0 := fun h =>
  hβ.2.1 ((add_eq_zero_iff_of_nonneg hβ.1 hγ.1).1 h).1

/-- The vector with coordinates `x` in the torus and `z` in the planes of the vectors `e j`. -/
def planeVector (τ : L →ₛₗ[starRingEnd ℂ] L) {P : ℕ} (e : Fin P → L) :
    ((ι → ℝ) × (Fin P → ℂ)) →ₗ[ℝ] L where
  toFun w := (2 * Real.pi * Complex.I : ℂ) • cartanVec b w.1 +
    ∑ j, (w.2 j • e j + τ (w.2 j • e j))
  map_add' v w := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, smul_add, add_smul,
      Finset.sum_add_distrib]
    abel
  map_smul' r w := by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, map_smul, RingHom.id_apply, smul_add,
      Finset.smul_sum, smul_assoc]
    congr 1
    · exact smul_comm _ _ _
    · refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      rw [← Complex.coe_smul, LinearMap.map_smulₛₗ, Complex.conj_ofReal, Complex.coe_smul]

/-- The value of the vector of coordinates. -/
theorem planeVector_apply (τ : L →ₛₗ[starRingEnd ℂ] L) {P : ℕ} (e : Fin P → L) (x : ι → ℝ)
    (z : Fin P → ℂ) : planeVector b τ e (x, z) =
      (2 * Real.pi * Complex.I : ℂ) • cartanVec b x + ∑ j, (z j • e j + τ (z j • e j)) :=
  rfl

namespace IsCompactFrame

variable {b} {φ : L →ₗ[ℂ] Matrix n n ℂ} {G : Submonoid (Matrix n n ℂ)}
  {τ : L →ₛₗ[starRingEnd ℂ] L} (hF : IsCompactFrame G φ b τ)
include hF

/-- The trace form is invariant. -/
theorem trace_map_lie (h x y : L) :
    Matrix.trace (φ ⁅h, x⁆ * φ y) = -Matrix.trace (φ x * φ ⁅h, y⁆) := by
  rw [hF.isCompactForm.map_lie, hF.isCompactForm.map_lie, sub_mul, mul_sub, Matrix.trace_sub,
    Matrix.trace_sub, neg_sub, mul_assoc (φ h), Matrix.trace_mul_comm (φ h), mul_assoc (φ x) (φ h),
    mul_assoc (φ x) (φ y)]

/-- Weight vectors of weights which do not sum to zero are orthogonal. -/
theorem trace_map_mul_eq_zero {β γ : ι → ℤ} {x y : L} (hx : x ∈ b.weightSpace β)
    (hy : y ∈ b.weightSpace γ) (hne : β + γ ≠ 0) : Matrix.trace (φ x * φ y) = 0 := by
  obtain ⟨j, hj⟩ : ∃ j, ∑ i, (β + γ) i * b.A i j ≠ ∑ i, (0 : ι → ℤ) i * b.A i j := by
    by_contra h
    push Not at h
    exact hne (b.eq_of_forall_sum_mul_eq h)
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero] at hj
  have h := hF.trace_map_lie (b.h j) x y
  rw [b.mem_weightSpace_iff.1 hx, b.mem_weightSpace_iff.1 hy, map_zsmul, map_zsmul, smul_mul_assoc,
    mul_smul_comm, Matrix.trace_smul, Matrix.trace_smul, eq_neg_iff_add_eq_zero, ← add_smul,
    smul_eq_zero] at h
  exact h.resolve_left hj

/-- A vector of the torus is orthogonal to the root vectors. -/
theorem trace_cartanVec_mul_eq_zero {β : ι → ℤ} {y : L} (hy : y ∈ b.weightSpace β) (hβ : β ≠ 0)
    (c : ℂ) (x : ι → ℝ) : Matrix.trace (φ (c • cartanVec b x) * φ y) = 0 := by
  refine hF.trace_map_mul_eq_zero (Submodule.smul_mem _ c ?_) hy (by rwa [zero_add])
  simp only [cartanVec, LinearMap.coe_mk, AddHom.coe_mk]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (b.h_mem_weightSpace j)

/-- The conjugation is injective. -/
theorem conj_injective : Function.Injective τ :=
  Function.Involutive.injective hF.conj_conj

/-- The conjugation takes a vector of a weight to one of the opposite weight. -/
theorem conj_mem {β : ι → ℤ} {x : L} (hx : x ∈ b.weightSpace β) :
    τ x ∈ b.weightSpace (-β) :=
  b.conjugation_mem_weightSpace τ hF.conj_lie hF.conj_h hx

/-- The coordinates give fixed points. -/
theorem conj_planeVector {P : ℕ} (e : Fin P → L) (x : ι → ℝ) (z : Fin P → ℂ) :
    τ (planeVector b τ e (x, z)) = planeVector b τ e (x, z) := by
  rw [planeVector_apply, map_add, map_sum,
    show (2 * Real.pi * Complex.I : ℂ) = ((2 * Real.pi : ℝ) : ℂ) * Complex.I by push_cast; ring,
    hF.conj_smul_cartanVec]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_add, hF.conj_conj, add_comm]

variable [IsKilling ℂ L] [FiniteDimensional ℂ L]

omit [IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- **Normalised root vectors.**  When the group is unitary, a positive root has a vector `e`
with `tr (φ e φ (τ e)) = -1/2`. -/
theorem exists_rootVector (hsk : ∀ X ∈ Gauge.lieAlgebra G, Xᴴ = -X) {β : ι → ℤ}
    (hβ : β ∈ positiveRootSet b) :
    ∃ e ∈ b.weightSpace β, Matrix.trace (φ e * φ (τ e)) = -(1 / 2) := by
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 hβ.2.2
  have hτx := hF.conj_mem hx
  have h2 : β + β ≠ 0 := add_ne_zero_of_mem_positiveRootSet hβ hβ
  set A := φ (x + τ x) with hA
  have hskew : Aᴴ = -A := hsk A <| (hF.mem_lieAlgebra A).2
    ⟨x + τ x, by rw [map_add, hF.conj_conj, add_comm], rfl⟩
  have hA0 : A ≠ 0 := fun h => by
    have h1 : x + τ x = 0 := hF.isCompactForm.injective (h.trans (map_zero φ).symm)
    have h3 : x ∈ b.weightSpace β ⊓ b.weightSpace (-β) :=
      ⟨hx, by rw [eq_neg_of_add_eq_zero_left h1]; exact neg_mem hτx⟩
    rw [(b.iSupIndep_weightSpace.pairwiseDisjoint (by
      simpa [eq_neg_iff_add_eq_zero] using h2)).eq_bot] at h3
    exact hx0 h3
  set s : ℝ := ∑ i, ∑ j, Complex.normSq (A i j)
  have hs : (s : ℂ) = -(2 * Matrix.trace (φ x * φ (τ x))) := by
    have h1 : Matrix.trace (A * A) = 2 * Matrix.trace (φ x * φ (τ x)) := by
      rw [hA, map_add, add_mul, mul_add, mul_add, Matrix.trace_add, Matrix.trace_add,
        Matrix.trace_add, hF.trace_map_mul_eq_zero hx hx h2,
        hF.trace_map_mul_eq_zero hτx hτx (by simpa [← neg_add_rev] using h2),
        Matrix.trace_mul_comm (φ (τ x))]
      ring
    rw [← h1, ← Matrix.trace_neg, ← neg_mul, ← hskew]
    simp only [s, Complex.ofReal_sum, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Complex.normSq_eq_conj_mul_self]
    exact Finset.sum_comm
  have hspos : 0 < s := by
    obtain ⟨i, j, hij⟩ : ∃ i j, A i j ≠ 0 := by
      by_contra! h
      exact hA0 (Matrix.ext h)
    exact Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _)
      ⟨i, Finset.mem_univ _, Finset.sum_pos' (fun j _ => Complex.normSq_nonneg _)
        ⟨j, Finset.mem_univ _, Complex.normSq_pos.2 hij⟩⟩
  refine ⟨((Real.sqrt s)⁻¹ : ℂ) • x, Submodule.smul_mem _ _ hx, ?_⟩
  rw [LinearMap.map_smulₛₗ τ, map_inv₀, Complex.conj_ofReal, map_smul, map_smul, smul_mul_assoc,
    mul_smul_comm, smul_smul, Matrix.trace_smul, smul_eq_mul, ← mul_inv, ← Complex.ofReal_mul,
    Real.mul_self_sqrt hspos.le]
  rw [show Matrix.trace (φ x * φ (τ x)) = -((s : ℂ) / 2) by rw [hs]; ring]
  field_simp [Complex.ofReal_ne_zero.2 hspos.ne']

omit [IsKilling ℂ L] in
/-- There are normalised vectors for an enumeration of the positive roots. -/
theorem exists_rootVectors (hsk : ∀ X ∈ Gauge.lieAlgebra G, Xᴴ = -X) :
    ∃ (P : ℕ) (β : Fin P → ι → ℤ) (e : Fin P → L), Function.Injective β ∧
      Set.range β = positiveRootSet b ∧ (∀ j, e j ∈ b.weightSpace (β j)) ∧
      ∀ j, Matrix.trace (φ (e j) * φ (τ (e j))) = -(1 / 2) := by
  have hfin := (finite_positiveRootSet b).fintype
  let β : Fin (Fintype.card (positiveRootSet b)) → ι → ℤ :=
    fun j => (((Fintype.equivFin (positiveRootSet b)).symm j : positiveRootSet b) : ι → ℤ)
  choose e he he' using fun j =>
    hF.exists_rootVector hsk (β := β j) ((Fintype.equivFin (positiveRootSet b)).symm j).2
  refine ⟨_, β, e, Subtype.val_injective.comp (Equiv.injective _), Set.ext fun γ => ?_, he, he'⟩
  exact ⟨by rintro ⟨j, rfl⟩; exact ((Fintype.equivFin (positiveRootSet b)).symm j).2,
    fun h => ⟨Fintype.equivFin (positiveRootSet b) ⟨γ, h⟩, by simp [β]⟩⟩

section Planes

variable {P : ℕ} {β : Fin P → ι → ℤ} {e : Fin P → L}
  (hβ : Set.range β = positiveRootSet b) (he : ∀ j, e j ∈ b.weightSpace (β j))
include hβ

omit [IsKilling ℂ L] [FiniteDimensional ℂ L] in
include he in
/-- The trace form in the coordinates. -/
theorem trace_planeVector_mul_self (hinj : Function.Injective β)
    (hn : ∀ j, Matrix.trace (φ (e j) * φ (τ (e j))) = -(1 / 2)) (x : ι → ℝ) (z : Fin P → ℂ) :
    Matrix.trace (φ (planeVector b τ e (x, z)) * φ (planeVector b τ e (x, z))) =
      Matrix.trace (torusDir b φ x * torusDir b φ x) - ∑ j, (Complex.normSq (z j) : ℂ) := by
  have hmem : ∀ j, β j ∈ positiveRootSet b := fun j => hβ ▸ Set.mem_range_self j
  have hu : ∀ j, z j • e j ∈ b.weightSpace (β j) := fun j => Submodule.smul_mem _ _ (he j)
  have hτu : ∀ j, τ (z j • e j) ∈ b.weightSpace (-β j) := fun j => hF.conj_mem (hu j)
  have hT : ∀ j, Matrix.trace (φ ((2 * Real.pi * Complex.I : ℂ) • cartanVec b x) *
      φ (z j • e j + τ (z j • e j))) = 0 := fun j => by
    rw [map_add, mul_add, Matrix.trace_add, hF.trace_cartanVec_mul_eq_zero (hu j) (hmem j).2.1,
      hF.trace_cartanVec_mul_eq_zero (hτu j) (neg_ne_zero.2 (hmem j).2.1), add_zero]
  have hoff : ∀ j l, j ≠ l →
      Matrix.trace (φ (z j • e j + τ (z j • e j)) * φ (z l • e l + τ (z l • e l))) = 0 := by
    intro j l hjl
    have h1 : β j + β l ≠ 0 := add_ne_zero_of_mem_positiveRootSet (hmem j) (hmem l)
    have h2 : β j ≠ β l := hinj.ne hjl
    rw [map_add, map_add, add_mul, mul_add, mul_add, Matrix.trace_add, Matrix.trace_add,
      Matrix.trace_add, hF.trace_map_mul_eq_zero (hu j) (hu l) h1,
      hF.trace_map_mul_eq_zero (hu j) (hτu l) (by rwa [← sub_eq_add_neg, sub_ne_zero]),
      hF.trace_map_mul_eq_zero (hτu j) (hu l) (by rwa [neg_add_eq_sub, sub_ne_zero, ne_comm]),
      hF.trace_map_mul_eq_zero (hτu j) (hτu l) (by rwa [← neg_add, neg_ne_zero]), add_zero,
      add_zero]
  have hdiag : ∀ j, Matrix.trace (φ (z j • e j + τ (z j • e j)) *
      φ (z j • e j + τ (z j • e j))) = -(Complex.normSq (z j) : ℂ) := by
    intro j
    have h1 : β j + β j ≠ 0 := add_ne_zero_of_mem_positiveRootSet (hmem j) (hmem j)
    rw [map_add, add_mul, mul_add, mul_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
      hF.trace_map_mul_eq_zero (hu j) (hu j) h1,
      hF.trace_map_mul_eq_zero (hτu j) (hτu j) (by rwa [← neg_add, neg_ne_zero]),
      Matrix.trace_mul_comm (φ (τ _)), LinearMap.map_smulₛₗ τ, map_smul, map_smul, smul_mul_assoc,
      mul_smul_comm, smul_smul, Matrix.trace_smul, hn, smul_eq_mul, Complex.mul_conj]
    ring
  rw [planeVector_apply, map_add, map_sum, add_mul, mul_add, mul_add, Matrix.trace_add,
    Matrix.trace_add, Matrix.trace_add, Finset.mul_sum, Finset.sum_mul, Matrix.trace_sum,
    Finset.sum_eq_zero (fun j _ => hT j), Matrix.trace_sum,
    Finset.sum_eq_zero (fun j _ => (Matrix.trace_mul_comm _ _).trans (hT j)), add_zero, zero_add,
    ← torusDir, Finset.sum_mul, Matrix.trace_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, Matrix.trace_sum,
    Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun l _ hlj => hoff j l hlj.symm, hdiag]

omit [IsKilling ℂ L] [FiniteDimensional ℂ L] hβ in
include he in
/-- **A point of the torus turns the planes.** -/
theorem torusPoint_mul_planeVector (y x : ι → ℝ) (z : Fin P → ℂ) :
    torusPoint b φ y * φ (planeVector b τ e (x, z)) =
      φ (planeVector b τ e (x, fun j =>
        Complex.exp (2 * Real.pi * Complex.I * rootForm b (β j) y) * z j)) * torusPoint b φ y := by
  simp only [planeVector_apply, map_add, map_sum, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
  congr 1
  · rw [← torusDir, torusPoint]
    exact ((hF.commute_torusDir y x).exp_left).eq
  refine Finset.sum_congr rfl fun j _ => ?_
  have hu : z j • e j ∈ b.weightSpace (β j) := Submodule.smul_mem _ _ (he j)
  congr 1
  · rw [hF.torusPoint_mul_map hu y, mul_smul, map_smul φ (Complex.exp _), smul_mul_assoc]
  · rw [hF.torusPoint_mul_map (hF.conj_mem hu) y, mul_smul, LinearMap.map_smulₛₗ τ (Complex.exp _),
      map_smul φ ((starRingEnd ℂ) _), smul_mul_assoc]
    congr 1
    rw [← Complex.exp_conj, rootForm_neg, LinearMap.neg_apply]
    simp [map_ofNat]

include he in
/-- **The fixed points are the torus directions and the planes.** -/
theorem exists_planeVector_eq (hne : ∀ j, e j ≠ 0) {v : L} (hv : τ v = v) :
    ∃ w, planeVector b τ e w = v := by
  classical
  suffices h : ∀ u : L, u + τ u ∈ LinearMap.range (planeVector b τ e) by
    have h' := h ((2 : ℂ)⁻¹ • v)
    rw [LinearMap.map_smulₛₗ τ, hv, map_inv₀, map_ofNat, ← add_smul] at h'
    norm_num at h'
    obtain ⟨a, z, h'⟩ := h'
    exact ⟨(a, z), h'⟩
  have hpos : ∀ γ ∈ positiveRootSet b, ∀ u ∈ b.weightSpace γ,
      u + τ u ∈ LinearMap.range (planeVector b τ e) := by
    intro γ hγ u hu
    obtain ⟨j, rfl⟩ := hβ.symm ▸ hγ
    obtain ⟨c, rfl⟩ := b.exists_smul_eq_of_mem_weightSpace hγ.2.1 (he j) (hne j) hu
    refine ⟨(0, Pi.single j c), ?_⟩
    rw [planeVector_apply, map_zero, smul_zero, zero_add, Finset.sum_eq_single_of_mem j
      (Finset.mem_univ j) fun l _ hlj => by simp [hlj]]
    simp
  intro u
  have hu : u ∈ ⨆ γ, b.weightSpace γ := b.iSup_weightSpace ▸ Submodule.mem_top
  induction hu using Submodule.iSup_induction' with
  | mem γ u hu =>
    by_cases h0 : γ = 0
    · subst h0
      have hH : u ∈ Submodule.span ℂ (Set.range b.h) := by
        rw [← b.coe_cartan_eq_span, ← b.weightSpace_zero]
        exact hu
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hH
      refine ⟨(fun j => (c j).im / Real.pi, 0), ?_⟩
      rw [planeVector_apply]
      simp only [Pi.zero_apply, zero_smul, map_zero, add_zero, Finset.sum_const_zero, map_sum,
        LinearMap.map_smulₛₗ, hF.conj_h, smul_neg, cartanVec, LinearMap.coe_mk, AddHom.coe_mk,
        Finset.smul_sum, smul_smul, ← Finset.sum_add_distrib, ← sub_eq_add_neg, ← sub_smul]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      rw [Complex.sub_conj]
      push_cast
      field_simp
    by_cases hz : u = 0
    · exact hz ▸ by simp
    have hne' : b.weightSpace γ ≠ ⊥ := (Submodule.ne_bot_iff _).2 ⟨u, hu, hz⟩
    rcases b.nonneg_or_nonpos_of_weightSpace_ne_bot hne' with h | h
    · exact hpos γ ⟨h, h0, hne'⟩ u hu
    · have hτ := hF.conj_mem hu
      have hz' : τ u ≠ 0 := fun h1 => hz (hF.conj_injective (h1.trans (map_zero τ).symm))
      have h1 := hpos (-γ) ⟨neg_nonneg.2 h, neg_ne_zero.2 h0,
        (Submodule.ne_bot_iff _).2 ⟨τ u, hτ, hz'⟩⟩ (τ u) hτ
      rwa [hF.conj_conj, add_comm] at h1
  | zero => simp
  | add u u' _ _ h h' =>
    rw [map_add, add_add_add_comm]
    exact add_mem h h'

end Planes

omit [IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- **A multiplicative function on the group is one on the torus.** -/
theorem map_torusPoint_eq_one {M : Type*} [CommMonoid M] (χ : G →* M) (x : ι → ℝ) :
    χ ⟨torusPoint b φ x, hF.torusPoint_mem x⟩ = 1 := by
  classical
  let T : (ι → ℝ) → M := fun y => χ ⟨torusPoint b φ y, hF.torusPoint_mem y⟩
  have hadd : ∀ y z, T (y + z) = T y * T z := fun y z => by
    simp only [T, ← map_mul]
    exact congrArg χ (Subtype.ext (hF.torusPoint_add y z))
  have h0 : T 0 = 1 :=
    (congrArg χ (Subtype.ext torusPoint_zero)).trans (map_one χ)
  have hi : ∀ (i : ι) (s : ℝ), T (s • Pi.single i 1) = 1 := by
    intro i s
    set γ : ι → ℝ := Pi.single i 1
    have ht := hF.isSl2Triple_simple i
    have hw : b.e i ∈ b.weightSpace (Pi.single i 1) := b.e_mem_weightSpace i
    set w := (Complex.I / 2) • (b.e i + -τ (b.e i))
    have hW := (hF.mem_lieAlgebra (φ w)).2 ⟨w, hF.conj_rotationDir _, rfl⟩
    let u : G := ⟨exp (Real.pi • φ w), hW Real.pi⟩
    let u' : G := ⟨exp ((-Real.pi) • φ w), hW (-Real.pi)⟩
    have huu : χ u * χ u' = 1 := by
      rw [← map_mul, ← map_one χ]
      refine congrArg χ (Subtype.ext ?_)
      show exp (Real.pi • φ w) * exp ((-Real.pi) • φ w) = 1
      rw [neg_smul, exp_mul_exp_neg]
    have hrot : ∀ y, T (y - rootForm b (Pi.single i 1) y • γ) = T y := fun y => by
      have h : (⟨torusPoint b φ (y - rootForm b (Pi.single i 1) y • γ),
          hF.torusPoint_mem _⟩ : G) = u * ⟨torusPoint b φ y, hF.torusPoint_mem y⟩ * u' :=
        Subtype.ext <| by
          show _ = exp (Real.pi • φ w) * exp (torusDir b φ y) * exp ((-Real.pi) • φ w)
          rw [neg_smul, exp_conj, ← neg_smul, hF.rotation_torusDir hw ht]
          rfl
      simp only [T, h, map_mul]
      rw [mul_right_comm, huu, one_mul]
    have h2 : rootForm b (Pi.single i 1) γ = 2 := by
      have h := lie_cartanVec b hw γ
      rw [ht.lie_h_e_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_ofNat] at h
      have h3 : (rootForm b (Pi.single i 1) γ : ℂ) = ((2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_ofNat]
        exact (smul_left_injective ℂ ht.e_ne_zero h).symm
      exact Complex.ofReal_injective h3
    have h := hrot ((s / 2) • γ)
    rw [map_smul, h2, smul_eq_mul, show (s / 2) • γ - (s / 2 * 2) • γ = -((s / 2) • γ) by
      module] at h
    calc T (s • γ) = T ((s / 2) • γ) * T ((s / 2) • γ) := by
          rw [← hadd]; congr 1; module
      _ = T (-((s / 2) • γ)) * T ((s / 2) • γ) := by rw [h]
      _ = 1 := by rw [← hadd, neg_add_cancel, h0]
  have hx : x = ∑ i, x i • (Pi.single i 1 : ι → ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  show T x = 1
  rw [hx]
  refine Finset.sum_induction _ (fun y => T y = 1) (fun y z hy hz => ?_) h0 fun i _ => hi i (x i)
  rw [hadd, hy, hz, one_mul]

end IsCompactFrame

end LieStrata

end
