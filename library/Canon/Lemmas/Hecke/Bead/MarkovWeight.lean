import Canon.Lemmas.Hecke.Bead.Radical

/-!
# The Markov trace with the weight of the path model

A Markov functional on the union of the tower has the weight that it takes on the first
idempotent generator, so exactly one Markov functional has the weight
`η = (q - q ^ k) / ((1 + q) (1 - q ^ k))` at `q = exp (2 π i / l)`.

## Main results

* `HeckeAlgebraB.IsMarkovTrace.apply_mul_idem`: the weight is the value on the first idempotent.
* `HeckeAlgebraB.Bead.existsUnique_markovTrace`: existence and uniqueness.
-/

namespace HeckeAlgebraB

/-- The weight of a Markov functional is its value on the first idempotent generator. -/
theorem IsMarkovTrace.apply_mul_idem {F : Type*} [Field F] {q w : F}
    {Tr : Limit F (q - 1) q →ₗ[F] F} (h : IsMarkovTrace q Tr)
    (hw : Tr (toLimit (q - 1) q 2 (idem q 0)) = w) (n : ℕ)
    (x : HeckeAlgebraB F (q - 1) q (n + 1)) :
    Tr (toLimit (q - 1) q (n + 1) x * toLimit (q - 1) q (n + 2) (idem q (Fin.last n))) =
      w * Tr (toLimit (q - 1) q (n + 1) x) := by
  obtain ⟨h1, -, e, he⟩ := h
  have h0 := he 0 1
  rw [map_one, one_mul, h1, mul_one] at h0
  rw [he n x, ← hw, ← h0]
  rfl

/-- For `q ≠ -1` the generators give idempotents. -/
theorem idem_mul_idem_self {F : Type*} [Field F] {q : F} (hq : 1 + q ≠ 0) {n : ℕ}
    (i : Fin (n - 1)) : idem q i * idem q i = idem q i := by
  simp only [idem, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul,
    mul_one, T_mul_self, Algebra.algebraMap_eq_smul_one]
  match_scalars <;> field_simp <;> ring

namespace Bead

variable {l k : ℕ} [NeZero l]

/-- The star of a generator is its inverse. -/
theorem conjStar_T_inverse (hl : 3 ≤ l) {n : ℕ} (i : Fin (n - 1)) :
    conjStar hl n (T (root l - 1) (root l) i) * T (root l - 1) (root l) i = 1 ∧
      T (root l - 1) (root l) i * conjStar hl n (T (root l - 1) (root l) i) = 1 := by
  simp only [conjStar, starAnti_T]
  have h := starGen_mul_T (root l) (one_add_root_ne_zero hl) root_mul_conj i
  refine ⟨h, ?_⟩
  rwa [show T (root l - 1) (root l) i * starGen (root l) i =
      starGen (root l) i * T (root l - 1) (root l) i by
    simp [starGen, mul_add, add_mul]]

/-- The parameter `η` of the path model. -/
noncomputable abbrev weightEta (l k : ℕ) [NeZero l] : ℂ :=
  (root l - root l ^ k) / ((1 + root l) * (1 - root l ^ k))

/-- **There is exactly one Markov functional with the weight `η`.** -/
theorem existsUnique_markovTrace (hl : 3 ≤ l) (hk : 1 ≤ k) (hkl : k < l) :
    ∃! Tr : Limit ℂ (root l - 1) (root l) →ₗ[ℂ] ℂ,
      IsMarkovTrace (root l) Tr ∧
        Tr (toLimit _ _ 2 (idem (root l) 0)) = weightEta l k := by
  obtain ⟨Tr, h1, h2, h3⟩ := exists_limit_trace (root l - 1) (root l) (markovParam l k)
  have hq := one_add_root_ne_zero hl
  have hη : ∀ (n : ℕ) (x : HeckeAlgebraB ℂ (root l - 1) (root l) (n + 1)),
      Tr (toLimit _ _ (n + 1) x * toLimit _ _ (n + 2) (idem (root l) (Fin.last n))) =
        weightEta l k * Tr (toLimit _ _ (n + 1) x) := by
    intro n x
    rw [idem, map_smul, map_sub, map_smul, map_one, mul_smul_comm, mul_sub, mul_smul_comm,
      mul_one, map_smul, map_sub, map_smul, smul_eq_mul, smul_eq_mul, h3 n x,
      markovParam_eq hl hk hkl, inv_mul_eq_iff_eq_mul₀ hq]
    ring
  have hw : Tr (toLimit _ _ 2 (idem (root l) 0)) = weightEta l k := by
    have h0 := hη 0 1
    rw [map_one, one_mul, h1, mul_one] at h0
    exact h0
  refine ⟨Tr, ⟨⟨h1, h2, weightEta l k, hη⟩, hw⟩, fun Tr' ⟨h', hw'⟩ => ?_⟩
  refine LinearMap.ext fun y => ?_
  obtain ⟨m, x, rfl⟩ := exists_toLimit_eq _ _ y
  rw [trace_eq_of_markov hl hk hkl h'.1 h'.2.1 (h'.apply_mul_idem hw'),
    trace_eq_of_markov hl hk hkl h1 h2 hη]

end Bead

end HeckeAlgebraB
