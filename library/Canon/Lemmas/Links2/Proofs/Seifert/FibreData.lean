/-
The class of a flat connection on a manifold with Seifert blocks and the labels of its holonomy.
-/
import Canon.Lemmas.Gauge.SeifertLeadingTerm.FibreData
import Canon.Published2.Seifert.FlatConnections

/-!
# The fibre data of a flat connection

The proofs say that an `SU(2)` connection on a manifold with Seifert blocks has the class `(m, v)`
when its holonomy along the fibres is `(-1) ^ m` and the holonomy around the `k`-th end has the half
trace `cos (π v k q k / p k)`.  The official version labels representations in `SU(2)` by pairs
`(m, ℓ)` with the half traces `cos (π (p k - ℓ k) / p k)`.  Each class has exactly one label with
`ℓ k ≤ p k`, and a connection has the class exactly when its holonomies have the sign and the half
traces of the label.

## Main definitions and results

* `Published2.Links.Seifert.IsLabelOf`: the label of a class.
* `Published2.Links.Seifert.existsUnique_isLabelOf`: each class has exactly one label.
* `Published2.Links.Seifert.hasFibreData_iff`: the two conditions on a connection agree.
-/

open Real Manifold3.SeifertBlocks Published2.Seifert
open scoped Manifold ContDiff Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

namespace Published2.Links.Seifert

/-- The label `c = (m', ℓ)` **belongs to the class** `d = (m, v)` for the multiplicities `p` and the
numbers `q`: `m' = m` modulo `2`, and `p k - ℓ k` is `v k q k` or `-v k q k` modulo `2 p k`. -/
structure IsLabelOf (p : Fin 3 → ℕ) (q : Fin 3 → ℤ) (d : ℕ × (Fin 3 → ℕ))
    (c : Fin 2 × (Fin 3 → ℕ)) : Prop where
  /-- The signs of the fibre agree. -/
  fst_eq : (c.1 : ℕ) = d.1 % 2
  /-- The angles at the exceptional fibres agree up to the sign. -/
  snd_eq : ∀ k, (p k - c.2 k : ℤ) ≡ d.2 k * q k [ZMOD 2 * p k] ∨
    (p k - c.2 k : ℤ) ≡ -(d.2 k * q k) [ZMOD 2 * p k]

variable {p : Fin 3 → ℕ} {q : Fin 3 → ℤ} {d : ℕ × (Fin 3 → ℕ)} {c : Fin 2 × (Fin 3 → ℕ)}

/-- The half traces of a class and of its label are equal. -/
theorem IsLabelOf.halfTrace_eq (h : IsLabelOf p q d c) (k : Fin 3) :
    Gauge.SeifertLeadingTerm.halfTrace p q d.2 k = cos (π * (p k - c.2 k) / p k) := by
  rw [Gauge.SeifertLeadingTerm.halfTrace]
  rcases eq_or_ne (p k : ℝ) 0 with hp | hp
  · rw [hp, div_zero, div_zero]
  have key : ∀ x : ℤ, (p k - c.2 k : ℤ) ≡ x [ZMOD 2 * p k] →
      cos (π * (p k - c.2 k) / p k) = cos (π * x / p k) := fun x hx => by
    obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.1 hx.symm
    have ht' : (p k - c.2 k : ℝ) = x + 2 * p k * t := by exact_mod_cast eq_add_of_sub_eq' ht
    rw [ht', ← cos_add_int_mul_two_pi (π * x / p k) t]
    congr 1
    field_simp
  rcases h.snd_eq k with h | h <;> rw [key _ h]
  · push_cast
    rw [mul_assoc]
  · rw [← cos_neg]
    congr 1
    push_cast
    ring

/-- Two numbers between `0` and `p` that agree modulo `2 p` up to the sign are equal. -/
private theorem eq_of_modEq {p r r' : ℤ} (hp : 0 < p) (h0 : 0 ≤ r) (h1 : r ≤ p) (h0' : 0 ≤ r')
    (h1' : r' ≤ p) (h : r ≡ r' [ZMOD 2 * p] ∨ r ≡ -r' [ZMOD 2 * p]) : r = r' := by
  rcases h with h | h
  · rwa [Int.ModEq, Int.emod_eq_of_lt h0 (by linarith), Int.emod_eq_of_lt h0' (by linarith)] at h
  · obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.1 h
    have h2 : -2 < t := by nlinarith
    have h3 : t ≤ 0 := by nlinarith
    obtain rfl | rfl : t = 0 ∨ t = -1 := by omega
    · linarith
    · linarith

/-- Every number agrees with one between `0` and `p` modulo `2 p` up to the sign. -/
private theorem exists_modEq {p : ℕ} (hp : 0 < p) (x : ℤ) : ∃ l : ℕ, l ≤ p ∧
    ((p - l : ℤ) ≡ x [ZMOD 2 * p] ∨ (p - l : ℤ) ≡ -x [ZMOD 2 * p]) := by
  have h0 := Int.emod_nonneg x (b := 2 * p) (by positivity)
  have h1 := Int.emod_lt_of_pos x (b := 2 * p) (by positivity)
  rcases le_or_gt (x % (2 * p)) p with h | h
  · refine ⟨(p - x % (2 * p)).toNat, by omega, .inl ?_⟩
    rw [Int.toNat_of_nonneg (by omega), sub_sub_cancel]
    exact Int.mod_modEq x _
  · refine ⟨(x % (2 * p) - p).toNat, by omega, .inr ?_⟩
    rw [Int.toNat_of_nonneg (by omega),
      show (p - (x % (2 * p) - p) : ℤ) = 2 * p - x % (2 * p) by ring]
    exact ((Int.ModEq.refl (2 * p : ℤ)).sub (Int.mod_modEq x _)).trans (by simp [Int.ModEq])

/-- Each class has exactly one label whose numbers are at most the multiplicities. -/
theorem existsUnique_isLabelOf (hp : ∀ k, 0 < p k) (q : Fin 3 → ℤ) (d : ℕ × (Fin 3 → ℕ)) :
    ∃! c, IsLabelOf p q d c ∧ ∀ k, c.2 k ≤ p k := by
  choose l hl hl' using fun k => exists_modEq (hp k) (d.2 k * q k)
  refine ⟨(⟨d.1 % 2, Nat.mod_lt _ two_pos⟩, l), ⟨⟨rfl, hl'⟩, hl⟩, fun c hc => ?_⟩
  refine Prod.ext (Fin.ext hc.1.fst_eq) (funext fun k => ?_)
  have h1 := hc.2 k
  have h2 := hl k
  suffices h : (p k - c.2 k : ℤ) = p k - l k by
    show c.2 k = l k
    omega
  refine eq_of_modEq (Int.natCast_pos.2 (hp k)) (by omega) (by omega) (by omega) (by omega) ?_
  rcases hc.1.snd_eq k with h | h <;> rcases hl' k with h' | h'
  · exact .inl (h.trans h'.symm)
  · exact .inr (h.trans (by simpa using h'.neg.symm))
  · exact .inr (h.trans h'.neg.symm)
  · exact .inl (h.trans h'.symm)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}

/-- **The class of a connection.**  A connection on a manifold with Seifert blocks has the class `d`
in the sense of the proofs exactly when its holonomies around the three ends and along the fibres
have the half traces and the sign of the official label that belongs to `d`. -/
theorem hasFibreData_iff (B : Manifold3.SeifertBlocks o α β a b)
    (A : Gauge.Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ))
    (h : IsLabelOf (fun k => (β k).toNat) (fun k => -α k) d c) :
    B.HasFibreData A d ↔ ∃ τ : PathTransport M (Matrix.specialUnitaryGroup (Fin 2) ℂ),
      Gauge.IsTransport A τ ∧ ∀ (z : ℂ) (hz : z ∈ domain),
        (τ.toFun (B.fibreLoop hz)).1 = (-1) ^ (c.1 : ℕ) ∧
          ∀ k, (τ.toFun (B.ringLoop k)).1.trace =
            2 * cos (π * ((β k).toNat - c.2 k) / (β k).toNat) := by
  have h1 : ((-1) ^ (c.1 : ℕ) : Matrix (Fin 2) (Fin 2) ℂ) = (-1) ^ d.1 := by
    rw [h.fst_eq]
    exact (neg_one_pow_eq_pow_mod_two _).symm
  refine exists_congr fun τ => and_congr_right fun _ => ?_
  simp only [h1, h.halfTrace_eq, Complex.ofReal_mul, Complex.ofReal_ofNat]
  exact ⟨fun hτ z hz => ⟨hτ.1 z hz, hτ.2⟩,
    fun hτ => ⟨fun z hz => (hτ z hz).1, (hτ _ (ring_mem_domain 0 0 0)).2⟩⟩

end Published2.Links.Seifert
