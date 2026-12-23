/-
The Berge parameter of torsion coefficients read in a linear lattice.
-/
import Canon.Lemmas.FloerLinks.Greene.ClassBridge
import Canon.Lemmas.FloerLinks.Greene.GluedLattice

/-!
# The Berge parameter of non-negative torsion coefficients

If the torsion coefficients of a linear lattice are not negative, one of them vanishes, as the
vector of ones is characteristic in the glued lattice `ℤ ^ (n+1)`.  If they fall on `[0, p/2]` like
those of a knot, the vector of norm `p` becomes a changemaker, and the class `a` of the glue is,
up to sign and inversion, a parameter of the Berge list.

## Main results

* `FloerLinks.Greene.exists_latticeTorsion_eq_zero`.
* `FloerLinks.Greene.exists_isBergeParameter_of_latticeTorsion`.
-/

namespace FloerLinks.Greene

open Matrix _root_.Greene

variable {l : List ℤ} {p : ℕ} {m t a u : ℤ} (hl : ∀ x ∈ l, (2 : ℤ) ≤ x) (hp : num l = p)
  (hp2 : 2 ≤ p) (hm : m ^ 2 + den l = p * t) (ha : m * a - 1 = p * u)
  (hT : ∀ i, 0 ≤ latticeTorsion l p m t i)

include hl hp hp2 hm ha hT in
/-- **A vanishing torsion coefficient.** -/
theorem exists_latticeTorsion_eq_zero : ∃ i, latticeTorsion l p m t i = 0 := by
  obtain ⟨σ, w, hσ, hgram, -, hg⟩ := exists_perp_embedding hl hp hm ha hp2 hT
  set c : Fin (l.length + 1) → ℤ := fun _ => 1
  -- the class of the vector of ones
  set s := c ⬝ᵥ σ
  have hev : Even (s + p) := by
    rw [← hσ, show s + σ ⬝ᵥ σ = ∑ j, (σ j + σ j * σ j) by
      simp [s, c, dotProduct, Finset.sum_add_distrib]]
    exact Finset.even_sum _ fun j _ => by
      simpa [mul_add, add_comm] using Int.even_mul_succ_self (σ j)
  obtain ⟨i, hi⟩ : ∃ i, s = p + 2 * i :=
    ⟨(s - p) / 2, by rw [Int.even_iff] at hev; omega⟩
  refine ⟨i, le_antisymm ?_ (hT i)⟩
  have hle := (hg i).2 ⟨c, fun _ => odd_one, by rw [← hi], rfl⟩
  have hdet : (Matrix.of fun j k => perpForm σ (w j) (w k)).det = σ ⬝ᵥ σ := by
    rw [hgram, det_chainMatrix, hσ, hp]
  rw [dotProduct_gram_inv_mulVec hdet (by rw [hσ]; omega) c, hσ] at hle
  rw [show c ⬝ᵥ c = (l.length : ℤ) + 1 by simp [c, dotProduct]] at hle
  rw [latticeTorsion, slopeShift]
  set r := i % (p : ℤ) with hr
  have h0 := Int.emod_nonneg i (show (p : ℤ) ≠ 0 by omega)
  have h1 := Int.emod_lt_of_pos i (show (0 : ℤ) < p by omega)
  have hrs : (2 * r - (p : ℤ)) ^ 2 ≤ s ^ 2 := by
    set k := i / (p : ℤ) + 1 with hk
    have hsr : s = 2 * r - p + 2 * p * k := by
      have := Int.emod_add_mul_ediv i (p : ℤ)
      linear_combination hi - 2 * this
    refine sq_le_sq.2 ?_
    rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
    · have : (p : ℤ) * k ≤ -p := by nlinarith
      rw [abs_of_neg (by nlinarith : s < 0), abs_le]
      constructor <;> nlinarith
    · simp [hsr, hk0]
    · have : (p : ℤ) ≤ p * k := by nlinarith
      rw [abs_of_nonneg (by nlinarith : 0 ≤ s), abs_le]
      constructor <;> nlinarith
  have hrs' : (2 * (r : ℚ) - p) ^ 2 / p ≤ (s : ℚ) ^ 2 / p :=
    div_le_div_of_nonneg_right (by exact_mod_cast hrs) (Nat.cast_nonneg p)
  push_cast at hle
  linarith

include hl hp hp2 hm ha hT in
/-- **The class is on the list.**  If the torsion coefficients are `V` on `[0, p/2]` for a
decreasing `V`, the class of the glue is a Berge parameter up to sign and inversion. -/
theorem exists_isBergeParameter_of_latticeTorsion {V : ℕ → ℕ} {g : ℕ} (hV : Antitone V)
    (hg : IsLeast {i | V i = 0} g)
    (hVT : ∀ i : ℕ, 2 * i ≤ p → latticeTorsion l p m t i = V i) :
    ∃ k : ℤ, IsBergeParameter p k ∧
      ((p : ℤ) ∣ k - a ∨ (p : ℤ) ∣ k + a ∨ (p : ℤ) ∣ k * a - 1 ∨ (p : ℤ) ∣ k * a + 1) := by
  classical
  obtain ⟨σ, w, hσ, hgram, hdvd, hgr⟩ := exists_perp_embedding hl hp hm ha hp2 hT
  have hdet : (Matrix.of fun i j => perpForm σ (w i) (w j)).det = σ ⬝ᵥ σ := by
    rw [hgram, det_chainMatrix, hσ, hp]
  have hw : ∀ i j, perpForm σ (w i) (w j) = chainMatrix l i j := fun i j => by
    rw [← hgram]; rfl
  have hd : ∀ i : ℕ, 2 * i ≤ p → IsGreatest {r : ℚ | ∃ c : Fin (l.length + 1) → ℤ,
      (∀ j, Odd (c j)) ∧ c ⬝ᵥ σ ≡ (p : ℤ) + 2 * i [ZMOD 2 * p] ∧
      r = ((l.length : ℚ) - restrictedSquare w c) / 4}
      (((2 * (i : ℚ) - p) ^ 2 / p - 1) / 4 - 2 * V i) := fun i hi => by
    convert hgr i using 1
    have h := hVT i hi
    rw [latticeTorsion, slopeShift_eq (by omega) (by omega)] at h
    push_cast at h
    linarith
  have hnorm : ∑ i, σ i ^ 2 = (p : ℤ) := hσ ▸ Finset.sum_congr rfl fun i _ => sq (σ i)
  have hshort : ∀ i : ℕ, 2 * i ≤ p →
      ((∃ c : Fin (l.length + 1) → ℤ, (∀ j, c j = 1 ∨ c j = -1) ∧
        ∑ j, c j * σ j ≡ (p : ℤ) + 2 * i [ZMOD 2 * p]) ↔ g ≤ i) := fun i hi =>
    (exists_short_iff_of_isLeast
      (isLeast_norm_of_isGreatest_shift hdet hσ (by omega) hi (hd i hi))).trans
      ⟨fun h => hg.2 h, fun h => Nat.le_zero.1 ((hV h).trans hg.1.le)⟩
  have hone : ∀ x ∈ Submodule.span ℤ (Set.range w), perpForm σ x x ≠ 1 := by
    set S := Submodule.span ℤ (Set.range w) with hS
    let v : Fin l.length → S := fun i => ⟨w i, Submodule.subset_span ⟨i, rfl⟩⟩
    have hv : Submodule.span ℤ (Set.range v) = ⊤ := by
      refine Submodule.map_injective_of_injective S.injective_subtype ?_
      rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp]
      exact hS.symm
    obtain ⟨e, he, -⟩ := LinearLatticeData.exists_isometry_of_chain
      (B := (perpForm σ).compl₁₂ S.subtype S.subtype) hl v hv fun i j => hw i j
    intro x hx h
    have h2 : (LinearLatticeData.ofString l).form (e ⟨x, hx⟩) (e ⟨x, hx⟩) = 1 := by
      rw [he]; exact h
    have hne : e ⟨x, hx⟩ ≠ 0 := fun h0 => by simp [h0] at h2
    have := LinearLatticeData.two_le_form_self hne
    omega
  have hchange : ∀ k : ℕ, k ≤ ∑ i, (σ i).natAbs →
      ∃ A : Finset (Fin (l.length + 1)), ∑ i ∈ A, (σ i).natAbs = k :=
    fun k hk => exists_subset_sum_natAbs_eq hnorm hshort hk
  obtain ⟨htop, -⟩ := exists_isChangemaker_of_correctionTerms hdet hone hσ (by omega) hV hg hd
  have hne := ne_zero_of_forall_ne_one (σ := σ) fun x => hone x (htop ▸ Submodule.mem_top)
  obtain ⟨f, hf, hcm, -⟩ := exists_dotProduct_equiv_isChangemaker hne hchange
  obtain ⟨A, hA⟩ := hchange 1 ((Nat.one_le_iff_ne_zero.2 (by simpa using hne 0)).trans
    (Finset.single_le_sum (f := fun i => (σ i).natAbs) (fun i _ => Nat.zero_le _)
      (Finset.mem_univ 0)))
  obtain ⟨i₀, hi₀, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show ∑ i ∈ A, (σ i).natAbs ≠ 0 by omega)
  have h₀ : σ i₀ = 1 ∨ σ i₀ = -1 := by
    have := hA ▸ Finset.single_le_sum (f := fun i => (σ i).natAbs) (fun i _ => Nat.zero_le _) hi₀
    have := hne i₀
    omega
  obtain ⟨k, hk, hcase⟩ := exists_isBergeParameter_of_chain_map f hf hcm hl w htop hw h₀
  rw [hp] at hk hcase
  refine ⟨k, hk, ?_⟩
  obtain ⟨c, hc⟩ := hdvd i₀
  rw [← homologyClass] at hc
  set X := homologyClass l.get (fun i => (w i : Fin (l.length + 1) → ℤ)) i₀
  have hν := mul_gluedNorm (l := l) hm ha
  -- the class read in the lattice is the class of the glue up to sign
  obtain ⟨d, hd'⟩ : (p : ℤ) ∣ X + σ i₀ * a :=
    ⟨gluedNorm p t a u * X + a * c, by linear_combination a * hc - X * hν⟩
  rcases h₀ with hs | hs <;> rw [hs] at hd' <;>
    rcases hcase with ⟨e, he⟩ | ⟨e, he⟩ | ⟨e, he⟩ | ⟨e, he⟩
  · exact Or.inr (Or.inl ⟨e + d, by linear_combination he + hd'⟩)
  · exact Or.inl ⟨e - d, by linear_combination he - hd'⟩
  · exact Or.inr (Or.inr (Or.inr ⟨k * d - e, by linear_combination k * hd' - he⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨k * d - e, by linear_combination k * hd' - he⟩))
  · exact Or.inl ⟨e + d, by linear_combination he + hd'⟩
  · exact Or.inr (Or.inl ⟨e - d, by linear_combination he - hd'⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨e - k * d, by linear_combination he - k * hd'⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨e - k * d, by linear_combination he - k * hd'⟩))

end FloerLinks.Greene
