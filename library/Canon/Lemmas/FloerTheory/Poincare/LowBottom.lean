/-
A low bottom from a chain map given by coefficients of degrees that are bounded above.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.Step.BlockMap
import Canon.Lemmas.FloerTheory.Poincare.LowImage

/-!
# Low bottoms from chain maps of bounded degree

The map of a negative definite cobordism is a sum over infinitely many structures, with degrees
that tend to minus infinity, so it need not be defined on the infinity complex.  Its terms of
degree at least a given number are defined there, and form a chain map when the differentials
lower the degree by one.  Below the least difference of degrees of two generators such a cut
leaves the multiplicity zero alone, so it has the hat cone of the whole map.

## Main definitions

* `FloerTheory.Poincare.degreeCut q q' e φ`: the coefficients of degree at least `e`.

## Main results

* `FloerTheory.Poincare.exists_blockBottom_le_of_convolve`: a low bottom over a field, from a map
  that commutes with the differentials as coefficients.
* `FloerTheory.Poincare.exists_blockBottom_le_int_of_convolve`: the same over the integers.
-/

open HeegaardFloer FloerAnalysis FloerAnalysis.FlavourLevels Set

noncomputable section

namespace FloerTheory.Poincare

variable {R : Type*} [CommRing R] {G G' ι ι' : Type*} {q : G → ℚ} {q' : G' → ℚ} {e : ℚ}
  {c : G → G → ℤ → R} {c' : G' → G' → ℤ → R} {φ : G → G' → ℤ → R}

open Classical in
/-- The coefficients of degree at least `e`, that of `[x, i] ↦ [y, i - n]` being
`q' y - q x - 2 n`. -/
def degreeCut (q : G → ℚ) (q' : G' → ℚ) (e : ℚ) (φ : G → G' → ℤ → R) (x : G) (y : G') (n : ℤ) :
    R :=
  if e ≤ q' y - q x - 2 * n then φ x y n else 0

/-- The cut has no negative multiplicities. -/
theorem degreeCut_neg (hφ : ∀ x y n, n < 0 → φ x y n = 0) :
    ∀ x y n, n < 0 → degreeCut q q' e φ x y n = 0 :=
  fun x y n hn => by rw [degreeCut, hφ x y n hn, ite_self]

/-- A term of the cut is a term of the map. -/
theorem ne_zero_of_degreeCut {x : G} {y : G'} {n : ℤ} (h : degreeCut q q' e φ x y n ≠ 0) :
    φ x y n ≠ 0 := fun h0 => h (by rw [degreeCut, h0, ite_self])

/-- The cut has finitely many multiplicities between two generators. -/
theorem finite_degreeCut (hφ : ∀ x y n, n < 0 → φ x y n = 0) (x : G) (y : G') :
    {n | degreeCut q q' e φ x y n ≠ 0}.Finite := by
  refine (Set.finite_Icc (0 : ℤ) ⌊(q' y - q x - e) / 2⌋).subset fun n hn => ⟨?_, ?_⟩
  · by_contra h
    exact hn (degreeCut_neg hφ x y n (not_le.1 h))
  · refine Int.le_floor.2 ?_
    by_contra h
    refine hn (if_neg ?_)
    linarith

/-- On the multiplicity zero a low cut is the whole map. -/
theorem degreeCut_zero (he : ∀ x y, e ≤ q' y - q x) (x : G) (y : G') :
    degreeCut q q' e φ x y 0 = φ x y 0 :=
  if_pos (by simpa using he x y)

/-- **A cut of a chain map is a chain map** of the infinity complexes. -/
theorem levelMap_degreeCut_comm [Finite G] [Finite G']
    (hc : ∀ x y n, n < 0 → c x y n = 0) (hc' : ∀ x y n, n < 0 → c' x y n = 0)
    (hφ : ∀ x y n, n < 0 → φ x y n = 0) (hq : ∀ x y n, c x y n ≠ 0 → q y = q x - 1 + 2 * n)
    (hq' : ∀ x y n, c' x y n ≠ 0 → q' y = q' x - 1 + 2 * n)
    (h : convolve c φ = convolve φ c') (v : G × Flavour.infinity.levels →₀ R) :
    levelMap c' Flavour.infinity.levels
        (levelMap (degreeCut q q' e φ) Flavour.infinity.levels v) =
      levelMap (degreeCut q q' e φ) Flavour.infinity.levels
        (levelMap c Flavour.infinity.levels v) := by
  classical
  have := ordConnected_levels Flavour.infinity
  have key : ∀ (x : G) (z : G') (n : ℤ), (e ≤ q' z - q x - 2 * n + 1 →
      convolve c (degreeCut q q' e φ) x z n = convolve c φ x z n ∧
      convolve (degreeCut q q' e φ) c' x z n = convolve φ c' x z n) ∧
      (¬ e ≤ q' z - q x - 2 * n + 1 → convolve c (degreeCut q q' e φ) x z n = 0 ∧
        convolve (degreeCut q q' e φ) c' x z n = 0) := by
    intro x z n
    have h₁ : ∀ (y : G) (k : ℤ), c x y k * degreeCut q q' e φ y z (n - k) =
        if e ≤ q' z - q x - 2 * n + 1 then c x y k * φ y z (n - k) else 0 := fun y k => by
      by_cases h0 : c x y k = 0
      · simp [h0]
      · have : q' z - q y - 2 * ((n - k : ℤ) : ℚ) = q' z - q x - 2 * n + 1 := by
          rw [hq x y k h0]; push_cast; ring
        rw [degreeCut, this, mul_ite, mul_zero]
    have h₂ : ∀ y k, degreeCut q q' e φ x y k * c' y z (n - k) =
        if e ≤ q' z - q x - 2 * n + 1 then φ x y k * c' y z (n - k) else 0 := fun y k => by
      by_cases h0 : c' y z (n - k) = 0
      · simp [h0]
      · have : q' y - q x - 2 * (k : ℚ) = q' z - q x - 2 * n + 1 := by
          rw [hq' y z _ h0]; push_cast; ring
        rw [degreeCut, this, ite_mul, zero_mul]
    simp only [convolve, h₁, h₂]
    refine ⟨fun he => ?_, fun he => ?_⟩ <;> simp [he]
  have e₁ : convolve c (degreeCut q q' e φ) = convolve (degreeCut q q' e φ) c' := by
    funext x z n
    by_cases he : e ≤ q' z - q x - 2 * n + 1
    · rw [((key x z n).1 he).1, ((key x z n).1 he).2, h]
    · rw [((key x z n).2 he).1, ((key x z n).2 he).2]
  have f₁ : ∀ x y, {n | c x y n ≠ 0}.Finite := fun x y => Set.Subsingleton.finite fun n hn m hm =>
    by exact_mod_cast (show (n : ℚ) = m by linarith [hq x y n hn, hq x y m hm])
  have f₂ : ∀ x y, {n | c' x y n ≠ 0}.Finite := fun x y => Set.Subsingleton.finite fun n hn m hm =>
    by exact_mod_cast (show (n : ℚ) = m by linarith [hq' x y n hn, hq' x y m hm])
  have f₃ := finite_degreeCut (q := q) (q' := q') (e := e) hφ
  have s₁ := isSummable_of_finite f₁ Flavour.infinity.levels
  have s₂ := isSummable_of_finite f₂ Flavour.infinity.levels
  have s₃ := isSummable_of_finite f₃ Flavour.infinity.levels
  have h₁ := levelMap_comp (degreeCut_neg hφ) hc' s₃ s₂ (isSummable_of_finite
    (fun x z => NegativeDefinite.finite_convolve x z (f₃ x) fun y => f₂ y z) _)
  have h₂ := levelMap_comp hc (degreeCut_neg hφ) s₁ s₃ (isSummable_of_finite
    (fun x z => NegativeDefinite.finite_convolve x z (f₁ x) fun y => f₃ y z) _)
  exact LinearMap.congr_fun
    (h₁.trans ((congrArg (fun k => levelMap k _) e₁.symm).trans h₂.symm)) v

/-- On hat a map is given by its multiplicity zero. -/
theorem levelMap_hat_congr {H H' : Type*} {a b : H → H' → ℤ → R} (h : ∀ x y, a x y 0 = b x y 0) :
    levelMap a Flavour.hat.levels = levelMap b Flavour.hat.levels := by
  refine Finsupp.lhom_ext fun ⟨x, i⟩ r => ?_
  have hi : ∀ k : Flavour.hat.levels, (i : ℤ) - k = 0 := fun k => by
    have h₁ : (i : ℤ) = 0 := i.2
    have h₂ : (k : ℤ) = 0 := k.2
    rw [h₁, h₂, sub_zero]
  simp only [levelMap, Finsupp.linearCombination_single, hi, h]

section Field

variable {K : Type*} [Field K] [Finite G] [Finite G'] {c : G → G → ℤ → K} {c' : G' → G' → ℤ → K}
  {φ : G → G' → ℤ → K} {σ : G → ι} {σ' : G' → ι'} [Fintype ι] [Fintype ι']

/-- **A low bottom from a chain map of bounded degree**, over a field. -/
theorem exists_blockBottom_le_of_convolve (hc : ∀ x y n, n < 0 → c x y n = 0)
    (hc' : ∀ x y n, n < 0 → c' x y n = 0) (hφ : ∀ x y n, n < 0 → φ x y n = 0)
    (hsq : ∀ v, levelMap c Flavour.plus.levels (levelMap c Flavour.plus.levels v) = 0)
    (hsq' : ∀ v, levelMap c' Flavour.plus.levels (levelMap c' Flavour.plus.levels v) = 0)
    (hchain : convolve c φ = convolve φ c')
    (hσ : ∀ x y n, c x y n ≠ 0 → σ x = σ y) (hσ' : ∀ x y n, c' x y n ≠ 0 → σ' x = σ' y)
    {d : ι → ℚ} {d' : ι' → ℚ} (h : ∀ b, IsBlockBottom c σ q b (d b))
    (h' : ∀ b, IsBlockBottom c' σ' q' b (d' b)) {E r : ℚ} (hE : ∀ b, d b ≤ E)
    (hdeg : ∀ x y n, φ x y n ≠ 0 → q' y ≤ q x + r + 2 * n)
    {n : ℕ} (hn : HasHatRankLE (coneCoeff c c' φ) n) (hι : n < Fintype.card ι) :
    ∃ b, d' b ≤ E + r := by
  obtain ⟨e, he⟩ : ∃ e : ℚ, ∀ x y, e ≤ q' y - q x := by
    obtain ⟨e, he⟩ := (Set.finite_range fun p : G × G' => q' p.2 - q p.1).bddBelow
    exact ⟨e, fun x y => he ⟨(x, y), rfl⟩⟩
  refine exists_blockBottom_le hc hc' (degreeCut_neg hφ) hsq hsq'
    (isSummable_of_finite (finite_degreeCut hφ) _)
    (levelMap_degreeCut_comm (e := e) hc hc' hφ (degree_eq_of_isBlockBottom hσ h)
      (degree_eq_of_isBlockBottom hσ' h') hchain)
    hσ hσ' h h' hE (fun x y k hk => hdeg x y k (ne_zero_of_degreeCut hk)) ?_ hι
  have : levelMap (coneCoeff c c' (degreeCut q q' e φ)) Flavour.hat.levels =
      levelMap (coneCoeff c c' φ) Flavour.hat.levels :=
    levelMap_hat_congr (by rintro (x | x) (y | y) <;> simp [coneCoeff, degreeCut_zero he])
  unfold HasHatRankLE
  rw [this]
  exact hn

end Field

variable [Finite G] [Finite G'] {c : G → G → ℤ → ℤ} {c' : G' → G' → ℤ → ℤ}
  {φ : G → G' → ℤ → ℤ} {σ : G → ι} {σ' : G' → ι'} [Fintype ι] [Fintype ι']

/-- **A low bottom from a chain map of bounded degree**, over the integers. -/
theorem exists_blockBottom_le_int_of_convolve (hc : ∀ x y n, n < 0 → c x y n = 0)
    (hc' : ∀ x y n, n < 0 → c' x y n = 0) (hφ : ∀ x y n, n < 0 → φ x y n = 0)
    (hsq : ∀ v, levelMap c Flavour.plus.levels (levelMap c Flavour.plus.levels v) = 0)
    (hsq' : ∀ v, levelMap c' Flavour.plus.levels (levelMap c' Flavour.plus.levels v) = 0)
    (hchain : convolve c φ = convolve φ c')
    (hσ : ∀ x y n, c x y n ≠ 0 → σ x = σ y) (hσ' : ∀ x y n, c' x y n ≠ 0 → σ' x = σ' y)
    {d : ι → ℚ} {d' : ι' → ℚ} (h : ∀ b, IsBlockBottom c σ q b (d b))
    (h' : ∀ b, IsBlockBottom c' σ' q' b (d' b)) {E r : ℚ} (hE : ∀ b, d b ≤ E)
    (hdeg : ∀ x y n, φ x y n ≠ 0 → q' y ≤ q x + r + 2 * n)
    {n : ℕ} (hn : HasHatRankLE (castCoeff (ZMod 2) (coneCoeff c c' φ)) n)
    (hι : n < Fintype.card ι) : ∃ b, d' b ≤ E + r := by
  obtain ⟨e, he⟩ : ∃ e : ℚ, ∀ x y, e ≤ q' y - q x := by
    obtain ⟨e, he⟩ := (Set.finite_range fun p : G × G' => q' p.2 - q p.1).bddBelow
    exact ⟨e, fun x y => he ⟨(x, y), rfl⟩⟩
  refine exists_blockBottom_le_int hc hc' (degreeCut_neg hφ) hsq hsq'
    (isSummable_of_finite (finite_degreeCut hφ) _)
    (levelMap_degreeCut_comm (e := e) hc hc' hφ (degree_eq_of_isBlockBottom hσ h)
      (degree_eq_of_isBlockBottom hσ' h') hchain)
    hσ hσ' h h' hE (fun x y k hk => hdeg x y k (ne_zero_of_degreeCut hk)) ?_ hι
  have : levelMap (castCoeff (ZMod 2) (coneCoeff c c' (degreeCut q q' e φ))) Flavour.hat.levels =
      levelMap (castCoeff (ZMod 2) (coneCoeff c c' φ)) Flavour.hat.levels :=
    levelMap_hat_congr
      (by rintro (x | x) (y | y) <;> simp [castCoeff, coneCoeff, degreeCut_zero he])
  unfold HasHatRankLE
  rw [this]
  exact hn

end FloerTheory.Poincare

end
