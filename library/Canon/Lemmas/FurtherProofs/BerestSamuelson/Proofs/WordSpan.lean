/-
Cuffs and circles round two feet span the skein module above the plane of a plat.
-/
import Canon.Lemmas.FurtherProofs.BerestSamuelson.Proofs.UpperFamilies

/-!
# The span of the skein module above the plane of a plat

The space above the plane off the two caps is a handlebody of genus two. Its skein module is
generated from the empty link by two small loops of the plane round the feet of the caps and a loop
round two feet. These loops add a cuff or a circle round two feet to a word, so the words span.

## Main results

* `Canon.PlatModel.isLinkIn_wordSet`: words are links.
* `Canon.PlatModel.span_wordSet`: words span the skein module above the plane.
* `Canon.PlatModel.span_spaceClass`: links of the upper region span the skein module of the
  complement of a plat.
-/

open scoped Manifold ContDiff
open Set Function Real MulOpposite

noncomputable section

namespace Canon.PlatModel

open Canon.Skein
open Canon.Skein.FourPuncturedSphere (holeLoop pairLoop puncture ellipsePoint)

variable {R : Type*} [CommRing R] {A : Rˣ} {V : FramedLink (𝓡 3) upperHandlebody} {m n k : ℕ}

/-- The points of a word lie on circles round the caps or round two feet. -/
theorem exists_proj_eq {v : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hv : v ∈ wordSet m n k) :
    (∃ (y : ℝ) (i : ℕ) (t : ℝ), (y = -1 ∧ i < m ∨ y = 1 ∧ i < n) ∧
      v.proj = straighten (ringPoint y (1 / 2 + 1 / (i + 2)) 1 (1 / 50) t)) ∨
    ∃ (i : ℕ) (t : ℝ), i < k ∧ v.proj =
      !₂[1 + 8 / 5 * cos (2 * π * t), 8 / 5 * sin (2 * π * t), 1 / 8 + 1 / (16 * (i + 1))] := by
  simp only [wordSet, mem_union, mem_iUnion, Finset.mem_range, exists_prop, ← tiltedCuff_one] at hv
  rcases hv with (⟨i, hi, t, rfl⟩ | ⟨i, hi, t, rfl⟩) | ⟨i, hi, t, rfl⟩
  · exact .inl ⟨-1, i, t, .inl ⟨rfl, hi⟩, rfl⟩
  · exact .inl ⟨1, i, t, .inr ⟨rfl, hi⟩, rfl⟩
  · exact .inr ⟨i, t, hi, rfl⟩

/-- The angles of the cuffs of a word. -/
theorem cuffAngle_mem (i : ℕ) : (1 / 2 + 1 / (i + 2) : ℝ) ∈ Ioc (1 / 2) 1 :=
  ⟨by linarith [show (0 : ℝ) < 1 / (i + 2) by positivity], by
    have : (1 / (i + 2) : ℝ) ≤ 1 / 2 :=
      one_div_le_one_div_of_le two_pos (by linarith [i.cast_nonneg (α := ℝ)])
    linarith⟩

/-- The heights of the circles round two feet of a word. -/
theorem feetHeight_mem (i : ℕ) : (1 / 8 + 1 / (16 * (i + 1)) : ℝ) ∈ Ioc (1 / 8) (3 / 16) := by
  have h : (1 / (16 * (i + 1)) : ℝ) ≤ 1 / 16 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [i.cast_nonneg (α := ℝ)])
  exact ⟨by linarith [show (0 : ℝ) < 1 / (16 * (i + 1)) by positivity], by linarith⟩

/-- The heights of a word with `k` circles round two feet. -/
theorem lt_height_of_mem_wordSet {v : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hv : v ∈ wordSet m n k) : 1 / 8 + 1 / (16 * (k + 1)) < v.proj 2 := by
  rcases exists_proj_eq hv with ⟨y, i, t, -, h⟩ | ⟨i, t, hi, h⟩ <;> rw [h]
  · have hi := cuffAngle_mem i
    have hs := mul_le_sin (x := 1 / 2 + 1 / (i + 2)) (by linarith [hi.1])
      (by linarith [hi.2, pi_gt_three])
    have hk : (1 / (16 * (k + 1)) : ℝ) ≤ 1 / 16 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [k.cast_nonneg (α := ℝ)])
    rw [div_mul_eq_mul_div, div_le_iff₀ pi_pos] at hs
    set φ : ℝ := 1 / 2 + 1 / (i + 2)
    have h1 : 1 / 4 < sin φ := by nlinarith [hi.1, pi_pos, pi_lt_four]
    show _ < sin φ + 1 / 50 * (cos (2 * π * t) * (1 * sin φ) + sin (2 * π * t) * 0)
    nlinarith [neg_one_le_cos (2 * π * t)]
  · show _ < (1 / 8 + 1 / (16 * (i + 1)) : ℝ)
    have : (i + 1 : ℝ) < k + 1 := by exact_mod_cast Nat.succ_lt_succ hi
    gcongr

/-- The circles that slide up a cap below the cuffs of a word miss the word. -/
theorem ringPoint_ne {v : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))} (hv : v ∈ wordSet m n k)
    {y₀ φ ρ : ℝ} (hφ : 0 < φ) (hρ : ρ ∈ Ioc (0 : ℝ) (1 / 10))
    (h : y₀ = -1 ∧ φ ≤ 1 / 2 + 1 / (m + 2) ∨ y₀ = 1 ∧ φ ≤ 1 / 2 + 1 / (n + 2)) (t : ℝ) :
    v.proj ≠ straighten (ringPoint y₀ φ 1 ρ t) := by
  intro e
  have hb : ∀ {a : ℝ}, |a| ≤ 1 → ρ * a ∈ Icc (-(1 / 10)) (1 / 10) := fun ha => abs_le.1 (by
    rw [abs_mul, abs_of_pos hρ.1]
    exact (mul_le_of_le_one_right hρ.1.le ha).trans hρ.2)
  have hc := hb (abs_cos_le_one (2 * π * t))
  have hs := hb (abs_sin_le_one (2 * π * t))
  have hφ' : φ ≤ 1 := by
    rcases h with ⟨-, h⟩ | ⟨-, h⟩
    exacts [h.trans (cuffAngle_mem m).2, h.trans (cuffAngle_mem n).2]
  rcases exists_proj_eq hv with ⟨y, i, s, hy, h'⟩ | ⟨i, s, hi, h'⟩ <;> rw [h'] at e
  · have e' := straighten.injective e
    have e1 : y + 50⁻¹ * sin (2 * π * s) = y₀ + ρ * sin (2 * π * t) := by
      simpa [ringPoint] using congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 1) e'
    have hs' := abs_le.1 (abs_sin_le_one (2 * π * s))
    have hanti : ∀ {l : ℕ}, i < l → (1 / 2 + 1 / (l + 2) : ℝ) < 1 / 2 + 1 / (i + 2) := fun hl => by
      have : (i : ℝ) < _ := Nat.cast_lt.2 hl
      gcongr
    have hlt : φ < 1 / 2 + 1 / (i + 2) := by
      rcases hy with ⟨rfl, hi⟩ | ⟨rfl, hi⟩ <;> rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · exact h.trans_lt (hanti hi)
      · linarith [hs.1, hs'.2]
      · linarith [hs.2, hs'.1]
      · exact h.trans_lt (hanti hi)
    have hi := (cuffAngle_mem i).2
    generalize (1 / 2 + 1 / (i + 2) : ℝ) = ψ at e' hlt hi
    have e0 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) e'
    have e2 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 2) e'
    simp [ringPoint] at e0 e2
    have h0 : (1 + 50⁻¹ * cos (2 * π * s)) * (1 + ρ * cos (2 * π * t)) * sin (ψ - φ) = 0 := by
      rw [sin_sub]
      linear_combination (1 + ρ * cos (2 * π * t)) * (cos φ * e2 - sin φ * e0)
    have h1 : 0 < sin (ψ - φ) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_gt_three])
    have h2 : 0 < 1 + 50⁻¹ * cos (2 * π * s) := by linarith [neg_one_le_cos (2 * π * s)]
    exact (mul_pos (mul_pos h2 (by linarith [hc.1])) h1).ne' h0
  · have hz := feetHeight_mem i
    generalize (1 / 8 + 1 / (16 * (i + 1)) : ℝ) = z at e hz
    have e0 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) e
    have e1 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 1) e
    have e2 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 2) e
    rw [straighten_apply] at e0
    simp at e0 e1 e2
    rw [← e2] at e0
    simp [ringPoint] at e0 e1
    have hl := verticalStretch_sq (z := z) (abs_le.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩)
    have hl0 := verticalStretch_pos z
    have hl1 : verticalStretch z ^ 2 ≤ (11 / 10) ^ 2 := by
      nlinarith [pow_le_pow_left₀ (by linarith [hz.1]) hz.2 2]
    have hφ₀ := cos_pos_of_mem_Ioo (x := φ) ⟨by linarith [pi_pos], by linarith [pi_gt_three]⟩
    have hX : cos φ * (1 + ρ * cos (2 * π * t)) ≤ 1 * (11 / 10) :=
      mul_le_mul (cos_le_one φ) (by linarith [hc.2]) (by linarith [hc.1]) zero_le_one
    have hX₀ := mul_pos hφ₀ (show 0 < 1 + ρ * cos (2 * π * t) by linarith [hc.1])
    have hx := mul_le_mul ((sq_le_sq₀ hl0.le (by norm_num)).1 hl1) hX hX₀.le (by norm_num)
    have hx₀ := mul_pos hl0 hX₀
    have e0' : 1 + 8 / 5 * cos (2 * π * s) =
        verticalStretch z * (cos φ * (1 + ρ * cos (2 * π * t))) := by rw [e0]; ring
    rw [← e0'] at hx hx₀
    have hy : 8 / 5 * sin (2 * π * s) ∈ Icc (-(11 / 10)) (11 / 10) := by
      rw [e1]
      rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> constructor <;> linarith [hs.1, hs.2]
    linarith [sin_sq_add_cos_sq (2 * π * s), mul_nonneg (sub_nonneg.2 hy.1) (sub_nonneg.2 hy.2),
      mul_nonneg hx₀.le (show 0 ≤ 1 - 8 / 5 * cos (2 * π * s) by linarith)]

/-- The points of a link above the plane with the framed points of a word. -/
theorem exists_mem_wordSet (hV : spacePoints V = wordSet m n k) {p : upperHandlebody}
    (hp : p ∈ V.image) :
    ∃ v ∈ wordSet m n k, v.proj = (p : EuclideanSpace ℝ (Fin 3)) := by
  obtain ⟨w, hw, rfl⟩ := hp
  exact ⟨_, hV.subset (mem_image_of_mem _ hw), rfl⟩

/-- The small circle round `(1, -1)` or `(1, 1)` adds a cuff to a word. -/
theorem exists_markedAction_holeLoop (hV : spacePoints V = wordSet m n k) :
    (∃ V', markedAction R A (op ((holeLoop 1).skein _ R A))
        (SkeinModule.mk upperOrientation R A V) = SkeinModule.mk _ R A V' ∧
      spacePoints V' = wordSet (m + 1) n k) ∧
    ∃ V', markedAction R A (op ((holeLoop 2).skein _ R A))
        (SkeinModule.mk upperOrientation R A V) = SkeinModule.mk _ R A V' ∧
      spacePoints V' = wordSet m (n + 1) k := by
  have hk : (0 : ℝ) < 1 / (16 * (k + 1)) := by positivity
  have hh : ∀ p ∈ V.image, 1 / 8 < (p : EuclideanSpace ℝ (Fin 3)) 2 := fun p hp => by
    obtain ⟨v, hv, e⟩ := exists_mem_wordSet hV hp
    rw [← e]
    linarith [lt_height_of_mem_wordSet hv]
  have key : ∀ (i : Fin 3) (y : ℝ) (l : ℕ), puncture i = (1, y) →
      (y = -1 ∧ l = m ∨ y = 1 ∧ l = n) → ∃ V', markedAction R A (op ((holeLoop i).skein _ R A))
          (SkeinModule.mk upperOrientation R A V) = SkeinModule.mk _ R A V' ∧
        spacePoints V' = wordSet m n k ∪ cuff y (1 / 2 + 1 / (l + 2)) (1 / 50) := by
    intro i y l hi hl
    obtain ⟨N, hN, e⟩ := exists_markedAction_mk (R := R) (A := A) (holeLoop i)
      fun p hp => by linarith [hh p hp]
    have hl' := cuffAngle_mem l
    obtain ⟨V', hV', e'⟩ := exists_isIsotopic_cuff (V := V) (N := N) (y₀ := y)
      (φ₁ := 1 / 2 + 1 / (l + 2)) (by rcases hl with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num)
      ⟨hl'.1.le, by linarith [hl'.2, pi_gt_three]⟩ hh (fun φ hφ ρ hρ t p hp => by
        obtain ⟨v, hv, e⟩ := exists_mem_wordSet hV hp
        rw [← e]
        refine ringPoint_ne hv hφ.1 hρ ?_ t
        rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [.inl ⟨rfl, hφ.2⟩, .inr ⟨rfl, hφ.2⟩]) (e.trans (congrArg _ (congrArg range
          (funext fun t => by
            show spaceFramedPoint !₂[(ellipsePoint (puncture i) (1 / 10, 0) (0, 1 / 10) t).1,
              (ellipsePoint (puncture i) (1 / 10, 0) (0, 1 / 10) t).2, 1 / 32] _ = _
            rw [hi]
            simp [ellipsePoint, mul_comm]))))
    exact ⟨V', hN.trans (SkeinModule.mk_eq_mk_of_isIsotopic hV'), e'.trans (by rw [hV])⟩
  obtain ⟨V₁, h₁, e₁⟩ := key 1 (-1) m rfl (.inl ⟨rfl, rfl⟩)
  obtain ⟨V₂, h₂, e₂⟩ := key 2 1 n rfl (.inr ⟨rfl, rfl⟩)
  refine ⟨⟨V₁, h₁, e₁.trans ?_⟩, V₂, h₂, e₂.trans ?_⟩ <;>
    simp only [wordSet, Finset.range_add_one, Finset.set_biUnion_insert] <;> ac_rfl

/-- The circle round two feet adds a circle round two feet to a word. -/
theorem exists_markedAction_pairLoop (hV : spacePoints V = wordSet m n k) :
    ∃ V', markedAction R A (op ((pairLoop 1).skein _ R A))
        (SkeinModule.mk upperOrientation R A V) = SkeinModule.mk _ R A V' ∧
      spacePoints V' = wordSet m n (k + 1) := by
  have hh : ∀ p ∈ V.image, 1 / 8 + 1 / (16 * (k + 1)) < (p : EuclideanSpace ℝ (Fin 3)) 2 :=
    fun p hp => by
    obtain ⟨v, hv, e⟩ := exists_mem_wordSet hV hp
    exact e ▸ lt_height_of_mem_wordSet hv
  obtain ⟨N, hN, e⟩ := exists_markedAction_mk (R := R) (A := A) (pairLoop 1)
    fun p hp => by linarith [hh p hp, (feetHeight_mem k).1]
  obtain ⟨V', hV', e'⟩ := exists_isIsotopic_feetLoop (feetHeight_mem k) hh
    (e.trans (congrArg _ (congrArg range (funext fun t => by
      show spaceFramedPoint !₂[(ellipsePoint (1, 0) (8 / 5, 0) (0, 8 / 5) t).1,
        (ellipsePoint (1, 0) (8 / 5, 0) (0, 8 / 5) t).2, 1 / 32] _ = _
      simp [ellipsePoint, mul_comm]))))
  refine ⟨V', hN.trans (SkeinModule.mk_eq_mk_of_isIsotopic hV'), e'.trans ?_⟩
  simp only [hV, wordSet, Finset.range_add_one, Finset.set_biUnion_insert]
  ac_rfl

/-- Every word is a link above the plane. -/
theorem exists_support_eq_wordSet (m n k : ℕ) :
    ∃ V : FramedLink (𝓡 3) upperHandlebody, spacePoints V = wordSet m n k := by
  induction k with
  | succ k ih =>
    obtain ⟨V, hV⟩ := ih
    obtain ⟨V', -, h⟩ := exists_markedAction_pairLoop (R := ℤ) (A := 1) hV
    exact ⟨V', h⟩
  | zero =>
  induction n with
  | succ n ih =>
    obtain ⟨V, hV⟩ := ih
    obtain ⟨V', -, h⟩ := (exists_markedAction_holeLoop (R := ℤ) (A := 1) hV).2
    exact ⟨V', h⟩
  | zero =>
  induction m with
  | succ m ih =>
    obtain ⟨V, hV⟩ := ih
    obtain ⟨V', -, h⟩ := (exists_markedAction_holeLoop (R := ℤ) (A := 1) hV).1
    exact ⟨V', h⟩
  | zero =>
    refine ⟨FramedLink.emptyLink _ _, ?_⟩
    rw [spacePoints, show (FramedLink.emptyLink (𝓡 3) upperHandlebody).support = ∅ from
      iUnion_of_empty (ι := Fin 0) _]
    simp [wordSet]

/-- Words lie in the upper region. -/
theorem proj_mem_upperRegion {v : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hv : v ∈ wordSet m n k) :
    v.proj ∈ upperRegion := by
  refine ⟨?_, ?_⟩
  · have h := lt_height_of_mem_wordSet hv
    have hk : (0 : ℝ) < 1 / (16 * (k + 1)) := by positivity
    have hs := sin_le (x := 1 / 32) (by norm_num)
    linarith
  rcases exists_proj_eq hv with ⟨y, i, t, hy, h⟩ | ⟨i, t, hi, h⟩ <;> rw [h, capDistSq]
  · have hc := neg_one_le_cos (2 * π * t)
    have hs := abs_le.1 (abs_sin_le_one (2 * π * t))
    have h0 := sin_sq_add_cos_sq (2 * π * t)
    rw [Diffeomorph.symm_apply_apply]
    generalize (1 / 2 + 1 / (i + 2) : ℝ) = ψ
    rw [show ringPoint y ψ 1 (1 / 50) t 0 ^ 2 + ringPoint y ψ 1 (1 / 50) t 2 ^ 2 =
        (1 + 1 / 50 * cos (2 * π * t)) ^ 2 by
      simp [ringPoint]
      linear_combination (1 + 50⁻¹ * cos (2 * π * t)) ^ 2 * sin_sq_add_cos_sq ψ,
      sqrt_sq (by linarith), show ringPoint y ψ 1 (1 / 50) t 1 = y + 1 / 50 * sin (2 * π * t) by
        simp [ringPoint]]
    rcases hy with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · rw [abs_of_neg (by linarith)]
      nlinarith
    · rw [abs_of_pos (by linarith)]
      nlinarith
  · have hz := feetHeight_mem i
    generalize (1 / 8 + 1 / (16 * (i + 1)) : ℝ) = z at hz
    have hl := verticalStretch_sq (z := z) (abs_le.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩)
    have hl0 := verticalStretch_pos z
    have hxy : (1 + 8 / 5 * cos (2 * π * t) - 1) ^ 2 + (8 / 5 * sin (2 * π * t)) ^ 2 = 64 / 25 := by
      linear_combination 64 / 25 * sin_sq_add_cos_sq (2 * π * t)
    generalize 1 + 8 / 5 * cos (2 * π * t) = x at hxy
    generalize 8 / 5 * sin (2 * π * t) = y at hxy
    show _ < (√(((verticalStretch z)⁻¹ * x) ^ 2 + z ^ 2) - 1) ^ 2 + (|y| - 1) ^ 2
    rw [show ((verticalStretch z)⁻¹ * x) ^ 2 = x ^ 2 * (1 - z ^ 2) by
      field_simp
      linear_combination -x ^ 2 * hl]
    have hz' : 0 ≤ 1 - z ^ 2 ∧ z ^ 2 ≤ 1 / 16 :=
      ⟨by nlinarith [hz.1, hz.2], by nlinarith [hz.1, hz.2]⟩
    have hr := sq_sqrt (add_nonneg (mul_nonneg (sq_nonneg x) hz'.1) (sq_nonneg z))
    have hr0 := sqrt_nonneg (x ^ 2 * (1 - z ^ 2) + z ^ 2)
    generalize √(x ^ 2 * (1 - z ^ 2) + z ^ 2) = r at hr hr0
    rw [← sq_abs y] at hxy
    have hy := abs_nonneg y
    generalize |y| = a at hxy hy
    by_contra! hlt
    have h1 := abs_le.1 (abs_le_of_sq_le_sq (show (r - 1) ^ 2 ≤ (1 / 80) ^ 2 by
      linarith [sq_nonneg (a - 1)]) (by norm_num))
    have h2 := abs_le.1 (abs_le_of_sq_le_sq (show (a - 1) ^ 2 ≤ (1 / 80) ^ 2 by
      linarith [sq_nonneg (r - 1)]) (by norm_num))
    have h3 : 9 / 10 ≤ x ^ 2 := by
      by_contra! h
      nlinarith [mul_nonneg (sub_nonneg.2 h.le) hz'.1]
    have h4 : x ^ 2 ≤ 11 / 10 := by
      by_contra! h
      nlinarith [mul_nonneg (sub_nonneg.2 h.le) hz'.1]
    have h5 : 0 ≤ x := by nlinarith
    have h6 : x ≤ 1 / 2 := by nlinarith
    nlinarith

/-- Words are links of the upper region. -/
theorem isLinkIn_wordSet (m n k : ℕ) : IsLinkIn upperRegion (wordSet m n k) := by
  obtain ⟨V, hV⟩ := exists_support_eq_wordSet m n k
  have hs : (V.map contMDiff_subtype_val Subtype.val_injective fun x => by
      rw [mfderiv_opens_val]; exact injective_id).support = wordSet m n k :=
    (FramedLink.support_map _ _ _ _).trans hV
  refine ⟨_, hs, ?_⟩
  rw [FramedLink.image, hs]
  rintro _ ⟨v, hv, rfl⟩
  exact proj_mem_upperRegion hv

/-- **The cuffs and the loops round two feet span the skein module above the plane.** -/
theorem span_wordSet (A : Rˣ) :
    Submodule.span R {v | ∃ (m n k : ℕ) (V : FramedLink (𝓡 3) upperHandlebody),
      tangentMap (𝓡 3) (𝓡 3) Subtype.val '' V.support = wordSet m n k ∧
        v = SkeinModule.mk upperOrientation R A V} = ⊤ := by
  set S := Submodule.span R {v | ∃ (m n k : ℕ) (V : FramedLink (𝓡 3) upperHandlebody),
      tangentMap (𝓡 3) (𝓡 3) Subtype.val '' V.support = wordSet m n k ∧
        v = SkeinModule.mk upperOrientation R A V}
  have hgen : ∀ w ∈ rightSubalgebra R A, S ≤ S.comap (markedAction R A (op w)) := by
    intro w hw
    induction hw using Algebra.adjoin_induction with
    | mem w hw =>
      refine Submodule.span_le.2 ?_
      rintro _ ⟨m, n, k, V, hV, rfl⟩
      obtain ⟨V', h, m', n', k', h'⟩ : ∃ V', markedAction R A (op w)
          (SkeinModule.mk upperOrientation R A V) = SkeinModule.mk _ R A V' ∧
            ∃ m n k, spacePoints V' = wordSet m n k := by
        rcases hw with rfl | rfl | rfl
        · exact (exists_markedAction_holeLoop hV).1.imp fun _ h => ⟨h.1, _, _, _, h.2⟩
        · exact (exists_markedAction_holeLoop hV).2.imp fun _ h => ⟨h.1, _, _, _, h.2⟩
        · exact (exists_markedAction_pairLoop hV).imp fun _ h => ⟨h.1, _, _, _, h.2⟩
      exact (congrArg (· ∈ S) h).mpr (Submodule.subset_span ⟨m', n', k', V', h', rfl⟩)
    | algebraMap r =>
      intro x hx
      rw [← MulOpposite.algebraMap_apply, AlgHom.commutes]
      exact S.smul_mem r hx
    | add a b _ _ ha hb =>
      intro x hx
      rw [op_add, map_add]
      exact S.add_mem (ha hx) (hb hx)
    | mul a b _ _ ha hb =>
      intro x hx
      rw [op_mul, map_mul]
      exact hb (ha hx)
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨w, hw, rfl⟩ := exists_markedAction_eq R A x
  refine hgen w hw (Submodule.subset_span ⟨0, 0, 0, _, ?_, rfl⟩)
  rw [show (FramedLink.emptyLink (𝓡 3) upperHandlebody).support = ∅ from
    iUnion_of_empty (ι := Fin 0) _]
  simp [wordSet]

variable {K : Canon.Knot} {f : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)}

/-- Links of the upper region span the skein module of the complement of a plat. -/
theorem span_spaceClass (A : Rˣ) (hf : f '' endPoints = endPoints)
    (hK : K.1.image = platSet f) :
    Submodule.span R {v | ∃ S, IsLinkIn upperRegion S ∧ v = spaceClass K R A S} = ⊤ := by
  rw [eq_top_iff, ← LinearMap.range_eq_top.2 (surjective_platProjection hf hK R A),
    ← Submodule.map_top, ← span_wordSet A, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨m, n, k, V, hV, rfl⟩, rfl⟩
  refine Submodule.subset_span ⟨_, isLinkIn_wordSet m n k, ?_⟩
  rw [platProjection, SkeinModule.map_mk]
  refine (spaceClass_eq ?_).symm
  rw [FramedLink.support_map, ← hV, image_image, image_image]
  exact image_congr fun v _ => tangentMap_val_upperInclusion hf hK v

end Canon.PlatModel

end
