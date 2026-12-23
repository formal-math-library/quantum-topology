import Canon.Lemmas.GarsideBaxter.Orthoscheme.Filtration.Comonotone
import Canon.Lemmas.GarsideBaxter.Orthoscheme.Filtration.Exchange

/-!
# Heights along a line and below a hyperplane

Moving a flag by `σ` along a line raises the value of its vector, and the straight segments from
a flag in a common chamber to the moved flag only add the line to their levels. The squared
distance grows by `σ² + 2σ` times the difference of the two heights. This is what makes the height
concave along geodesics of a complex of flags whose levels may be joined with the line. Dually the
coheight below a hyperplane is convex.

* `GarsideBaxter.Orthoscheme.WeightedFlag.height`: the height of a vector.
* `GarsideBaxter.Orthoscheme.WeightedFlag.coheight`: the greatest height outside a hyperplane.
* `GarsideBaxter.Orthoscheme.WeightedFlag.exists_raise`: moving a flag up along a line.
* `GarsideBaxter.Orthoscheme.WeightedFlag.exists_lower`: moving a flag down below a hyperplane.
-/

open Module Finset

namespace GarsideBaxter.Orthoscheme.WeightedFlag

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {ι : Type*}

/-- The height of a vector in a flag, as a real number (`0` for the zero vector). -/
noncomputable def height (v : WeightedFlag K V) (x : V) : ℝ :=
  (v x).untopD 0

/-- The greatest height of a vector outside a hyperplane: the supremum of the `s` at which the
level is not contained in it (`0` if there is none). -/
noncomputable def coheight (v : WeightedFlag K V) (H : Submodule K V) : ℝ :=
  sSup {s | ¬ v.level s ≤ H}

variable {v : WeightedFlag K V} {g : Basis ι K V} {a : ι → ℝ} {i₀ : ι}

/-- The height of a vector of an adapted basis. -/
theorem Adapted.height_eq (h : v.Adapted g a) (i : ι) : v.height (g i) = a i := by
  simp [height, h.apply_basis]

/-- The coheight of the hyperplane of all but one vector of an adapted basis. -/
theorem Adapted.coheight_eq (h : v.Adapted g a) {φ : V →ₗ[K] K} (h₀ : φ (g i₀) ≠ 0)
    (hker : ∀ i, i ≠ i₀ → φ (g i) = 0) : v.coheight φ.ker = a i₀ := by
  have : {s | ¬ v.level s ≤ φ.ker} = Set.Iic (a i₀) := by
    ext s
    rw [Set.mem_ofPred_eq, Set.mem_Iic, h.level_eq, Submodule.span_le]
    refine ⟨fun hs => ?_, fun hs hle => h₀ (hle ⟨i₀, hs, rfl⟩)⟩
    by_contra hlt
    refine hs ?_
    rintro _ ⟨i, hi, rfl⟩
    exact hker i fun hii => hlt (hii ▸ hi)
  rw [coheight, this, csSup_Iic]

/-- Adding one place to a set of a basis adds its line to the span. -/
private theorem span_image_insert (g : Basis ι K V) (i₀ : ι) (S : Set ι) :
    Submodule.span K (g '' insert i₀ S) =
      Submodule.span K (g '' S) ⊔ Submodule.span K {g i₀} := by
  rw [Set.image_insert_eq, Submodule.span_insert, sup_comm]

/-- Deleting the one place outside a hyperplane meets the span with it. -/
private theorem span_image_diff (g : Basis ι K V) {φ : V →ₗ[K] K} (h₀ : φ (g i₀) ≠ 0)
    (hker : ∀ i, i ≠ i₀ → φ (g i) = 0) (S : Set ι) :
    Submodule.span K (g '' (S \ {i₀})) = Submodule.span K (g '' S) ⊓ φ.ker := by
  refine le_antisymm (le_inf (Submodule.span_mono (Set.image_mono Set.sdiff_subset))
    (Submodule.span_le.2 ?_)) fun x ⟨hx, hxφ⟩ => ?_
  · rintro _ ⟨i, ⟨_, hi⟩, rfl⟩
    exact hker i hi
  · refine g.mem_span_image.2 fun i hi => ⟨g.mem_span_image.1 hx hi, fun hii => ?_⟩
    have hφx : φ x = g.repr x i₀ * φ (g i₀) := by
      conv_lhs => rw [← g.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum,
        map_sum]
      rw [Finset.sum_eq_single i₀] <;> simp +contextual [hker]
    have hne : g.repr x i₀ ≠ 0 := Finsupp.mem_support_iff.1 (hii ▸ hi)
    exact mul_ne_zero hne h₀ (hφx ▸ hxφ)

/-- Changing one coordinate of one point changes the squared distance as in the line. -/
private theorem sum_sq_sub_shift [Fintype ι] [DecidableEq ι] (c a : ι → ℝ) (j : ι) (σ : ℝ) :
    ∑ i, (c i - (a i + if i = j then σ else 0)) ^ 2 =
      ∑ i, (c i - a i) ^ 2 + 2 * σ * (a j - c j) + σ ^ 2 := by
  rw [← Finset.add_sum_erase _ _ (mem_univ j), ← Finset.add_sum_erase _ _ (mem_univ j),
    sum_congr rfl fun i (hi : i ∈ univ.erase j) => by rw [if_neg (ne_of_mem_erase hi), add_zero],
    if_pos rfl]
  ring

variable [Finite V]

/-- **Raising along a line.** The flag `v` can be moved by `σ` along a nonzero vector `x`. For
every flag `w` in a common chamber with `v` the square of the distance to the moved flag is given
by the heights, and the levels of the segment to it are those of the segment to `v`, possibly with
the line added. -/
theorem exists_raise (v : WeightedFlag K V) {x : V} (hx : x ≠ 0) {σ : ℝ} (hσ : 0 ≤ σ) :
    ∃ M : WeightedFlag K V,
      (∀ s, M.level s =
        if s ≤ v.height x + σ then v.level s ⊔ Submodule.span K {x} else v.level s) ∧
      ∀ w : WeightedFlag K V, Comonotone v w →
        dist w M ^ 2 = dist w v ^ 2 + 2 * σ * (v.height x - w.height x) + σ ^ 2 ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s, (w.segment M t).level s = (w.segment v t).level s ∨
          (w.segment M t).level s = (w.segment v t).level s ⊔ Submodule.span K {x} := by
  classical
  -- the moved flag in any adapted basis containing `x`
  have key : ∀ (g : Basis (Fin (finrank K V)) K V) (i₀ : Fin (finrank K V))
      (a : Fin (finrank K V) → ℝ), v.Adapted g a → g i₀ = x → ∀ s,
      (ofBasis g fun i => a i + if i = i₀ then σ else 0).level s =
        if s ≤ v.height x + σ then v.level s ⊔ Submodule.span K {x} else v.level s := by
    intro g i₀ a hv hg s
    have hh : v.height x = a i₀ := hg ▸ hv.height_eq i₀
    rw [(adapted_ofBasis g _).level_eq, hv.level_eq, hh]
    split_ifs with hs
    · rw [← hg, ← span_image_insert]
      congr 2
      ext i
      by_cases hi : i = i₀ <;> simp [hi, hs]
    · congr 2
      ext i
      by_cases hi : i = i₀
      · simp [hi, hs, show ¬ s ≤ a i₀ by linarith [not_le.1 hs]]
      · simp [hi]
  obtain ⟨g, a, c, hv, hw⟩ := exists_common_adapted v v
  obtain ⟨g, i₀, hg, hv, -⟩ := exists_adapted_mem hv hv (fun i j h => h.le) hx
  refine ⟨ofBasis g fun i => a i + if i = i₀ then σ else 0, key g i₀ a hv hg, fun w hcom => ?_⟩
  obtain ⟨b, a', c', hv', hw'⟩ := exists_common_adapted v w
  obtain ⟨b, j₀, hb, hv', hw'⟩ := exists_adapted_mem hv' hw' (fun i j =>
    hcom.apply_le hv' hw') hx
  have hM : ofBasis g (fun i => a i + if i = i₀ then σ else 0) =
      ofBasis b fun i => a' i + if i = j₀ then σ else 0 :=
    eq_of_level_eq fun s => (key g i₀ a hv hg s).trans (key b j₀ a' hv' hb s).symm
  rw [hM]
  refine ⟨?_, fun t ht s => ?_⟩
  · rw [dist_eq_of_adapted hw' (adapted_ofBasis b _), dist_eq_of_adapted hw' hv',
      Real.sq_sqrt (sum_nonneg fun i _ => sq_nonneg _),
      Real.sq_sqrt (sum_nonneg fun i _ => sq_nonneg _),
      ← hb, hv'.height_eq, hw'.height_eq, sum_sq_sub_shift]
  · rw [(adapted_segment hw' (adapted_ofBasis b _) ht.1 ht.2).level_eq,
      (adapted_segment hw' hv' ht.1 ht.2).level_eq, ← hb, ← span_image_insert]
    by_cases hs : s ≤ (1 - t) * c' j₀ + t * (a' j₀ + σ)
    · refine Or.inr (congrArg _ (congrArg _ (Set.ext fun i => ?_)))
      by_cases hi : i = j₀ <;> simp [hi, hs]
    · refine Or.inl (congrArg _ (congrArg _ (Set.ext fun i => ?_)))
      by_cases hi : i = j₀
      · simp only [hi, Set.mem_ofPred_eq, if_true, hs, false_iff]
        nlinarith [mul_nonneg ht.1 hσ, not_le.1 hs]
      · simp [hi]

/-- **Lowering below a hyperplane.** The flag `v` can be moved by `σ` away from the kernel of a
nonzero functional. For every flag `w` in a common chamber with `v` the square of the distance to
the moved flag is given by the coheights, and the levels of the segment to it are those of the
segment to `v`, possibly met with the hyperplane. -/
theorem exists_lower (v : WeightedFlag K V) {φ : V →ₗ[K] K} (hφ : φ ≠ 0) {σ : ℝ} (hσ : 0 ≤ σ) :
    ∃ M : WeightedFlag K V,
      (∀ s, M.level s = if v.coheight φ.ker - σ < s then v.level s ⊓ φ.ker else v.level s) ∧
      ∀ w : WeightedFlag K V, Comonotone v w →
        dist w M ^ 2 = dist w v ^ 2 + 2 * σ * (w.coheight φ.ker - v.coheight φ.ker) + σ ^ 2 ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s, (w.segment M t).level s = (w.segment v t).level s ∨
          (w.segment M t).level s = (w.segment v t).level s ⊓ φ.ker := by
  classical
  have key : ∀ (g : Basis (Fin (finrank K V)) K V) (i₀ : Fin (finrank K V))
      (a : Fin (finrank K V) → ℝ), v.Adapted g a → φ (g i₀) ≠ 0 →
      (∀ i, i ≠ i₀ → φ (g i) = 0) → ∀ s,
      (ofBasis g fun i => a i - if i = i₀ then σ else 0).level s =
        if v.coheight φ.ker - σ < s then v.level s ⊓ φ.ker else v.level s := by
    intro g i₀ a hv h₀ hker s
    rw [(adapted_ofBasis g _).level_eq, hv.level_eq, hv.coheight_eq h₀ hker]
    split_ifs with hs
    · rw [← span_image_diff g h₀ hker]
      congr 2
      ext i
      by_cases hi : i = i₀ <;> simp [hi, hs]
    · congr 2
      ext i
      by_cases hi : i = i₀
      · simp only [hi, Set.mem_ofPred_eq, if_true]
        constructor <;> intro _ <;> linarith [not_lt.1 hs]
      · simp [hi]
  obtain ⟨g, a, c, hv, hw⟩ := exists_common_adapted v v
  obtain ⟨g, i₀, h₀, hker, hv, -⟩ := exists_adapted_ker hv hv (fun i j h => h.le) hφ
  refine ⟨ofBasis g fun i => a i - if i = i₀ then σ else 0, key g i₀ a hv h₀ hker,
    fun w hcom => ?_⟩
  obtain ⟨b, a', c', hv', hw'⟩ := exists_common_adapted v w
  obtain ⟨b, j₀, hb, hbker, hv', hw'⟩ := exists_adapted_ker hv' hw' (fun i j =>
    hcom.apply_le hv' hw') hφ
  have hM : ofBasis g (fun i => a i - if i = i₀ then σ else 0) =
      ofBasis b fun i => a' i - if i = j₀ then σ else 0 :=
    eq_of_level_eq fun s => (key g i₀ a hv h₀ hker s).trans (key b j₀ a' hv' hb hbker s).symm
  rw [hM]
  refine ⟨?_, fun t ht s => ?_⟩
  · rw [dist_eq_of_adapted hw' (adapted_ofBasis b _), dist_eq_of_adapted hw' hv',
      Real.sq_sqrt (sum_nonneg fun i _ => sq_nonneg _),
      Real.sq_sqrt (sum_nonneg fun i _ => sq_nonneg _),
      hv'.coheight_eq hb hbker, hw'.coheight_eq hb hbker]
    have := sum_sq_sub_shift c' a' j₀ (-σ)
    simp only [sub_eq_add_neg, neg_ite, neg_zero] at this ⊢
    linarith [this]
  · rw [(adapted_segment hw' (adapted_ofBasis b _) ht.1 ht.2).level_eq,
      (adapted_segment hw' hv' ht.1 ht.2).level_eq, ← span_image_diff b hb hbker]
    by_cases hs : s ≤ (1 - t) * c' j₀ + t * (a' j₀ - σ)
    · refine Or.inl (congrArg _ (congrArg _ (Set.ext fun i => ?_)))
      by_cases hi : i = j₀
      · simp only [hi, Set.mem_ofPred_eq, if_true, hs, true_iff]
        nlinarith [mul_nonneg ht.1 hσ]
      · simp [hi]
    · refine Or.inr (congrArg _ (congrArg _ (Set.ext fun i => ?_)))
      by_cases hi : i = j₀ <;> simp [hi, hs]

end GarsideBaxter.Orthoscheme.WeightedFlag
