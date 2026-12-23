/-
The horizontal chords of a slab of a string link.
-/
import Canon.Lemmas.FurtherTheory.StringLinkIntegral.Halves
import Canon.Kontsevich.StringLink

/-!
# Levels, chords and forms of a slab

If a tangle is the part of another one between two levels, then it has the same regular levels
and the same horizontal chords there, with the same signs and the same forms.

## Main results

* `FurtherTheory.StringLinkIntegral.IsSlab.isRegularLevel_iff`: the regular levels of a slab.
* `FurtherTheory.StringLinkIntegral.IsSlab.isChord_iff`: the chords of a slab.
* `FurtherTheory.StringLinkIntegral.IsSlab.sign_mul_chordForm_eq`: their signs and forms.
* `FurtherTheory.StringLinkIntegral.isMorse_of_isProduct`, `numMaxima_of_isProduct`: the critical
  points of a product of string links.
-/

noncomputable section

namespace FurtherTheory.StringLinkIntegral

open Set Filter Kontsevich Kontsevich.stringLinkIntegral TangleB
open scoped ContDiff Topology

variable {m : ℕ} {T' T : TangleB m 0} {δ : ℝ} {φ : Fin m → ℝ → ℝ}

/-- The pair of points of the strands of a tangle that a change of parameter of the strands makes
of a pair of points. -/
def moveChord (φ : Fin m → ℝ → ℝ) (q : (Fin m × ℝ) × (Fin m × ℝ)) :
    (Fin m × ℝ) × (Fin m × ℝ) :=
  ((q.1.1, φ q.1.1 q.1.2), (q.2.1, φ q.2.1 q.2.2))

namespace IsSlab

theorem arcHeight_eq (h : IsSlab T' T δ φ) {i : Fin m} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    T.arcHeight i (φ i s) = T'.arcHeight i s + δ :=
  congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) (h.arc_eq i s hs)

theorem planar_eq (h : IsSlab T' T δ φ) {i : Fin m} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    planar T i (φ i s) = planar T' i s := by
  unfold planar
  rw [h.arc_eq i s hs]
  simp

theorem deriv_arcHeight (h : IsSlab T' T δ φ) {i : Fin m} {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    deriv (T'.arcHeight i) s = deriv (T.arcHeight i) (φ i s) * deriv (φ i) s := by
  have h1 : T'.arcHeight i =ᶠ[𝓝 s] fun s => T.arcHeight i (φ i s) - δ := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with u hu
    rw [h.arcHeight_eq (Ioo_subset_Icc_self hu), add_sub_cancel_right]
  rw [h1.deriv_eq]
  exact ((((T.contDiff_arcHeight i).differentiable (by simp)).differentiableAt.hasDerivAt.comp s
    ((h.diffeo i).hasDerivAt s)).sub_const δ).deriv

theorem deriv_planar (h : IsSlab T' T δ φ) {i : Fin m} {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    deriv (planar T' i) s = deriv (φ i) s • deriv (planar T i) (φ i s) := by
  have h1 : planar T' i =ᶠ[𝓝 s] fun s => planar T i (φ i s) := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with u hu
    exact (h.planar_eq (Ioo_subset_Icc_self hu)).symm
  rw [h1.deriv_eq]
  exact (((T.contDiff_planar i).differentiable (by simp)).differentiableAt.hasDerivAt.scomp s
    ((h.diffeo i).hasDerivAt s)).deriv

/-- The sign of a point of a slab is that of the point of the whole tangle. -/
theorem sign_eq (h : IsSlab T' T δ φ) {i : Fin m} {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    sign T (i, φ i s) = sign T' (i, s) := by
  unfold sign
  have h1 : deriv (T'.arcHeight i) s < 0 ↔ deriv (T.arcHeight i) (φ i s) < 0 := by
    have hp := (h.diffeo i).deriv_pos s
    rw [h.deriv_arcHeight hs]
    exact ⟨fun h => not_le.1 fun h' => not_le.2 h (mul_nonneg h' hp.le),
      fun h => mul_neg_of_neg_of_pos h hp⟩
  exact if_congr h1.symm rfl rfl

theorem slope_eq (h : IsSlab T' T δ φ) {i : Fin m} {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    stringLinkIntegral.slope T (i, φ i s) = stringLinkIntegral.slope T' (i, s) := by
  have h1 : ((deriv (φ i) s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ((h.diffeo i).deriv_pos s).ne'
  unfold stringLinkIntegral.slope
  rw [h.deriv_arcHeight hs, h.deriv_planar hs, Complex.real_smul, Complex.ofReal_mul, mul_comm,
    mul_div_mul_right _ _ h1]

/-- The form of a chord of a slab is that of the chord of the whole tangle. -/
theorem chordForm_eq (h : IsSlab T' T δ φ) {q : (Fin m × ℝ) × (Fin m × ℝ)}
    (h1 : q.1.2 ∈ Ioo (0 : ℝ) 1) (h2 : q.2.2 ∈ Ioo (0 : ℝ) 1) :
    chordForm T (moveChord φ q) = chordForm T' q := by
  unfold chordForm moveChord
  rw [h.slope_eq h1, h.slope_eq h2, h.planar_eq (Ioo_subset_Icc_self h1),
    h.planar_eq (Ioo_subset_Icc_self h2)]

/-- A level of a slab is regular exactly if it is a regular level of the whole tangle. -/
theorem isRegularLevel_iff (h : IsSlab T' T δ φ) (h0 : 0 ≤ δ) (h1 : δ + T'.height ≤ T.height)
    {t : ℝ} (ht : t ∈ Ioo 0 T'.height) : IsRegularLevel T (t + δ) ↔ IsRegularLevel T' t := by
  have hI : ∀ {i s}, s ∈ Icc (0 : ℝ) 1 → T'.arcHeight i s = t → s ∈ Ioo (0 : ℝ) 1 :=
    fun {i} _ hs hst => T'.mem_Ioo_of_arcHeight_mem_Ioo i hs (hst ▸ ht)
  constructor
  · rintro ⟨-, -, hr⟩
    refine ⟨ht.1, ht.2, fun i s hs hst => ?_⟩
    rw [h.deriv_arcHeight (hI hs hst)]
    exact mul_ne_zero (hr i _ (h.mem i s hs) (by rw [h.arcHeight_eq hs, hst]))
      ((h.diffeo i).deriv_pos s).ne'
  · rintro ⟨-, -, hr⟩
    refine ⟨by linarith [ht.1], by linarith [ht.2], fun i u hu hut => ?_⟩
    obtain ⟨s, hs, rfl⟩ := h.onto i u hu (by rw [hut]; constructor <;> linarith [ht.1, ht.2])
    have hst : T'.arcHeight i s = t := by
      have := h.arcHeight_eq (i := i) hs
      linarith
    have h2 := hr i s hs hst
    rw [h.deriv_arcHeight (hI hs hst)] at h2
    exact left_ne_zero_of_mul h2

/-- The chords of the whole tangle at a level of a slab are the chords of the slab. -/
theorem isChord_iff (h : IsSlab T' T δ φ) {t : ℝ} (ht : t ∈ Ioo 0 T'.height)
    {q : (Fin m × ℝ) × (Fin m × ℝ)} :
    IsChord T (t + δ) q ↔ ∃ r, IsChord T' t r ∧ moveChord φ r = q := by
  have hlex : ∀ {i i' : Fin m} {s s' : ℝ},
      toLex (i, φ i s) < toLex (i', φ i' s') ↔ toLex (i, s) < toLex (i', s') := by
    intro i i' s s'
    rw [Prod.Lex.toLex_lt_toLex, Prod.Lex.toLex_lt_toLex]
    refine or_congr Iff.rfl (and_congr_right fun e => ?_)
    obtain rfl : i = i' := e
    exact (h.diffeo i).strictMono.lt_iff_lt
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have hm : ∀ {x}, x = t + δ → x ∈ Ioo δ (δ + T'.height) := fun e => by
      rw [e]
      constructor <;> linarith [ht.1, ht.2]
    obtain ⟨s, hs, e⟩ := h.onto q.1.1 q.1.2 h1 (hm h3)
    obtain ⟨s', hs', e'⟩ := h.onto q.2.1 q.2.2 h2 (hm h4)
    have e1 : q = ((q.1.1, φ q.1.1 s), (q.2.1, φ q.2.1 s')) := by rw [e, e']
    refine ⟨((q.1.1, s), (q.2.1, s')), ⟨hs, hs', ?_, ?_, ?_⟩, e1.symm⟩
    · have := h.arcHeight_eq (i := q.1.1) hs
      rw [e, h3] at this
      exact (add_right_cancel this).symm
    · have := h.arcHeight_eq (i := q.2.1) hs'
      rw [e', h4] at this
      exact (add_right_cancel this).symm
    · rw [e1] at h5
      exact hlex.1 h5
  · rintro ⟨r, ⟨h1, h2, h3, h4, h5⟩, rfl⟩
    exact ⟨h.mem _ _ h1, h.mem _ _ h2, (h.arcHeight_eq h1).trans (congrArg (· + δ) h3),
      (h.arcHeight_eq h2).trans (congrArg (· + δ) h4), hlex.2 h5⟩

/-- The signs and the form of a chord of a slab between its bottom and its top are those of the
chord of the whole tangle. -/
theorem sign_mul_chordForm_eq (h : IsSlab T' T δ φ) {t : ℝ} (ht : t ∈ Ioo 0 T'.height)
    {q : (Fin m × ℝ) × (Fin m × ℝ)} (hq : IsChord T' t q) :
    sign T (moveChord φ q).1 * sign T (moveChord φ q).2 * chordForm T (moveChord φ q) =
      sign T' q.1 * sign T' q.2 * chordForm T' q := by
  have h1 := T'.mem_Ioo_of_arcHeight_mem_Ioo q.1.1 hq.1 (hq.2.2.1 ▸ ht)
  have h2 := T'.mem_Ioo_of_arcHeight_mem_Ioo q.2.1 hq.2.1 (hq.2.2.2.1 ▸ ht)
  rw [h.chordForm_eq h1 h2]
  exact congrArg₂ (fun a b => a * b * chordForm T' q) (h.sign_eq h1) (h.sign_eq h2)

/-- The maxima of the height inside the strands of a slab are those of the whole tangle. -/
theorem isLocalMax_iff (h : IsSlab T' T δ φ) {i : Fin m} {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    IsLocalMax (T.arcHeight i) (φ i s) ↔ IsLocalMax (T'.arcHeight i) s := by
  have e : map (φ i) (𝓝 s) = 𝓝 (φ i s) := ((h.diffeo i).contDiff.contDiffAt.hasStrictDerivAt
    (by simp)).map_nhds_eq ((h.diffeo i).deriv_pos s).ne'
  unfold IsLocalMax IsMaxFilter
  rw [← e, eventually_map]
  refine eventually_congr ?_
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with u hu
  rw [h.arcHeight_eq (Ioo_subset_Icc_self hu), h.arcHeight_eq (Ioo_subset_Icc_self hs)]
  exact add_le_add_iff_right δ

/-- On a slab in Morse position the critical points of the whole tangle are non-degenerate. -/
theorem deriv_deriv_arcHeight_ne_zero (h : IsSlab T' T δ φ) (hM : T'.IsMorse) {i : Fin m} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (h0 : deriv (T.arcHeight i) (φ i s) = 0) :
    deriv (deriv (T.arcHeight i)) (φ i s) ≠ 0 := by
  have hf : ContDiff ℝ ∞ (T.arcHeight i) := T.contDiff_arcHeight i
  have hf' : ContDiff ℝ ∞ (T'.arcHeight i) := T'.contDiff_arcHeight i
  have hφ : ContDiff ℝ ∞ (φ i) := (h.diffeo i).contDiff
  have hd : ∀ {g : ℝ → ℝ}, ContDiff ℝ ∞ g → ContDiff ℝ ∞ (deriv g) := fun hg =>
    (contDiff_infty_iff_deriv.1 hg).2
  have hg : ContDiff ℝ ∞ fun s => deriv (T.arcHeight i) (φ i s) * deriv (φ i) s :=
    ((hd hf).comp hφ).mul (hd hφ)
  have h1 : EqOn (deriv (T'.arcHeight i)) (fun s => deriv (T.arcHeight i) (φ i s) * deriv (φ i) s)
      (Ioo 0 1) := fun s hs => h.deriv_arcHeight hs
  have hI : closure (Ioo (0 : ℝ) 1) = Icc 0 1 := closure_Ioo zero_ne_one
  have h2 := (h1.closure (hd hf').continuous hg.continuous) (hI.symm ▸ hs)
  have h3 := ((h1.deriv isOpen_Ioo).closure (hd (hd hf')).continuous (hd hg).continuous)
    (hI.symm ▸ hs)
  simp only [h0, zero_mul] at h2
  have h4 : HasDerivAt (fun s => deriv (T.arcHeight i) (φ i s) * deriv (φ i) s)
      (deriv (deriv (T.arcHeight i)) (φ i s) * deriv (φ i) s * deriv (φ i) s +
        deriv (T.arcHeight i) (φ i s) * deriv (deriv (φ i)) s) s :=
    (((hd hf).differentiable (by simp)).differentiableAt.hasDerivAt.comp s
      ((h.diffeo i).hasDerivAt s)).mul
      ((hd hφ).differentiable (by simp)).differentiableAt.hasDerivAt
  rw [h4.deriv, h0, zero_mul, add_zero] at h3
  intro h5
  exact hM.1 i s hs h2 (by rw [h3, h5, zero_mul, zero_mul])

end IsSlab

section Product

variable {p : Fin m → ℝ} {T₁ T₂ : TangleB m 0}

/-- A product of string links in Morse position is in Morse position. -/
theorem isMorse_of_isProduct (h₁ : T₁.IsStringLink p) (h₂ : T₂.IsStringLink p)
    (hT : T.IsStringLink p) (hM₁ : T₁.IsMorse) (hM₂ : T₂.IsMorse) (h : IsProduct T₁ T₂ T) :
    T.IsMorse := by
  obtain ⟨φ, ψ, hφ, hψ, hm⟩ := exists_isSlab h₁ h₂ hT h
  refine ⟨fun i t ht h0 => ?_, fun j => j.elim0⟩
  obtain ⟨e0, e1, e2⟩ := hm i
  rcases le_total t (φ i 1) with h3 | h3
  · obtain ⟨s, hs, rfl⟩ := exists_mem_Icc_of_isIncrDiffeo (hφ.diffeo i) (e0.trans_le ht.1) h3
    exact hφ.deriv_deriv_arcHeight_ne_zero hM₁ hs h0
  · obtain ⟨s, hs, rfl⟩ := exists_mem_Icc_of_isIncrDiffeo (hψ.diffeo i) (e1.symm.trans_le h3)
      (ht.2.trans_eq e2.symm)
    exact hψ.deriv_deriv_arcHeight_ne_zero hM₂ hs h0

/-- The maxima of the height inside a strand of a product of string links in Morse position are
those inside the strands of the two factors. -/
theorem numMaxima_of_isProduct (h₁ : T₁.IsStringLink p) (h₂ : T₂.IsStringLink p)
    (hT : T.IsStringLink p) (hM₁ : T₁.IsMorse) (hM₂ : T₂.IsMorse) (h : IsProduct T₁ T₂ T)
    (i : Fin m) : numMaxima T i = numMaxima T₁ i + numMaxima T₂ i := by
  obtain ⟨φ, ψ, hφ, hψ, hm⟩ := exists_isSlab h₁ h₂ hT h
  obtain ⟨e0, e1, e2⟩ := hm i
  have hfin : ∀ {L : TangleB m 0}, L.IsMorse →
      {s : ℝ | s ∈ Ioo (0 : ℝ) 1 ∧ IsLocalMax (L.arcHeight i) s}.Finite := fun hL =>
    (hL.finite_critical_arc i).subset fun s hs => ⟨Ioo_subset_Icc_self hs.1, hs.2.deriv_eq_zero⟩
  -- above the level where the factors meet there are points of the strand near their meeting point
  have hmid : ¬ IsLocalMax (T.arcHeight i) (φ i 1) := by
    intro hmax
    have h3 := (hφ.diffeo i).contDiff.continuous.continuousAt.eventually hmax
    obtain ⟨s, h4, hs⟩ := ((h3.filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsLT (zero_lt_one (α := ℝ)))).exists
    rw [hφ.arcHeight_eq (Ioo_subset_Icc_self hs), hφ.arcHeight_eq (right_mem_Icc.2 zero_le_one),
      add_le_add_iff_right] at h4
    have h5 : T₁.arcHeight i 1 = 0 := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) (h₁.2 i).2
    exact not_lt.2 (h4.trans_eq h5) (T₁.arcHeight_mem_Ioo i hs).1
  have hunion : {s : ℝ | s ∈ Ioo (0 : ℝ) 1 ∧ IsLocalMax (T.arcHeight i) s} =
      φ i '' {s : ℝ | s ∈ Ioo (0 : ℝ) 1 ∧ IsLocalMax (T₁.arcHeight i) s} ∪
        ψ i '' {s : ℝ | s ∈ Ioo (0 : ℝ) 1 ∧ IsLocalMax (T₂.arcHeight i) s} := by
    ext t
    constructor
    · rintro ⟨ht, hmax⟩
      rcases le_total t (φ i 1) with h3 | h3
      · obtain ⟨s, hs, rfl⟩ := exists_mem_Icc_of_isIncrDiffeo (hφ.diffeo i) (e0.trans_le ht.1.le) h3
        have hs' : s ∈ Ioo (0 : ℝ) 1 :=
          ⟨lt_of_le_of_ne hs.1 fun h4 => ht.1.ne' (h4 ▸ e0),
            lt_of_le_of_ne hs.2 fun h4 => hmid (h4 ▸ hmax)⟩
        exact Or.inl ⟨s, ⟨hs', (hφ.isLocalMax_iff hs').1 hmax⟩, rfl⟩
      · obtain ⟨s, hs, rfl⟩ := exists_mem_Icc_of_isIncrDiffeo (hψ.diffeo i) (e1.symm.trans_le h3)
          (ht.2.le.trans_eq e2.symm)
        have hs' : s ∈ Ioo (0 : ℝ) 1 :=
          ⟨lt_of_le_of_ne hs.1 fun h4 => hmid (e1 ▸ h4 ▸ hmax),
            lt_of_le_of_ne hs.2 fun h4 => ht.2.ne (h4 ▸ e2)⟩
        exact Or.inr ⟨s, ⟨hs', (hψ.isLocalMax_iff hs').1 hmax⟩, rfl⟩
    · rintro (⟨s, ⟨hs, hmax⟩, rfl⟩ | ⟨s, ⟨hs, hmax⟩, rfl⟩)
      · exact ⟨⟨e0.symm.trans_lt ((hφ.diffeo i).strictMono hs.1),
          ((hφ.diffeo i).strictMono hs.2).trans_le (hφ.mem i 1 (right_mem_Icc.2 zero_le_one)).2⟩,
          (hφ.isLocalMax_iff hs).2 hmax⟩
      · exact ⟨⟨(hψ.mem i 0 (left_mem_Icc.2 zero_le_one)).1.trans_lt
          ((hψ.diffeo i).strictMono hs.1), ((hψ.diffeo i).strictMono hs.2).trans_eq e2⟩,
          (hψ.isLocalMax_iff hs).2 hmax⟩
  have hdisj : Disjoint (φ i '' {s : ℝ | s ∈ Ioo (0 : ℝ) 1 ∧ IsLocalMax (T₁.arcHeight i) s})
      (ψ i '' {s : ℝ | s ∈ Ioo (0 : ℝ) 1 ∧ IsLocalMax (T₂.arcHeight i) s}) := by
    rw [Set.disjoint_left]
    rintro _ ⟨s, ⟨hs, -⟩, rfl⟩ ⟨s', ⟨hs', -⟩, e⟩
    have h3 := (hφ.diffeo i).strictMono hs.2
    have h4 := (hψ.diffeo i).strictMono hs'.1
    linarith
  unfold numMaxima
  rw [hunion, ncard_union_eq hdisj ((hfin hM₁).image _) ((hfin hM₂).image _),
    ncard_image_of_injective _ (hφ.diffeo i).strictMono.injective,
    ncard_image_of_injective _ (hψ.diffeo i).strictMono.injective]

end Product

end FurtherTheory.StringLinkIntegral

end
