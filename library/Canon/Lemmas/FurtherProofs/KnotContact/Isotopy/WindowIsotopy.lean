/-
Windows of lengths along isotopies.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.FoldSteps
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.Isotopic
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.LocalSteps
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.WindowCocycles

/-!
# Windows along isotopies

A knot and a point are moved, and meanwhile no mixed chord has one of the lengths `L₁` and `L₂`, and
all pure chords are longer.  Then the chords with lengths between `L₁` and `L₂` have no cocycles but
zero if there are none of these chords in the end.

## Main definitions

* `KnotContact.HasWindow K p L₁ L₂ δ`: the lengths of the mixed chords differ from `L₁` and `L₂`.
* `KnotContact.HasEmptyWindow K p L₁ L₂`: there is no mixed chord between these lengths.

## Main results

* `KnotContact.LinkChoices.isWindowTrivial_of_family`: windows that can be emptied are trivial.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KnotContact

/-- The pure chords are longer than `L₂`, and the lengths of the mixed chords differ from `L₁` and
`L₂` by more than `δ`. -/
def HasWindow (K : SpaceKnot) (p : Space) (L₁ L₂ δ : ℝ) : Prop :=
  ∀ c : LinkChord K p, (c.IsPure → L₂ < c.length) ∧
    (¬ c.IsPure → δ < |c.length - L₁| ∧ δ < |c.length - L₂|)

/-- Windows are stable. -/
theorem HasWindow.eventually {K : ℕ → SpaceKnot} {K₀ : SpaceKnot} {p : ℕ → Space} {p₀ : Space}
    {L₁ L₂ : ℝ} {δ : ℕ → ℝ} {δ₀ : ℝ} (h : HasWindow K₀ p₀ L₁ L₂ δ₀) (hK : KnotTendsto K K₀)
    (hp : Tendsto p atTop (𝓝 p₀)) (hne : ∀ s, K₀ 0 s ≠ p₀) (hδ : Tendsto δ atTop (𝓝 δ₀)) :
    ∀ᶠ n in atTop, HasWindow (K n) (p n) L₁ L₂ (δ n) := by
  refine eventually_forall_linkChord hK hp hne fun c V hν hc hlike => ?_
  have hl : Tendsto (fun i : Σ n, LinkChord (K n) (p n) => i.2.length) V (𝓝 c.length) :=
    (continuous_snd.tendsto c.place).comp hc
  have hL (L : ℝ) : Tendsto (fun i : Σ n, LinkChord (K n) (p n) => |i.2.length - L|) V
      (𝓝 |c.length - L|) := (hl.sub_const L).abs
  by_cases hcp : c.IsPure
  · filter_upwards [hlike, hl.eventually_const_lt ((h c).1 hcp)] with i h1 h2
    exact ⟨fun _ => h2, fun h3 => absurd (h1.1.2 hcp) h3⟩
  · obtain ⟨h1, h2⟩ := (h c).2 hcp
    filter_upwards [hlike, (hδ.comp hν).eventually_lt (hL L₁) h1,
      (hδ.comp hν).eventually_lt (hL L₂) h2] with i h3 h4 h5
    exact ⟨fun h6 => absurd (h3.1.1 h6) hcp, fun _ => ⟨h4, h5⟩⟩

/-- No mixed chord has a length from `L₁` to `L₂`. -/
def HasEmptyWindow (K : SpaceKnot) (p : Space) (L₁ L₂ : ℝ) : Prop :=
  ∀ c : LinkChord K p, ¬ c.IsPure → c.length ∉ Icc L₁ L₂

/-- Empty windows are stable. -/
theorem HasEmptyWindow.eventually {K : ℕ → SpaceKnot} {K₀ : SpaceKnot} {p : ℕ → Space} {p₀ : Space}
    {L₁ L₂ : ℝ} (h : HasEmptyWindow K₀ p₀ L₁ L₂) (hK : KnotTendsto K K₀)
    (hp : Tendsto p atTop (𝓝 p₀)) (hne : ∀ s, K₀ 0 s ≠ p₀) :
    ∀ᶠ n in atTop, HasEmptyWindow (K n) (p n) L₁ L₂ := by
  refine eventually_forall_linkChord hK hp hne fun c V hν hc hlike => ?_
  have hl : Tendsto (fun i : Σ n, LinkChord (K n) (p n) => i.2.length) V (𝓝 c.length) :=
    (continuous_snd.tendsto c.place).comp hc
  by_cases hcp : c.IsPure
  · exact hlike.mono fun i h1 h2 => absurd (h1.1.2 hcp) h2
  · filter_upwards [hl.eventually (isClosed_Icc.isOpen_compl.mem_nhds (h c hcp))] with i h1 _
    exact h1

section Isotopy

variable {F : ℝ → SpaceKnot} {P : ℝ → Space} {L₁ L₂ : ℝ}

/-- Knots near the members of a family converge to a member. -/
private theorem knotTendsto_of_wave (hF : ContDiff ℝ ∞ fun x : ℝ × ℝ => F x.1 0 x.2) {β : ℝ → ℝ}
    (hβ : ContDiff ℝ ∞ β) {t : ℕ → ℝ} {t₀ : ℝ} (ht : Tendsto t atTop (𝓝 t₀))
    {c : ℕ → Fin 9 → Fin 3 → ℂ} (hc : Tendsto c atTop (𝓝 0)) {K : ℕ → SpaceKnot}
    (hK : ∀ n s, K n 0 s = F (t n) 0 s + β (t n) • wave (c n) s) : KnotTendsto K (F t₀) := by
  refine knotTendsto_of_contDiff (f := fun x : (ℝ × (Fin 9 → Fin 3 → ℂ)) × ℝ =>
    F x.1.1 0 x.2 + β x.1.1 • wave x.1.2 x.2) ?_ (ht.prodMk_nhds hc) hK fun s => ?_
  · have h1 : ContDiff ℝ ∞ fun x : (ℝ × (Fin 9 → Fin 3 → ℂ)) × ℝ => x.1.1 := contDiff_fst.fst
    exact (hF.comp (h1.prodMk contDiff_snd)).add
      ((hβ.comp h1).smul (contDiff_wave.comp (contDiff_fst.snd.prodMk contDiff_snd)))
  · have h1 : wave 0 s = 0 := by simpa using wave_smul 0 0 s
    simp [h1]

/-- A family with a window, empty at the end, can be moved into general position. -/
private theorem exists_generic_window (hF : ContDiff ℝ ∞ fun x : ℝ × ℝ => F x.1 0 x.2)
    (hP : ContDiff ℝ ∞ P) (hne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s, F t 0 s ≠ P t)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, HasWindow (F t) (P t) L₁ L₂ 0)
    (h1 : HasEmptyWindow (F 1) (P 1) L₁ L₂) :
    ∃ (G : ℝ → SpaceKnot) (Q : ℝ → Space) (δ : ℝ), ContDiff ℝ ∞ (fun x : ℝ × ℝ => G x.1 0 x.2) ∧
      ContDiff ℝ ∞ Q ∧ G 0 = F 0 ∧ Q 0 = P 0 ∧ 0 < δ ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasWindow (G t) (Q t) L₁ L₂ δ) ∧
      (∀ t ∈ Icc (1 - δ) 1, HasEmptyWindow (G t) (Q t) L₁ L₂) ∧
      ∀ t ∈ Ioc (0 : ℝ) 1, HasSimpleFolds G Q t ∧
        HasSimpleLines (unitConormal (G t) ∪ unitFibre (Q t)) := by
  let τ := Real.smoothTransition
  have hτ : ContDiff ℝ ∞ τ := Real.smoothTransition.contDiff
  have hβ : ContDiff ℝ ∞ fun t => τ t * τ (2 - t) := hτ.mul (hτ.comp (by fun_prop))
  have hβ0 (t : ℝ) : τ t * τ (2 - t) = 0 ↔ t ≤ 0 ∨ 2 ≤ t := by
    rw [mul_eq_zero, Real.smoothTransition.zero_iff_nonpos, Real.smoothTransition.zero_iff_nonpos,
      sub_nonpos]
  have hc : HasCompactSupport fun t => τ t * τ (2 - t) :=
    .of_support_subset_isCompact (isCompact_Icc (a := (0 : ℝ)) (b := 2)) fun t ht => by
      rw [Function.mem_support, ne_eq, hβ0, not_or, not_le, not_le] at ht
      exact ⟨ht.1.le, ht.2.le⟩
  choose c G Q hcn hG hQ hGs hQs h₀ h₁ using fun n : ℕ =>
    exists_generic_family hF hP hβ hc (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
  have hc0 : Tendsto c atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => (hcn n).le) tendsto_one_div_add_atTop_nhds_zero_nat
  -- members of the families converge
  have hlim {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {t : ℕ → ℝ} {t₀ : ℝ}
      (ht : Tendsto t atTop (𝓝 t₀)) : KnotTendsto (fun n => G (φ n) (t n)) (F t₀) ∧
        Tendsto (fun n => Q (φ n) (t n)) atTop (𝓝 (P t₀)) := by
    have h2 := hc0.comp hφ
    refine ⟨knotTendsto_of_wave hF hβ ht (h2.fst_nhds) fun n => hG _ _, ?_⟩
    have h3 := ((hP.continuous.tendsto t₀).comp ht).add
      (((hβ.continuous.tendsto t₀).comp ht).smul h2.snd_nhds)
    simpa [hQ, Function.comp_def] using h3
  have hδ (n : ℕ) : (0 : ℝ) < 1 / (n + 1) := Nat.one_div_pos_of_nat
  have hex (I : Set ℝ) (hI : I.Nonempty) (p : ℝ → Prop) : ∃ t ∈ I, p t → ∀ t' ∈ I, p t' := by
    by_contra! hc
    obtain ⟨t, ht⟩ := hI
    obtain ⟨-, t', ht', h2⟩ := hc t ht
    exact h2 (hc t' ht').1
  choose t ht ht' using fun n : ℕ => hex (Icc 0 1) (nonempty_Icc.2 zero_le_one) fun t =>
    HasWindow (G n t) (Q n t) L₁ L₂ (1 / (n + 1))
  choose u hu hu' using fun n : ℕ => hex (Icc (1 - 1 / (n + 1)) 1)
    (nonempty_Icc.2 (sub_le_self 1 (hδ n).le)) fun t => HasEmptyWindow (G n t) (Q n t) L₁ L₂
  obtain ⟨t₀, ht₀, φ, hφ, hφt⟩ := isCompact_Icc.tendsto_subseq ht
  have hu1 : Tendsto u atTop (𝓝 1) := tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_sub (1 : ℝ)) tendsto_const_nhds
    (fun n => (hu n).1) fun n => (hu n).2
  have h2 := hlim hφ.tendsto_atTop hφt
  have h3 := hlim hφ.tendsto_atTop (hu1.comp hφ.tendsto_atTop)
  obtain ⟨n, h4, h5⟩ := (((h t₀ ht₀).eventually h2.1 h2.2 (hne t₀ ht₀)
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)).and
      (h1.eventually h3.1 h3.2 (hne 1 (right_mem_Icc.2 zero_le_one)))).exists
  have h6 := h₀ (φ n) 0 ((hβ0 0).2 (.inl le_rfl))
  exact ⟨G (φ n), Q (φ n), 1 / (φ n + 1), hGs _, hQs _, h6.1, h6.2, hδ _, ht' _ h4, hu' _ h5,
    fun t ht => h₁ _ t fun h7 => ((hβ0 t).1 h7).elim ht.1.not_ge fun h8 => by linarith [ht.2]⟩

/-- If the ranks follow the lengths, they see which mixed chords are shorter than the bounds of a
window. -/
private theorem isBelow_of_le {K K' : SpaceKnot} {p p' : Space} {δ : ℝ} {w : LinkChord K p → ℕ}
    {w' : LinkChord K' p' → ℕ} (hL : L₁ ≤ L₂) (h : HasWindow K p L₁ L₂ δ)
    (h' : HasWindow K' p' L₁ L₂ δ) (hl : HasLengthRanks w w' δ) (L : ℝ) (hL' : L = L₁ ∨ L = L₂)
    (x y : LinkChord K p ⊕ LinkChord K' p') (hxy : x.elim w w' ≤ y.elim w w')
    (hy : y.elim (LinkChord.IsBelow L) (LinkChord.IsBelow L)) :
    x.elim (LinkChord.IsBelow L) (LinkChord.IsBelow L) := by
  have h1 : (x.elim LinkChord.IsPure LinkChord.IsPure →
      L₂ < x.elim LinkChord.length LinkChord.length) := by
    cases x
    exacts [(h _).1, (h' _).1]
  have h2 : y.elim LinkChord.length LinkChord.length + δ < L := by
    have h3 : δ < |y.elim LinkChord.length LinkChord.length - L| ∧
        y.elim LinkChord.length LinkChord.length < L := by
      cases y
      · exact ⟨hL'.elim (fun e => e ▸ ((h _).2 hy.1).1) fun e => e ▸ ((h _).2 hy.1).2, hy.2⟩
      · exact ⟨hL'.elim (fun e => e ▸ ((h' _).2 hy.1).1) fun e => e ▸ ((h' _).2 hy.1).2, hy.2⟩
    rw [abs_of_neg (sub_neg.2 h3.2)] at h3
    linarith [h3.1]
  have h3 := (hl x y hxy).trans h2
  have h4 : L ≤ L₂ := by rcases hL' with rfl | rfl <;> [exact hL; exact le_rfl]
  cases x
  exacts [⟨fun h5 => (h1 h5).not_ge (h3.le.trans h4), h3⟩,
    ⟨fun h5 => (h1 h5).not_ge (h3.le.trans h4), h3⟩]

/-- Windows are trivial on both sides of small steps up and down. -/
private theorem isWindowTrivial_iff {K K' : SpaceKnot} {D : LinkChoices K}
    {D' : LinkChoices K'} {I Q Q' : Type} {e : I ⊕ (Q ⊕ Q) ≃ LinkChord K D.point}
    {e' : I ⊕ (Q' ⊕ Q') ≃ LinkChord K' D'.point} {w : I ⊕ Q → ℕ} {w' : I ⊕ Q' → ℕ} {δ : ℝ}
    (hL : L₁ ≤ L₂) (h : HasWindow K D.point L₁ L₂ δ) (h' : HasWindow K' D'.point L₁ L₂ δ)
    (hl : HasLengthRanks (fun x => w (pairName e x)) (fun x => w' (pairName e' x)) δ)
    (hC : ∃ C : Cobordism K D.point D.acs K' D'.point D'.acs, C.IsSmallStep e e' w w')
    (hC' : ∃ C : Cobordism K' D'.point D'.acs K D.point D.acs, C.IsSmallStep e' e w' w)
    (A : Type) [CommRing A] : D.IsWindowTrivial A L₁ L₂ ↔ D'.IsWindowTrivial A L₁ L₂ := by
  obtain ⟨C, hC⟩ := hC
  obtain ⟨C', hC'⟩ := hC'
  refine ⟨hC'.isWindowTrivial (isBelow_of_le hL h' h fun x y hxy => ?_),
    hC.isWindowTrivial (isBelow_of_le hL h h' hl)⟩
  rcases x with x | x <;> rcases y with y | y
  exacts [hl (.inr x) (.inr y) hxy, hl (.inr x) (.inl y) hxy, hl (.inl x) (.inr y) hxy,
    hl (.inl x) (.inl y) hxy]

/-- Windows are trivial on both sides of a fold. -/
private theorem exists_isWindowTrivial_iff (hL : L₁ ≤ L₂)
    (hF : ContDiff ℝ ∞ fun x : ℝ × ℝ => F x.1 0 x.2) (hP : ContDiff ℝ ∞ P) {δ : ℝ} (hδ : 0 < δ)
    (hw : ∀ t ∈ Icc (0 : ℝ) 1, HasWindow (F t) (P t) L₁ L₂ δ) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1)
    (h : HasSimpleFolds F P t₀) (hl : HasSimpleLines (unitConormal (F t₀) ∪ unitFibre (P t₀)))
    (A : Type) [CommRing A] {ε : ℝ} (hε : 0 < ε) :
    ∃ t ∈ Ioo (t₀ - ε) t₀, ∃ t' ∈ Ioo t₀ (t₀ + ε), ∃ (D : LinkChoices (F t))
      (D' : LinkChoices (F t')), D.point = P t ∧ D'.point = P t' ∧
        (D.IsWindowTrivial A L₁ L₂ ↔ D'.IsWindowTrivial A L₁ L₂) := by
  obtain ⟨η, hη, h1, h2, h3, h4⟩ : ∃ η > 0, η ≤ ε ∧ η ≤ δ ∧ η ≤ t₀ ∧ η ≤ 1 - t₀ :=
    ⟨min (min ε δ) (min t₀ (1 - t₀)), lt_min (lt_min hε hδ) (lt_min ht₀.1 (sub_pos.2 ht₀.2)),
      by simp, by simp, by simp, by simp⟩
  obtain ⟨t, ht, t', ht', J, J', hJ, hJ', I, Q, Q', _, _, _, e, e', w, w', h5, hC, hC'⟩ :=
    h.exists_isSmallStep hF hP hl hη
  have h6 := hw t ⟨by linarith [ht.1], by linarith [ht.2, ht₀.2]⟩
  have h7 := hw t' ⟨by linarith [ht'.1, ht₀.1], by linarith [ht'.2]⟩
  obtain ⟨D, hD, rfl⟩ := hJ.2.exists_linkChoices
  obtain ⟨D', hD', rfl⟩ := hJ'.2.exists_linkChoices
  refine ⟨t, ⟨by linarith [ht.1], ht.2⟩, t', ⟨ht'.1, by linarith [ht'.2]⟩, D, D', hD, hD', ?_⟩
  generalize P t = p at hD e h5 hC hC' h6
  generalize P t' = p' at hD' e' h5 hC hC' h7
  subst hD hD'
  exact isWindowTrivial_iff hL h6 h7 (fun x y hxy => (h5 x y hxy).trans_le (by linarith)) hC hC' A

/-- **Windows that can be emptied are trivial.**  The knot and the point are moved, and the bounds
of the window are never lengths of mixed chords, until no such chord is in the window. -/
theorem LinkChoices.isWindowTrivial_of_family (hL : L₁ ≤ L₂)
    (hF : ContDiff ℝ ∞ fun x : ℝ × ℝ => F x.1 0 x.2) (hP : ContDiff ℝ ∞ P)
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s, F t 0 s ≠ P t)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, HasWindow (F t) (P t) L₁ L₂ 0)
    (h1 : HasEmptyWindow (F 1) (P 1) L₁ L₂) (D : LinkChoices (F 0)) (hD : D.point = P 0)
    (A : Type) [CommRing A] : D.IsWindowTrivial A L₁ L₂ := by
  obtain ⟨G, Q, δ, hG, hQ, hG0, hQ0, hδ, hw, he, hgen⟩ := exists_generic_window hF hP hne h h1
  rw [← hQ0] at hD
  generalize F 0 = K at hG0 D
  subst hG0
  have h0 : HasMorseLinkChords (G 0) (Q 0) := hD ▸ D.isRegular.nondegenerate.hasMorseLinkChords
  have hfin : {t ∈ Icc (0 : ℝ) 1 | ¬ HasMorseLinkChords (G t) (Q t)}.Finite := by
    refine finite_of_isolated isCompact_Icc (fun t ht => ht.1) fun t ht => ?_
    rcases ht.1.eq_or_lt with rfl | h2
    · exact ((h0.eventually hG hQ).filter_mono nhdsWithin_le_nhds).mono fun u hu h => h.2 hu
    · exact ((hgen t ⟨h2, ht.2⟩).1.eventually_hasMorseLinkChords hG hQ).mono
        fun u hu h => h.2 hu
  have hgen' : IsGenericIsotopy G Q := ⟨hG, hQ.continuous,
    (hfin.union (finite_singleton 0)).subset fun t ht => by
      rcases ht.1.1.eq_or_lt with rfl | h2
      · exact .inr rfl
      · exact .inl ⟨ht.1, fun h3 => ht.2 ⟨h3, (hgen t ⟨h2, ht.1.2⟩).2⟩⟩⟩
  obtain ⟨T, hT, hTn⟩ :=
    (Ioo_infinite (max_lt (sub_lt_self 1 hδ) one_pos)).exists_notMem_finite hfin
  rw [mem_Ioo, max_lt_iff] at hT
  have hTI : T ∈ Icc (0 : ℝ) 1 := ⟨hT.1.2.le, hT.2.le⟩
  have hTg : HasMorseLinkChords (G T) (Q T) := by_contra fun hc => hTn ⟨hTI, hc⟩
  have hdense (R : ℝ) (K : SpaceKnot) (p : Space) (J : Phase → Phase →L[ℝ] Phase)
      (h2 : HasMorseLinkChords K p) (h3 : HasSimpleLines (unitConormal K ∪ unitFibre p))
      (hJ : IsAdmissible J) (hK : ∀ s, ‖K 0 s‖ < R) (hp : ‖p‖ < R) :
      ∃ J' : ℕ → Phase → Phase →L[ℝ] Phase, (∀ n, ∃ x : Σ K : SpaceKnot, LinkChoices K,
        x.1 = K ∧ x.2.point = p ∧ x.2.acs = J' n) ∧ StructureTendsto R J' J := by
    obtain ⟨J', hJ', h4⟩ := hJ.exists_isRegularStructure (ι := Unit) (fun _ => h2) (fun _ => h3)
      fun _ => ⟨hK, hp⟩
    exact ⟨J', fun n => (h4 n ()).2.1.exists_linkChoices.imp' (fun D => ⟨K, D⟩)
      fun D hD => ⟨rfl, hD⟩, hJ'⟩
  have hadm {K : SpaceKnot} (D : LinkChoices K) : IsAdmissible D.acs :=
    ⟨D.isRegular.cylindrical, D.isRegular.standard_at_infinity⟩
  have hG' := hgen'.part le_rfl hT.1.2 hT.2.le
  obtain ⟨R, hR⟩ := hG'.exists_bound
  have hR1 := hR 1 (right_mem_Icc.2 zero_le_one)
  simp only [zero_add, sub_zero, mul_one] at hG' hR1
  obtain ⟨J', hJ', -⟩ := hdense R _ _ _ hTg (hgen T ⟨hT.1.2, hT.2.le⟩).2 (hadm D) hR1.1 hR1.2
  obtain ⟨⟨_, D'⟩, rfl, hD', -⟩ := hJ' 0
  have he' : HasEmptyWindow (G T) D'.point L₁ L₂ := hD' ▸ he T ⟨hT.1.1.le, hT.2.le⟩
  have hend : D'.IsWindowTrivial A L₁ L₂ := fun M _ C φ hφ => funext fun c => by
    by_contra hc
    obtain ⟨-, h2, h3⟩ := hφ.support c hc
    exact he' c h2.1 ⟨not_lt.1 fun h4 => h3 ⟨h2.1, h4⟩, h2.2.le⟩
  refine (rel_of_isGenericIsotopy_of_fold (D := Σ K : SpaceKnot, LinkChoices K)
    (rel := fun x y => x.2.IsWindowTrivial A L₁ L₂ ↔ y.2.IsWindowTrivial A L₁ L₂)
    (IsDatum := fun x K p J => x.1 = K ∧ x.2.point = p ∧ x.2.acs = J) Iff.symm Iff.trans ?_
    exists_isStructurePath hdense ?_ hG' (by simpa using h0) (by simpa using hTg) ?_
    (x := ⟨G 0, D⟩) (x' := ⟨G T, D'⟩) ⟨by simp, by simpa using hD, rfl⟩
    ⟨by simp, by simpa using hD', rfl⟩).2 hend
  · rintro ⟨K, D⟩ _ _ _ ⟨rfl, rfl, rfl⟩
    exact hadm D
  · intro R t₀ ht₀ J₀ h2 hJ₀ K K' p p' J J' x x' h3 h4 h5 h6 h7 h8 hx hx'
    obtain rfl : K = fun n => (x n).1 := funext fun n => (hx n).1.symm
    obtain rfl : K' = fun n => (x' n).1 := funext fun n => (hx' n).1.symm
    obtain rfl : p = fun n => (x n).2.point := funext fun n => (hx n).2.1.symm
    obtain rfl : p' = fun n => (x' n).2.point := funext fun n => (hx' n).2.1.symm
    obtain rfl : J = fun n => (x n).2.acs := funext fun n => (hx n).2.2.symm
    obtain rfl : J' = fun n => (x' n).2.acs := funext fun n => (hx' n).2.2.symm
    have h9 := hw (T * t₀) ⟨mul_nonneg hTI.1 ht₀.1, mul_le_one₀ hTI.2 ht₀.1 ht₀.2⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((h9.eventually h3 h5 h2.notMem tendsto_const_nhds).and
      (h9.eventually h4 h6 h2.notMem tendsto_const_nhds))
    have hNt := tendsto_add_atTop_nat N
    obtain ⟨n, -, -, e, e', w, w', hl, hC, hC'⟩ := h2.exists_isSmallStep
      (fun m V hV => hNt.eventually (h3 m V hV)) (fun m V hV => hNt.eventually (h4 m V hV))
      (h5.comp hNt) (h6.comp hNt) hJ₀ (h7.comp hNt) (h8.comp hNt) (fun n => hadm _)
      (fun n => hadm _) hδ
    exact ⟨n + N, isWindowTrivial_iff hL (hN _ le_add_self).1 (hN _ le_add_self).2 hl hC hC' A⟩
  · intro t₀ ht₀ _ ε hε
    have ht₁ : T * t₀ ∈ Ioo (0 : ℝ) 1 := ⟨mul_pos hT.1.2 ht₀.1, mul_lt_one_of_nonneg_of_lt_one_left
      hTI.1 hT.2 ht₀.2.le⟩
    obtain ⟨t, ht, t', ht', D₁, D₂, h2, h3, h4⟩ := exists_isWindowTrivial_iff hL hG hQ hδ hw ht₁
      (hgen _ ⟨ht₁.1, ht₁.2.le⟩).1 (hgen _ ⟨ht₁.1, ht₁.2.le⟩).2 A (mul_pos hT.1.2 hε)
    have hT0 (t : ℝ) : T * (t / T) = t := mul_div_cancel₀ t hT.1.2.ne'
    refine ⟨t / T, ?_, t' / T, ?_, ⟨_, D₁⟩, ⟨_, D₂⟩, _, _, ⟨by rw [hT0], by rw [hT0, h2], rfl⟩,
      ⟨by rw [hT0], by rw [hT0, h3], rfl⟩, h4⟩
    · rw [mem_Ioo, lt_div_iff₀' hT.1.2, div_lt_iff₀' hT.1.2, mul_sub]
      exact ht
    · rw [mem_Ioo, lt_div_iff₀' hT.1.2, div_lt_iff₀' hT.1.2, mul_add]
      exact ht'

end Isotopy

end KnotContact

end
