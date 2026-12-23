/-
The cut-off families of pictures of Morse knots are regular and keep the order of their end
levels (for the invariance of the Kontsevich integral; Chmutov, Duzhin and Mostovoy,
Introduction to Vassiliev knot invariants, Sections 8.4 to 8.7).
-/
import Canon.Lemmas.Kontsevich.Invariance.FormBound
import Canon.Lemmas.Kontsevich.Invariance.Variation
import Canon.Lemmas.Order.FinitePositive

/-!
# Cut-off families are regular

A family of pictures of Morse knots is cut off near its critical points
(`PictureFamily.trunc`), and a single picture is cut off by every small size
(`Picture.truncFamily`).  This file shows that these families are regular in the sense of
`PictureFamily.IsRegularOn`, and that the end levels of their edges keep their order
(`PictureFamily.HasConstantOrderOn`): for the cut-off of a family in the time near a compact
interval of times at which the critical levels are pairwise different, and for the family of
the cut-offs of one picture near every size of the cut outside a finite set.

## Main results

* `PictureFamily.IsMorseLikeOn.exists_isRegularOn_trunc`: the cut-offs of a family are regular
  in the time.
* `PictureFamily.IsMorseLikeOn.exists_hasConstantOrderOn_trunc`: while the critical levels are
  pairwise different, their end levels keep their order.
* `PictureFamily.IsMorseLikeOn.exists_isRegularOn_truncFamily`: the cut-offs of one picture are
  regular in the size of the cut, and their end levels keep their order off a finite set of
  sizes.
-/

open scoped ContDiff Topology
open Set

noncomputable section

namespace Kontsevich

namespace Invariance

/-- A property of real numbers that holds on a compact interval and near its two ends holds on
a larger compact interval. -/
theorem exists_Icc_of_eventually {P : ℝ → Prop} {a b : ℝ} (hP : ∀ u ∈ Icc a b, P u)
    (ha : ∀ᶠ u in 𝓝 a, P u) (hb : ∀ᶠ u in 𝓝 b, P u) :
    ∃ a' b' : ℝ, a' < a ∧ b < b' ∧ ∀ u ∈ Icc a' b', P u := by
  obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff.1 ha
  obtain ⟨ε', hε', h2⟩ := Metric.eventually_nhds_iff.1 hb
  refine ⟨a - ε / 2, b + ε' / 2, by linarith, by linarith, fun u hu => ?_⟩
  rcases lt_or_ge u a with h | h
  · refine h1 ?_
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hu.1]
  rcases lt_or_ge b u with h' | h'
  · refine h2 ?_
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hu.2]
  · exact hP u ⟨h, h'⟩

namespace PictureFamily

namespace IsMorseLikeOn

variable {F : PictureFamily} {Λ : Set ℝ}

/-- The upper end of an edge is the level of one critical point at all times. -/
theorem exists_hi_eq_tipLevel (h : F.IsMorseLikeOn Λ) (e : Fin F.c) :
    ∃ p : Fin F.c, ∀ u ∈ Λ, F.hi e u = (F.pic u).tipLevel p := by
  obtain ⟨p, he, hp⟩ := h.exists_tip e true
  exact ⟨p, fun u hu => by rw [h.tipLevel_eq he hu, if_pos hp]⟩

/-- The lower end of an edge is the level of one critical point at all times. -/
theorem exists_lo_eq_tipLevel (h : F.IsMorseLikeOn Λ) (e : Fin F.c) :
    ∃ p : Fin F.c, ∀ u ∈ Λ, F.lo e u = (F.pic u).tipLevel p := by
  obtain ⟨p, he, hp⟩ := h.exists_tip e false
  have hp' : ¬F.up p = true := by
    rw [hp]
    exact Bool.false_ne_true
  exact ⟨p, fun u hu => by rw [h.tipLevel_eq he hu, if_neg hp']⟩

/-- The cut-offs of a family of pictures of Morse knots, of all sizes below a bound, are regular
over every open set of times of the family. -/
theorem exists_forall_isRegularOn_trunc (h : F.IsMorseLikeOn Λ) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ U : Set ℝ, IsOpen U → U ⊆ Λ → ∀ η ∈ Ioo 0 η₀,
      (F.trunc η).IsRegularOn U := by
  obtain ⟨f, δ, hδ, hf, -, -⟩ := h.tips
  refine ⟨δ ^ 2 / 2, by positivity, fun U hU hUΛ η hη => ?_⟩
  have hlt : ∀ ξ ∈ U, ∀ e, F.lo e ξ + η < F.hi e ξ - η := fun ξ hξ e => by
    have h1 := ((hf e).2 ξ (hUΛ hξ)).2.1
    have h2 := hη.2
    linarith
  refine ⟨hlt, fun e => ((h.smooth_lo e).mono hUΛ).add contDiffOn_const,
    fun e => ((h.smooth_hi e).mono hUΛ).sub contDiffOn_const, fun e => ?_, ?_⟩
  · refine ⟨{p : ℝ × ℝ | p.1 ∈ U ∧ F.lo e p.1 < p.2 ∧ p.2 < F.hi e p.1}, ?_, ?_, ?_⟩
    · have hc : ContinuousOn (fun p : ℝ × ℝ => (p.2 - F.lo e p.1, F.hi e p.1 - p.2))
          (U ×ˢ (univ : Set ℝ)) := by
        have h1 : ContinuousOn (fun p : ℝ × ℝ => F.lo e p.1) (U ×ˢ (univ : Set ℝ)) :=
          ((h.smooth_lo e).continuousOn.mono hUΛ).comp continuousOn_fst fun p hp => hp.1
        have h2 : ContinuousOn (fun p : ℝ × ℝ => F.hi e p.1) (U ×ˢ (univ : Set ℝ)) :=
          ((h.smooth_hi e).continuousOn.mono hUΛ).comp continuousOn_fst fun p hp => hp.1
        exact (continuousOn_snd.sub h1).prodMk (h2.sub continuousOn_snd)
      have ho := hc.isOpen_inter_preimage (hU.prod isOpen_univ)
        ((isOpen_Ioi (a := (0 : ℝ))).prod (isOpen_Ioi (a := (0 : ℝ))))
      convert ho using 1
      ext p
      simp only [mem_ofPred_eq, mem_inter_iff, mem_prod, mem_univ, and_true, mem_preimage,
        mem_Ioi, sub_pos]
    · rintro p ⟨hp, h1, h2⟩
      have h3 := hη.1
      have h1' : F.lo e p.1 + η ≤ p.2 := h1
      have h2' : p.2 ≤ F.hi e p.1 - η := h2
      exact ⟨hp, by linarith, by linarith⟩
    · exact (h.smooth e).mono fun p hp => ⟨hUΛ hp.1, hp.2⟩
  · intro ξ hξ e g t heg he hg
    have h3 := hη.1
    have he1 : F.lo e ξ + η ≤ t := he.1
    have he2 : t ≤ F.hi e ξ - η := he.2
    have hg1 : F.lo g ξ + η ≤ t := hg.1
    have hg2 : t ≤ F.hi g ξ - η := hg.2
    have hae : F.lo e ξ < t ∧ t < F.hi e ξ := ⟨by linarith, by linarith⟩
    have hag : F.lo g ξ < t ∧ t < F.hi g ξ := ⟨by linarith, by linarith⟩
    exact h.pos_ne ξ (hUΛ hξ) e g t heg hae hag

/-- A compact interval of times of a family of pictures of Morse knots lies inside a larger
interval of times over whose interior the cut-offs of the family, of every small enough size,
are regular families. -/
theorem exists_isRegularOn_trunc (hΛ : IsOpen Λ) (h : F.IsMorseLikeOn Λ) {a b : ℝ} (hab : a ≤ b)
    (hΛab : Icc a b ⊆ Λ) :
    ∃ η₀ a' b' : ℝ, 0 < η₀ ∧ a' < a ∧ b < b' ∧ Icc a' b' ⊆ Λ ∧
      ∀ η ∈ Ioo 0 η₀, (F.trunc η).IsRegularOn (Ioo a' b') := by
  obtain ⟨η₀, hη₀, hreg⟩ := h.exists_forall_isRegularOn_trunc
  obtain ⟨a', b', ha', hb', hsub⟩ := exists_Icc_of_eventually (P := fun u => u ∈ Λ) hΛab
    (hΛ.mem_nhds (hΛab ⟨le_rfl, hab⟩)) (hΛ.mem_nhds (hΛab ⟨hab, le_rfl⟩))
  exact ⟨η₀, a', b', hη₀, ha', hb', hsub,
    hreg _ isOpen_Ioo (Ioo_subset_Icc_self.trans hsub)⟩

/-- Near a time at which the critical levels of a family of pictures of Morse knots are pairwise
different they stay pairwise different. -/
theorem eventually_isStrictAt (hΛ : IsOpen Λ) (h : F.IsMorseLikeOn Λ) {u : ℝ} (hu : u ∈ Λ)
    (hs : F.IsStrictAt u) : ∀ᶠ x in 𝓝 u, F.IsStrictAt x := by
  have key : ∀ p q : Fin F.c, ∀ᶠ x in 𝓝 u,
      (F.pic x).tipLevel p = (F.pic x).tipLevel q → p = q := by
    intro p q
    rcases eq_or_ne p q with hpq | hpq
    · exact Filter.Eventually.of_forall fun _ _ => hpq
    · have hp := (h.continuousOn_tipLevel p).continuousAt (hΛ.mem_nhds hu)
      have hq := (h.continuousOn_tipLevel q).continuousAt (hΛ.mem_nhds hu)
      have hne : (F.pic u).tipLevel p - (F.pic u).tipLevel q ≠ 0 :=
        sub_ne_zero.2 fun e => hpq (hs e)
      exact ((hp.sub hq).eventually_ne hne).mono fun x hx e => absurd (sub_eq_zero.2 e) hx
  have key' := Filter.eventually_all.2 fun p => Filter.eventually_all.2 (key p)
  exact key'.mono fun x hx p q e => hx p q e

/-- On a compact interval of times at which the critical levels of a family of pictures of
Morse knots are pairwise different, any two of them keep their strict order, with a gap that
does not depend on the time. -/
theorem exists_gap_tipLevel (h : F.IsMorseLikeOn Λ) {a b : ℝ} (hΛab : Icc a b ⊆ Λ)
    (hs : ∀ u ∈ Icc a b, F.IsStrictAt u) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ p q : Fin F.c, p ≠ q →
      (∀ u ∈ Icc a b, (F.pic u).tipLevel p + γ ≤ (F.pic u).tipLevel q) ∨
        ∀ u ∈ Icc a b, (F.pic u).tipLevel q + γ ≤ (F.pic u).tipLevel p := by
  have hpair : ∀ r : Fin F.c × Fin F.c, ∃ γ : ℝ, 0 < γ ∧ (r.1 ≠ r.2 →
      (∀ u ∈ Icc a b, (F.pic u).tipLevel r.1 + γ ≤ (F.pic u).tipLevel r.2) ∨
        ∀ u ∈ Icc a b, (F.pic u).tipLevel r.2 + γ ≤ (F.pic u).tipLevel r.1) := by
    rintro ⟨p, q⟩
    rcases eq_or_ne p q with hpq | hpq
    · exact ⟨1, one_pos, fun hne => absurd hpq hne⟩
    rcases (Icc a b).eq_empty_or_nonempty with hE | hE
    · exact ⟨1, one_pos, fun _ => Or.inl fun u hu => by rw [hE] at hu; exact absurd hu (by simp)⟩
    have hc : ContinuousOn (fun u => (F.pic u).tipLevel q - (F.pic u).tipLevel p) (Icc a b) :=
      ((h.continuousOn_tipLevel q).sub (h.continuousOn_tipLevel p)).mono hΛab
    have hne : ∀ u ∈ Icc a b, (F.pic u).tipLevel q - (F.pic u).tipLevel p ≠ 0 := fun u hu =>
      sub_ne_zero.2 fun e => hpq (hs u hu e).symm
    have hsign : (∀ u ∈ Icc a b, 0 < (F.pic u).tipLevel q - (F.pic u).tipLevel p) ∨
        ∀ u ∈ Icc a b, (F.pic u).tipLevel q - (F.pic u).tipLevel p < 0 := by
      by_contra hcon
      rw [not_or] at hcon
      obtain ⟨h1, h2⟩ := hcon
      simp only [not_forall, not_lt] at h1 h2
      obtain ⟨x, hx, hx'⟩ := h1
      obtain ⟨y, hy, hy'⟩ := h2
      have hxy : uIcc x y ⊆ Icc a b := uIcc_subset_Icc hx hy
      obtain ⟨z, hz, hz'⟩ := intermediate_value_uIcc (hc.mono hxy)
        (show (0 : ℝ) ∈ uIcc _ _ from mem_uIcc.2 (Or.inl ⟨hx', hy'⟩))
      exact hne z (hxy hz) hz'
    rcases hsign with hpos | hneg
    · obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn hE hc
      refine ⟨_, hpos x hx, fun _ => Or.inl fun u hu => ?_⟩
      have := hmin hu
      simp only [mem_ofPred_eq] at this
      linarith
    · obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn hE hc
      refine ⟨_, neg_pos.2 (hneg x hx), fun _ => Or.inr fun u hu => ?_⟩
      have := hmax hu
      simp only [mem_ofPred_eq] at this
      linarith
  choose γ hγ hγ' using hpair
  obtain ⟨g, hg, hg'⟩ := Finite.exists_pos_forall_le hγ
  refine ⟨g, hg, fun p q hpq => ?_⟩
  have h1 := hg' (p, q)
  rcases hγ' (p, q) hpq with h2 | h2
  · exact Or.inl fun u hu => by linarith [h2 u hu]
  · exact Or.inr fun u hu => by linarith [h2 u hu]

/-- If the critical levels of a family of pictures of Morse knots are pairwise different at
every time of a compact interval, then over the interior of a larger interval of times the
cut-offs of the family, of every small enough size, are regular and the end levels of their
edges keep their order: the gap between two different critical levels is larger than twice
the size of the cut. -/
theorem exists_hasConstantOrderOn_trunc (hΛ : IsOpen Λ) (h : F.IsMorseLikeOn Λ) {a b : ℝ}
    (hab : a ≤ b) (hΛab : Icc a b ⊆ Λ) (hs : ∀ u ∈ Icc a b, F.IsStrictAt u) :
    ∃ η₀ a' b' : ℝ, 0 < η₀ ∧ a' < a ∧ b < b' ∧ Icc a' b' ⊆ Λ ∧
      ∀ η ∈ Ioo 0 η₀, (F.trunc η).IsRegularOn (Ioo a' b') ∧
        (F.trunc η).HasConstantOrderOn (Ioo a' b') := by
  obtain ⟨η₁, hη₁, hreg⟩ := h.exists_forall_isRegularOn_trunc
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  obtain ⟨a', b', ha', hb', hsub⟩ := exists_Icc_of_eventually
    (P := fun u => u ∈ Λ ∧ F.IsStrictAt u) (fun u hu => ⟨hΛab hu, hs u hu⟩)
    ((hΛ.eventually_mem (hΛab ha)).and (h.eventually_isStrictAt hΛ (hΛab ha) (hs a ha)))
    ((hΛ.eventually_mem (hΛab hb)).and (h.eventually_isStrictAt hΛ (hΛab hb) (hs b hb)))
  have hsubΛ : Icc a' b' ⊆ Λ := fun u hu => (hsub u hu).1
  obtain ⟨γ, hγ, hgap⟩ := h.exists_gap_tipLevel hsubΛ fun u hu => (hsub u hu).2
  refine ⟨min η₁ (γ / 2), a', b', lt_min hη₁ (half_pos hγ), ha', hb', hsubΛ, fun η hη => ?_⟩
  have hη0 : 0 < η := hη.1
  have hη1 : η ∈ Ioo 0 η₁ := ⟨hη.1, hη.2.trans_le (min_le_left _ _)⟩
  have hη2 : 2 * η < γ := by
    have := hη.2.trans_le (min_le_right _ _)
    linarith
  refine ⟨hreg _ isOpen_Ioo (Ioo_subset_Icc_self.trans hsubΛ) η hη1, fun e g => ?_⟩
  have hI : ∀ ξ ∈ Ioo a' b', ξ ∈ Icc a' b' := fun ξ hξ => Ioo_subset_Icc_self hξ
  have hIΛ : ∀ ξ ∈ Ioo a' b', ξ ∈ Λ := fun ξ hξ => hsubΛ (hI ξ hξ)
  obtain ⟨pe, hpe⟩ := h.exists_hi_eq_tipLevel e
  obtain ⟨pg, hpg⟩ := h.exists_hi_eq_tipLevel g
  obtain ⟨qe, hqe⟩ := h.exists_lo_eq_tipLevel e
  obtain ⟨qg, hqg⟩ := h.exists_lo_eq_tipLevel g
  have hord : ∀ p q : Fin F.c,
      (∀ ξ ∈ Ioo a' b', (F.pic ξ).tipLevel p = (F.pic ξ).tipLevel q) ∨
        (∀ ξ ∈ Ioo a' b', (F.pic ξ).tipLevel p < (F.pic ξ).tipLevel q) ∨
          ∀ ξ ∈ Ioo a' b', (F.pic ξ).tipLevel q < (F.pic ξ).tipLevel p := by
    intro p q
    rcases eq_or_ne p q with rfl | hpq
    · exact Or.inl fun _ _ => rfl
    rcases hgap p q hpq with h1 | h1
    · exact Or.inr (Or.inl fun ξ hξ => by linarith [h1 ξ (hI ξ hξ)])
    · exact Or.inr (Or.inr fun ξ hξ => by linarith [h1 ξ (hI ξ hξ)])
  refine ⟨?_, ?_, ?_⟩
  · rcases hord pe pg with h1 | h1 | h1
    · refine Or.inl fun ξ hξ => ?_
      show F.hi e ξ - η = F.hi g ξ - η
      rw [hpe ξ (hIΛ ξ hξ), hpg ξ (hIΛ ξ hξ), h1 ξ hξ]
    · refine Or.inr (Or.inl fun ξ hξ => ?_)
      show F.hi e ξ - η < F.hi g ξ - η
      rw [hpe ξ (hIΛ ξ hξ), hpg ξ (hIΛ ξ hξ)]
      linarith [h1 ξ hξ]
    · refine Or.inr (Or.inr fun ξ hξ => ?_)
      show F.hi g ξ - η < F.hi e ξ - η
      rw [hpe ξ (hIΛ ξ hξ), hpg ξ (hIΛ ξ hξ)]
      linarith [h1 ξ hξ]
  · rcases hord qe qg with h1 | h1 | h1
    · refine Or.inl fun ξ hξ => ?_
      show F.lo e ξ + η = F.lo g ξ + η
      rw [hqe ξ (hIΛ ξ hξ), hqg ξ (hIΛ ξ hξ), h1 ξ hξ]
    · refine Or.inr (Or.inl fun ξ hξ => ?_)
      show F.lo e ξ + η < F.lo g ξ + η
      rw [hqe ξ (hIΛ ξ hξ), hqg ξ (hIΛ ξ hξ)]
      linarith [h1 ξ hξ]
    · refine Or.inr (Or.inr fun ξ hξ => ?_)
      show F.lo g ξ + η < F.lo e ξ + η
      rw [hqe ξ (hIΛ ξ hξ), hqg ξ (hIΛ ξ hξ)]
      linarith [h1 ξ hξ]
  · rcases eq_or_ne qe pg with hq | hq
    · refine Or.inr (Or.inr fun ξ hξ => ?_)
      show F.hi g ξ - η < F.lo e ξ + η
      rw [hqe ξ (hIΛ ξ hξ), hpg ξ (hIΛ ξ hξ), hq]
      linarith
    rcases hgap qe pg hq with h1 | h1
    · refine Or.inr (Or.inl fun ξ hξ => ?_)
      show F.lo e ξ + η < F.hi g ξ - η
      rw [hqe ξ (hIΛ ξ hξ), hpg ξ (hIΛ ξ hξ)]
      linarith [h1 ξ (hI ξ hξ)]
    · refine Or.inr (Or.inr fun ξ hξ => ?_)
      show F.hi g ξ - η < F.lo e ξ + η
      rw [hqe ξ (hIΛ ξ hξ), hpg ξ (hIΛ ξ hξ)]
      linarith [h1 ξ (hI ξ hξ)]

/-- For a family of pictures of Morse knots there is a bound, the same for all times, such
that the cut-offs of the picture at any one time form a regular family in the size of the cut
below the bound.  The end levels of the edges of these cut-offs keep their order near every
size that is not half the distance from the lower end of an edge to the upper end of an edge;
these exceptional sizes are finitely many. -/
theorem exists_isRegularOn_truncFamily (h : F.IsMorseLikeOn Λ) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ u ∈ Λ, (F.pic u).truncFamily.IsRegularOn (Ioo 0 η₀) ∧
      ∃ T : Finset ℝ, ∀ η ∈ Ioo 0 η₀, η ∉ T →
        ∃ ε > 0, (F.pic u).truncFamily.HasConstantOrderOn (Ioo (η - ε) (η + ε)) := by
  obtain ⟨f, δ, hδ, hf, -, -⟩ := h.tips
  refine ⟨δ ^ 2 / 2, by positivity, fun u hu => ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩⟩
  · intro ξ hξ e
    have h1 := ((hf e).2 u hu).2.1
    have h2 := hξ.2
    show F.lo e u + ξ < F.hi e u - ξ
    linarith
  · exact fun e => (contDiff_const.add contDiff_id).contDiffOn
  · exact fun e => (contDiff_const.sub contDiff_id).contDiffOn
  · intro e
    refine ⟨{p : ℝ × ℝ | F.lo e u < p.2 ∧ p.2 < F.hi e u}, ?_, ?_, ?_⟩
    · exact (isOpen_Ioo (a := F.lo e u) (b := F.hi e u)).preimage continuous_snd
    · rintro p ⟨hp, h1, h2⟩
      have h3 := hp.1
      have h1' : F.lo e u + p.1 ≤ p.2 := h1
      have h2' : p.2 ≤ F.hi e u - p.1 := h2
      exact ⟨by linarith, by linarith⟩
    · exact (h.smooth e).comp (f := fun p : ℝ × ℝ => (u, p.2))
        (contDiff_const.prodMk contDiff_snd).contDiffOn fun p hp => ⟨hu, hp.1, hp.2⟩
  · intro ξ hξ e g t heg he hg
    have h3 := hξ.1
    have he1 : F.lo e u + ξ ≤ t := he.1
    have he2 : t ≤ F.hi e u - ξ := he.2
    have hg1 : F.lo g u + ξ ≤ t := hg.1
    have hg2 : t ≤ F.hi g u - ξ := hg.2
    have hae : F.lo e u < t ∧ t < F.hi e u := ⟨by linarith, by linarith⟩
    have hag : F.lo g u < t ∧ t < F.hi g u := ⟨by linarith, by linarith⟩
    exact h.pos_ne u hu e g t heg hae hag
  · classical
    let T : Finset ℝ :=
      Finset.univ.image fun r : Fin F.c × Fin F.c => (F.hi r.2 u - F.lo r.1 u) / 2
    refine ⟨T, fun η _ hηT => ?_⟩
    have hopen : IsOpen ((T : Set ℝ)ᶜ) := T.finite_toSet.isClosed.isOpen_compl
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen η (by simpa using hηT)
    refine ⟨ε, hε, fun e g => ⟨?_, ?_, ?_⟩⟩
    · rcases lt_trichotomy (F.hi e u) (F.hi g u) with h1 | h1 | h1
      · refine Or.inr (Or.inl fun ξ _ => ?_)
        show F.hi e u - ξ < F.hi g u - ξ
        linarith
      · refine Or.inl fun ξ _ => ?_
        show F.hi e u - ξ = F.hi g u - ξ
        rw [h1]
      · refine Or.inr (Or.inr fun ξ _ => ?_)
        show F.hi g u - ξ < F.hi e u - ξ
        linarith
    · rcases lt_trichotomy (F.lo e u) (F.lo g u) with h1 | h1 | h1
      · refine Or.inr (Or.inl fun ξ _ => ?_)
        show F.lo e u + ξ < F.lo g u + ξ
        linarith
      · refine Or.inl fun ξ _ => ?_
        show F.lo e u + ξ = F.lo g u + ξ
        rw [h1]
      · refine Or.inr (Or.inr fun ξ _ => ?_)
        show F.lo g u + ξ < F.lo e u + ξ
        linarith
    · have hx : (F.hi g u - F.lo e u) / 2 ∈ T :=
        Finset.mem_image.2 ⟨(e, g), Finset.mem_univ _, rfl⟩
      have hnot : (F.hi g u - F.lo e u) / 2 ∉ Metric.ball η ε := fun hmem => hball hmem hx
      rw [Metric.mem_ball, Real.dist_eq, not_lt] at hnot
      rcases le_total ((F.hi g u - F.lo e u) / 2) η with h1 | h1
      · rw [abs_of_nonpos (by linarith)] at hnot
        refine Or.inr (Or.inr fun ξ hξ => ?_)
        have h2 := hξ.1
        show F.hi g u - ξ < F.lo e u + ξ
        linarith
      · rw [abs_of_nonneg (by linarith)] at hnot
        refine Or.inr (Or.inl fun ξ hξ => ?_)
        have h2 := hξ.2
        show F.lo e u + ξ < F.hi g u - ξ
        linarith

end IsMorseLikeOn

end PictureFamily

end Invariance

end Kontsevich

end
