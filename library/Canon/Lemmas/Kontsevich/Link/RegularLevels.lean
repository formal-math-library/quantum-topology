/-
The decreasing sequences of regular levels of a link that a link picture presents.
-/
import Canon.Lemmas.Kontsevich.Link.EdgePoint
import Canon.Lemmas.Kontsevich.Invariance.RegularLevels

/-!
# Sequences of regular levels of a link

The Kontsevich integral of a link integrates over the decreasing sequences of regular levels,
and the integral of a link picture over all decreasing sequences of heights.  For a link picture
that presents the link the two domains differ by sequences at which the integrand of a word
vanishes, up to the null set of the sequences that meet a critical value.

A regular level of a link lies strictly between the heights of two points of the link, which
need not be on one component: a level between two components that is a height of no edge is
regular, and there the integrand of every word vanishes.

## Main results

* `Kontsevich.LinkInvariance.volume_critical_eq_zero`: the sequences that meet a critical value
  of the link form a null set.
* `LinkPicture.PresentsBy.isRegularLevel_iff`: the regular levels of the link.
* `LinkPicture.PresentsBy.measurableSet_regular`: the decreasing sequences of regular levels
  form a measurable set.
* `LinkPicture.PresentsBy.setIntegral_regular_wordIntegrand`: the integral of a word over the
  decreasing sequences of regular levels is its integral over all decreasing sequences.
-/

open MeasureTheory Set

noncomputable section

namespace Kontsevich

namespace LinkInvariance

open Invariance

variable {k : ℕ}

/-- The sequences of `m` heights one of which is a critical value of the link form a null
set. -/
theorem volume_critical_eq_zero (L : Link3 k) (P : Fin k → Picture)
    (s : ∀ i, Fin ((P i).c + 1) → ℝ) (m : ℕ) :
    volume {τ : Fin m → ℝ | ∃ (j : Fin m) (x : Σ i, Fin (P i).c),
      τ j = L.height x.1 (s x.1 x.2.castSucc)} = 0 := by
  have h : {τ : Fin m → ℝ | ∃ (j : Fin m) (x : Σ i, Fin (P i).c),
        τ j = L.height x.1 (s x.1 x.2.castSucc)} =
      ⋃ j, ⋃ x : Σ i, Fin (P i).c,
        {τ : Fin m → ℝ | τ j = L.height x.1 (s x.1 x.2.castSucc)} := by
    ext τ
    simp only [mem_ofPred_eq, mem_iUnion]
  rw [h, measure_iUnion_null_iff]
  intro j
  rw [measure_iUnion_null_iff]
  intro x
  rw [volume_pi]
  exact Measure.pi_hyperplane _ j _

namespace LinkPicture.PresentsBy

variable {L : Link3 k} {M : LinkPicture k} {P : Fin k → Picture}
  {φ : (Σ i, Fin (P i).c) ≃ Fin M.c} {s : ∀ i, Fin ((P i).c + 1) → ℝ}

/-- The regular levels of the link are the heights strictly between the heights of two of its
points that are not critical values. -/
theorem isRegularLevel_iff (hP : M.PresentsBy L P φ s) (t : ℝ) :
    integral.IsRegularLevel L t ↔
      (∃ p q : Fin k × ℝ, L.height p.1 p.2 < t ∧ t < L.height q.1 q.2) ∧
        ∀ x : Σ i, Fin (P i).c, L.height x.1 (s x.1 x.2.castSucc) ≠ t := by
  constructor
  · rintro ⟨h1, hreg⟩
    exact ⟨h1, fun x hx => hreg x.1 _ hx ((hP.presents x.1).deriv_height_castSucc x.2)⟩
  · rintro ⟨h1, hne⟩
    refine ⟨h1, fun i x hx h0 => ?_⟩
    obtain ⟨e, n, hn⟩ := ((hP.presents i).crit x).1 h0
    have hper : L.height i (s i e.castSucc + n * (2 * Real.pi)) = L.height i (s i e.castSucc) :=
      ((L.component i).periodic_height 0).int_mul n _
    apply hne ⟨i, e⟩
    show L.height i (s i e.castSucc) = t
    rw [← hx, hn, hper]

/-- A height of an edge lies strictly between the heights of two points of the link. -/
theorem exists_height_lt_of_alive (hP : M.PresentsBy L P φ s) {e : Fin M.c} {t : ℝ}
    (he : M.Alive e t) :
    ∃ p q : Fin k × ℝ, L.height p.1 p.2 < t ∧ t < L.height q.1 q.2 := by
  obtain ⟨he1, he2⟩ := (hP.alive_iff e t).1 he
  rw [(hP.presents _).lo] at he1
  rw [(hP.presents _).hi] at he2
  rcases min_lt_iff.1 he1 with h1 | h1 <;> rcases lt_max_iff.1 he2 with h2 | h2
  · exact ⟨(_, _), (_, _), h1, h2⟩
  · exact ⟨(_, _), (_, _), h1, h2⟩
  · exact ⟨(_, _), (_, _), h1, h2⟩
  · exact ⟨(_, _), (_, _), h1, h2⟩

/-- The regular levels of a link that a link picture presents form a measurable set. -/
theorem measurableSet_isRegularLevel (hP : M.PresentsBy L P φ s) :
    MeasurableSet {t : ℝ | integral.IsRegularLevel L t} := by
  have h : {t : ℝ | integral.IsRegularLevel L t} =
      (⋃ p : Fin k × ℝ, ⋃ q : Fin k × ℝ, Ioo (L.height p.1 p.2) (L.height q.1 q.2)) ∩
        ⋂ x : Σ i, Fin (P i).c, {L.height x.1 (s x.1 x.2.castSucc)}ᶜ := by
    ext t
    simp only [mem_ofPred_eq, hP.isRegularLevel_iff, mem_inter_iff, mem_iUnion, mem_Ioo,
      mem_iInter, mem_compl_iff, mem_singleton_iff]
    exact and_congr Iff.rfl
      (forall_congr' fun e => ⟨fun h h' => h h'.symm, fun h h' => h h'.symm⟩)
  rw [h]
  exact (isOpen_iUnion fun p => isOpen_iUnion fun q => isOpen_Ioo).measurableSet.inter
    (MeasurableSet.iInter fun e => (measurableSet_singleton _).compl)

/-- The decreasing sequences of regular levels form a measurable set. -/
theorem measurableSet_regular (hP : M.PresentsBy L P φ s) (m : ℕ) :
    MeasurableSet
      {τ : Fin m → ℝ | StrictAnti τ ∧ ∀ j, integral.IsRegularLevel L (τ j)} := by
  have h : {τ : Fin m → ℝ | StrictAnti τ ∧ ∀ j, integral.IsRegularLevel L (τ j)} =
      {τ | StrictAnti τ} ∩
        ⋂ j, (fun τ : Fin m → ℝ => τ j) ⁻¹' {t | integral.IsRegularLevel L t} := by
    ext τ
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage]
  rw [h]
  exact (measurableSet_strictAnti m).inter
    (MeasurableSet.iInter fun j => measurable_pi_apply j hP.measurableSet_isRegularLevel)

/-- The integral of a word over the decreasing sequences of regular levels is its integral over
all decreasing sequences: off a null set, the integrand vanishes at the other sequences. -/
theorem setIntegral_regular_wordIntegrand (hP : M.PresentsBy L P φ s) {m : ℕ}
    (w : Fin m → Fin M.c × Fin M.c) :
    ∫ τ in {τ : Fin m → ℝ | StrictAnti τ ∧ ∀ j, integral.IsRegularLevel L (τ j)},
        M.wordIntegrand w τ = M.wordIntegral w := by
  refine (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
    (measurableSet_strictAnti m).nullMeasurableSet (fun τ hτ => hτ.1) ?_).symm
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (volume_critical_eq_zero L P s m)] with
    τ hτ hmem
  obtain ⟨j, hj⟩ : ∃ j, ¬ integral.IsRegularLevel L (τ j) := by
    by_contra hcon
    exact hmem.2 ⟨hmem.1, fun j => not_not.1 fun hj => hcon ⟨j, hj⟩⟩
  have hdead : ¬ M.Alive (w j).1 (τ j) := fun ha =>
    hj ((hP.isRegularLevel_iff (τ j)).2
      ⟨hP.exists_height_lt_of_alive ha, fun x hx => hτ ⟨j, x, hx.symm⟩⟩)
  exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg fun ha => hdead ha.1)

end LinkPicture.PresentsBy

end LinkInvariance

end Kontsevich

end
