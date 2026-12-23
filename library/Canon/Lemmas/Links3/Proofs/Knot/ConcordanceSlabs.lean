import Canon.Lemmas.Knot.Concordance.AnnulusSlicing
import Canon.Lemmas.Knot.Concordance.SlabChain
import Canon.Lemmas.Links3.Knot.ConcordanceSlabs

/-!
# Slab chains made of one concordance

A chain of slab maps (`Knot.IsSlabChain`) cuts a surface in `ℝ³ × ℝ` of any genus into slabs, each
with a map of its own.  When all maps are one concordance of knots of `ℝ³`, the chains are the
elementary cuts `Published3.IsElementaryCut` of the annulus by the height of the concordance, and
their signed count of critical points is `Published3.signedCriticalCount`.

## Main results

* `Published3.Links.ConcordanceSlabs.isElementaryCut_iff`: the cuts are the chains of one map.
* `Published3.Links.ConcordanceSlabs.euler_eq_signedCriticalCount`: the signed counts agree.
-/

open scoped Manifold
open Knot Set

namespace Published3.Links.ConcordanceSlabs

/-- Every height between the first and the last level lies in a slab. -/
theorem exists_mem_Ioc {N : ℕ} {t : Fin (N + 1) → ℝ} {x : ℝ} (h0 : t 0 < x) (j : Fin (N + 1)) :
    x ≤ t j → ∃ i : Fin N, x ∈ Ioc (t i.castSucc) (t i.succ) := by
  induction j using Fin.induction with
  | zero => exact fun h => absurd h0 (not_lt.2 h)
  | succ i ih =>
    intro h
    by_cases hi : x ≤ t i.castSucc
    · exact ih hi
    · exact ⟨i, not_le.1 hi, h⟩

variable {K₀ K₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
  {F : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ} {N : ℕ} {t : Fin (N + 1) → ℝ} {c : Fin N → ℝ × ℝ}

/-- A critical point of the height of a concordance lies in a slab, whose critical point it is. -/
theorem exists_eq_add_deck (hF : IsConcordance K₀ K₁ F)
    (h : IsSlabChain (fun _ => F) (fun _ => univ) t c) (h0 : t 0 = 0) (h1 : t (Fin.last N) = 1)
    {p : ℝ × ℝ} (hp : fderiv ℝ (fun q => (F q).2) p = 0) :
    ∃ i : Fin N, (fderiv ℝ (fun p => (F p).2) (c i) = 0 ∧
      Function.Injective (fderiv ℝ (fderiv ℝ fun p => (F p).2) (c i)) ∧
      (F (c i)).2 ∈ Ioo (t i.castSucc) (t i.succ)) ∧ ∃ k : ℤ, p = c i + deck k := by
  have hu := hF.isAnnulusHeight.snd_mem_Ioo_of_fderiv_eq_zero hp
  have hI := hF.isAnnulusHeight.mem_Ioo p.1 p.2 hu.1 hu.2
  obtain ⟨i, hi⟩ := exists_mem_Ioc (x := (F p).2) (h0 ▸ hI.1) (Fin.last N) (h1 ▸ hI.2.le)
  refine ⟨i, ?_⟩
  rcases h.critical i with ⟨a, b, d, e⟩ | ⟨-, e⟩
  · exact ⟨⟨a, b, d⟩, e p hp (Ioc_subset_Icc_self hi)⟩
  · exact absurd hp (e p (Ioc_subset_Icc_self hi))

/-- No level lies strictly between two consecutive levels. -/
theorem ne_of_mem_Ioo (ht : StrictMono t) {i : Fin N} {x : ℝ}
    (hx : x ∈ Ioo (t i.castSucc) (t i.succ)) (j : Fin (N + 1)) : x ≠ t j := by
  rintro rfl
  have h1 := ht.lt_iff_lt.1 hx.1
  have h2 := ht.lt_iff_lt.1 hx.2
  exact absurd (Fin.castSucc_lt_iff_succ_le.1 h1) (not_le.2 h2)

/-- The second derivative of the height of a concordance is invariant under the deck
translations. -/
theorem fderiv_fderiv_add_deck (hF : IsConcordance K₀ K₁ F) (p : ℝ × ℝ) (k : ℤ) :
    fderiv ℝ (fderiv ℝ fun q => (F q).2) (p + deck k) =
      fderiv ℝ (fderiv ℝ fun q => (F q).2) p :=
  fderiv_add_deck_of_forall (fun q => hF.isAnnulusHeight.fderiv_add_deck q 1) p k

/-- **The elementary cuts of the annulus of a concordance are the chains of slab maps that consist
of the concordance.** -/
theorem isElementaryCut_iff (hF : IsConcordance K₀ K₁ F) :
    IsElementaryCut (𝓡∂ 2) (annulusFun fun p => (F p).2) t ↔
      t 0 = 0 ∧ t (Fin.last N) = 1 ∧ ∃ c, IsSlabChain (fun _ => F) (fun _ => univ) t c := by
  rw [hF.isAnnulusHeight.isElementaryCut_iff]
  constructor
  · rintro ⟨hmono, h0, h1, hcrit, hsub⟩
    refine ⟨h0, h1, ?_⟩
    have hc : ∀ i : Fin N, ∃ c : ℝ × ℝ, (fderiv ℝ (fun p => (F p).2) c = 0 ∧
        Function.Injective (fderiv ℝ (fderiv ℝ fun p => (F p).2) c) ∧
        (F c).2 ∈ Ioo (t i.castSucc) (t i.succ) ∧ ∀ p, fderiv ℝ (fun p => (F p).2) p = 0 →
          (F p).2 ∈ Icc (t i.castSucc) (t i.succ) → ∃ k : ℤ, p = c + deck k) ∨
        (fderiv ℝ (fun p => (F p).2) c ≠ 0 ∧ ∀ p, (F p).2 ∈ Icc (t i.castSucc) (t i.succ) →
          fderiv ℝ (fun p => (F p).2) p ≠ 0) := by
      intro i
      have hopen : ∀ p, fderiv ℝ (fun p => (F p).2) p = 0 →
          (F p).2 ∈ Icc (t i.castSucc) (t i.succ) → (F p).2 ∈ Ioo (t i.castSucc) (t i.succ) :=
        fun p hp h => ⟨lt_of_le_of_ne h.1 ((hcrit p hp).2 _).symm,
          lt_of_le_of_ne h.2 ((hcrit p hp).2 _)⟩
      by_cases h : ∃ p, fderiv ℝ (fun p => (F p).2) p = 0 ∧
          (F p).2 ∈ Ioo (t i.castSucc) (t i.succ)
      · obtain ⟨c, hc, hci⟩ := h
        exact ⟨c, .inl ⟨hc, (hcrit c hc).1, hci, fun p hp hpi =>
          hsub i p c hp (hopen p hp hpi) hc hci⟩⟩
      · refine ⟨(0, -1), .inr ⟨fun h0 => ?_, fun p hp h0 => h ⟨p, h0, hopen p h0 hp⟩⟩⟩
        have := (hF.isAnnulusHeight.snd_mem_Ioo_of_fderiv_eq_zero h0).1
        norm_num at this
    choose c hc using hc
    exact ⟨c, ⟨hmono, fun _ => hF.isSlabMap, fun _ => mem_univ _, fun _ => subset_univ _, hc,
      fun i p _ => ⟨id, contDiffAt_id, .of_forall fun _ => rfl, by
        simp [ContinuousLinearMap.det]⟩,
      fun i q _ => ⟨q, rfl⟩⟩⟩
  · rintro ⟨h0, h1, c, h⟩
    refine ⟨h.strictMono, h0, h1, fun p hp => ?_, fun i p q hp hpi hq hqi => ?_⟩
    · obtain ⟨i, ⟨a, b, d⟩, k, rfl⟩ := exists_eq_add_deck hF h h0 h1 hp
      rw [fderiv_fderiv_add_deck hF, hF.apply_add_deck]
      exact ⟨b, ne_of_mem_Ioo h.strictMono d⟩
    · rcases h.critical i with ⟨-, -, -, e⟩ | ⟨-, e⟩
      · obtain ⟨k, rfl⟩ := e p hp (Ioo_subset_Icc_self hpi)
        obtain ⟨l, rfl⟩ := e q hq (Ioo_subset_Icc_self hqi)
        exact ⟨-l + k, by rw [deck_add, deck_neg]; abel⟩
      · exact absurd hp (e p (Ioo_subset_Icc_self hpi))

/-- **The signed counts agree**: the critical points of a chain that consists of one concordance,
counted with signs, are those of the annulus. -/
theorem euler_eq_signedCriticalCount (hF : IsConcordance K₀ K₁ F)
    (h : IsSlabChain (fun _ => F) (fun _ => univ) t c) (h0 : t 0 = 0) (h1 : t (Fin.last N) = 1) :
    IsSlabChain.euler (fun _ => F) c =
      signedCriticalCount (𝓡∂ 2) (annulusFun fun p => (F p).2) := by
  classical
  have hg := hF.isAnnulusHeight
  have hp2 := fun {p : ℝ × ℝ} (hp : fderiv ℝ (fun q => (F q).2) p = 0) =>
    hg.snd_mem_Ioo_of_fderiv_eq_zero hp
  have hslab : ∀ i, fderiv ℝ (fun q => (F q).2) (c i) = 0 →
      Function.Injective (fderiv ℝ (fderiv ℝ fun q => (F q).2) (c i)) ∧
        (F (c i)).2 ∈ Ioo (t i.castSucc) (t i.succ) := fun i hi =>
    (h.critical i).elim (fun h => ⟨h.2.1, h.2.2.1⟩) fun h => absurd hi h.1
  have hlt : ∀ i j, fderiv ℝ (fun q => (F q).2) (c i) = 0 →
      fderiv ℝ (fun q => (F q).2) (c j) = 0 → i < j → (F (c i)).2 < (F (c j)).2 :=
    fun i j hi hj hij => (hslab i hi).2.2.trans_le
      ((h.strictMono.monotone (Fin.succ_le_castSucc_iff.2 hij)).trans (hslab j hj).2.1.le)
  have hbij : BijOn (fun i => annulusPoint (c i)) {i | fderiv ℝ (fun q => (F q).2) (c i) = 0}
      {x | Manifold.IsCriticalPoint (𝓡∂ 2) (annulusFun fun p => (F p).2) x} := by
    refine ⟨fun i hi => (hg.isCriticalPoint_annulusFun_annulusPoint_iff (hp2 hi)).2 hi,
      fun i hi j hj e => ?_, fun x hx => ?_⟩
    · obtain ⟨k, hk⟩ := exists_eq_add_deck_of_annulusPoint_eq (Ioo_subset_Icc_self (hp2 hi))
        (Ioo_subset_Icc_self (hp2 hj)) e
      have e' : (F (c i)).2 = (F (c j)).2 := by rw [hk, hF.apply_add_deck]
      rcases lt_trichotomy i j with hij | hij | hij
      · exact absurd e' (hlt i j hi hj hij).ne
      · exact hij
      · exact absurd e' (hlt j i hj hi hij).ne'
    · obtain ⟨p, -, rfl, hp⟩ := hg.exists_of_isCriticalPoint hx
      obtain ⟨i, ⟨hi, -⟩, k, rfl⟩ := exists_eq_add_deck hF h h0 h1 hp
      exact ⟨i, hi, (annulusPoint_add_deck _ _).symm⟩
  refine Eq.trans (b := ∑ᶠ i ∈ {i | fderiv ℝ (fun q => (F q).2) (c i) = 0},
    if IsSaddleAt (fun p => (F p).2) (c i) then (-1 : ℤ)
      else if IsMinAt (fun p => (F p).2) (c i) ∨ IsMaxAt (fun p => (F p).2) (c i) then 1 else 0)
    ?_ (finsum_mem_eq_of_bijOn _ hbij fun i hi => ?_)
  · rw [finsum_mem_def, indicator_eq_self.2, finsum_eq_sum_of_fintype]
    · rfl
    · intro i hi
      by_contra hc
      exact hi ((if_neg fun h => hc h.1).trans (if_neg fun h => hc (h.elim And.left And.left)))
  · rw [hg.morseIndex_annulusFun_annulusPoint (hp2 hi) hi]
    rcases isMinAt_or_isMaxAt_or_isSaddleAt hg.contDiff hi (hslab i hi).1 with hc | hc | hc
    · rw [hc.sigNeg_eq, if_neg fun h => h.not_isMinAt hc, if_pos (.inl hc), pow_zero]
    · rw [hc.sigNeg_eq, if_neg fun h => h.not_isMaxAt hc, if_pos (.inr hc), even_two.neg_one_pow]
    · rw [hc.sigNeg_eq, if_pos hc, pow_one]

end Published3.Links.ConcordanceSlabs
