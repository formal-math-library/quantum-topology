/-
Small steps exist.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.ChordPairs
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.RegularCobordisms
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.ShortCobordisms
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.ThinStripsUnique
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.ShortDiscs

/-!
# Small steps exist

Let two sequences of data have one limit, and let their chords have names, so that those near
nondegenerate chords of the limit have the same names for both sequences and the others form pairs.
Regular cobordisms near the trivial one are then small steps between them.

## Main definitions

* `KnotContact.HasLengthRanks`: the ranks of chords follow their lengths.

## Main results

* `KnotContact.IsNearTrivial.eventually_isSmallStep`: cobordisms near the trivial one.
* `KnotContact.exists_isNearTrivial_isSmallStep`: small steps near the trivial cobordism exist.
* `KnotContact.exists_isSmallStep`: small steps exist.
-/

open Set Filter Topology

noncomputable section

namespace KnotContact

/-- The number of shorter chords. -/
def LinkChord.rank {K : SpaceKnot} {p : Space} (c : LinkChord K p) : ℕ :=
  {x : LinkChord K p | x.length < c.length}.ncard

theorem LinkChord.rank_lt {K : SpaceKnot} {p : Space} [Finite (LinkChord K p)]
    {a b : LinkChord K p} (h : a.length < b.length) : a.rank < b.rank :=
  ncard_lt_ncard ⟨fun _ hx => lt_trans hx h, fun h' => lt_irrefl a.length (h' h)⟩

/-- The chords of the limit, with one name for both chords of a pair. -/
def limitChord {K : SpaceKnot} {p : Space} {I Q : Type*} (c : I ⊕ (Q ⊕ Q) → LinkChord K p) :
    I ⊕ Q → LinkChord K p :=
  Sum.elim (fun i => c (.inl i)) fun q => c (.inr (.inl q))

/-- Chords of two links that are in the order of the ranks `w` and `w'` are in that of the lengths,
but for an error `ε`. -/
def HasLengthRanks {K K' : SpaceKnot} {p p' : Space} (w : LinkChord K p → ℕ)
    (w' : LinkChord K' p' → ℕ) (ε : ℝ) : Prop :=
  ∀ x y : LinkChord K p ⊕ LinkChord K' p', x.elim w w' ≤ y.elim w w' →
    x.elim LinkChord.length LinkChord.length < y.elim LinkChord.length LinkChord.length + ε

variable {K K' : ℕ → SpaceKnot} {K₀ : SpaceKnot} {p p' : ℕ → Space} {p₀ : Space} {R : ℝ}
  {J J' : ℕ → Phase → Phase →L[ℝ] Phase} {J₀ : Phase → Phase →L[ℝ] Phase}
  {I Q Q' : Type} {c : I ⊕ (Q ⊕ Q) → LinkChord K₀ p₀} {c' : I ⊕ (Q' ⊕ Q') → LinkChord K₀ p₀}
  {e : ∀ n, I ⊕ (Q ⊕ Q) ≃ LinkChord (K n) (p n)}
  {e' : ∀ n, I ⊕ (Q' ⊕ Q') ≃ LinkChord (K' n) (p' n)}

private theorem limitChord_pairName (hq : ∀ q, c (.inr (.inl q)) = c (.inr (.inr q))) {X : Type*}
    (e : I ⊕ (Q ⊕ Q) ≃ X) (x : X) : limitChord c (pairName e x) = c (e.symm x) := by
  rcases h : e.symm x with i | q | q <;> simp [limitChord, pairName, h, hq]

/-- The names of the nondegenerate chords of the limit. -/
private theorem exists_name (hI : ∀ i, (c (.inl i)).IsNondegenerate)
    (hq : ∀ q, c (.inr (.inl q)) = c (.inr (.inr q)) ∧ ¬ (c (.inr (.inl q))).IsNondegenerate)
    (a : I ⊕ (Q ⊕ Q)) : (∃ i, a = .inl i ∧ (c a).IsNondegenerate) ∨
      ∃ q, c (.inr (.inl q)) = c a ∧ ¬ (c a).IsNondegenerate := by
  rcases a with i | q | q
  exacts [.inl ⟨i, rfl, hI i⟩, .inr ⟨q, rfl, (hq q).2⟩, .inr ⟨q, (hq q).1, (hq q).1 ▸ (hq q).2⟩]

/-- Chords that are named are near their limits. -/
private theorem ChordsTendsto.eventually_near [Finite I] [Finite Q] (he : ChordsTendsto c e) {μ : ℝ}
    (hμ : 0 < μ) : ∀ᶠ n in atTop, ∀ x : LinkChord (K n) (p n),
      ‖x.start - (c ((e n).symm x)).start‖ + |x.length - (c ((e n).symm x)).length| ≤ μ := by
  have h1 : ∀ᶠ n in atTop, ∀ a,
      ‖(e n a).start - (c a).start‖ + |(e n a).length - (c a).length| ≤ μ :=
    eventually_all.2 fun a => by
      have h1 := ((he.start a).sub_const (c a).start).norm.add
        ((he.length a).sub_const (c a).length).abs
      rw [sub_self, sub_self, norm_zero, abs_zero, add_zero] at h1
      exact h1.eventually_le_const hμ
  filter_upwards [h1] with n hn x
  simpa using hn ((e n).symm x)

/-- The order of the lengths can be seen from the limit, but for a small error. -/
private theorem ChordsTendsto.eventually_length_lt [Finite I] [Finite Q] [Finite Q']
    (hfin : Finite (LinkChord K₀ p₀)) (he : ChordsTendsto c e) (he' : ChordsTendsto c' e')
    (hq : ∀ q, c (.inr (.inl q)) = c (.inr (.inr q)))
    (hq' : ∀ q, c' (.inr (.inl q)) = c' (.inr (.inr q))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x x', (limitChord c (pairName (e n) x)).rank ≤
      (limitChord c' (pairName (e' n) x')).rank → x.length < x'.length + ε := by
  filter_upwards [he.eventually_near (μ := ε / 3) (by positivity),
    he'.eventually_near (μ := ε / 3) (by positivity)] with n hn hn' x x' h
  rw [limitChord_pairName hq, limitChord_pairName hq'] at h
  have h1 := not_lt.1 fun h' => h.not_gt (LinkChord.rank_lt h')
  have h2 := (le_add_of_nonneg_left (norm_nonneg _)).trans (hn x)
  have h3 := (le_add_of_nonneg_left (norm_nonneg _)).trans (hn' x')
  linarith [(abs_le.1 h2).2, (abs_le.1 h3).1]

/-- **The ranks follow the lengths** if they are those of the limits. -/
theorem ChordsTendsto.eventually_hasLengthRanks [Finite I] [Finite Q] [Finite Q']
    (hfin : Finite (LinkChord K₀ p₀)) (he : ChordsTendsto c e) (he' : ChordsTendsto c' e')
    (hq : ∀ q, c (.inr (.inl q)) = c (.inr (.inr q)))
    (hq' : ∀ q, c' (.inr (.inl q)) = c' (.inr (.inr q))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, HasLengthRanks (fun x => (limitChord c (pairName (e n) x)).rank)
      (fun x => (limitChord c' (pairName (e' n) x)).rank) ε := by
  filter_upwards [he.eventually_length_lt hfin he hq hq hε,
    he.eventually_length_lt hfin he' hq hq' hε, he'.eventually_length_lt hfin he hq' hq hε,
    he'.eventually_length_lt hfin he' hq' hq' hε] with n h1 h2 h3 h4
  rintro (x | x) (y | y)
  exacts [h1 x y, h2 x y, h3 x y, h4 x y]

/-- **Short letters** of the discs of data that converge. -/
theorem ChordsTendsto.eventually_hasShortLetters [Finite I] [Finite Q] (he : ChordsTendsto c e)
    (hK : KnotTendsto K K₀) (hp : Tendsto p atTop (𝓝 p₀)) (h₀ : ∀ s, K₀ 0 s ≠ p₀)
    (hfin : Finite (LinkChord K₀ p₀)) (hJ : ∀ n, IsCylindrical (J n)) (hJ₀ : IsAdmissible J₀)
    (h : StructureTendsto R J J₀) (hq : ∀ q, c (.inr (.inl q)) = c (.inr (.inr q)))
    (hinj : Function.Injective (limitChord c)) :
    ∀ᶠ n in atTop, HasShortLetters (J n) (e n) fun a => (limitChord c a).rank := by
  filter_upwards [he.eventually_short hK hp h₀ hfin hJ hJ₀ h one_pos] with n hn D hD
  refine (hn D hD).imp (fun h1 i => LinkChord.rank_lt ?_) fun h1 => ⟨h1.1, fun i => hinj ?_⟩
  · rw [limitChord_pairName hq, limitChord_pairName hq]
    exact h1 i
  · obtain ⟨-, b, h2, h3, -⟩ := h1
    rw [limitChord_pairName hq, limitChord_pairName hq, h2, h3]

/-- **Small steps.**  Regular cobordisms near the trivial one are small steps. -/
theorem IsNearTrivial.eventually_isSmallStep [Finite I] [Finite Q] [Finite Q']
    {C : ∀ n, Cobordism (K n) (p n) (J n) (K' n) (p' n) (J' n)} (h : IsNearTrivial C R J₀)
    (hK : KnotTendsto K K₀) (hK' : KnotTendsto K' K₀) (hp : Tendsto p atTop (𝓝 p₀))
    (hp' : Tendsto p' atTop (𝓝 p₀)) (h₀ : ∀ s, K₀ 0 s ≠ p₀) (hfin : Finite (LinkChord K₀ p₀))
    (hJ₀ : IsAdmissible J₀) {R' : ℝ} (hJ : StructureTendsto R' J J₀)
    (hJ' : StructureTendsto R' J' J₀) (hcyl : ∀ n, IsCylindrical (J n))
    (hcyl' : ∀ n, IsCylindrical (J' n)) (he : ChordsTendsto c e) (he' : ChordsTendsto c' e')
    (hI : ∀ i, c (.inl i) = c' (.inl i) ∧ (c (.inl i)).IsNondegenerate)
    (hq : ∀ q, c (.inr (.inl q)) = c (.inr (.inr q)) ∧ ¬ (c (.inr (.inl q))).IsNondegenerate)
    (hq' : ∀ q, c' (.inr (.inl q)) = c' (.inr (.inr q)) ∧ ¬ (c' (.inr (.inl q))).IsNondegenerate)
    (hinj : Function.Injective (limitChord c)) (hinj' : Function.Injective (limitChord c'))
    (hne : ∀ q q', c (.inr (.inl q)) ≠ c' (.inr (.inl q')))
    (hpairs : ∀ n, HasPairs (J n) (e n)) (hpairs' : ∀ n, HasPairs (J' n) (e' n))
    (hreg : ∀ n, (C n).IsShort → ∀ D : (C n).Disc, D.IsCountedShape →
      (∀ E : LinkDisc (K' n) (p' n) (J' n), E.top = D.top →
        E.arity = 0 ∨ E.arity = 1 ∧ E.IsProductShape → E.IsRegular) → D.problem.IsRegular) :
    ∀ᶠ n in atTop, (C n).IsSmallStep (e n) (e' n) (fun a => (limitChord c a).rank)
      fun a => (limitChord c' a).rank := by
  have hs (i : I) := he.start (.inl i)
  have hl (i : I) := he.length (.inl i)
  have hs' (i : I) := (hI i).1 ▸ he'.start (.inl i)
  have hl' (i : I) := (hI i).1 ▸ he'.length (.inl i)
  -- chords of the limit are apart
  choose ε hε hsep using fun x : LinkChord K₀ p₀ => x.exists_eq_of_dist_lt
  obtain ⟨ε₀, hε₀, hε₀'⟩ := ((eventually_all.2 fun x => (Ioc_mem_nhdsGT (hε x) :
    ∀ᶠ t in 𝓝[>] 0, t ∈ Ioc 0 (ε x))).and eventually_mem_nhdsWithin).exists
  obtain ⟨δ, hδ, hstrip⟩ := h.exists_eventually_strip hK hK' hp hp' h₀ hfin hcyl hcyl' hJ₀.1
    (ε := ε₀ / 4) (by positivity [mem_Ioi.1 hε₀'])
  have hμ : 0 < min (ε₀ / 2) (δ / 2) := by positivity [mem_Ioi.1 hε₀']
  filter_upwards [hstrip, h.eventually_isShort hJ₀.1, he.eventually_near hμ, he'.eventually_near hμ,
    he.eventually_hasShortLetters hK hp h₀ hfin hcyl hJ₀ hJ (fun q => (hq q).1) hinj,
    he'.eventually_hasShortLetters hK' hp' h₀ hfin hcyl' hJ₀ hJ' (fun q => (hq' q).1) hinj',
    eventually_all.2 fun i => h.eventually_exists_isStrip hK hK' hp hp' h₀ hcyl hcyl' hJ₀.1 (hI i).2
      (hs i) (hl i) (hs' i) (hl' i),
    eventually_all.2 fun i => h.eventually_isMoved hK hK' hp hp' h₀ hfin hcyl hcyl' hJ₀.1 hJ hJ'
      (hI i).2 (hs i) (hl i) (hs' i) (hl' i)] with n hstrip hshort hn hn' hlow hup hex hmov
  refine ⟨hpairs n, hpairs' n, hlow, hup, hshort.1, hshort.2, hreg n hshort.1, fun i => ?_,
    fun i => ?_, fun i => ?_, hex, hmov, fun D b hb => ?_⟩
  · exact congrArg LinkChord.rank (hI i).1
  · rw [he.isPure_iff, he'.isPure_iff, (hI i).1]
  · rw [he.degree_eq n _ (hI i).2, he'.degree_eq n _ ((hI i).1 ▸ (hI i).2), (hI i).1]
  by_cases hδb : ∃ i, D.top.length ≤ (b i).length + δ
  · obtain ⟨i, hi⟩ := hδb
    obtain ⟨h1, x, h2, h3, h4, h5, -⟩ := hstrip D b hb i hi
    have heq {y : LinkChord K₀ p₀} {s : Phase} {ℓ : ℝ}
        (hy : ‖s - y.start‖ + |ℓ - y.length| ≤ min (ε₀ / 2) (δ / 2)) (hs : ‖s - x.start‖ < ε₀ / 4)
        (hℓ : |ℓ - x.length| < ε₀ / 4) : y = x := by
      have h6 := norm_sub_le_norm_sub_add_norm_sub y.start s x.start
      have h7 := abs_sub_le y.length ℓ x.length
      rw [norm_sub_rev _ s] at h6
      rw [abs_sub_comm _ ℓ] at h7
      exact hsep x y (by linarith [(hε₀ x).2, min_le_left (ε₀ / 2) (δ / 2)])
    have h6 := heq (hn (b i)) h4 h5
    have h7 := heq (hn' D.top) h2 h3
    rcases exists_name (fun i => (hI i).2) hq ((e n).symm (b i)) with ⟨j, hj, hx⟩ | ⟨q, hx, hx0⟩ <;>
      rcases exists_name (fun i => (hI i).1 ▸ (hI i).2) hq' ((e' n).symm D.top) with
        ⟨j', hj', hx'⟩ | ⟨q', hx', hx0'⟩
    · obtain rfl : j = j' := Sum.inl_injective (hinj (by
        rw [hj] at h6
        rw [hj', ← (hI j').1] at h7
        exact h6.trans h7.symm))
      refine .inr ⟨j, ((e' n).symm_apply_eq.1 hj'), h1, fun i' => ?_⟩
      obtain rfl : i' = i := Fin.ext (by omega)
      rw [hb, (e n).symm_apply_eq.1 hj]
    · exact absurd (h6 ▸ hx) (h7 ▸ hx0')
    · exact absurd (h7 ▸ hx') (h6 ▸ hx0)
    · exact absurd (hx.trans (h6.trans (h7.symm.trans hx'.symm))) (hne q q')
  · push Not at hδb
    refine .inl fun i => LinkChord.rank_lt ?_
    rw [limitChord_pairName fun q => (hq q).1, limitChord_pairName fun q => (hq' q).1]
    have h1 := (le_add_of_nonneg_left (norm_nonneg _)).trans ((hn (b i)).trans (min_le_right _ _))
    have h2 := (le_add_of_nonneg_left (norm_nonneg _)).trans ((hn' D.top).trans (min_le_right _ _))
    linarith [hδb i, (abs_le.1 h1).1, (abs_le.1 h2).2]

private theorem ChordsTendsto.comp (he : ChordsTendsto c e) {ψ : ℕ → ℕ}
    (hψ : Tendsto ψ atTop atTop) : ChordsTendsto c fun n => e (ψ n) :=
  ⟨fun a => (he.start a).comp hψ, fun a => (he.length a).comp hψ, fun _ => he.degree_eq _,
    fun _ => he.isPure_iff _, fun _ => he.isToKnot_iff _, fun _ => he.isFromKnot_iff _⟩

/-- **Small steps near the trivial cobordism** exist near data whose chords are known by name. -/
theorem exists_isNearTrivial_isSmallStep [Finite I] [Finite Q] [Finite Q'] (hK : KnotTendsto K K₀)
    (hK' : KnotTendsto K' K₀) (hp : Tendsto p atTop (𝓝 p₀)) (hp' : Tendsto p' atTop (𝓝 p₀))
    (h₀ : ∀ s, K₀ 0 s ≠ p₀) (hfin : Finite (LinkChord K₀ p₀)) (hJ₀ : IsAdmissible J₀)
    (hJ : StructureTendsto R J J₀) (hJ' : StructureTendsto R J' J₀)
    (hadm : ∀ n, IsAdmissible (J n)) (hadm' : ∀ n, IsAdmissible (J' n))
    (hn : ∀ n, HasMorseLinkChords (K n) (p n))
    (hn' : ∀ n, HasMorseLinkChords (K' n) (p' n)) (he : ChordsTendsto c e)
    (he' : ChordsTendsto c' e')
    (hI : ∀ i, c (.inl i) = c' (.inl i) ∧ (c (.inl i)).IsNondegenerate)
    (hq : ∀ q, c (.inr (.inl q)) = c (.inr (.inr q)) ∧ ¬ (c (.inr (.inl q))).IsNondegenerate)
    (hq' : ∀ q, c' (.inr (.inl q)) = c' (.inr (.inr q)) ∧ ¬ (c' (.inr (.inl q))).IsNondegenerate)
    (hinj : Function.Injective (limitChord c)) (hinj' : Function.Injective (limitChord c'))
    (hne : ∀ q q', c (.inr (.inl q)) ≠ c' (.inr (.inl q')))
    (hpairs : ∀ n, HasPairs (J n) (e n)) (hpairs' : ∀ n, HasPairs (J' n) (e' n)) :
    ∃ (R' : ℝ) (ψ : ℕ → ℕ) (C : ∀ n, Cobordism (K (ψ n)) (p (ψ n)) (J (ψ n)) (K' (ψ n)) (p' (ψ n))
      (J' (ψ n))), map ψ atTop = atTop ∧ IsNearTrivial C R' J₀ ∧
        ∀ᶠ n in atTop, (C n).IsSmallStep (e (ψ n)) (e' (ψ n)) (fun a => (limitChord c a).rank)
          fun a => (limitChord c' a).rank := by
  obtain ⟨R₁, N, C, hC⟩ := exists_isNearTrivial hK hK' hp hp' h₀ hadm hadm' hJ₀ hJ hJ'
  obtain ⟨R₂, hR₂⟩ := ((K₀.periodic 0).compact_of_continuous (by positivity)
    (K₀.contDiff 0).continuous).isBounded.exists_norm_le
  set R₃ := max R₁ (max (R₂ + 1) (‖p₀‖ + 1))
  have hN := tendsto_add_atTop_nat N
  have h1 : ∀ᶠ n in atTop, ∀ s, ‖K n 0 s‖ < R₃ := by
    filter_upwards [Metric.tendstoUniformly_iff.1 (hK 0) 1 one_pos] with n h1 s
    have h2 := h1 s
    rw [iteratedDeriv_zero, iteratedDeriv_zero, dist_comm, dist_eq_norm] at h2
    have h3 : ‖K n 0 s‖ < R₂ + 1 := by
      linarith [norm_le_norm_add_norm_sub' (K n 0 s) (K₀ 0 s), hR₂ _ (mem_range_self s)]
    exact h3.trans_le ((le_max_left _ _).trans (le_max_right _ _))
  have h2 : ∀ᶠ n in atTop, ‖p n‖ < R₃ := hp.norm.eventually_lt_const
    ((lt_add_one _).trans_le ((le_max_right _ _).trans (le_max_right _ _)))
  obtain ⟨N', hN'⟩ := eventually_atTop.1
    ((hN.eventually (h1.and h2)).and (hC.eventually_isShort hJ₀.1))
  obtain ⟨C', hC', -, hreg⟩ := (hC.comp_add N').exists_isRegular (fun _ => (hadm _).1)
    (fun _ => (hadm' _).1) (fun _ => hn _) (fun _ => hn' _) (le_max_left _ _) fun n =>
      have h3 := hN' (n + N') (Nat.le_add_left _ _)
      ⟨h3.1.1, h3.1.2, h3.2.2⟩
  have hψ : Tendsto (fun n => n + N' + N) atTop atTop := hN.comp (tendsto_add_atTop_nat N')
  refine ⟨R₃, fun n => n + N' + N, C', ?_, hC', ?_⟩
  · rw [← Function.comp_def (· + N), ← map_map, map_add_atTop_eq_nat, map_add_atTop_eq_nat]
  · exact hC'.eventually_isSmallStep (fun m V hV => hψ.eventually (hK m V hV))
      (fun m V hV => hψ.eventually (hK' m V hV)) (hp.comp hψ) (hp'.comp hψ) h₀ hfin hJ₀ (hJ.comp hψ)
      (hJ'.comp hψ) (fun _ => (hadm _).1) (fun _ => (hadm' _).1) (he.comp hψ) (he'.comp hψ) hI hq
      hq' hinj hinj' hne (fun _ => hpairs _) (fun _ => hpairs' _) hreg

/-- **Small steps exist**, up and down, near data whose chords are known by name. -/
theorem exists_isSmallStep [Finite I] [Finite Q] [Finite Q'] (hK : KnotTendsto K K₀)
    (hK' : KnotTendsto K' K₀) (hp : Tendsto p atTop (𝓝 p₀)) (hp' : Tendsto p' atTop (𝓝 p₀))
    (h₀ : ∀ s, K₀ 0 s ≠ p₀) (hfin : Finite (LinkChord K₀ p₀)) (hJ₀ : IsAdmissible J₀)
    (hJ : StructureTendsto R J J₀) (hJ' : StructureTendsto R J' J₀)
    (hadm : ∀ n, IsAdmissible (J n)) (hadm' : ∀ n, IsAdmissible (J' n))
    (hn : ∀ n, HasMorseLinkChords (K n) (p n))
    (hn' : ∀ n, HasMorseLinkChords (K' n) (p' n)) (he : ChordsTendsto c e)
    (he' : ChordsTendsto c' e')
    (hI : ∀ i, c (.inl i) = c' (.inl i) ∧ (c (.inl i)).IsNondegenerate)
    (hq : ∀ q, c (.inr (.inl q)) = c (.inr (.inr q)) ∧ ¬ (c (.inr (.inl q))).IsNondegenerate)
    (hq' : ∀ q, c' (.inr (.inl q)) = c' (.inr (.inr q)) ∧ ¬ (c' (.inr (.inl q))).IsNondegenerate)
    (hinj : Function.Injective (limitChord c)) (hinj' : Function.Injective (limitChord c'))
    (hne : ∀ q q', c (.inr (.inl q)) ≠ c' (.inr (.inl q')))
    (hpairs : ∀ n, HasPairs (J n) (e n)) (hpairs' : ∀ n, HasPairs (J' n) (e' n)) :
    ∀ᶠ n in atTop, (∃ C : Cobordism (K n) (p n) (J n) (K' n) (p' n) (J' n),
      C.IsSmallStep (e n) (e' n) (fun a => (limitChord c a).rank) fun a => (limitChord c' a).rank) ∧
        ∃ C : Cobordism (K' n) (p' n) (J' n) (K n) (p n) (J n), C.IsSmallStep (e' n) (e n)
          (fun a => (limitChord c' a).rank) fun a => (limitChord c a).rank := by
  obtain ⟨-, ψ, C, hψ, -, h⟩ := exists_isNearTrivial_isSmallStep hK hK' hp hp' h₀ hfin hJ₀ hJ hJ'
    hadm hadm' hn hn' he he' hI hq hq' hinj hinj' hne hpairs hpairs'
  obtain ⟨-, ψ', C', hψ', -, h'⟩ := exists_isNearTrivial_isSmallStep hK' hK hp' hp h₀ hfin hJ₀ hJ'
    hJ hadm' hadm hn' hn he' he (fun i => ⟨(hI i).1.symm, (hI i).1 ▸ (hI i).2⟩) hq' hq hinj' hinj
    (fun q q' h => hne q' q h.symm) hpairs' hpairs
  refine .and ?_ ?_
  · rw [← hψ, eventually_map]
    exact h.mono fun n h => ⟨C n, h⟩
  · rw [← hψ', eventually_map]
    exact h'.mono fun n h => ⟨C' n, h⟩

end KnotContact

end
