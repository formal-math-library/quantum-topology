/-
Late sheets of twisted curves at east infinity converge to the sheets of the limit curve.
-/
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Compactness.ClosedStrip
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.East.ChordsAtHeight
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.East.DoubleNear
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.East.LimitSheets

/-!
# Matched sheets

Where late twisted curves consist of sheets over a half disc at `1 + i t`, so does the curve of
their limit over a smaller one, and along a subsequence the sheets converge each to one of its
sheets.

## Main results

* `BorderedFloer.Isotopy.East.exists_limit_radius`: a radius for the limit.
* `BorderedFloer.Isotopy.East.exists_matched_sheets`: the matching.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric HeegaardFloer SectorPuncture FloerAnalysis

noncomputable section

namespace BorderedFloer.Isotopy.East

open Strips Strips.East

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {J : H.StructureFamily} {X₀ : Type} [TopologicalSpace X₀]
  [ChartedSpace (EuclideanHalfSpace 2) X₀] {x₀ y₀ : H.Generator}
  {ρs₀ : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm₀ Pp₀ E₀ : Set X₀} {u₀ : X₀ → H.Surface}
  {v₀ : X₀ → ℂ}

/-- **A radius for the limit.**  Over a small half disc at `1 + i t` a simple curve has all its
preimages, finitely many given values are avoided off the centre, and it meets east infinity over
the centre only. -/
theorem exists_limit_radius (h₀ : IsSimpleCurve H J x₀ y₀ ρs₀ Pm₀ Pp₀ E₀ u₀ v₀) {B : Set ℂ}
    (hB : B.Finite) (t : ℝ) {R : ℝ} (hR0 : 0 < R) (hR : R ≤ 1) :
    ∃ R' > 0, R' ≤ R ∧ ∀ ζ ∈ ball (0 : ℂ) R' ∩ {ζ : ℂ | 0 ≤ ζ.im},
      {q | q ∉ Pm₀ ∪ Pp₀ ∧ v₀ q = eastPoint t ζ}.ncard = H.genus ∧
        (ζ ≠ 0 → eastPoint t ζ ∉ B ∧ ∀ q ∈ E₀, v₀ q ≠ eastPoint t ζ) := by
  obtain ⟨hle, hline, hfin⟩ := h₀.fibre_bounds
  set bad : Set ℂ := ({w : ℂ | w.re ∈ Icc (0 : ℝ) 1 ∧
    {q | q ∉ Pm₀ ∪ Pp₀ ∧ v₀ q = w}.ncard ≠ H.genus} ∪ B ∪ v₀ '' E₀) \ {eastPoint t 0}
  have hbad : bad.Finite :=
    ((hfin.union hB).union ((h₀.punctures.1.subset subset_union_right).image v₀)).subset
      sdiff_subset
  obtain ⟨R₁, hR₁, hsub⟩ := Metric.mem_nhds_iff.1 ((continuous_eastPoint t).continuousAt
    (x := (0 : ℂ)) |>.preimage_mem_nhds (hbad.isClosed.isOpen_compl.mem_nhds fun hh => hh.2 rfl))
  refine ⟨min R₁ R, lt_min hR₁ hR0, min_le_right _ _, fun ζ hζ => ?_⟩
  have hre := eastPoint_mem_strip t
    ((mem_ball_zero_iff.1 hζ.1).le.trans ((min_le_right _ _).trans hR)) hζ.2
  have hout : ζ ≠ 0 → eastPoint t ζ ∉ bad ∧ eastPoint t ζ ≠ eastPoint t 0 := fun hne =>
    ⟨hsub (ball_subset_ball (min_le_left _ _) hζ.1), fun e => hne (eastPoint_injective t e)⟩
  refine ⟨?_, fun hne => ⟨fun hh => (hout hne).1 ⟨.inl (.inr hh), (hout hne).2⟩,
    fun q hq e => (hout hne).1 ⟨.inr ⟨q, hq, e⟩, (hout hne).2⟩⟩⟩
  rcases eq_or_ne ζ 0 with rfl | hne
  · exact hline _ (.inr (by simp))
  · exact by_contra fun hh => (hout hne).1 ⟨.inl (.inl ⟨hre, hh⟩), (hout hne).2⟩

variable {X : ℕ → Type} [∀ n, TopologicalSpace (X n)]
  [∀ n, ChartedSpace (EuclideanHalfSpace 2) (X n)] {x y : ℕ → H.Generator}
  {ρs : ℕ → List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : ∀ n, Set (X n)}
  {u : ∀ n, X n → H.Surface} {v : ∀ n, X n → ℂ} {M : ℕ}
  {w : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {wW : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {W : ℝ × ℝ → SymmetricProductSpace H.Surface H.genus} {B : Set ℂ} {V : Set H.Surface}

/-- **The matched sheets.** -/
theorem exists_matched_sheets (h : IsLimitMap H J M w W B)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) (hV : IsOpen V)
    (hpV : H.puncture ∈ V)
    (hc : ∀ n, IsTwistedCurve H.1 J (x n) (y n) (ρs n) (Pm n) (Pp n) (E n) (u n) (v n))
    (hT : ∀ n, IsTautological H.1 (Pm n) (Pp n) (u n) (v n) (w n))
    (h₀ : IsSimpleCurve H J x₀ y₀ ρs₀ Pm₀ Pp₀ E₀ u₀ v₀)
    (hwW : IsTautological H.1 Pm₀ Pp₀ u₀ v₀ wW) (hW : ∀ p ∈ closedStrip, stripForm wW p = W p)
    {t R : ℝ} (hR0 : 0 < R) (hR : R ≤ 1)
    (hfull : ∀ n, ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im},
      {q | q ∉ Pm n ∪ Pp n ∧ v n q = eastPoint t ζ}.ncard = H.genus) :
    ∃ (φ : ℕ → ℕ) (R' : ℝ) (S : ∀ n, Fin H.genus → ℂ → X (φ n))
      (S₀ : Fin H.genus → ℂ → X₀), StrictMono φ ∧ 0 < R' ∧ R' ≤ R ∧
      (∀ n i, IsSheet (Pm (φ n)) (Pp (φ n)) (v (φ n)) t R' (S n i)) ∧
      (∀ i, IsSheet Pm₀ Pp₀ v₀ t R' (S₀ i)) ∧
      (∀ n, ∀ ζ ∈ ball (0 : ℂ) R' ∩ {ζ : ℂ | 0 ≤ ζ.im}, Function.Injective fun i => S n i ζ) ∧
      (∀ n, ∀ ζ ∈ ball (0 : ℂ) R' ∩ {ζ : ℂ | 0 ≤ ζ.im}, ∀ q, q ∉ Pm (φ n) ∪ Pp (φ n) →
        v (φ n) q = eastPoint t ζ → ∃ i, S n i ζ = q) ∧
      Function.Injective (fun i => S₀ i 0) ∧
      (∀ q, q ∉ Pm₀ ∪ Pp₀ → v₀ q = eastPoint t 0 → ∃ i, S₀ i 0 = q) ∧
      (∀ i, ∀ ζ ∈ ball (0 : ℂ) R' ∩ {ζ : ℂ | 0 ≤ ζ.im}, S₀ i ζ ∈ E₀ → ζ = 0) ∧
      ∀ i, ∀ ζ ∈ ball (0 : ℂ) R' ∩ {ζ : ℂ | 0 ≤ ζ.im}, Tendsto
        (fun a : ℕ × ℂ => u (φ a.1) (S a.1 i a.2))
        (atTop ×ˢ 𝓝[ball (0 : ℂ) R' ∩ {ζ | 0 ≤ ζ.im}] ζ) (𝓝 (u₀ (S₀ i ζ))) := by
  classical
  obtain ⟨R', hR'0, hR'R, hrad⟩ := exists_limit_radius h₀ h.finite t hR0 hR
  have hR'1 : R' ≤ 1 := hR'R.trans hR
  set D : Set ℂ := ball (0 : ℂ) R' ∩ {ζ | 0 ≤ ζ.im} with hD
  set D' : Set ℂ := annulus 0 R' ∩ {z : ℂ | 0 ≤ z.im} with hD'def
  have h0D : (0 : ℂ) ∈ D := ⟨mem_ball_self hR'0, le_refl (0 : ℝ)⟩
  have hD'D : ∀ ζ ∈ D', ζ ∈ D ∧ ζ ≠ 0 := fun ζ hζ =>
    ⟨⟨mem_ball_zero_iff.2 hζ.1.2, hζ.2⟩, norm_pos_iff.1 hζ.1.1⟩
  have hre : ∀ ζ ∈ D, (eastPoint t ζ).re ∈ Icc (0 : ℝ) 1 := fun ζ hζ =>
    eastPoint_mem_strip t ((mem_ball_zero_iff.1 hζ.1).le.trans hR'1) hζ.2
  obtain ⟨φ₀, S, U, hφ₀, hS, hUc, hUmk, hUlim⟩ := exists_subseq_sheets h hc hT hR'0 hR'1
    fun n ζ hζ => hfull n ζ ⟨ball_subset_ball hR'R hζ.1, hζ.2⟩
  obtain ⟨S₁, hS₁, hinj₁, hall₁, hmk₁⟩ := exists_tuple_sheets h₀ hwW hR'0 hR'1
    fun ζ hζ => (hrad ζ hζ).1
  choose _ _ _ hc using hc
  -- the limiting entries are the sheets of the limit, reordered
  have hUinj : ∀ ζ ∈ D', Function.Injective (U ζ) := fun ζ hζ => by
    obtain ⟨hζD, hne⟩ := hD'D ζ hζ
    refine SymmetricProductSpace.nodup_points_mk.1 ?_
    rw [hUmk ζ hζD]
    exact h.nodup_closedStrip hJ hV hpV (hre ζ hζD) ((hrad ζ hζD).2 hne).1
  have hc₁ : ContinuousOn (fun ζ i => u₀ (S₁ i ζ)) D := continuousOn_pi.2 fun i =>
    h₀.continuous.1.comp_continuousOn (hS₁ i).continuousOn
  obtain ⟨π₀, hπ⟩ := SymmetricProductSpace.exists_perm_of_ordering
    (isPreconnected_half_annulus le_rfl) (T := U) (T' := fun ζ i => u₀ (S₁ i ζ))
    (hUc.mono fun ζ hζ => (hD'D ζ hζ).1) (hc₁.mono fun ζ hζ => (hD'D ζ hζ).1) hUinj
    fun ζ hζ => by
      obtain ⟨hζD, -⟩ := hD'D ζ hζ
      rw [hmk₁ ζ hζD, hUmk ζ hζD, atPoint, hW _ ⟨hre ζ hζD, mem_univ _⟩]
  have hU : ∀ ζ ∈ D, ∀ i, U ζ i = u₀ (S₁ (π₀.symm i) ζ) := fun ζ hζ i => by
    have key : ∀ ζ ∈ D', U ζ i = u₀ (S₁ (π₀.symm i) ζ) := fun ζ hζ => by
      have := congrFun (hπ ζ hζ) (π₀.symm i)
      simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
      exact this.symm
    rcases eq_or_ne ζ 0 with rfl | hne
    · refine EqOn.of_subset_closure (s := D') (t := D' ∪ {0}) (f := fun ζ => U ζ i)
        (g := fun ζ => u₀ (S₁ (π₀.symm i) ζ)) key
        (((continuous_apply i).comp_continuousOn hUc).mono ?_)
        (((continuous_apply _).comp_continuousOn hc₁).mono ?_) subset_union_left ?_ (.inr rfl)
      · exact union_subset (fun ζ hζ => (hD'D ζ hζ).1) (singleton_subset_iff.2 h0D)
      · exact union_subset (fun ζ hζ => (hD'D ζ hζ).1) (singleton_subset_iff.2 h0D)
      · refine union_subset subset_closure (singleton_subset_iff.2 ?_)
        have ht : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[>] 0) (𝓝 0) :=
          (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).mono_left
            nhdsWithin_le_nhds
        refine mem_closure_of_tendsto ht ?_
        filter_upwards [Ioo_mem_nhdsGT hR'0] with s hs
        exact ⟨by simp [annulus, abs_of_pos hs.1, hs.1.ne', hs.2],
          show (0 : ℝ) ≤ (s : ℂ).im by simp⟩
    · exact key ζ ⟨⟨norm_pos_iff.2 hne, mem_ball_zero_iff.1 hζ.1⟩, hζ.2⟩
  -- late sheets are different
  set a : ℂ := ((R' / 2 : ℝ) : ℂ) * Complex.I
  have ha : a ∈ D' :=
    ⟨by
      show 0 < ‖a‖ ∧ ‖a‖ < R'
      rw [show ‖a‖ = R' / 2 by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (half_pos hR'0)]]
      exact ⟨half_pos hR'0, half_lt_self hR'0⟩,
      show (0 : ℝ) ≤ a.im by simp [a]; linarith⟩
  have haD := (hD'D a ha).1
  have hev : ∀ᶠ n in atTop, ∀ i j, i ≠ j → u (φ₀ n) (S n i a) ≠ u (φ₀ n) (S n j a) := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => eventually_imp_distrib_left.2
      fun hij => ?_
    obtain ⟨O, O', hO, hO', hiO, hjO, hd⟩ := t2_separation ((hUinj a ha).ne hij)
    have h1 := (hUlim a haD).comp (tendsto_id.prodMk (tendsto_nhdsWithin_iff.2
      ⟨tendsto_const_nhds (x := a) (f := (atTop : Filter ℕ)), .of_forall fun _ => haD⟩))
    filter_upwards [((tendsto_pi_nhds.1 h1 i).eventually (hO.mem_nhds hiO)),
      ((tendsto_pi_nhds.1 h1 j).eventually (hO'.mem_nhds hjO))] with n hn hn' e
    exact disjoint_left.1 hd hn (by simp only [Function.comp_apply, id_eq] at *; rw [e]; exact hn')
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hev
  have hinj : ∀ n, ∀ ζ ∈ D, Function.Injective fun i => S (n₀ + n) i ζ := fun n ζ hζ i j e =>
    by_contra fun hij => hn₀ _ (Nat.le_add_right _ _) i j hij <| congrArg _ <| by
      have := (hc (φ₀ (n₀ + n))).source.2
      exact (hS _ i).eqOn (hS _ j) hζ e haD
  refine ⟨fun n => φ₀ (n₀ + n), R', fun n => S (n₀ + n), fun i => S₁ (π₀.symm i),
    fun p q hpq => hφ₀ (Nat.add_lt_add_left hpq n₀), hR'0, hR'R, fun n i => hS _ i,
    fun i => hS₁ _, hinj, fun n ζ hζ q hq hv => ?_,
    (hinj₁ 0 h0D).comp π₀.symm.injective, fun q hq hv => ?_, fun i ζ hζ hE => ?_, fun i ζ hζ => ?_⟩
  · obtain ⟨hfin, hle⟩ := (hc (φ₀ (n₀ + n))).fibre_bounds.1 (eastPoint t ζ) (hre ζ hζ)
    have hsub : range (fun i => S (n₀ + n) i ζ) ⊆
        {q | q ∉ Pm (φ₀ (n₀ + n)) ∪ Pp (φ₀ (n₀ + n)) ∧ v (φ₀ (n₀ + n)) q = eastPoint t ζ} :=
      range_subset_iff.2 fun i => (hS _ i).lifts ζ hζ
    have heq := Set.eq_of_subset_of_ncard_le hsub (by
      rw [ncard_range_of_injective (hinj n ζ hζ), Nat.card_fin]
      exact hle) hfin
    exact heq.ge ⟨hq, hv⟩
  · obtain ⟨i, hi⟩ := hall₁ 0 h0D q hq hv
    exact ⟨π₀ i, by simpa using hi⟩
  · by_contra hne
    exact ((hrad ζ hζ).2 hne).2 _ hE ((hS₁ _).lifts ζ hζ).2
  · rw [← hU ζ hζ i]
    exact ((continuous_apply i).tendsto _).comp ((hUlim ζ hζ).comp
      (((tendsto_atTop_mono (fun n => Nat.le_add_left n n₀) tendsto_id).comp tendsto_fst).prodMk
        tendsto_snd))

end BorderedFloer.Isotopy.East

end
