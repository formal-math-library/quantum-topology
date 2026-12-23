/-
Solutions with regular local limits have bounded transforms, with one bound.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.CalmPieces
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.LoudWindows
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.BoundedUnion
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Join
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Sweep

/-!
# One bound for all solutions

The members of a set of solutions on a four-manifold with ends have regular local limits.  Then each
of them has a bounded transform, and the bound is the same for all: on pieces of the ends with
little energy the solutions are close to finitely many constant connections, and there is a bounded
number of other pieces.

## Main results

* `QuaternionBundle.Ends.HasLimitsBefore.exists_isBoundedOn`: solutions up to later and later times
  on some ends.
* `QuaternionBundle.Ends.HasRegularLimits.exists_norm_gaugeTransform_le`: solutions on one manifold.
-/

open scoped Manifold ContDiff Quaternion ENNReal Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}

/-- A bounded transform on a piece of a cylinder. -/
private theorem isBoundedOn_of_exists {N : SliceDatum J} {j : OpenPartialHomeomorph (ℝ × N.Slice) M}
    (h : N.bundle.cylinder.IsIdentification F.toMetricBundle j) {g : ℝ × N.Slice → ℍ[ℝ]}
    (hg : g ∈ N.bundle.cylinder.gaugeGroup) {A : M → FormSpace} {S : Set M} {C : ℝ}
    (hS : ∀ x ∈ S, ∃ p ∈ j.source, j p = x ∧ ‖N.bundle.cylinder.gaugeTransform g (A ∘ j) p‖ ≤ C) :
    F.IsBoundedOn S A C := by
  refine ⟨g ∘ j.symm, fun x hx => ?_⟩
  obtain ⟨p, hp, rfl, h1⟩ := hS x hx
  refine ⟨isSmoothAt_comp_symm h hg (j.map_source hp), ?_⟩
  rwa [gaugeTransform_comp h hg (j.map_source hp), j.left_inv hp]

namespace Ends

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [J.Boundaryless] {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}
  {P : Perturbation F} {R : ℝ} {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {Z : Set κ}
  {b : ι → ℝ} {K : ι → Set (M → FormSpace)}

/-- Bounds near the core. -/
private theorem HasLimitsBefore.exists_isBoundedOn_core (hK : W.HasLimitsBefore l P Z b K) (c : ℝ) :
    ∃ C : ℝ, ∀ᶠ i in l, ∀ A ∈ K i, F.IsBoundedOn {x | W.time x ≤ c} A C := by
  by_contra! h
  obtain ⟨i, hi, h⟩ := exists_seq_of_frequently fun n : ℕ => h n
  choose A hA h using h
  obtain ⟨B, ⟨-, ⟨b, hb⟩, -⟩, hB⟩ := hK.exists_limit hi hA
  obtain ⟨n, ⟨g, hg, hgB⟩, hn⟩ := ((hB c 1 one_pos).and
    (Nat.hyperfilter_le_atTop (tendsto_natCast_atTop_atTop.eventually_ge_atTop (b + 1)))).exists
  refine h n ⟨g, fun x hx => ⟨⟨hg.1.isSmoothAt x, hg.2 x⟩, ?_⟩⟩
  linarith [norm_le_norm_add_norm_sub' (F.gaugeTransform g (A n) x) (B x), hgB x hx, hb x]

/-- Bounds on pieces of the ends of a fixed length. -/
private theorem HasLimitsBefore.exists_isBoundedOn_piece (hK : W.HasLimitsBefore l P Z b K) (k : κ)
    (ℓ : ℝ) : ∃ C : ℝ, ∀ᶠ i in l, ∀ A ∈ K i, ∀ a, 0 ≤ a → (k ∈ Z → a + C ≤ b i) →
      F.IsBoundedOn (W.piece k (Ioo a (a + ℓ))) A C := by
  by_contra! h
  obtain ⟨i, hi, h⟩ := exists_seq_of_frequently fun n : ℕ => h n
  choose A hA a ha hab h using h
  have hnat := (tendsto_natCast_atTop_atTop (R := ℝ)).mono_left Nat.hyperfilter_le_atTop
  by_cases hlim : Tendsto a (hyperfilter ℕ) atTop
  · obtain ⟨B, ⟨-, ⟨b, hb⟩, -⟩, hB⟩ := hK.exists_limit_far (k := k) hi hA hlim fun hk =>
      tendsto_atTop_mono (fun n => by linarith [hab n hk]) hnat
    obtain ⟨n, ⟨g, hg, hgB⟩, hn⟩ := ((hB ℓ 1 one_pos).and (hnat.eventually_ge_atTop (b + 1))).exists
    refine h n (isBoundedOn_of_exists (((N k).bundle.isIdentification_translate (ε k * a n)).trans
      (W.endAt k).isIdentification) hg fun x hx => ?_)
    obtain ⟨p, hp, rfl⟩ := (mem_piece_iff fun t ht => (ha n).trans_lt ht.1).1 hx
    have h1 : (p.1 - ε k * a n + ε k * a n, p.2) = p := by rw [sub_add_cancel]
    refine ⟨(p.1 - ε k * a n, p.2), ⟨mem_univ _, ?_⟩, congrArg (W.endAt k).map h1, ?_⟩
    · exact (congrArg (· ∈ (W.endAt k).map.source) h1).mpr
        (((W.endAt k).mem_source_map p).2 ((ha n).trans_lt hp.1))
    · have h2 : |p.1 - ε k * a n| ≤ ℓ := by
        have h3 : p.1 - ε k * a n = ε k * (ε k * p.1 - a n) := by
          linear_combination -p.1 * W.sign_mul_self k
        have h4 : |ε k| = 1 := by
          rcases mul_self_eq_one_iff.1 (W.sign_mul_self k) with h | h <;> simp [h]
        rw [h3, abs_mul, h4, one_mul, abs_le]
        constructor <;> linarith [hp.1, hp.2]
      exact (norm_le_norm_add_norm_sub' _ (B (p.1 - ε k * a n, p.2))).trans
        ((add_le_add (hb _) (hgB (p.1 - ε k * a n, p.2) h2)).trans hn)
  · obtain ⟨c, hc⟩ : ∃ c, ∀ᶠ n in hyperfilter ℕ, a n ≤ c := by
      rw [tendsto_atTop] at hlim
      push Not at hlim
      obtain ⟨c, hc⟩ := hlim
      exact ⟨c, hc.mono fun n hn => hn.le⟩
    obtain ⟨C, hC⟩ := hK.exists_isBoundedOn_core (c + ℓ)
    obtain ⟨n, hn, hn', hn''⟩ :=
      (hc.and ((hnat.eventually_ge_atTop C).and (hi.eventually hC))).exists
    exact h n ((hn'' _ (hA n)).mono (fun x hx => (show W.time x ≤ c + ℓ by linarith [hx.2.2])) hn')

variable [BoundarylessManifold I M] [Finite κ]

/-- **One bound for all solutions** up to later and later times on some ends: they have transforms
with one bound, except near these times. -/
theorem HasLimitsBefore.exists_isBoundedOn (hP : ∀ k, (W.toEnd k).IsSliceTermAfter P.toFun R)
    (hN : ∀ k, (N k).term.IsRegular) (hc : ∀ k, ConnectedSpace (N k).Slice)
    (hK : W.HasLimitsBefore l P Z b K) :
    ∃ C : ℝ, ∀ᶠ i in l, ∀ A ∈ K i, F.IsBoundedOn (W.beforeOn Z (b i - C)) A C := by
  obtain ⟨e, he, δ, hδ, C₀, hC₀, r, hcalm⟩ := exists_norm_sub_le_of_isQuietBefore hP hN hc
  obtain ⟨E, hE⟩ := hK.exists_lintegral_le
  obtain ⟨m, hm⟩ := W.exists_isQuietBefore E he
  obtain ⟨q, hq⟩ := W.exists_forall_sweep m
  set L := 2 * |r| + 6
  obtain ⟨L', hL'⟩ := hq L
  -- the bounds on the parts
  obtain ⟨C₁, hC₁⟩ := hK.exists_isBoundedOn_core L'
  choose C₂ hC₂ using fun k => hK.exists_isBoundedOn_piece k L'
  choose C₃ _ h₃ using W.exists_isBoundedOn_union
  have := fun k => (N k).term.finite_criticalClass (hN k)
  choose C₄ hC₄ using fun k (x : (N k).CriticalClass) => show ∃ C, ∀ y, ‖x.out.1 y‖ ≤ C by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
      x.out.2.1.1.continuous_norm.continuousOn
    exact ⟨C, fun y => by simpa using hC y (mem_univ y)⟩
  obtain ⟨B, hB₀, hB₁, hB₂, hB₄⟩ := ((eventually_ge_atTop (0 : ℝ)).and ((eventually_ge_atTop C₁).and
    ((eventually_all.2 fun k => eventually_ge_atTop (C₂ k)).and (eventually_all.2 fun k =>
      eventually_all.2 fun x => eventually_ge_atTop (C₄ k x + C₀))))).exists
  obtain ⟨D, hD₁, hD⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (eventually_all.2 fun k => eventually_ge_atTop (C₃ k))).exists
  have hB (i : ℕ) : 0 ≤ D ^ i * B := by positivity
  have hr := abs_nonneg r
  have hr' := le_abs_self r
  obtain ⟨c, hc0, hcL, hc₂⟩ := ((eventually_ge_atTop (0 : ℝ)).and ((eventually_ge_atTop L).and
    (eventually_all.2 fun k => eventually_ge_atTop (C₂ k)))).exists
  refine ⟨max (D ^ q * B) c, ?_⟩
  filter_upwards [hE, hC₁, eventually_all.2 hC₂, hK.tendsto.eventually_gt_atTop (c + 3)]
    with i hE hC₁ hC₂ hbi A hA
  obtain ⟨S, hS, hSe, -⟩ := hm Z (b i) A (hE A hA)
  have hAc := hK.isConnection hA
  have hcalm' := fun k a ha => hcalm Z (b i) A S hAc (hK.equation_eq_zero hA) hSe k a ha
  -- the pieces with little energy
  have hnear {k : κ} {x : (N k).CriticalClass} {g : ℝ × (N k).Slice → ℍ[ℝ]}
      (hg : g ∈ (N k).bundle.cylinder.gaugeGroup) {s : Set ℝ} (hs : s ⊆ Ioi 0)
      (h : ∀ p : ℝ × (N k).Slice, ε k * p.1 ∈ s → ‖(N k).bundle.cylinder.gaugeTransform g
        (A ∘ (W.endAt k).map) p - liftForm (x.out.1 p.2)‖ ≤ C₀) :
      F.IsBoundedOn (W.piece k s) A (D ^ 0 * B) := by
    refine isBoundedOn_of_exists (W.endAt k).isIdentification hg fun y hy => ?_
    obtain ⟨p, hp, rfl⟩ := (mem_piece_iff hs).1 hy
    refine ⟨p, ((W.endAt k).mem_source_map p).2 (hs hp), rfl, ?_⟩
    rw [pow_zero, one_mul]
    refine (norm_le_norm_add_norm_sub' _ (liftForm (x.out.1 p.2))).trans
      ((add_le_add ?_ (h p hp)).trans (hB₄ k x))
    exact (norm_liftForm _).trans_le (hC₄ k x p.2)
  have hcalm₀ {k : κ} {a a' : ℝ} (ha : L ≤ a) (haa : a < a') (ha' : k ∈ Z → a' + c ≤ b i)
      (h : ∀ j : ℕ, (k, j) ∈ S → j < a - L ∨ a' + L < j) :
      F.IsBoundedOn (W.piece k (Ioo a a')) A (D ^ 0 * B) := by
    obtain ⟨x, g, hg, hgx⟩ := (hcalm' k (a - 1) (by linarith)).1 (a' + L) (by linarith)
      (fun hk => by linarith [ha' hk]) fun j hj => (h j hj).imp (fun h => by linarith) id
    refine hnear hg (fun t ht => (show 0 < t by linarith [ht.1])) fun p hp =>
      (hgx p ⟨by linarith [hp.1], by linarith [hp.2]⟩).trans (mul_le_of_le_one_right hC₀.le ?_)
    rw [Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hδ.le)
      (le_min (by linarith [hp.1]) (by linarith [hp.2]))
  set t₀ := b i - c
  have hlt {k : κ} {s : Set ℝ} {x : M} (hk : k ∈ Z) (hx : x ∈ W.piece k s ∩ W.beforeOn Z t₀) :
      W.time x < t₀ := not_le.1 fun h => hx.2 k hk ⟨hx.1.1, h⟩
  have hcalm₁ {k : κ} {a a' : ℝ} (ha : L ≤ a)
      (h : ∀ j : ℕ, (k, j) ∈ S → j < a - L ∨ a' + L < j) :
      F.IsBoundedOn (W.piece k (Ioo a a') ∩ W.beforeOn Z t₀) A (D ^ 0 * B) := by
    by_cases hk : k ∈ Z
    · rcases le_or_gt (min a' t₀) a with h1 | h1
      · refine ⟨1, fun x hx => absurd h1 (not_le.2 (lt_min ?_ ?_))⟩
        exacts [hx.1.2.1.trans hx.1.2.2, hx.1.2.1.trans (hlt hk hx)]
      · refine (hcalm₀ ha h1 (fun _ => by linarith [min_le_right a' t₀]) fun j hj =>
          (h j hj).imp_right fun h => by linarith [min_le_left a' t₀]).mono (fun x hx => ?_) le_rfl
        exact ⟨hx.1.1, hx.1.2.1, lt_min hx.1.2.2 (hlt hk hx)⟩
    · rcases le_or_gt a' a with h1 | h1
      · exact ⟨1, fun x hx => absurd h1 (not_le.2 (hx.1.2.1.trans hx.1.2.2))⟩
      · exact (hcalm₀ ha h1 (fun h => absurd h hk) h).mono inter_subset_left le_rfl
  have key : F.IsBoundedOn (univ ∩ W.beforeOn Z t₀) A (D ^ q * B) := by
    refine hL' S (fun j U => F.IsBoundedOn (U ∩ W.beforeOn Z t₀) A (D ^ j * B)) hS
      (fun i j U V hij hUV h => h.mono (inter_subset_inter_left _ hUV)
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hD₁ hij) hB₀))
      ((hC₁ A hA).mono (fun x hx => (show W.time x < L' from hx.1).le) (by simpa using hB₁))
      (fun k a ha => ?_) (fun k a a' ha h => hcalm₁ ha h) (fun k a ha h => ?_)
      (fun j k t U ht h hU hUt h₁ h₂ => ?_)
    · by_cases hk : k ∈ Z ∧ t₀ ≤ a
      · exact ⟨1, fun x hx => absurd (hk.2.trans hx.1.2.1.le) (not_le.2 (hlt hk.1 hx))⟩
      · refine (hC₂ k A hA a (by linarith) fun hkZ => ?_).mono inter_subset_left
          (by simpa using hB₂ k)
        linarith [not_le.1 fun h => hk ⟨hkZ, h⟩, hc₂ k]
    · by_cases hk : k ∈ Z
      · exact (hcalm₁ ha fun j hj => .inl (h j hj)).mono
          (fun x hx => ⟨⟨hx.1.1, hx.1.2, hlt hk hx⟩, hx.2⟩) le_rfl
      · obtain ⟨x, g, hg, hgx⟩ := (hcalm' k (a - |r|) (by linarith)).2 hk
          fun j hj => by linarith [h j hj]
        refine (hnear hg (fun t ht => (show 0 < t by linarith [mem_Ioi.1 ht])) fun p hp =>
          (hgx p (by linarith [mem_Ioi.1 hp])).trans (mul_le_of_le_one_right hC₀.le ?_)).mono
            inter_subset_left le_rfl
        rw [Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hδ.le) (by linarith [mem_Ioi.1 hp])
    · have h4 : D ^ j * B ≤ D ^ (j + 1) * B :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hD₁ j.le_succ) hB₀
      by_cases hk : k ∈ Z ∧ t₀ < t + 2
      · exact h₁.mono (fun x hx => ⟨⟨hx.1, fun h => hx.2 k hk.1 ⟨h.1, hk.2.le.trans h.2⟩⟩, hx.2⟩) h4
      · refine (h₃ k t (U ∩ W.beforeOn Z t₀) A _ (by linarith) (hU.inter (W.isOpen_beforeOn
          (by linarith))) (subset_inter hUt (W.piece_subset_beforeOn fun hkZ s hs => ?_)) hAc
          (h₁.mono (fun x hx => ⟨⟨hx.1.1, hx.2⟩, hx.1.2⟩) le_rfl)
          (h₂.mono (fun x hx => ⟨⟨hx.1.1, hx.2⟩, hx.1.2⟩) le_rfl)).mono Subset.rfl
          ((mul_le_mul_of_nonneg_right (hD k) (hB j)).trans_eq ?_)
        · exact hs.2.trans_le (not_lt.1 fun h => hk ⟨hkZ, h⟩)
        · ring
  refine key.mono (fun x hx => ⟨trivial, W.beforeOn_mono ?_ hx⟩) (le_max_left _ _)
  linarith [le_max_right (D ^ q * B) c]

/-- **One bound for all solutions.**  Solutions with regular local limits have transforms with one
bound. -/
theorem HasRegularLimits.exists_norm_gaugeTransform_le {K : Set (M → FormSpace)}
    (hP : ∀ k, (W.toEnd k).IsSliceTermAfter P.toFun R) (hN : ∀ k, (N k).term.IsRegular)
    (hc : ∀ k, ConnectedSpace (N k).Slice) (hK : W.HasRegularLimits P K) :
    ∃ C : ℝ, ∀ A ∈ K, ∃ g ∈ F.gaugeGroup, ∀ x, ‖F.gaugeTransform g A x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hK.hasLimitsBefore.exists_isBoundedOn hP hN hc
  obtain ⟨n, hn⟩ := hC.exists
  refine ⟨C, fun A hA => ?_⟩
  obtain ⟨u, hu⟩ := W.beforeOn_empty (t := n - C) ▸ hn A hA
  exact ⟨u, ⟨MetricBundle.isSmooth_iff.2 fun x => (hu x trivial).1.1,
    fun x => (hu x trivial).1.2⟩, fun x => (hu x trivial).2⟩

end Ends

end FurtherProofs.InstantonKnot.QuaternionBundle
