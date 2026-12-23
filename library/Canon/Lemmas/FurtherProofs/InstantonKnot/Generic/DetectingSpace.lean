/-
Perturbations on the ends of a four-manifold which detect the cokernels of the linearised equation.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Cobordism
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.Bumps
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.EndTerm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.SmoothSpace

/-!
# Detecting spaces of perturbations

On the ends of a four-manifold there are countably many perturbations, slice terms with functions of
the time as weights, which live at late times and detect all continuous functions of the time.  They
are directions in a Banach space of perturbations.  The space is smooth if the slice terms are.

## Main definition

* `FurtherProofs.InstantonKnot.PerturbationSpace.IsDetecting D W 𝓣 R`: the perturbations in `D`
  are made of the slice terms in `𝓣` at the times after `R`.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.exists_isDetecting`,
  `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.exists_isDetecting_isSmooth`: such
  perturbations.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] [BoundarylessManifold I M] {κ : Type*}
  {N : κ → SliceDatum J} {ε : κ → ℝ}

/-- The perturbations in the space `D` live on the ends `W` soon after the time `R`, and they only
depend on the connection on the slices.  On each end they are slice terms with functions of the time
as weights.  Each slice term in `𝓣` occurs with so many weights that they determine the continuous
functions of the time in an interval. -/
structure PerturbationSpace.IsDetecting {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (D : PerturbationSpace F X) (W : F.Ends N ε) (𝓣 : ∀ k, Set (SliceTerm (N k).bundle)) (R : ℝ) :
    Prop where
  lt_time {x : M} : x ∈ D.domain → R < W.time x
  time_le {x : M} : x ∈ D.domain → W.time x ≤ max R 0 + 2
  isLocalOver (i : ℕ) : (D.term i).IsLocalOver W.time
  exists_isWeightedTerm (k : κ) : ∃ (S : ℕ → SliceTerm (N k).bundle) (φ : ℕ → ℝ → ℝ) (B : ℕ → ℝ≥0),
    (Summable fun i => B i * (S i).majorant.bound) ∧ (∀ i t, ‖φ i t‖₊ ≤ B i) ∧
      ∀ i, (W.toEnd k).IsWeightedTerm (S i) (φ i) {t | 0 < ε k * t} (D.term i).toFun
  exists_determinesOn (k : κ) : ∃ a b, a < b ∧ (∀ t ∈ Ioo a b, R < ε k * t) ∧
    ∃ β, DeterminesOn β (Ioo a b) ∧ ∀ S ∈ 𝓣 k, ∀ j, ∃ w,
      (W.toEnd k).IsWeightedTerm S (β j) {t | 0 < ε k * t} (D.perturbation w).toFun ∧
        ∀ A, ∀ x ∉ (W.endAt k).map.target, (D.perturbation w).toFun A x = 0

/-- The derivatives of smooth functions with compact support are bounded. -/
private theorem exists_abs_iteratedDeriv_le {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (m : ℕ) : ∃ C, ∀ t, |iteratedDeriv m φ t| ≤ C := by
  obtain ⟨C, hC⟩ := (hφ.continuous_iteratedFDeriv (m := m)
    (by exact_mod_cast le_top)).bounded_above_of_compact_support (hc.iteratedFDeriv m)
  refine ⟨C, fun t => ?_⟩
  rw [← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact hC t

variable [SigmaCompactSpace M]

/-- The directions of a detecting space.  Their factors may be arbitrarily small. -/
private theorem exists_directions [Countable κ] (W : F.Ends N ε)
    {𝓣 : ∀ k, Set (SliceTerm (N k).bundle)} (h𝓣 : ∀ k, (𝓣 k).Countable) (R : ℝ) :
    ∃ (L : Set M) (Q : ℕ → Perturbation F), IsCompact L ∧ (∀ n, (Q n).support ⊆ L) ∧
      ((∀ k, ∀ S ∈ 𝓣 k, S.IsSmoothTerm) → ∀ n, (Q n).HasSmoothBounds) ∧ ∀ B : ℕ → ℝ≥0,
        ∃ (D : PerturbationSpace F (lp (fun _ : ℕ => ℝ) 1)) (s : ℕ → ℝ≥0), D.IsDetecting W 𝓣 R ∧
          (∀ i w, D.coordinate i w = w i) ∧ (Summable fun i => s i * B i) ∧
            ∀ i A, (D.term i).toFun A = (s i : ℝ) • (Q i).toFun A := by
  classical
  set r := max R 0
  -- the times
  set a : κ → ℝ := fun k => ε k * (r + 3 / 2) - 1 / 2
  set b : κ → ℝ := fun k => ε k * (r + 3 / 2) + 1 / 2
  have hab (k : κ) (t : ℝ) (ht : t ∈ Icc (a k) (b k)) : ε k * t ∈ Icc (r + 1) (r + 2) := by
    rcases mul_self_eq_one_iff.1 (W.sign_mul_self k) with h | h <;>
      simp only [a, b, h, mem_Icc] at ht ⊢ <;> constructor <;> linarith
  choose β hβ hβc hβO hβ0 using fun k => exists_seq_bump (Ioo (a k) (b k))
  have hβI (k : κ) (j : ℕ) : tsupport (β k j) ⊆ Icc (a k) (b k) :=
    (hβO k j).trans Ioo_subset_Icc_self
  choose Q hQ hQs hQJ hQl hQ' using fun (p : Σ k, 𝓣 k × ℕ) =>
    W.isEndSystem.exists_isWeightedTerm (Φ := W.toEnd) p.1 p.2.1.1 (hβ p.1 p.2.2)
      (exists_abs_iteratedDeriv_le (hβ p.1 p.2.2) (hβc p.1 p.2.2)) (δ := r + 1) (by positivity)
        fun t ht => (hab p.1 t (hβI _ _ ht)).1
  choose m hm using fun (p : Σ k, 𝓣 k × ℕ) => exists_abs_iteratedDeriv_le (hβ p.1 p.2.2)
    (hβc p.1 p.2.2) 0
  have hQt (p : Σ k, 𝓣 k × ℕ) : (Q p).support ⊆ (W.endAt p.1).map.target := by
    rw [hQs]
    rintro _ ⟨q, hq, rfl⟩
    exact (W.endAt p.1).map.map_source (((W.toEnd p.1).toEnd.mem_source_map _).2
      ((show 0 < r + 1 by positivity).trans_le (hab p.1 q.1 (hβI _ _ hq)).1))
  -- the space
  set L : Set M := {x | W.time x ≤ r + 2} ∩ {x | r + 1 ≤ W.time x}
  have hL : IsCompact L := (W.isEndSystem.isCompact_le _).inter_right
    (isClosed_le continuous_const W.isEndSystem.contMDiff.continuous)
  have hQL (p : Σ k, 𝓣 k × ℕ) : (Q p).support ⊆ L := by
    rw [hQs]
    rintro _ ⟨⟨t, y⟩, ht, rfl⟩
    have h1 := hab p.1 t (hβI _ _ ht)
    have h2 : W.time ((W.endAt p.1).map (t, y)) = ε p.1 * t := W.isEndSystem.apply_map p.1 (t, y)
      (((W.toEnd p.1).toEnd.mem_source_map _).2 ((show 0 < r + 1 by positivity).trans_le h1.1))
    exact ⟨h2.trans_le h1.2, h1.1.trans_eq h2.symm⟩
  have := fun k => (h𝓣 k).to_subtype
  obtain ⟨ν, hν⟩ := exists_surjective_nat (Option (Σ k, 𝓣 k × ℕ))
  have hQν (n : ℕ) : ((ν n).elim 0 Q).support ⊆ L := by
    rcases ν n with _ | p
    · exact empty_subset _
    · exact hQL p
  refine ⟨L, fun n => (ν n).elim 0 Q, hL, hQν, fun h n => ?_, fun B' => ?_⟩
  · show ((ν n).elim 0 Q).HasSmoothBounds
    rcases ν n with _ | p
    · exact Perturbation.hasSmoothBounds_zero
    · exact hQ' p (h p.1 _ p.2.1.2)
  obtain ⟨D, hD, hDc, ⟨s, hs, hDs⟩, hDw⟩ := exists_perturbationSpace hL hQν
    (fun n f g hfg => by
      rcases ν n with _ | p
      · rfl
      · exact hQJ p f g (hfg.mono (hQL p)))
    fun n => (ν n).elim 0 (fun p => (m p).toNNReal * p.2.1.1.majorant.bound) + B' n
  refine ⟨D, s, ⟨fun {x} hx => ?_, fun {x} hx => (hD ▸ hx : x ∈ L).1, fun i => ?_, fun k => ?_,
    fun k => ⟨a k, b k, by simp only [a, b]; linarith, fun t ht => ?_, β k, hβ0 k,
      fun S hS j => ?_⟩⟩, hDc, NNReal.summable_of_le (fun i => mul_le_mul' le_rfl le_add_self) hs,
        fun i A => ?_⟩
  · exact (le_max_left _ _).trans_lt ((lt_add_one r).trans_le (hD ▸ hx : x ∈ L).2)
  · obtain ⟨t, ht, h1, h3, e⟩ := hDs i
    rw [e]
    refine fun f h x hfh => congrArg (_ * ·) ?_
    rcases ν i with _ | p
    · rfl
    · exact hQl p f h x hfh
  · have key (i : ℕ) : ∃ (S : SliceTerm (N k).bundle) (φ : ℝ → ℝ) (B : ℝ≥0), (∀ t, ‖φ t‖₊ ≤ B) ∧
        B * S.majorant.bound ≤ s i * (ν i).elim 0 (fun p =>
          (m p).toNNReal * p.2.1.1.majorant.bound) ∧
            (W.toEnd k).IsWeightedTerm S φ {t | 0 < ε k * t} (D.term i).toFun := by
      obtain ⟨t, ht, h1, h3, e⟩ := hDs i
      rw [e]
      rcases hi : ν i with _ | p
      · refine ⟨(N k).term, 0, 0, fun t => by simp, by simp, fun A hA t ht y => ?_⟩
        show (s i : ℝ) • (0 : FormSpace) = (0 : ℝ) • _
        rw [smul_zero, zero_smul]
      by_cases hk : p.1 = k
      · obtain ⟨k', S, j⟩ := p
        obtain rfl : k' = k := hk
        refine ⟨S, fun t => s i * β k' j t, s i * (m ⟨k', S, j⟩).toNNReal, fun t => ?_,
          (mul_assoc _ _ _).le, fun A hA t ht y => ?_⟩
        · rw [nnnorm_mul, NNReal.nnnorm_eq]
          refine mul_le_mul' le_rfl (NNReal.coe_le_coe.1 (le_trans ?_ (Real.le_coe_toNNReal _)))
          simpa using hm ⟨k', S, j⟩ t
        · refine (congrArg ((s i : ℝ) • ·) (hQ ⟨k', S, j⟩ A hA t ht y)).trans ?_
          exact smul_smul _ _ _
      · refine ⟨(N k).term, 0, 0, fun t => by simp, by simp, fun A hA t ht y => ?_⟩
        have h0 : (Q p).toFun A ((W.toEnd k).toEnd.map (t, y)) = 0 := (Q p).eq_zero fun h =>
          (W.isEndSystem.disjoint hk).notMem_of_mem_left (hQt p h)
            ((W.toEnd k).toEnd.map.map_source (((W.toEnd k).toEnd.mem_source_map _).2 ht))
        show (s i : ℝ) • (Q p).toFun A _ = (0 : ℝ) • _
        rw [h0, smul_zero, zero_smul]
    choose S φ B h1 h2 h3 using key
    exact ⟨S, φ, B, NNReal.summable_of_le
      (fun i => (h2 i).trans (mul_le_mul' le_rfl le_self_add)) hs, h1, h3⟩
  · exact (le_max_left _ _).trans_lt ((lt_add_one r).trans_le (hab k t (Ioo_subset_Icc_self ht)).1)
  · obtain ⟨n, hn⟩ := hν (some ⟨k, ⟨S, hS⟩, j⟩)
    obtain ⟨w, hw⟩ := hDw n
    refine ⟨w, ?_⟩
    rw [hw, hn]
    exact ⟨hQ ⟨k, ⟨S, hS⟩, j⟩, fun A x hx => (Q ⟨k, ⟨S, hS⟩, j⟩).eq_zero fun h => hx (hQt _ h)⟩
  · obtain ⟨t, ht, h1, h3, e⟩ := hDs i
    rw [e]
    rfl

/-- **Perturbations which detect the cokernels** exist for countably many slice terms. -/
theorem QuaternionBundle.Ends.exists_isDetecting [Countable κ] (W : F.Ends N ε)
    {𝓣 : ∀ k, Set (SliceTerm (N k).bundle)} (h𝓣 : ∀ k, (𝓣 k).Countable) (R : ℝ) :
    ∃ D : PerturbationSpace F (lp (fun _ : ℕ => ℝ) 1), D.IsDetecting W 𝓣 R :=
  let ⟨_, _, _, _, _, h⟩ := exists_directions W h𝓣 R
  let ⟨D, _, hD, _⟩ := h 0
  ⟨D, hD⟩

/-- **Smooth perturbations which detect the cokernels** exist for countably many smooth slice
terms. -/
theorem QuaternionBundle.Ends.exists_isDetecting_isSmooth [I.Boundaryless] [T2Space M] [Countable κ]
    (W : F.Ends N ε) {𝓣 : ∀ k, Set (SliceTerm (N k).bundle)} (h𝓣 : ∀ k, (𝓣 k).Countable)
    (hs : ∀ k, ∀ S ∈ 𝓣 k, S.IsSmoothTerm) (R : ℝ) :
    ∃ D : PerturbationSpace F (lp (fun _ : ℕ => ℝ) 1), D.IsDetecting W 𝓣 R ∧ D.IsSmooth := by
  obtain ⟨L, Q, hL, hQL, hQ, h⟩ := exists_directions W h𝓣 R
  obtain ⟨B, hB⟩ := exists_forall_isSmooth hL hQL (hQ hs)
  obtain ⟨D, s, hD, hDc, hsB, hDs⟩ := h B
  exact ⟨D, hD, hB D s hDc hDs hsB⟩

end FurtherProofs.InstantonKnot
