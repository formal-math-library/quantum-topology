/-
Perturbations on the ends of a four-dimensional orbifold which detect the cokernels of the
linearised equation.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.Bumps
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.SmoothSpace
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Cobordism
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.EndTerm

/-!
# Detecting spaces of perturbations over orbifolds

On the ends of a four-dimensional orbifold there are countably many perturbations, slice terms with
functions of the time as weights, which live at late times and detect all continuous functions of
the time.  They are directions in a Banach space of perturbations.  One space does for countably
many bundles with the same ends.

## Main definition

* `FurtherProofs.Orbifold.PerturbationSpace.IsDetecting D W 𝓣 R`: the perturbations in `D`
  are made of the slice terms in `𝓣` at the times after `R`.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_isDetecting`,
  `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_isDetecting_of_countable`: such
  perturbations.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.InstantonKnot (DeterminesOn exists_seq_bump)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [I.Boundaryless] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}

/-- The perturbations in the space `D` live on the ends `W` soon after the time `R`, and they only
depend on the connection on the slices.  On each end they are slice terms in `𝓣` with functions of
the time as weights.  Each slice term in `𝓣` occurs with so many weights that they determine the
continuous functions of the time in an interval. -/
structure PerturbationSpace.IsDetecting {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (D : PerturbationSpace F X) (W : F.Ends N ε) (𝓣 : ∀ k, Set (SliceTerm (N k).bundle)) (R : ℝ) :
    Prop where
  lt_time {x : M} : x ∈ D.domain → R < W.time x
  time_le {x : M} : x ∈ D.domain → W.time x ≤ max R 0 + 2
  isLocalOver (i : ℕ) : (D.term i).IsLocalOver W.time
  exists_isWeightedTerm (k : κ) : ∃ (S : ℕ → SliceTerm (N k).bundle) (φ : ℕ → ℝ → ℝ) (B : ℕ → ℝ≥0),
    (Summable fun i => B i * (S i).majorant.bound) ∧ (∀ i t, ‖φ i t‖₊ ≤ B i) ∧
      (∀ i, φ i = 0 ∨ S i ∈ 𝓣 k) ∧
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

/-- **Perturbations which detect the cokernels** exist for countably many slice terms, on countably
many bundles with the same ends at once.  On each end the perturbations with one number are the same
slice term with the same weight for all bundles. -/
theorem QuaternionBundle.Ends.exists_isDetecting_of_countable [Countable κ] {ι : Type*}
    [Countable ι] {M : ι → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, OrbifoldSpace I (M i)]
    [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)] {T : ∀ i, MetricFrame I (M i) 4}
    {F : ∀ i, QuaternionBundle (T i)} (W : ∀ i, (F i).Ends N ε)
    {𝓣 : ∀ k, Set (SliceTerm (N k).bundle)} (h𝓣 : ∀ k, (𝓣 k).Countable) (R : ℝ) :
    ∃ D : ∀ i, PerturbationSpace (F i) (lp (fun _ : ℕ => ℝ) 1),
      (∀ i, (D i).IsDetecting (W i) 𝓣 R ∧ ∀ m w, (D i).coordinate m w = w m) ∧
        ∀ k m, ∃ (S : SliceTerm (N k).bundle) (φ : ℝ → ℝ), ∀ i,
          ((W i).toEnd k).IsWeightedTerm S φ {t | 0 < ε k * t} ((D i).term m).toFun := by
  classical
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i₀⟩⟩
  · exact ⟨isEmptyElim, isEmptyElim, fun k _ => ⟨(N k).term, 0, isEmptyElim⟩⟩
  set r := max R 0
  -- the times
  set a : κ → ℝ := fun k => ε k * (r + 3 / 2) - 1 / 2
  set b : κ → ℝ := fun k => ε k * (r + 3 / 2) + 1 / 2
  have hab (k : κ) (t : ℝ) (ht : t ∈ Icc (a k) (b k)) : ε k * t ∈ Icc (r + 1) (r + 2) := by
    rcases mul_self_eq_one_iff.1 ((W i₀).sign_mul_self k) with h | h <;>
      simp only [a, b, h, mem_Icc] at ht ⊢ <;> constructor <;> linarith
  choose β hβ hβc hβO hβ0 using fun k => exists_seq_bump (Ioo (a k) (b k))
  have hβI (k : κ) (j : ℕ) : tsupport (β k j) ⊆ Icc (a k) (b k) :=
    (hβO k j).trans Ioo_subset_Icc_self
  choose Q hQ hQs hQJ hQl _ using fun i (p : Σ k, 𝓣 k × ℕ) =>
    (W i).isEndSystem.exists_isWeightedTerm (Φ := (W i).toEnd) p.1 p.2.1.1 (hβ p.1 p.2.2)
      (exists_abs_iteratedDeriv_le (hβ p.1 p.2.2) (hβc p.1 p.2.2)) (δ := r + 1) (by positivity)
        fun t ht => (hab p.1 t (hβI _ _ ht)).1
  choose m hm using fun (p : Σ k, 𝓣 k × ℕ) => exists_abs_iteratedDeriv_le (hβ p.1 p.2.2)
    (hβc p.1 p.2.2) 0
  have hQt (i : ι) (p : Σ k, 𝓣 k × ℕ) : (Q i p).support ⊆ ((W i).endAt p.1).map.target := by
    rw [hQs]
    rintro _ ⟨q, hq, rfl⟩
    exact ((W i).endAt p.1).map.map_source ((((W i).toEnd p.1).toEnd.mem_source_map _).2
      ((show 0 < r + 1 by positivity).trans_le (hab p.1 q.1 (hβI _ _ hq)).1))
  -- the spaces
  set L : ∀ i, Set (M i) := fun i => {x | (W i).time x ≤ r + 2} ∩ {x | r + 1 ≤ (W i).time x}
  have hL (i : ι) : IsCompact (L i) := ((W i).isEndSystem.isCompact_le _).inter_right
    (isClosed_le continuous_const (W i).isEndSystem.contMDiff.continuous)
  have hQL (i : ι) (p : Σ k, 𝓣 k × ℕ) : (Q i p).support ⊆ L i := by
    rw [hQs]
    rintro _ ⟨⟨t, y⟩, ht, rfl⟩
    have h1 := hab p.1 t (hβI _ _ ht)
    have h2 : (W i).time (((W i).endAt p.1).map (t, y)) = ε p.1 * t :=
      (W i).isEndSystem.apply_map p.1 (t, y)
        ((((W i).toEnd p.1).toEnd.mem_source_map _).2 ((show 0 < r + 1 by positivity).trans_le h1.1))
    exact ⟨h2.trans_le h1.2, h1.1.trans_eq h2.symm⟩
  have := fun k => (h𝓣 k).to_subtype
  obtain ⟨ν, hν⟩ := exists_surjective_nat (Option (Σ k, 𝓣 k × ℕ))
  obtain ⟨D, s, hs, hD⟩ := exists_perturbationSpace hL (Q := fun i n => (ν n).elim 0 (Q i))
    (fun i n => by
      rcases ν n with _ | p
      · exact empty_subset _
      · exact hQL i p)
    (fun i n f g hfg => by
      rcases ν n with _ | p
      · rfl
      · exact hQJ i p f g (hfg.mono (hQL i p)))
    fun n => (ν n).elim 0 fun p => (m p).toNNReal * p.2.1.1.majorant.bound
  -- the weights
  have key (k : κ) (n : ℕ) : ∃ (S : SliceTerm (N k).bundle) (φ : ℝ → ℝ) (B : ℝ≥0),
      (∀ t, ‖φ t‖₊ ≤ B) ∧ B * S.majorant.bound ≤ s n * (ν n).elim 0 (fun p =>
        (m p).toNNReal * p.2.1.1.majorant.bound) ∧ (φ = 0 ∨ S ∈ 𝓣 k) ∧ ∀ i,
          ((W i).toEnd k).IsWeightedTerm S φ {t | 0 < ε k * t} ((D i).term n).toFun := by
    have hDn (i : ι) := (hD i).2.2.1 n
    rcases hn : ν n with _ | p
    · refine ⟨(N k).term, 0, 0, fun t => by simp, by simp, .inl rfl, fun i A hA t ht y => ?_⟩
      rw [hDn, hn]
      show (s n : ℝ) • (0 : FormSpace) = (0 : ℝ) • _
      rw [smul_zero, zero_smul]
    by_cases hk : p.1 = k
    · obtain ⟨k', S, j⟩ := p
      obtain rfl : k' = k := hk
      refine ⟨S, fun t => s n * β k' j t, s n * (m ⟨k', S, j⟩).toNNReal, fun t => ?_,
        (mul_assoc _ _ _).le, .inr S.2, fun i A hA t ht y => ?_⟩
      · rw [nnnorm_mul, NNReal.nnnorm_eq]
        refine mul_le_mul' le_rfl (NNReal.coe_le_coe.1 (le_trans ?_ (Real.le_coe_toNNReal _)))
        simpa using hm ⟨k', S, j⟩ t
      · rw [hDn, hn]
        refine (congrArg ((s n : ℝ) • ·) (hQ i ⟨k', S, j⟩ A hA t ht y)).trans ?_
        exact smul_smul _ _ _
    · refine ⟨(N k).term, 0, 0, fun t => by simp, by simp, .inl rfl, fun i A hA t ht y => ?_⟩
      have h0 : (Q i p).toFun A (((W i).toEnd k).toEnd.map (t, y)) = 0 := (Q i p).eq_zero fun h =>
        ((W i).isEndSystem.disjoint hk).notMem_of_mem_left (hQt i p h)
          (((W i).toEnd k).toEnd.map.map_source ((((W i).toEnd k).toEnd.mem_source_map _).2 ht))
      rw [hDn, hn]
      show (s n : ℝ) • (Q i p).toFun A _ = (0 : ℝ) • _
      rw [h0, smul_zero, zero_smul]
  choose S φ B h1 h2 h3 h4 using key
  refine ⟨D, fun i => ⟨⟨fun {x} hx => ?_, fun {x} hx => ((hD i).1 ▸ hx : x ∈ L i).1, fun n => ?_,
    fun k => ⟨S k, φ k, B k, NNReal.summable_of_le (h2 k) hs, h1 k, h3 k, fun n => h4 k n i⟩,
      fun k => ⟨a k, b k, by simp only [a, b]; linarith, fun t ht => ?_, β k, hβ0 k,
        fun S hS j => ?_⟩⟩, (hD i).2.1⟩, fun k n => ⟨S k n, φ k n, h4 k n⟩⟩
  · exact (le_max_left _ _).trans_lt ((lt_add_one r).trans_le ((hD i).1 ▸ hx : x ∈ L i).2)
  · obtain ⟨t, ht⟩ := (hD i).2.2.2.1 n
    refine fun f h x hfh => (ht f x).trans (((congrArg (_ * ·) ?_)).trans (ht h x).symm)
    rcases ν n with _ | p
    · rfl
    · exact hQl i p f h x hfh
  · exact (le_max_left _ _).trans_lt ((lt_add_one r).trans_le (hab k t (Ioo_subset_Icc_self ht)).1)
  · obtain ⟨n, hn⟩ := hν (some ⟨k, ⟨S, hS⟩, j⟩)
    obtain ⟨w, hw⟩ := (hD i).2.2.2.2 n
    refine ⟨w, ?_⟩
    rw [hw, hn]
    exact ⟨hQ i ⟨k, ⟨S, hS⟩, j⟩, fun A x hx =>
      (Q i ⟨k, ⟨S, hS⟩, j⟩).eq_zero fun h => hx (hQt i _ h)⟩

/-- **Perturbations which detect the cokernels** exist for countably many slice terms. -/
theorem QuaternionBundle.Ends.exists_isDetecting [Countable κ] (W : F.Ends N ε)
    {𝓣 : ∀ k, Set (SliceTerm (N k).bundle)} (h𝓣 : ∀ k, (𝓣 k).Countable) (R : ℝ) :
    ∃ D : PerturbationSpace F (lp (fun _ : ℕ => ℝ) 1), D.IsDetecting W 𝓣 R :=
  let ⟨D, hD, _⟩ := exists_isDetecting_of_countable (fun _ : Unit => W) h𝓣 R
  ⟨D (), (hD ()).1⟩

end FurtherProofs.Orbifold
