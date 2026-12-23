/-
The numbers of monopoles at the two ends of a regular path of equations.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.RegularFamily
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.RegularLevel
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.SignSystem

/-!
# The ends of a regular path

A regular path joins two families of equations on a four-manifold with ends.  Their numbers of
monopoles differ by those of the monopoles on the path which lose a trajectory.  The families may
have parameters, and conditions on the monopoles, if the parameters of the monopoles of small
dimension stay in a compact set.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Family.isRegularOver_path`: the path is regular.
* `FurtherProofs.MonopoleKnot.SpincBundle.Family.exists_number_sub_eq`: the difference.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Module MeasureTheory

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle.Family

open InstantonKnot

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {S : SpincBundle T} {κ : Type*} {N : κ → SliceDatum}
  {ε : κ → ℝ} {W : S.Ends N ε} {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {R : S.Family (Λ × ℝ)} {P : ℤˣ → S.Family Λ}
  {C : Λ × ℝ → (M → PairSpace) → Φ} {c : ℤˣ → Λ → (M → PairSpace) → Φ}
  (hR : R.HasRegularEnds W C)
  (hRP : ∀ i l, (R.problem C).AgreesNear (((P i).problem (c i)).comp Prod.fst) (l, ((i : ℤ) : ℝ)))
  (hr : ∀ x, (R.problem C).IsRegularTo {z | z.2 ∈ withLimits W.toEnd x} 1) {f : Λ → ℝ}
  (hf : ContDiff ℝ ∞ f) (hfc : IsCompact {l : Λ × ℝ | f l.1 + l.2 ^ 2 ≤ 2})
  (hf0 : ∀ x, ∀ z ∈ (R.problem C).solutions {z | z.2 ∈ withLimits W.toEnd x}, ∀ d ≤ 1,
    (R.problem C).HasDimension z d → f =ᶠ[𝓝 z.1.1] 0)
include hR hRP hr hf hfc hf0

/-- The path `R` between `t = -1` and `t = 1` is regular. -/
theorem isRegularOver_path : R.IsRegularOver W C {l | f l.1 + l.2 ^ 2 < 1} 1 := by
  have h0 : Continuous fun l : Λ × ℝ => f l.1 + l.2 ^ 2 := hf.continuous.fst'.add (by fun_prop)
  refine ⟨hR, isOpen_lt h0 continuous_const, hfc.closure_of_subset
    fun l (hl : f l.1 + l.2 ^ 2 < 1) => hl.le.trans one_le_two,
    fun x => (hr x).mono fun z hz => hz.1, fun x z hz hz' => ?_⟩
  have h1 : f z.1.1 + z.1.2 ^ 2 = 1 := frontier_lt_subset_eq h0 continuous_const hz'
  rw [(hf0 x z ⟨hz.1, hz.2.1⟩ 0 zero_le_one hz.2.2).self_of_nhds, Pi.zero_apply, zero_add,
    sq_eq_one_iff] at h1
  obtain ⟨i, hi⟩ : ∃ i : ℤˣ, z.1.2 = ((i : ℤ) : ℝ) := by
    rcases h1 with h1 | h1
    exacts [⟨1, by simpa using h1⟩, ⟨-1, by simpa using h1⟩]
  have h2 : (R.problem C).AgreesNear (((P i).problem (c i)).comp Prod.fst) (z.1.1, z.1.2) :=
    hi ▸ hRP i z.1.1
  have h3 := (h2.isRegularTo_iff (k := 0)).1 ((hr x).mono (singleton_subset_iff.2 hz.2.1))
  have h4 := h3.nonneg (z := (z.1.1, z.2)) ⟨h2.isSolution_iff.1 hz.1, rfl⟩
    (h2.hasDimension_iff.1 ((neg_add_cancel (1 : ℤ)).symm ▸ hz.2.2)) (by norm_num)
  norm_num at h4

variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [Fintype κ] [FiniteDimensional ℝ Λ]
  [FiniteDimensional ℝ Φ]

/-- **The numbers of monopoles of the ends** `P 1` and `P (-1)` of a path differ by those of the
monopoles on the path which lose a trajectory. -/
theorem exists_number_sub_eq {o : ∀ x, R.Signs (withLimits W.toEnd x)}
    {o' : ∀ i x, (P i).Signs (withLimits W.toEnd x)} (hE : finrank ℝ E = 4)
    (ho : ∀ x, (o x).IsInvariant) (ho' : ∀ i x, (o' i x).IsInvariant)
    (hc : ∀ i, S.theory.IsCondition (c i))
    (hoo' : ∀ (i : ℤˣ) x l {v} (hv : ((l, ((i : ℤ) : ℝ)), v) ∈ R.solutions (withLimits W.toEnd x))
      (hv' : (l, v) ∈ (P i).solutions (withLimits W.toEnd x)) {p q : ℕ}
      (L : S.pairs.jets × (Fin p → ℝ) →L[ℝ] Lp PairSpace 2 T.volume × (Fin q → ℝ)),
      (o x).sign ⟨((l, ((i : ℤ) : ℝ)), v), hv⟩ L = (o' i x).sign ⟨(l, v), hv'⟩ L) :
    ∃ t : ℤ, (t = 1 ∨ t = -1) ∧ ∀ x {b : κ → ℤ},
      (∀ k, W.HasLoss x (R.problem C) {l | f l.1 + l.2 ^ 2 < 1} ((o x).sgn (Ψ := Φ × ℝ)) k (b k)) →
        ((P 1).problem (c 1)).number {z | z.2 ∈ withLimits W.toEnd x} (o' 1 x).sgn -
          ((P (-1)).problem (c (-1))).number {z | z.2 ∈ withLimits W.toEnd x} (o' (-1) x).sgn =
            t * ∑ k, b k := by
  let φ (l : Λ × ℝ) : ℝ := f l.1 + l.2 ^ 2 - 1
  have hφ : ContDiff ℝ ∞ φ := by fun_prop
  have hφc : IsCompact {l | φ l ≤ 1} := by
    simpa only [φ, sub_le_iff_le_add, one_add_one_eq_two] using hfc
  have hφ1 : {l : Λ × ℝ | f l.1 + l.2 ^ 2 < 1} = {l | φ l < 0} := by simp only [φ, sub_neg]
  have h2 (i : ℤˣ) (x) : ((P i).problem (c i)).IsRegularTo
      {z | z.2 ∈ withLimits W.toEnd x} 0 := fun z hz =>
    (hRP i z.1).isRegularTo_iff (k := 0) (A := z.2).1 ((hr x).mono (singleton_subset_iff.2 hz.2)) z
      ⟨hz.1, rfl⟩
  have h3 (x) : ((R.problem C).level (fun l _ => φ l) 0).IsRegularTo
      {z | z.2 ∈ withLimits W.toEnd x} 0 :=
    Problem.isRegularTo_level (P := fun i => (P i).problem (c i)) (h := f) hRP (hf0 x)
      fun i => h2 i x
  have h4 (x) := (hr x).mono (K' := {z | z.2 ∈ withLimits W.toEnd x ∧ φ z.1 ≤ 1}) fun z hz => hz.1
  obtain ⟨t, ht, h5⟩ := exists_number_level_eq S Λ Φ
  refine ⟨-t, by rcases ht with rfl | rfl <;> simp, fun x b hb => ?_⟩
  rw [hφ1] at hb
  obtain ⟨h6, h7⟩ := hR.number_level_add_sum_eq_zero hE hφ one_pos hφc h4 h3 x (ho x)
  have h8 := (h5 hc hRP (V := withLimits W.toEnd x) subset_rfl (o := o x) (o' := fun i => o' i x)
    (fun i => ho' i _) (fun i l _ hv hv' _ _ L => hoo' i _ l hv hv' L) (hf0 x) h6).2
  have ht' : t * t = 1 := by rcases ht with rfl | rfl <;> norm_num
  have h9 := h7 hb
  linear_combination t * h9 - t * h8 - (((P 1).problem (c 1)).number
    {z | z.2 ∈ withLimits W.toEnd x} (o' 1 x).sgn - ((P (-1)).problem (c (-1))).number
      {z | z.2 ∈ withLimits W.toEnd x} (o' (-1) x).sgn) * ht'

end FurtherProofs.MonopoleKnot.SpincBundle.Family
