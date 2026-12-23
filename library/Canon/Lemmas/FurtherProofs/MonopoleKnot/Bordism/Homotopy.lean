/-
A path of metrics and perturbations on a bordism gives a chain homotopy.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.LevelFormula
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Values
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.RegularFamily
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.SignSystem

/-!
# Chain homotopies of bordisms

A regular path joins two regular families of equations on a bordism.  The monopoles on the path are
the matrix of a chain homotopy between the maps of the two families.  The families may have
parameters, and conditions on the monopoles, if the parameters of the monopoles of small dimension
stay in a compact set.

## Main results

* `FurtherProofs.MonopoleKnot.Bordism.exists_sub_eq`: the homotopy.
* `FurtherProofs.MonopoleKnot.Bordism.agreeOnHomology_of_sub_eq`: homotopic maps have the same
  effect on homology.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Module MeasureTheory
open FurtherProofs.AdmissibleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.Bordism

open InstantonKnot

/-- **Homotopic maps** have the same effect on homology. -/
theorem agreeOnHomology_of_sub_eq {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {d : Module.End ℤ A} {d' : Module.End ℤ B} {f f' K : A →ₗ[ℤ] B} {t s s' : ℤ}
    (h : f' - f = t • (s • K ∘ₗ d + s' • d' ∘ₗ K)) : AgreeOnHomology d d' f' f := fun a ha => by
  refine ⟨(t * s') • K a, ?_⟩
  rw [← LinearMap.sub_apply, h]
  simp [ha, mul_smul]

variable {m n : ℕ} {Y : Fin m → FramedSlice} {Y' : Fin n → FramedSlice}
  {N : ∀ i, (Y i).FloerData} {N' : ∀ i, (Y' i).FloerData}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] {T : MetricFrame I M 4}
  {S : SpincBundle T} {W : S.Cobordism (fun i => (N i).toSliceDatum) fun i => (N' i).toSliceDatum}
  {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [FiniteDimensional ℝ Φ] {R : S.Family (Λ × ℝ)}
  {P : ℤˣ → S.Family Λ} {C : Λ × ℝ → (M → PairSpace) → Φ} {c : ℤˣ → Λ → (M → PairSpace) → Φ}
  (hR : R.HasRegularEnds W C)
  (hRP : ∀ i l, (R.problem C).AgreesNear (((P i).problem (c i)).comp Prod.fst) (l, ((i : ℤ) : ℝ)))
  (hr : ∀ x, (R.problem C).IsRegularTo {z | z.2 ∈ withLimits W.toEnd x} 1) {f : Λ → ℝ}
  (hf : ContDiff ℝ ∞ f) (hfc : IsCompact {l : Λ × ℝ | f l.1 + l.2 ^ 2 ≤ 2})
  (hf0 : ∀ x, ∀ z ∈ (R.problem C).solutions {z | z.2 ∈ withLimits W.toEnd x}, ∀ d ≤ 1,
    (R.problem C).HasDimension z d → f =ᶠ[𝓝 z.1.1] 0)
include hR hRP hr hf hfc hf0

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℝ Λ]
  [FiniteDimensional ℝ Φ] in
/-- The path `R` between `t = -1` and `t = 1` is regular. -/
private theorem isRegularOver : R.IsRegularOver W C {l | f l.1 + l.2 ^ 2 < 1} 1 := by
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

/-- **The boundary of a path** `R` is the difference of the maps of its ends `P 1` and `P (-1)`. -/
theorem exists_sub_eq {o : ∀ x, R.Signs (withLimits W.toEnd x)}
    {o' : ∀ i x, (P i).Signs (withLimits W.toEnd x)} {s s' : ℤ} (hE : finrank ℝ E = 4)
    (ho : ∀ x, (o x).IsInvariant) (ho' : ∀ i x, (o' i x).IsInvariant)
    (hc : ∀ i, S.theory.IsCondition (c i))
    (hoo' : ∀ (i : ℤˣ) x l {v} (hv : ((l, ((i : ℤ) : ℝ)), v) ∈ R.solutions (withLimits W.toEnd x))
      (hv' : (l, v) ∈ (P i).solutions (withLimits W.toEnd x)) {p q : ℕ}
      (L : S.pairs.jets × (Fin p → ℝ) →L[ℝ] Lp PairSpace 2 T.volume × (Fin q → ℝ)),
      (o x).sign ⟨((l, ((i : ℤ) : ℝ)), v), hv⟩ L = (o' i x).sign ⟨(l, v), hv'⟩ L)
    (h : R.IsRegularOver W C {l | f l.1 + l.2 ^ 2 < 1} 1 →
      HasLosses o C {l | f l.1 + l.2 ^ 2 < 1} s s') :
    ∃ (K : Chains N →ₗ[ℤ] Chains N') (t : ℤ), (t = 1 ∨ t = -1) ∧
      mapOfMatrix (entries (o' 1) ((P 1).problem (c 1)) univ) -
          mapOfMatrix (entries (o' (-1)) ((P (-1)).problem (c (-1))) univ) =
        t • (s • K ∘ₗ boundary N + s' • boundary N' ∘ₗ K) := by
  replace h := h (isRegularOver hR hRP hr hf hfc hf0)
  let φ (l : Λ × ℝ) : ℝ := f l.1 + l.2 ^ 2 - 1
  have hφ : ContDiff ℝ ∞ φ := by fun_prop
  have hφc : IsCompact {l | φ l ≤ 1} := by
    simpa only [φ, sub_le_iff_le_add, one_add_one_eq_two] using hfc
  have hφ1 : {l : Λ × ℝ | f l.1 + l.2 ^ 2 < 1} = {l | φ l < 0} := by simp only [φ, sub_neg]
  rw [hφ1] at h
  have h2 (i : ℤˣ) (x) : ((P i).problem (c i)).IsRegularTo
      {z | z.2 ∈ withLimits W.toEnd x} 0 := fun z hz =>
    (hRP i z.1).isRegularTo_iff (k := 0) (A := z.2).1 ((hr x).mono (singleton_subset_iff.2 hz.2)) z
      ⟨hz.1, rfl⟩
  have h3 (x) : ((R.problem C).level (fun l _ => φ l) 0).IsRegularTo
      {z | z.2 ∈ withLimits W.toEnd x} 0 :=
    Problem.isRegularTo_level (P := fun i => (P i).problem (c i)) (h := f) hRP (hf0 x)
      fun i => h2 i x
  have h4 (x) := (hr x).mono (K' := {z | z.2 ∈ withLimits W.toEnd x ∧ φ z.1 ≤ 1}) fun z hz => hz.1
  obtain ⟨t, ht, h5⟩ := SpincBundle.Family.exists_number_level_eq S Λ Φ
  refine ⟨mapOfMatrix (entries o (R.problem C) {l | φ l < 0}), -t, ?_, ?_⟩
  · rcases ht with rfl | rfl <;> simp
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun y => ?_)
  have h6 := (h5 hc hRP (V := withLimits W.toEnd (limits x y)) subset_rfl (o := o (limits x y))
    (o' := fun i => o' i (limits x y)) (fun i => ho' i _)
    (fun i l _ hv hv' _ _ L => hoo' i _ l hv hv' L) (hf0 (limits x y))
    (hR.number_level_add_sum_eq_zero hE hφ one_pos hφc h4 h3 _ (ho _)).1).2
  have h7 := h.number_level_eq hE hR ho hφ one_pos hφc h4 h3 x y
  have h8 (i : ℤˣ) : entries (o' i) ((P i).problem (c i)) univ x y =
      ((P i).problem (c i)).number {z | z.2 ∈ withLimits W.toEnd (limits x y)}
        (o' i (limits x y)).sgn :=
    congrArg (((P i).problem (c i)).number · _) (ext fun z => and_iff_left (mem_univ z.1))
  have (i : Fin n) := (N' i).isRegular.finite_criticalClass
  have h9 := h6.symm.trans h7
  have ht' : t * t = 1 := by rcases ht with rfl | rfl <;> norm_num
  rw [← h8, ← h8] at h9
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply, Finsupp.sub_apply,
    Finsupp.lsingle_apply, mapOfMatrix_single_apply, one_mul, Finsupp.smul_apply] at h9 ⊢
  rw [smul_eq_mul, neg_mul, ← mul_neg, ← h9, ← mul_assoc, ht', one_mul]

end FurtherProofs.MonopoleKnot.Bordism
