/-
Forms on a space of connections which are cut off late on an end.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.ClassCharge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.LimitSlices
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.FunctionIntegrand

/-!
# Forms which are cut off late

A function of the connections of a slice, near one for all limits but one, is evaluated at a late
time of an end of a four-manifold.  If a form is multiplied with one minus this function, the two
sides of Stokes' theorem for manifolds with ends change little, because the differential of the
function has the right integrals over the lines of solutions on the cylinder.

## Main definitions

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.cutoff W S t`: the function.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.defect`: the difference of the two sides of
  Stokes' theorem.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.tendsto_defect`: its limit.
-/

open scoped ContDiff Topology
open Set Function Filter Manifold
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

theorem SectionForm.wedge_const_smul {M V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {k l : ℕ} (Ω : SectionForm M V k)
    (Ω' : SectionForm M V l) (c : ℝ) : Ω.wedge (c • Ω') = c • Ω.wedge Ω' := by
  funext A
  ext a
  have h (b) : (c • Ω') A b = c * Ω' A b := rfl
  rw [show (c • Ω.wedge Ω') A a = c * Ω.wedge Ω' A a from rfl]
  simp only [SectionForm.wedge_apply, h]
  rw [mul_left_comm]
  congr 1
  rw [WedgeAlgebra.altSum, WedgeAlgebra.altSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  ring

namespace QuaternionBundle.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}

/-- One minus the function of a slice term at the time `t` of the end `k`. -/
def cutoff (W : F.Ends N ε) {k : κ} (S : SliceTerm (N k).bundle) (t : ℝ) (A : M → FormSpace) : ℝ :=
  1 - S.function (sliceForm (W.endAt k).map (ε k * t) A)

/-- Its derivative. -/
def cutoffDifferential (W : F.Ends N ε) {k : κ} (S : SliceTerm (N k).bundle) (t : ℝ) :
    SectionForm M FormSpace 1 :=
  (-1 : ℝ) • S.differential.comap (sliceForm (W.endAt k).map (ε k * t))

variable {W : F.Ends N ε} {P : Perturbation F} {d : ℤ} {k : κ} {S : SliceTerm (N k).bundle}

/-- **The cut-off functions are smooth** near solutions. -/
theorem IsRegularUpTo.exists_isIntegrand_cutoff [Finite κ] [J.Boundaryless]
    [BoundarylessManifold I M] (hW : W.IsRegularUpTo P d) :
    ∃ R, ∀ t > R, ∀ {k} {S : SliceTerm (N k).bundle}, S.IsSmoothTerm →
      F.IsIntegrand (W.solutions P) (.ofFunction (W.cutoff S t)) (W.cutoffDifferential S t) := by
  obtain ⟨R, hR⟩ := hW.exists_isNeighbourhood
  refine ⟨max R 0, fun t ht k S hS => ?_⟩
  have h1 := (isIntegrand_one (W.solutions P)).add ((W.isIntegrand_comap_slice
    (S := W.solutions P) ((le_max_right R 0).trans_lt ht)
    (hR {t} isCompact_singleton (singleton_subset_iff.2 ((le_max_left R 0).trans_lt ht)))
    ((SliceTerm.isExtDeriv_function hS).mono fun A hA => hA.1)
    (SliceTerm.isBasic_function.mono fun A hA => hA.1)
    (SliceTerm.isBasic_differential.mono fun A hA => hA.1)).const_smul (-1))
  have h2 : SectionForm.ofFunction (W.cutoff S t) = (fun _ => AlternatingMap.constOfIsEmpty ℝ
      (M → FormSpace) (Fin 0) (1 : ℝ)) + (-1 : ℝ) • SectionForm.comap
        (sliceForm (W.endAt k).map (ε k * t)) (SectionForm.ofFunction S.function) :=
    funext fun A => AlternatingMap.ext fun a =>
      (sub_eq_add_neg (1 : ℝ) _).trans (congrArg (1 + ·) (neg_one_mul _).symm)
  rwa [← h2, zero_add] at h1

/-- **The limits of the cut-off functions** at a solution. -/
theorem IsRegularUpTo.tendsto_cutoff [Finite κ] [J.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] (hW : W.IsRegularUpTo P d) {x y : ∀ e, (N e).CriticalClass}
    (hS : (N k).IsClock S (x k)) {A : M → FormSpace} (hA : P.problem.IsSolution ((), A))
    (hy : A ∈ W.withLimits y) [Decidable (y k = x k)] :
    Tendsto (fun t => W.cutoff S t A) atTop (𝓝 (if y k = x k then 1 else 0)) := by
  have (e : κ) : ConnectedSpace (N e).Slice := (hW.isMorse e).connectedSpace
  obtain ⟨δ, hδ, hS⟩ := hS
  obtain ⟨R, hR⟩ := exists_isNearAfter hA.isField.1 hy (fun e =>
    hW.isCylindrical.isAdapted.exists_isSolutionAfter hA.isField.1 hA.equation_eq_zero e) hδ
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop R, eventually_gt_atTop 0] with t ht ht0
  have h1 : ε k * (ε k * t) = t := by rw [← mul_assoc, W.sign_mul_self, one_mul]
  have h2 := hR k (ε k * t) (by rwa [h1])
  have h3 := hS _ ((W.toEnd k).isConnection_slice hA.isField.1 (t := ε k * t)
    (by change 0 < ε k * (ε k * t); rwa [h1]))
  split_ifs with h
  · exact (sub_eq_self.2 (h3.1 (h ▸ h2))).symm
  · exact (sub_eq_zero.2 (h3.2 _ h h2).symm).symm

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] in
open Classical in
/-- The action of a matrix is continuous. -/
theorem tendsto_act {ι : Type*} {l : Filter ι} {r : κ → ℕ}
    {d : ∀ e, (N e).CriticalClass → ZMod 2} {x : ∀ e, (N e).CriticalClass} {e : κ}
    [Finite (N e).CriticalClass] (I : (N e).CriticalClass → (N e).CriticalClass → ℂ)
    {φ : ι → (∀ e, (N e).CriticalClass) → ℂ} {ψ : (∀ e, (N e).CriticalClass) → ℂ}
    (h : ∀ s, Tendsto (fun i => φ i (update x e s)) l (𝓝 (ψ (update x e s)))) :
    Tendsto (fun i => W.act r d e I (φ i) x) l (𝓝 (W.act r d e I ψ x)) := by
  have := Fintype.ofFinite (N e).CriticalClass
  simp only [act, finsum_eq_sum_of_fintype]
  exact tendsto_finsetSum _ fun s _ => (h s).const_mul _

section Stokes

variable [Fintype κ] [J.Boundaryless] [BoundarylessManifold I M] [T2Space M] {j : ℕ} {r : κ → ℕ}
  {d : ∀ e, (N e).CriticalClass → ZMod 2} {o₀ : ∀ e, (N e).Signs}
  {o : ∀ x, (P.family Unit).Signs (W.withLimits x)}
  {n : ∀ e, (N e).CriticalClass → (N e).CriticalClass → ℂ} {x : ∀ e, (N e).CriticalClass}

/-- The difference of the two sides of Stokes' theorem.  The sign `a` depends on conventions. -/
def defect (W : F.Ends N ε) (r : κ → ℕ) (d : ∀ e, (N e).CriticalClass → ZMod 2)
    (o : ∀ x, (P.family Unit).Signs (W.withLimits x))
    (n : ∀ e, (N e).CriticalClass → (N e).CriticalClass → ℂ) (a : ℂ) (x : ∀ e, (N e).CriticalClass)
    (Ω : SectionForm M FormSpace j) (Ω' : SectionForm M FormSpace (j + 1)) : ℂ :=
  W.integral (o x) Ω' - a * ∑ e, (if ε e = 1 then 1 else (-1) ^ (j + 1)) *
    W.act r d e (n e) (fun y => W.integral (o y) Ω) x

/-- **The defects of the cut-off forms** tend to the defect. -/
theorem tendsto_defect {d₀ : ℤ} (hW : W.IsRegularUpTo P d₀)
    (hi : ∀ {i : ℕ} {Ω : SectionForm M FormSpace i} {Ω' : SectionForm M FormSpace (i + 1)},
      i ≤ j + 1 → F.IsIntegrand (W.solutions P) Ω Ω' → ∀ y, W.IsIntegrable (o y) Ω)
    {k : κ} {S : SliceTerm (N k).bundle} (hS : S.IsSmoothTerm)
    (hSk : (N k).IsClock S (x k)) (hn : ∀ e s, n e s s = 0)
    {b c : ℂ} (hJ : ∀ s t, SliceDatum.integral (o₀ k) S.differential s t =
      b * ((({x k}ᶜ : Set _).indicator 1 s - ({x k}ᶜ : Set _).indicator 1 t) * n k s t))
    {Ω : SectionForm M FormSpace j} {Ω' : SectionForm M FormSpace (j + 1)}
    (hΩ : F.IsIntegrand (W.solutions P) Ω Ω')
    (h6 : Tendsto (fun t : ℝ => W.integral (o x) (Ω.wedge
      (S.differential.comap (sliceForm (W.endAt k).map (ε k * t))))) atTop
        (𝓝 (c * ((if ε k = 1 then (-1) ^ j else 1) * W.act r d k
          (SliceDatum.integral (o₀ k) S.differential) (fun y => W.integral (o y) Ω) x)))) :
    Tendsto (fun t => W.defect r d o n (c * b) x (W.cutoff S t • Ω)
      (W.cutoff S t • Ω' + (-1 : ℝ) ^ j • Ω.wedge (W.cutoffDifferential S t))) atTop
        (𝓝 (W.defect r d o n (c * b) x Ω Ω')) := by
  classical
  obtain ⟨R, hR⟩ := hW.exists_isIntegrand_cutoff
  have hc := (eventually_gt_atTop R).mono fun t ht => hR t ht hS
  -- the integral over the solutions with the limits `y`
  have h1 {i : ℕ} {Ω : SectionForm M FormSpace i} {Ω' : SectionForm M FormSpace (i + 1)}
      (hij : i ≤ j + 1) (hΩ : F.IsIntegrand (W.solutions P) Ω Ω') (y : ∀ e, (N e).CriticalClass) :
      Tendsto (fun t => W.integral (o y) (W.cutoff S t • Ω)) atTop
        (𝓝 ((if y k = x k then 1 else 0 : ℝ) * W.integral (o y) Ω)) := by
    refine (hi hij hΩ y).tendsto_integral_smul (C := 1 + S.bound)
      (hc.mono fun t ht => hi hij (ht.smul hΩ) y) ?_ fun z => ?_
    · filter_upwards [eventually_gt_atTop 0] with t ht z
      have h1 : ε k * (ε k * t) = t := by rw [← mul_assoc, W.sign_mul_self, one_mul]
      refine (abs_sub _ _).trans (add_le_add abs_one.le (S.abs_function_le ?_))
      exact (W.toEnd k).isConnection_slice z.isSolution.isField.1 (t := ε k * t)
        (by change 0 < ε k * (ε k * t); rwa [h1])
    · exact hW.tendsto_cutoff hSk z.isSolution z.mem.1
  -- the derivative of the cut-off form
  have h2 : ∀ᶠ t in atTop, W.integral (o x) (W.cutoff S t • Ω') + (-1) ^ (j + 1) *
      W.integral (o x) (Ω.wedge (S.differential.comap (sliceForm (W.endAt k).map (ε k * t)))) =
        W.integral (o x)
          (W.cutoff S t • Ω' + (-1 : ℝ) ^ j • Ω.wedge (W.cutoffDifferential S t)) := by
    filter_upwards [hc] with t ht
    have h2 := hi le_rfl (ht.smul hΩ.closed) x
    have h3 := (hi le_rfl (ht.smul hΩ).closed x).add (h2.const_smul (-1))
    have h4 : W.cutoff S t • Ω' + (-1 : ℝ) ^ j • Ω.wedge (W.cutoffDifferential S t) +
        (-1 : ℝ) • W.cutoff S t • Ω' = (-1 : ℝ) ^ j • Ω.wedge (W.cutoffDifferential S t) := by
      module
    rw [h4] at h3
    rw [h2.integral_add h3, integral_const_smul, cutoffDifferential, SectionForm.wedge_const_smul,
      integral_const_smul, pow_succ]
    push_cast
    ring
  have h3 := (h1 le_rfl hΩ.closed x).add (h6.const_mul ((-1) ^ (j + 1)))
  rw [if_pos rfl, Complex.ofReal_one, one_mul] at h3
  have (e : κ) : Finite (N e).CriticalClass := (hW.isMorse e).finite
  have h4 := (h3.congr' h2).sub ((tendsto_finsetSum Finset.univ fun e _ =>
    (W.tendsto_act (r := r) (d := d) (x := x) (n e) (l := atTop)
      (φ := fun t y => W.integral (o y) (W.cutoff S t • Ω))
        (ψ := fun y => (if y k = x k then 1 else 0 : ℝ) * W.integral (o y) Ω)
          fun s => h1 (Nat.le_succ j) hΩ _).const_mul
            (if ε e = 1 then 1 else (-1) ^ (j + 1))).const_mul (c * b))
  refine Eq.subst (motive := fun c => Tendsto _ atTop (𝓝 c)) ?_ h4
  rw [defect, add_sub_assoc, sub_eq_add_neg (W.integral (o x) Ω')]
  congr 1
  set φ := fun y => W.integral (o y) Ω
  have h5 (e : κ) (he : e ≠ k) : W.act r d e (n e)
      (fun y => ((if y k = x k then 1 else 0 : ℝ) : ℂ) * φ y) x = W.act r d e (n e) φ x :=
    finsum_congr fun s => by
      beta_reduce
      rw [update_of_ne he.symm, if_pos rfl, Complex.ofReal_one, one_mul]
  have h6 : W.act r d k (n k) (fun y => ((if y k = x k then 1 else 0 : ℝ) : ℂ) * φ y) x = 0 := by
    refine (finsum_congr fun s => ?_).trans finsum_zero
    beta_reduce
    rw [update_self]
    split_ifs with h1 h2 h2 <;> simp [h2, hn]
  have h7 : W.act r d k (SliceDatum.integral (o₀ k) S.differential) φ x =
      b * ((if ε k = 1 then 1 else -1) * W.act r d k (n k) φ x) := by
    have := Fintype.ofFinite (N k).CriticalClass
    simp only [act, finsum_eq_sum_of_fintype, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have h8 (s) : ({x k}ᶜ : Set (N k).CriticalClass).indicator (1 : (N k).CriticalClass → ℂ) s =
        if s = x k then 0 else 1 := by
      rw [indicator_apply]
      by_cases h : s = x k <;> simp [h]
    rw [hJ, hJ, h8, h8, if_pos rfl]
    split_ifs with h1 h2 h2 <;> simp [h2, hn] <;> ring
  rw [h7, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), h6, mul_zero, zero_add,
    Finset.sum_congr rfl fun e he => by rw [h5 e (Finset.ne_of_mem_erase he)],
    ← Finset.add_sum_erase (f := fun e => (if ε e = 1 then 1 else (-1) ^ (j + 1)) *
      W.act r d e (n e) φ x) _ (Finset.mem_univ k)]
  have h8 : ((-1) ^ j * (-1) ^ j : ℂ) = 1 := by rw [← mul_pow]; simp
  split_ifs
  · linear_combination (-(c * b) * W.act r d k (n k) φ x) * h8
  · ring

end Stokes

end QuaternionBundle.Ends

end FurtherProofs.InstantonKnot
