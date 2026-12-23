/-
Two sections with regular zeros are joined by a path of sections with regular zeros.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaks.SmallerDimension
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cut.FieldSections
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cut.GenericConditions

/-!
# Regular paths of sections

Two sections of the same line bundle over the monopoles on a manifold with cylindrical ends, which
have regular zeros there, are joined by a path which is constant near its ends.  The path depends on
further parameters.  For generic values of these it has no common zeros with a second section, and
its own zeros are regular.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.Family.exists_isCondition_of_hasRegularZeros`
-/

open scoped Manifold ContDiff ComplexConjugate Topology
open Set Function Manifold Module MeasureTheory

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- The values of two sections at the end `i` of a path. -/
private def valuesAt (w : ℤˣ ⊕ ℤˣ → ℂ) (i : ℤˣ) : ℂ × ℂ := (w (.inl i), w (.inr i))

/-- The time of a path which is constant near its ends. -/
private def pathTime (t : ℝ) : ℝ := Real.smoothTransition (t + 1 / 2)

/-- A path between the values of two sections, with parameters `x`. -/
private def pathValues (x : (ℂ × ℂ) × ℂ × ℂ) (t : ℝ) (w : ℤˣ ⊕ ℤˣ → ℂ) : ℂ × ℂ :=
  (1 - pathTime t) • valuesAt w (-1) + pathTime t • valuesAt w 1 +
    (pathTime t * (1 - pathTime t)) • (x.1.1 * w (.inl (-1)) + x.1.2 * w (.inr (-1)),
      x.2.1 * w (.inl (-1)) + x.2.2 * w (.inr (-1)))

private theorem contDiff_pathTime : ContDiff ℝ ∞ pathTime :=
  Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)

private theorem contDiff_pathValues {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    {f : Λ → ((ℂ × ℂ) × ℂ × ℂ) × ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞
      fun q : Λ × (ℤˣ ⊕ ℤˣ → ℂ) => pathValues (f q.1).1 (f q.1).2 q.2 := by
  have h1 : ContDiff ℝ ∞ fun q : Λ × (ℤˣ ⊕ ℤˣ → ℂ) => pathTime (f q.1).2 :=
    contDiff_pathTime.comp (by fun_prop)
  unfold pathValues valuesAt
  fun_prop

private theorem pathValues_smul (x : (ℂ × ℂ) × ℂ × ℂ) (t : ℝ) (c : ℂ) (w : ℤˣ ⊕ ℤˣ → ℂ) :
    pathValues x t (c • w) = c • pathValues x t w := by
  simp only [pathValues, valuesAt, Pi.smul_apply, smul_eq_mul, Prod.smul_mk, Prod.mk_add_mk,
    Complex.real_smul]
  exact Prod.ext (by ring) (by ring)

private theorem pathValues_of_eq_zero {x : (ℂ × ℂ) × ℂ × ℂ} {t : ℝ} (h : pathTime t = 0)
    (w : ℤˣ ⊕ ℤˣ → ℂ) : pathValues x t w = valuesAt w (-1) := by
  simp [pathValues, h]

private theorem pathValues_of_eq_one {x : (ℂ × ℂ) × ℂ × ℂ} {t : ℝ} (h : pathTime t = 1)
    (w : ℤˣ ⊕ ℤˣ → ℂ) : pathValues x t w = valuesAt w 1 := by
  simp [pathValues, h]

/-- Near the ends the path is constant. -/
private theorem eventually_pathValues_eq (i : ℤˣ) : ∀ᶠ t in 𝓝 ((i : ℤ) : ℝ), ∀ x w,
    pathValues x t w = valuesAt w i := by
  rcases Int.units_eq_one_or i with rfl | rfl
  · filter_upwards [lt_mem_nhds (show (1 / 2 : ℝ) < (((1 : ℤˣ) : ℤ) : ℝ) by norm_num)] with t ht x w
    exact pathValues_of_eq_one (Real.smoothTransition.one_of_one_le (by linarith)) w
  · filter_upwards [gt_mem_nhds (show (((-1 : ℤˣ) : ℤ) : ℝ) < -(1 / 2) by norm_num)] with t ht x w
    exact pathValues_of_eq_zero (Real.smoothTransition.zero_of_nonpos (by linarith)) w

/-- Between the ends the parameters give all values to first order. -/
private theorem exists_pathValues_add {t : ℝ} (h0 : pathTime t ≠ 0) (h1 : pathTime t ≠ 1)
    {w : ℤˣ ⊕ ℤˣ → ℂ} (hw : valuesAt w (-1) ≠ 0) (x : (ℂ × ℂ) × ℂ × ℂ) (b : ℂ × ℂ) :
    ∃ y : (ℂ × ℂ) × ℂ × ℂ, ∀ s : ℝ, pathValues (x + s • y) t w = pathValues x t w + s • b := by
  obtain ⟨e, he⟩ : ∃ e : ℂ × ℂ, e.1 * w (.inl (-1)) + e.2 * w (.inr (-1)) = 1 := by
    by_cases h2 : w (.inl (-1)) = 0
    · have h3 : w (.inr (-1)) ≠ 0 := fun h3 => hw (Prod.ext h2 h3)
      exact ⟨(0, (w (.inr (-1)))⁻¹), by simp [h3]⟩
    · exact ⟨((w (.inl (-1)))⁻¹, 0), by simp [h2]⟩
  have h2 : ((pathTime t * (1 - pathTime t) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (mul_ne_zero h0 (sub_ne_zero.2 h1.symm))
  set β : ℂ := ((pathTime t * (1 - pathTime t) : ℝ) : ℂ)
  have h3 (b : ℂ) : β * ((b / β * e.1) * w (.inl (-1)) + (b / β * e.2) * w (.inr (-1))) = b := by
    linear_combination β * (b / β) * he + mul_div_cancel₀ b h2
  refine ⟨((b.1 / β * e.1, b.1 / β * e.2), b.2 / β * e.1, b.2 / β * e.2), fun s => Prod.ext ?_ ?_⟩
  · simp only [pathValues, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      Complex.real_smul]
    linear_combination (s : ℂ) * h3 b.1
  · simp only [pathValues, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      Complex.real_smul]
    linear_combination (s : ℂ) * h3 b.2

/-- The conditions take all values to first order. -/
private theorem hasDerivAt_zeroPair {g : ℂ} (hg : g ≠ 0) (b : ℂ × ℝ) :
    HasDerivAt (fun s : ℝ => zeroPair (s * (b.1 / conj g)) g (s * (b.2 / ‖g‖ ^ 2))) b 0 := by
  have h1 : conj g ≠ 0 := (map_ne_zero _).2 hg
  have h2 : ‖g‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 hg)
  have h3 (s : ℝ) : zeroPair (s * (b.1 / conj g)) g (s * (b.2 / ‖g‖ ^ 2)) =
      s • b + s ^ 2 • ((0 : ℂ), ‖b.1 / conj g‖ ^ 2) := by
    refine Prod.ext ?_ ?_
    · simp [zeroPair, mul_assoc, div_mul_cancel₀ _ h1]
    · simp only [zeroPair, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        mul_assoc, div_mul_cancel₀ _ h2, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      ring
  refine HasDerivAt.congr_of_eventuallyEq ?_ (.of_forall h3)
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const b).fun_add
    ((hasDerivAt_pow 2 (0 : ℝ)).smul_const ((0 : ℂ), ‖b.1 / conj g‖ ^ 2))

namespace SpincBundle.Family

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M] [T2Space M] {T : MetricFrame I M 4}
  {S : SpincBundle T} {κ : Type*} [Fintype κ] {N : κ → SliceDatum} {ε : κ → ℝ} {W : S.Ends N ε}
  {P : S.Family Unit}

/-- The dimension with parameters and conditions. -/
theorem HasRegularEnds.hasDimension_constant_iff (hP : P.HasRegularEnds W fun _ _ => ())
    {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [FiniteDimensional ℝ Φ] {C : Λ → (M → PairSpace) → Φ}
    (hC : S.theory.IsCondition C) {l : Λ} {v : M → PairSpace}
    (hv : ((P.constant Λ).problem C).IsSolution (l, v)) {x : ∀ k, (N k).CriticalClass}
    (hx : v ∈ withLimits W.toEnd x) {d : ℤ} :
    ((P.constant Λ).problem C).HasDimension (l, v) (d + finrank ℝ Λ - finrank ℝ Φ) ↔
      (P.problem fun _ _ => ()).HasDimension ((), v) d := by
  have hC' : (P.constant Λ).HasRegularEnds W C := hP.comp contDiff_const hC
  have h1 : d + finrank ℝ Unit - finrank ℝ Unit = d := add_sub_cancel_right _ _
  exact ⟨fun h => h1 ▸ hC'.hasDimension hP.toHasRegularSlices hv hx h (), fun h =>
    hP.hasDimension hC'.toHasRegularSlices ⟨hv.1, hv.2, rfl⟩ hx (h1.symm ▸ h) l⟩

/-- **The second section** does not vanish at the zeros of the first one. -/
theorem HasRegularZeros.ne_zero {F G : (M → PairSpace) → ℂ} (h : P.HasRegularZeros W F G)
    (hP : P.HasRegularEnds W fun _ _ => ()) {x : ∀ k, (N k).CriticalClass} {v : M → PairSpace}
    (hv : ((), v) ∈ P.solutions (withLimits W.toEnd x)) {d : ℤ}
    (hd : (P.problem fun _ _ => ()).HasDimension ((), v) d) (hd2 : d ≤ 2) (hF : F v = 0) :
    G v ≠ 0 := fun hG => by
  have h1 (r : ℝ) : zeroPair (F v) (G v) r = 0 := by simp [hF, hG, zeroPair]
  have h0 : ((P.constant (Unit × ℝ)).problem fun l v => zeroPair (F v) (G v) l.2).IsSolution
      (((), 0), v) := ⟨hv.1.1, hv.1.2, h1 0⟩
  have h2 := (hP.hasDimension_constant_iff h.hasRegularEnds.isCondition h0 hv.2).2 hd
  have h3 : d + finrank ℝ (Unit × ℝ) - finrank ℝ (ℂ × ℝ) = d - 2 := by
    simp only [finrank_prod, finrank_self, finrank_zero_of_subsingleton,
      Complex.finrank_real_complex]
    push_cast
    ring
  rw [h3] at h2
  have h4 : (((), (0 : ℝ)), v) ∈ ((P.constant (Unit × ℝ)).problem fun l v =>
      zeroPair (F v) (G v) l.2).solutions {z | z.2 ∈ withLimits W.toEnd x ∧
        z.1 ∈ closure {l : Unit × ℝ | |l.2| < 1}} :=
    ⟨h0, hv.2, subset_closure (by simp)⟩
  obtain rfl : d = 2 := by linarith [(h.isRegularTo x).nonneg h4 h2 (by linarith)]
  obtain ⟨L, hL, hi⟩ := (h.isRegularTo x).isRegular h4 (by simpa using h2) le_rfl
  have h6 := linearization_comp_apply (f := fun _ => ()) (hf := contDiff_const) (l := ((), 1))
    (b := 0) hL (fun _ => rfl)
      ((hasDerivAt_const (0 : ℝ) 0).congr_of_eventuallyEq (.of_forall fun s => h1 _))
  have h7 := hi.injective (h6.trans (map_zero L).symm)
  simpa using congrArg (fun y => y.1.2) h7

section

omit [I.Boundaryless] [SigmaCompactSpace M] [T2Space M]

variable {ψ : (M → ℂ) → ℂ} (hψ : ∀ g, ContMDiff I 𝓘(ℝ, ℂ) ∞ g → (∀ x, ‖g x‖ = 1) → ‖ψ g‖ = 1)
  {w : ℤˣ ⊕ ℤˣ → (M → PairSpace) → ℂ} (hw : ∀ j, S.IsSection ψ (w j))
include hψ hw

/-- The conditions along the path. -/
private theorem isCondition_zeroPair {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    {f : Λ → ((ℂ × ℂ) × ℂ × ℂ) × ℝ} {r : Λ → ℝ} (hf : ContDiff ℝ ∞ f) (hr : ContDiff ℝ ∞ r) :
    S.theory.IsCondition fun l v => zeroPair (pathValues (f l).1 (f l).2 fun j => w j v).1
      (pathValues (f l).1 (f l).2 fun j => w j v).2 (r l) := by
  let φ (q : Λ × (ℤˣ ⊕ ℤˣ → ℂ)) : ℂ × ℝ :=
    zeroPair (pathValues (f q.1).1 (f q.1).2 q.2).1 (pathValues (f q.1).1 (f q.1).2 q.2).2 (r q.1)
  have h1 := contDiff_pathValues hf
  have h2 : ContDiff ℝ ∞ φ := contDiff_zeroPair.comp (h1.prodMk (hr.comp contDiff_fst))
  exact isCondition_of_isSection hψ hw h2 fun c hc l u => by
    simp only [φ, pathValues_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    exact zeroPair_mul hc

/-- The products with the conjugate of one of the sections. -/
private theorem isCondition_mul_conj (j : ℤˣ ⊕ ℤˣ) {Λ : Type*} [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] {f : Λ → ((ℂ × ℂ) × ℂ × ℂ) × ℝ} (hf : ContDiff ℝ ∞ f) :
    S.theory.IsCondition fun l v => conj (w j v) • pathValues (f l).1 (f l).2 fun j => w j v := by
  let φ (q : Λ × (ℤˣ ⊕ ℤˣ → ℂ)) : ℂ × ℂ := conj (q.2 j) • pathValues (f q.1).1 (f q.1).2 q.2
  have h1 := contDiff_pathValues hf
  have h2 : ContDiff ℝ ∞ φ := (Complex.conjCLE.contDiff.comp (by fun_prop)).smul h1
  exact isCondition_of_isSection hψ hw h2 fun c hc l u => by
    have h3 : conj c * c = 1 := by
      rw [Complex.conj_mul', hc]
      norm_num
    simp only [φ, pathValues_smul, Pi.smul_apply, smul_eq_mul, map_mul, smul_smul]
    rw [mul_right_comm, h3, one_mul]

end

omit [I.Boundaryless] [SigmaCompactSpace M] [T2Space M] [Fintype κ] in
/-- The monopoles of dimension at most two are regular. -/
private theorem exists_surjective (hP : P.IsRegularOver W (fun _ _ => ()) univ 2)
    {x : ∀ k, (N k).CriticalClass} {v : M → PairSpace}
    (hv : ((), v) ∈ P.solutions (withLimits W.toEnd x)) {d : ℤ}
    (hd : (P.problem fun _ _ => ()).HasDimension ((), v) d) (hd2 : d ≤ 2) :
    ∃ L, (P.problem fun _ _ => ()).IsLinearization ((), v) L ∧ Surjective L := by
  obtain ⟨L, hL, hF, hi⟩ := hd
  exact ⟨L, hL, hP.isRegularTo x ((), v) ⟨hv.1, hv.2, subset_closure trivial⟩ L hL hF
    (hi.trans_le hd2)⟩

/-- For generic parameters the two sections have no common zeros on the path where the section `w j`
does not vanish. -/
private theorem exists_isGδ_ne_zero (hE : finrank ℝ E = 4)
    (hP : P.IsRegularOver W (fun _ _ => ()) univ 2) {ψ : (M → ℂ) → ℂ}
    (hψ : ∀ g, ContMDiff I 𝓘(ℝ, ℂ) ∞ g → (∀ x, ‖g x‖ = 1) → ‖ψ g‖ = 1)
    {w : ℤˣ ⊕ ℤˣ → (M → PairSpace) → ℂ} (hw : ∀ j, S.IsSection ψ (w j)) (j : ℤˣ ⊕ ℤˣ) :
    ∃ G : Set ((ℂ × ℂ) × ℂ × ℂ), IsGδ G ∧ Dense G ∧ ∀ y ∈ G, ∀ (x : ∀ k, (N k).CriticalClass) v,
      ((), v) ∈ P.solutions (withLimits W.toEnd x) → ∀ d ≤ 2,
        (P.problem fun _ _ => ()).HasDimension ((), v) d → valuesAt (fun j => w j v) (-1) ≠ 0 →
          w j v ≠ 0 → ∀ t, pathTime t ≠ 0 → pathTime t ≠ 1 →
            pathValues y t (fun j => w j v) ≠ 0 := by
  have hC := isCondition_mul_conj hψ hw j (Λ := ℝ × ((ℂ × ℂ) × ℂ × ℂ)) (f := fun l => (l.2, l.1))
    (contDiff_snd.prodMk contDiff_fst)
  obtain ⟨G, hG, hGd, h⟩ := exists_isGδ_constant (Λ := ℝ) hE
    (hP.hasRegularEnds.comp contDiff_const hC)
  refine ⟨G, hG, hGd, fun y hy x v hv d hd2 hd h0 hj t ht0 ht1 h1 => ?_⟩
  obtain ⟨L₀, hL₀, hs⟩ := exists_surjective hP hv hd hd2
  have hC' := isCondition_mul_conj hψ hw j (f := fun t : ℝ => (y, t))
    (contDiff_const.prodMk contDiff_id)
  have hz : ((P.constant ℝ).problem fun l v => conj (w j v) • pathValues y l fun j =>
      w j v).IsSolution (t, v) :=
    ⟨hv.1.1, hv.1.2, (congrArg (conj (w j v) • ·) h1).trans (smul_zero _)⟩
  obtain ⟨L, hL, hF, hi⟩ := (hP.hasRegularEnds.hasDimension_constant_iff hC' hz hv.2).2 hd
  have h2 : d + finrank ℝ ℝ - finrank ℝ (ℂ × ℂ) = d - 3 := by
    simp only [finrank_prod, finrank_self, Complex.finrank_real_complex]
    push_cast
    ring
  rw [h2] at hi
  have h3 := h y hy (t, v) hz ⟨x, hv.2⟩ L₀ hL₀ hs (fun b => ?_) L hL hF (by omega)
  · rw [LinearMap.index_of_surjective (f := L.toLinearMap) h3] at hi
    omega
  · have hj' : conj (w j v) ≠ 0 := (map_ne_zero _).2 hj
    obtain ⟨m, hm⟩ := exists_pathValues_add ht0 ht1 h0 y ((conj (w j v))⁻¹ • b)
    refine ⟨(0, m), (((hasDerivAt_id (0 : ℝ)).smul_const b).congr_deriv (one_smul ℝ b)
      ).congr_of_eventuallyEq (.of_forall fun s => ?_)⟩
    have h3 : t + s • (0 : ℝ) = t := by rw [smul_zero, add_zero]
    change conj (w j v) • pathValues (y + s • m) (t + s • 0) (fun j => w j v) = s • b
    rw [h3, hm, h1, zero_add, smul_comm, smul_inv_smul₀ hj']

/-- For generic parameters the zeros of the first section on the path are regular. -/
private theorem exists_isGδ_surjective (hE : finrank ℝ E = 4)
    (hP : P.IsRegularOver W (fun _ _ => ()) univ 2) {ψ : (M → ℂ) → ℂ}
    (hψ : ∀ g, ContMDiff I 𝓘(ℝ, ℂ) ∞ g → (∀ x, ‖g x‖ = 1) → ‖ψ g‖ = 1)
    {w : ℤˣ ⊕ ℤˣ → (M → PairSpace) → ℂ} (hw : ∀ j, S.IsSection ψ (w j)) :
    ∃ G : Set ((ℂ × ℂ) × ℂ × ℂ), IsGδ G ∧ Dense G ∧ ∀ y ∈ G, ∀ (x : ∀ k, (N k).CriticalClass),
      ∀ z ∈ ((P.constant ((Unit × ℝ) × ℝ)).problem fun l v =>
        zeroPair (pathValues y l.2 fun j => w j v).1 (pathValues y l.2 fun j => w j v).2
          l.1.2).solutions {z | z.2 ∈ withLimits W.toEnd x}, ∀ d ≤ 2,
        (P.problem fun _ _ => ()).HasDimension ((), z.2) d →
          valuesAt (fun j => w j z.2) (-1) ≠ 0 → pathValues y z.1.2 (fun j => w j z.2) ≠ 0 →
            pathTime z.1.2 ≠ 0 → pathTime z.1.2 ≠ 1 → ∀ L,
              ((P.constant ((Unit × ℝ) × ℝ)).problem fun l v =>
                zeroPair (pathValues y l.2 fun j => w j v).1 (pathValues y l.2 fun j => w j v).2
                  l.1.2).IsLinearization z L → L.IsFredholm → L.toLinearMap.index ≤ 1 →
                    Surjective L := by
  have hC := isCondition_zeroPair hψ hw (Λ := ((Unit × ℝ) × ℝ) × ((ℂ × ℂ) × ℂ × ℂ))
    (f := fun l => (l.2, l.1.2)) (r := fun l => l.1.1.2) (by fun_prop) (by fun_prop)
  obtain ⟨G, hG, hGd, h⟩ := exists_isGδ_constant (Λ := (Unit × ℝ) × ℝ) hE
    (hP.hasRegularEnds.comp contDiff_const hC)
  refine ⟨G, hG, hGd, fun y hy x z hz d hd2 hd h0 h1 ht0 ht1 L hL hF hi => ?_⟩
  obtain ⟨L₀, hL₀, hs⟩ := exists_surjective hP (x := x) ⟨⟨hz.1.1, hz.1.2, rfl⟩, hz.2⟩ hd hd2
  refine h y hy z hz.1 ⟨x, hz.2⟩ L₀ hL₀ hs (fun b => ?_) L hL hF hi
  obtain ⟨⟨⟨⟨⟩, r⟩, t⟩, v⟩ := z
  set g := pathValues y t fun j => w j v
  obtain ⟨h2, rfl⟩ : g.1 = 0 ∧ r = 0 :=
    (zeroPair_eq_zero_iff fun ha hb => h1 (Prod.ext ha hb)).1 hz.1.condition_eq_zero
  have h3 : g.2 ≠ 0 := fun hb => h1 (Prod.ext h2 hb)
  obtain ⟨m, hm⟩ := exists_pathValues_add ht0 ht1 h0 y (b.1 / conj g.2, 0)
  refine ⟨((((), b.2 / ‖g.2‖ ^ 2), 0), m), (hasDerivAt_zeroPair h3 b).congr_of_eventuallyEq
    (.of_forall fun s => ?_)⟩
  have h4 : t + s • (0 : ℝ) = t := by rw [smul_zero, add_zero]
  change zeroPair (pathValues (y + s • m) (t + s • 0) fun j => w j v).1
    (pathValues (y + s • m) (t + s • 0) fun j => w j v).2 (0 + s • (b.2 / ‖g.2‖ ^ 2)) = _
  rw [h4, hm, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, h2]
  simp only [zero_add, smul_zero, add_zero, smul_eq_mul, Complex.real_smul]
  rfl

/-- **Two sections with regular zeros** are joined by a regular path. -/
theorem exists_isCondition_of_hasRegularZeros (hE : finrank ℝ E = 4)
    (hP : P.IsRegularOver W (fun _ _ => ()) univ 2) {ψ : (M → ℂ) → ℂ}
    (hψ : ∀ g, ContMDiff I 𝓘(ℝ, ℂ) ∞ g → (∀ x, ‖g x‖ = 1) → ‖ψ g‖ = 1)
    {F G : ℤˣ → (M → PairSpace) → ℂ} (hF : ∀ i, S.IsSection ψ (F i))
    (hG : ∀ i, S.IsSection ψ (G i)) (h : ∀ i, P.HasRegularZeros W (F i) (G i)) :
    ∃ C : (Unit × ℝ) × ℝ → (M → PairSpace) → ℂ × ℝ, S.theory.IsCondition C ∧
      (∀ i : ℤˣ, ∀ᶠ t in 𝓝 ((i : ℤ) : ℝ), ∀ l v, C (l, t) v = zeroPair (F i v) (G i v) l.2) ∧
      ∀ x, ((P.constant ((Unit × ℝ) × ℝ)).problem C).IsRegularTo
          {z | z.2 ∈ withLimits W.toEnd x} 1 ∧
        ∀ z ∈ ((P.constant ((Unit × ℝ) × ℝ)).problem C).solutions
          {z | z.2 ∈ withLimits W.toEnd x}, ∀ d ≤ 1,
            ((P.constant ((Unit × ℝ) × ℝ)).problem C).HasDimension z d → z.1.1.2 = 0 := by
  let w (j : ℤˣ ⊕ ℤˣ) (v : M → PairSpace) : ℂ := Sum.elim F G j v
  have hw : ∀ j, S.IsSection ψ (w j) := Sum.rec hF hG
  obtain ⟨G₁, hG₁, hGd₁, h1⟩ := exists_isGδ_ne_zero hE hP hψ hw (.inl (-1))
  obtain ⟨G₂, hG₂, hGd₂, h2⟩ := exists_isGδ_ne_zero hE hP hψ hw (.inr (-1))
  obtain ⟨G₃, hG₃, hGd₃, h3⟩ := exists_isGδ_surjective hE hP hψ hw
  obtain ⟨y, ⟨hy1, hy2⟩, hy3⟩ := ((hGd₁.inter_of_Gδ hG₁ hG₂ hGd₂).inter_of_Gδ (hG₁.inter hG₂) hG₃
    hGd₃).nonempty
  -- There are no common zeros at the ends and on the path.
  have h4 {x} {v} (hv : ((), v) ∈ P.solutions (withLimits W.toEnd x)) {d : ℤ}
      (hd : (P.problem fun _ _ => ()).HasDimension ((), v) d) (hd2 : d ≤ 2) (i : ℤˣ) :
      valuesAt (fun j => w j v) i ≠ 0 := fun h0 =>
    (h i).ne_zero hP.hasRegularEnds hv hd hd2 (congrArg Prod.fst h0) (congrArg Prod.snd h0)
  have h5 {x} {v} (hv : ((), v) ∈ P.solutions (withLimits W.toEnd x)) {d : ℤ}
      (hd : (P.problem fun _ _ => ()).HasDimension ((), v) d) (hd2 : d ≤ 2) (t : ℝ) :
      pathValues y t (fun j => w j v) ≠ 0 := by
    by_cases ht0 : pathTime t = 0
    · exact pathValues_of_eq_zero ht0 _ ▸ h4 hv hd hd2 _
    by_cases ht1 : pathTime t = 1
    · exact pathValues_of_eq_one ht1 _ ▸ h4 hv hd hd2 _
    by_cases hj : w (.inl (-1)) v = 0
    · exact h2 y hy2 x v hv d hd2 hd (h4 hv hd hd2 _)
        (fun hj' => h4 hv hd hd2 (-1) (Prod.ext hj hj')) t ht0 ht1
    · exact h1 y hy1 x v hv d hd2 hd (h4 hv hd hd2 _) hj t ht0 ht1
  have h6 := h3 y hy3
  obtain ⟨C, hC, hCe, h7⟩ : ∃ C : (Unit × ℝ) × ℝ → (M → PairSpace) → ℂ × ℝ,
      S.theory.IsCondition C ∧ (∀ l v, C l v = zeroPair (pathValues y l.2 fun j => w j v).1
        (pathValues y l.2 fun j => w j v).2 l.1.2) ∧ ∀ (x : ∀ k, (N k).CriticalClass),
          ∀ z ∈ ((P.constant ((Unit × ℝ) × ℝ)).problem C).solutions
            {z | z.2 ∈ withLimits W.toEnd x}, ∀ d ≤ 2,
            (P.problem fun _ _ => ()).HasDimension ((), z.2) d →
              valuesAt (fun j => w j z.2) (-1) ≠ 0 → pathValues y z.1.2 (fun j => w j z.2) ≠ 0 →
                pathTime z.1.2 ≠ 0 → pathTime z.1.2 ≠ 1 → ∀ L,
                  ((P.constant ((Unit × ℝ) × ℝ)).problem C).IsLinearization z L →
                    L.IsFredholm → L.toLinearMap.index ≤ 1 → Surjective L :=
    ⟨_, isCondition_zeroPair hψ hw (Λ := (Unit × ℝ) × ℝ) (f := fun l => (y, l.2))
      (r := fun l => l.1.2) (by fun_prop) (by fun_prop), fun _ _ => rfl, h6⟩
  have h8 {x z} (hz : z ∈ ((P.constant ((Unit × ℝ) × ℝ)).problem C).solutions
      {z | z.2 ∈ withLimits W.toEnd x}) {d : ℤ}
      (hd : ((P.constant ((Unit × ℝ) × ℝ)).problem C).HasDimension z d) :
      (P.problem fun _ _ => ()).HasDimension ((), z.2) (d + 1) := by
    refine (hP.hasRegularEnds.hasDimension_constant_iff hC hz.1 hz.2).1 ?_
    convert hd using 1
    simp only [finrank_prod, finrank_self, finrank_zero_of_subsingleton,
      Complex.finrank_real_complex]
    push_cast
    ring
  have h9 {x z} (hz : z ∈ ((P.constant ((Unit × ℝ) × ℝ)).problem C).solutions
      {z | z.2 ∈ withLimits W.toEnd x}) {d : ℤ} (hd : d ≤ 1)
      (hzd : ((P.constant ((Unit × ℝ) × ℝ)).problem C).HasDimension z d) : z.1.1.2 = 0 := by
    have h10 := h5 ⟨⟨hz.1.1, hz.1.2, rfl⟩, hz.2⟩ (h8 hz hzd) (by linarith) z.1.2
    exact ((zeroPair_eq_zero_iff fun ha hb => h10 (Prod.ext ha hb)).1
      ((hCe _ _).symm.trans hz.1.condition_eq_zero)).2
  refine ⟨C, hC, fun i => (eventually_pathValues_eq i).mono fun t ht l v => ?_,
    fun x => ⟨fun z hz L hL hF hi => ?_, fun z hz d hd hzd => h9 hz hd hzd⟩⟩
  · rw [hCe, ht]
    rfl
  · have h10 := h8 hz ⟨L, hL, hF, rfl⟩
    obtain ⟨⟨m, t⟩, v⟩ := z
    have h11 : m.2 = 0 := h9 hz hi ⟨L, hL, hF, rfl⟩
    have h12 (i : ℤˣ) (ht : ∀ u, pathValues y t u = valuesAt u i) : Surjective L := by
      have h13 : (fun l => C (l, t)) = fun l v => zeroPair (F i v) (G i v) l.2 := by
        funext l v
        rw [hCe, ht]
        rfl
      have h14 : ((P.constant (Unit × ℝ)).problem fun l v =>
          zeroPair (F i v) (G i v) l.2).IsSolution (m, v) :=
        ⟨hz.1.1, hz.1.2, (congrFun (congrFun h13 m) v).symm.trans hz.1.3⟩
      obtain ⟨L', hL', hF', hi'⟩ := (hP.hasRegularEnds.hasDimension_constant_iff
        (h i).hasRegularEnds.isCondition h14 hz.2).2 h10
      have h15 := hL.comp (Λ' := Unit × ℝ) (f := fun l => (l, t)) (l' := m)
        (π := .inl ℝ (Unit × ℝ) ℝ) fun m => Prod.ext rfl (add_zero t).symm
      have h17 := hL'
      rw [← h13] at h17
      obtain rfl := h17.eq h15
      have h16 := (h i).isRegularTo x (m, v) ⟨h14, hz.2, subset_closure (by simp [h11])⟩ _ hL'
        hF' <| hi'.trans_le <| by
          simp only [finrank_prod, finrank_self, finrank_zero_of_subsingleton,
            Complex.finrank_real_complex]
          push_cast
          linarith
      exact fun b => (h16 b).imp' _ fun _ => id
    by_cases ht0 : pathTime t = 0
    · exact h12 (-1) (pathValues_of_eq_zero ht0)
    by_cases ht1 : pathTime t = 1
    · exact h12 1 (pathValues_of_eq_one ht1)
    have h13 := h4 ⟨⟨hz.1.1, hz.1.2, rfl⟩, hz.2⟩ h10 (by linarith) (-1)
    exact h7 x _ hz _ (by linarith) h10 h13
      (h5 ⟨⟨hz.1.1, hz.1.2, rfl⟩, hz.2⟩ h10 (by linarith) t) ht0 ht1 L hL hF hi

end SpincBundle.Family

end FurtherProofs.MonopoleKnot
