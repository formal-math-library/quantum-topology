/-
The common kernel of the Lie derivative and the horizontal part as four sums of line kernels.
-/
import Canon.Lemmas.Gauge.SeifertFlow.CrossingKernel.Boundary
import Canon.Lemmas.Gauge.SeifertFlow.CrossingKernel.Extend
import Canon.Lemmas.Gauge.SeifertFlow.CrossingKernel.Members

/-!
# The kernel by its parts

Let the fibre components of two configurations differ by the integer `k` in the column `j` and by
no integer in the other one. The parts of an invariant pair killed by the horizontal part are
sections of the line kernels of the entry lines and their opposites, these determine the pair, and
every such family of sections occurs.

* `Gauge.SeifertFlow.invariantKernel`: the pairs.
* `Gauge.SeifertFlow.lineSpace`: the two line kernels of a line.
* `Gauge.SeifertFlow.parts_mem_lineSpace`, `Gauge.SeifertFlow.eq_zero_of_parts`,
  `Gauge.SeifertFlow.exists_parts_eq`: the three facts.
-/

open Set Function Filter Topology Asymptotics Manifold3.SeifertBlocks
open scoped Manifold ContDiff ComplexConjugate Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.SeifertFlow

/-- The bounded sections of a line and its bounded forms of type `(1, 0)`. -/
def lineSpace (N β : Fin 3 → ℤ) : Submodule ℝ ((ℂ → ℂ) × (ℂ → ℂ)) :=
  ((lineKernel N β fun _ => 0).restrictScalars ℝ).prod
    ((lineKernel N β fun l => (coneExponent β l : ℝ) / β l).restrictScalars ℝ)

/-- A bound on a function passes to its conjugate. -/
theorem isBigO_conj {w : ℝ} {S : ℂ → ℂ}
    (h : (fun ξ => ((‖ξ‖ ^ w : ℝ) : ℂ) * S ξ) =O[𝓝[≠] 0] fun _ => (1 : ℂ)) :
    (fun ξ => ((‖ξ‖ ^ w : ℝ) : ℂ) * conj (S ξ)) =O[𝓝[≠] 0] fun _ => (1 : ℂ) :=
  h.norm_left.congr_left (fun ξ => by simp) |>.of_norm_left

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}
  {B : Manifold3.SeifertBlocks o α β a b} (hβ : ∀ i, 0 < β i)
  {n n' : Fin 3 → Fin 2 → ℤ} {c c' : Fin 2 → ℝ} {G G' : ℝ × ℂ → Matrix (Fin 2) (Fin 2) ℂ}
  (hG : IsPantsFrame α β a b n G) (hG' : IsPantsFrame α β a b n' G')
  {f f' : skewHermitianForms (𝓡 3) M} (hf : HasReading B G (lineForm α β n c) f.1)
  (hf' : HasReading B G' (lineForm α β n' c') f'.1)
  (hF : ∀ (x : M) (v : TangentSpace (𝓡 3) x),
    twistedCurvature (matrixPair (𝓡 3) M (f, f')).1 x ((B.fibreData hβ).field x) v = 0)
  (hΦ : Manifold.IsSmoothForm (𝓡 3) (matrixPair (𝓡 3) M (f, f')).1)
  {v : valuedForms (𝓡 3) M MatrixValues 1 × valuedForms (𝓡 3) M MatrixValues 3}
  {j : Fin 2} {k : ℤ}

/-- The invariant pairs that the horizontal part kills. -/
def invariantKernel :
    Submodule ℝ (valuedForms (𝓡 3) M MatrixValues 1 × valuedForms (𝓡 3) M MatrixValues 3) :=
  LinearMap.ker ((B.fibreData hβ).circleCalculus hF hΦ).liePair ⊓
    LinearMap.ker ((B.fibreData hβ).circleCalculus hF hΦ).horizontalPart

include hG hG' hf hf' in
/-- The four readings of an invariant pair turn in the column `j` with the fibre. -/
theorem frameEntry_readings_eq (hv : v ∈ invariantKernel hβ hF hΦ) {i : Fin 2}
    (hk : c i - c' j = k) {p : ℝ × ℂ} (hp : p.2 ∈ ({0, 1}ᶜ : Set ℂ)) :
    frameEntry (G p) (G' p) i j (densityReading B hβ v.2 p) =
        Complex.exp (-(k * p.1 : ℝ) * Complex.I) *
          sliceEntry G G' i j (densityReading B hβ v.2) p.2 ∧
      frameEntry (G p) (G' p) i j (chartValue B v.1.1 ((1 : ℝ), 0) p) =
        Complex.exp (-(k * p.1 : ℝ) * Complex.I) *
          sliceEntry G G' i j (valueReading B ((1 : ℝ), 0) v.1) p.2 ∧
      ∀ x : ℂ, frameEntry (G p) (G' p) i j (chartLift B v.1.1 x p) =
        Complex.exp (-(k * p.1 : ℝ) * Complex.I) *
          sliceEntry G G' i j (liftReading B x v.1) p.2 :=
  ⟨(isInvariantReading_chartFunction hβ hF hΦ hv.1).frameEntry_eq hG hG' hf hf' hk hp,
    (isInvariantReading_chartValue hβ hF hΦ hv.1 _).frameEntry_eq hG hG' hf hf' hk hp,
    fun x => (isInvariantReading_chartLift hβ hF hΦ hv.1 x).frameEntry_eq hG hG' hf hf' hk hp⟩

include hG hG' hf hf' in
/-- The readings of an invariant pair vanish in the columns without integral difference. -/
theorem frameEntry_readings_eq_zero (hv : v ∈ invariantKernel hβ hF hΦ) {i l : Fin 2}
    (hk : ∀ k : ℤ, c i - c' l ≠ k) {p : ℝ × ℂ} (hp : p.2 ∈ ({0, 1}ᶜ : Set ℂ)) :
    frameEntry (G p) (G' p) i l (chartValue B v.1.1 ((1 : ℝ), 0) p) = 0 ∧
      frameEntry (G p) (G' p) i l (chartLift B v.1.1 1 p) = 0 ∧
      frameEntry (G p) (G' p) i l (chartLift B v.1.1 Complex.I p) = 0 ∧
      frameEntry (G p) (G' p) i l (densityReading B hβ v.2 p) = 0 :=
  ⟨(isInvariantReading_chartValue hβ hF hΦ hv.1 _).frameEntry_eq_zero hG hG' hf hf' hk hp,
    (isInvariantReading_chartLift hβ hF hΦ hv.1 1).frameEntry_eq_zero hG hG' hf hf' hk hp,
    (isInvariantReading_chartLift hβ hF hΦ hv.1 _).frameEntry_eq_zero hG hG' hf hf' hk hp,
    (isInvariantReading_chartFunction hβ hF hΦ hv.1).frameEntry_eq_zero hG hG' hf hf' hk hp⟩

include hG hG' hf hf' in
/-- **The parts are sections of the line kernels.** -/
theorem parts_mem_lineSpace (hv : v ∈ invariantKernel hβ hF hΦ) {i : Fin 2}
    (hk : c i - c' j = k) :
    holoParts B hβ G G' j v i ∈ lineSpace (entryLine α n n' k i j) β ∧
      antiParts B hβ G G' j v i ∈ lineSpace (-entryLine α n n' k i j) β := by
  have hol := fun z hz => isCovariantHolomorphicAt_holoParts hβ hG hG' hf hf' hF hΦ hv.1 hv.2 hk
    (i := i) (z := z) hz
  have hz : ∀ z, z ∉ ({0, 1}ᶜ : Set ℂ) → ∀ s, sliceEntry G G' i j s z = 0 :=
    fun z h s => sliceEntry_of_notMem G G' i j s h
  have hh : ∀ m, (fun ξ => ((‖ξ‖ ^ (0 : ℝ) : ℝ) : ℂ) *
      sliceEntry G G' i j (densityReading B hβ v.2) (cusp m ξ)) =O[𝓝[≠] 0] fun _ => (1 : ℂ) :=
    fun m => isBigO_sliceEntry_function B hβ hG hG' m
      (((B.fibreData hβ).circleCalculus hF hΦ).star 3 0 v.2)
      fun p hp => (frameEntry_readings_eq hβ hG hG' hf hf' hF hΦ hv hk hp).1
  have hff : ∀ m, (fun ξ => ((‖ξ‖ ^ (0 : ℝ) : ℝ) : ℂ) *
      sliceEntry G G' i j (valueReading B ((1 : ℝ), 0) v.1) (cusp m ξ))
        =O[𝓝[≠] 0] fun _ => (1 : ℂ) :=
    fun m => isBigO_sliceEntry_function B hβ hG hG' m
      (((B.fibreData hβ).circleCalculus hF hΦ).star 3 0
        (((B.fibreData hβ).circleCalculus hF hΦ).symbol v).2)
      fun p hp => (congrArg (frameEntry (G p) (G' p) i j)
        (chartFunction_symbol hβ hF hΦ v hp)).trans
          (frameEntry_readings_eq hβ hG hG' hf hf' hF hΦ hv hk hp).2.1
  have hl := fun m => isBigO_sliceEntry_form B hβ hG hG' m v.1
    (fun p hp => (frameEntry_readings_eq hβ hG hG' hf hf' hF hΦ hv hk hp).2.2 1)
    fun p hp => (frameEntry_readings_eq hβ hG hG' hf hf' hF hΦ hv hk hp).2.2 Complex.I
  refine ⟨⟨⟨fun z h => (hol z h).1.1, ?_, ?_, fun m => ?_⟩,
    ⟨fun z h => (hol z h).1.2, ?_, ?_, fun m => ?_⟩⟩,
    ⟨⟨fun z h => (hol z h).2.1, ?_, ?_, fun m => ?_⟩,
    ⟨fun z h => (hol z h).2.2, ?_, ?_, fun m => ?_⟩⟩⟩
  · simp [holoParts_fst, hz]
  · simp [holoParts_fst, hz]
  · exact ((hh m).add ((hff m).const_mul_left Complex.I)).congr_left fun ξ => by
      rw [holoParts_fst]; ring
  · simp [holoParts_snd, hz]
  · simp [holoParts_snd, hz]
  · exact (hl m).1.congr_left fun ξ => by rw [holoParts_snd]
  · simp [antiParts_fst, hz]
  · simp [antiParts_fst, hz]
  · exact (isBigO_conj (S := fun ξ => sliceEntry G G' i j (densityReading B hβ v.2) (cusp m ξ) +
        -Complex.I * sliceEntry G G' i j (valueReading B ((1 : ℝ), 0) v.1) (cusp m ξ))
      (((hh m).add ((hff m).const_mul_left (-Complex.I))).congr_left fun ξ => by ring)).congr_left
        fun ξ => by rw [antiParts_fst]
  · simp [antiParts_snd, hz]
  · simp [antiParts_snd, hz]
  · exact (isBigO_conj (hl m).2).congr_left fun ξ => by rw [antiParts_snd, neg_neg]

include hG hG' hf hf' in
/-- **The parts determine the pair.** -/
theorem eq_zero_of_parts (hv : v ∈ invariantKernel hβ hF hΦ) (hk : ∀ i, c i - c' j = k)
    (hne : ∀ i l, l ≠ j → ∀ k' : ℤ, c i - c' l ≠ k')
    (h : holoParts B hβ G G' j v = 0) (h' : antiParts B hβ G G' j v = 0) : v = 0 := by
  refine eq_of_frameEntry_eq_chart (B := B) hβ hG hG' fun p hp i l => ?_
  have z : ∀ x p, chartLift B (0 : valuedForms (𝓡 3) M MatrixValues 1 ×
      valuedForms (𝓡 3) M MatrixValues 3).1.1 x p = 0 :=
    fun x p => congrFun (map_zero (liftReading B x)) p
  have z' : chartValue B (0 : valuedForms (𝓡 3) M MatrixValues 1 ×
      valuedForms (𝓡 3) M MatrixValues 3).1.1 ((1 : ℝ), 0) p = 0 := rfl
  simp only [Prod.snd_zero, map_zero, Pi.zero_apply, z, z']
  rcases eq_or_ne l j with rfl | hl
  · obtain ⟨e1, e2, e3⟩ := frameEntry_readings_eq hβ hG hG' hf hf' hF hΦ hv (hk i) hp
    obtain ⟨s1, s2, s3, s4⟩ := sliceEntry_eq_of_parts (B := B) hβ (w := 0) p.2
      (h.trans (map_zero _).symm) (h'.trans (map_zero _).symm) i
    simp only [Prod.fst_zero, Prod.snd_zero, map_zero, Pi.zero_apply] at s1 s2 s3 s4
    rw [e1, e2, e3, e3, s1, s2, s3, s4, mul_zero]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · exact frameEntry_readings_eq_zero hβ hG hG' hf hf' hF hΦ hv (hne i l hl) hp

/-- The real and the imaginary combination of `A` and the conjugate of `A'`. -/
theorem combinations (A A' : ℂ) :
    (A + conj A') / 2 + Complex.I * (-Complex.I * (A - conj A') / 2) = A ∧
      (A + conj A') / 2 + -Complex.I * (-Complex.I * (A - conj A') / 2) = conj A' ∧
      (A + conj A') / 2 + -Complex.I * (Complex.I * (A - conj A') / 2) = A ∧
      (A + conj A') / 2 + Complex.I * (Complex.I * (A - conj A') / 2) = conj A' := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination -(A - conj A') / 2 * Complex.I_mul_I
  · linear_combination (A - conj A') / 2 * Complex.I_mul_I
  · linear_combination -(A - conj A') / 2 * Complex.I_mul_I
  · linear_combination (A - conj A') / 2 * Complex.I_mul_I

/-- The combinations of differentiable sections are differentiable. -/
theorem differentiableAt_combinations {A A' : ℂ → ℂ} {z : ℂ} (hA : DifferentiableAt ℝ A z)
    (hA' : DifferentiableAt ℝ A' z) :
    DifferentiableAt ℝ (fun q => (A q + conj (A' q)) / 2) z ∧
      DifferentiableAt ℝ (fun q => -Complex.I * (A q - conj (A' q)) / 2) z ∧
      DifferentiableAt ℝ (fun q => Complex.I * (A q - conj (A' q)) / 2) z := by
  have hc : DifferentiableAt ℝ (fun q => conj (A' q)) z :=
    Complex.conjCLE.toContinuousLinearMap.differentiableAt.comp _ hA'
  simp only [div_eq_mul_inv]
  exact ⟨(hA.add hc).fun_mul (differentiableAt_const _),
    ((hA.sub hc).const_mul _).fun_mul (differentiableAt_const _),
    ((hA.sub hc).const_mul _).fun_mul (differentiableAt_const _)⟩

/-- The conjugate of a section of the opposite line. -/
theorem isCovariantAntiholomorphicAt_conj {N β : Fin 3 → ℤ} {S : ℂ → ℂ} {z : ℂ}
    (hS : IsCovariantHolomorphicAt (connectionForm (-N) β) S z) :
    IsCovariantAntiholomorphicAt (connectionForm N β) (fun y => conj (S y)) z := by
  refine (isCovariantAntiholomorphicAt_iff_conj _ _ _).2 ?_
  simp only [Complex.conj_conj]
  rw [show (fun y => -connectionForm N β y) = connectionForm (-N) β from
    funext fun y => (connectionForm_neg N β y).symm]
  exact hS

section Entries

variable {w : valuedForms (𝓡 3) M MatrixValues 1 × valuedForms (𝓡 3) M MatrixValues 3}
  {H F U V : Fin 2 → ℂ → ℂ}

/-- The slices of a pair with given entries. -/
theorem sliceEntry_of_entries
    (eH : ∀ p : ℝ × ℂ, p.2 ∈ ({0, 1}ᶜ : Set ℂ) → ∀ i l : Fin 2,
      frameEntry (G p) (G' p) i l (densityReading B hβ w.2 p) =
        if l = j then Complex.exp (-(k * p.1 : ℝ) * Complex.I) * H i p.2 else 0)
    (eη : ∀ p : ℝ × ℂ, p.2 ∈ ({0, 1}ᶜ : Set ℂ) → ∀ (u : ℝ × ℂ) (i l : Fin 2),
      frameEntry (G p) (G' p) i l (chartValue B w.1.1 u p) =
        if l = j then Complex.exp (-(k * p.1 : ℝ) * Complex.I) *
          ((chartForm α β p.2 u : ℝ) * F i p.2 + u.2.re * U i p.2 + u.2.im * V i p.2) else 0)
    {i : Fin 2} {z : ℂ} (hz : z ∈ ({0, 1}ᶜ : Set ℂ)) :
    sliceEntry G G' i j (densityReading B hβ w.2) z = H i z ∧
      sliceEntry G G' i j (valueReading B ((1 : ℝ), 0) w.1) z = F i z ∧
      sliceEntry G G' i j (liftReading B 1 w.1) z = U i z ∧
      sliceEntry G G' i j (liftReading B Complex.I w.1) z = V i z := by
  have e : Complex.exp (-(k * ((0 : ℝ), z).1 : ℝ) * Complex.I) = 1 := by simp
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [sliceEntry_apply G G' i j _ hz]
  · rw [eH ((0 : ℝ), z) hz, if_pos rfl, e, one_mul]
  · change frameEntry _ _ i j (chartValue B w.1.1 ((1 : ℝ), 0) ((0 : ℝ), z)) = _
    rw [eη ((0 : ℝ), z) hz, if_pos rfl, e, one_mul]
    simp [chartForm]
  · change frameEntry _ _ i j (chartLift B w.1.1 1 ((0 : ℝ), z)) = _
    rw [chartLift, map_sub, map_smul, eη ((0 : ℝ), z) hz, eη ((0 : ℝ), z) hz, if_pos rfl,
      if_pos rfl, e, one_mul, one_mul]
    simp [chartForm, Complex.real_smul]
  · change frameEntry _ _ i j (chartLift B w.1.1 Complex.I ((0 : ℝ), z)) = _
    rw [chartLift, map_sub, map_smul, eη ((0 : ℝ), z) hz, eη ((0 : ℝ), z) hz, if_pos rfl,
      if_pos rfl, e, one_mul, one_mul]
    simp [chartForm, Complex.real_smul]

end Entries

include hβ in
/-- The forms with given sections as their parts. -/
theorem exists_forms_of_sections (hG : IsPantsFrame α β a b n G) (hG' : IsPantsFrame α β a b n' G')
    {y y' : Fin 2 → (ℂ → ℂ) × (ℂ → ℂ)}
    (hy : ∀ i, y i ∈ lineSpace (entryLine α n n' k i j) β)
    (hy' : ∀ i, y' i ∈ lineSpace (-entryLine α n n' k i j) β) :
    ∃ (h : valuedForms (𝓡 3) M MatrixValues 0) (η : valuedForms (𝓡 3) M MatrixValues 1),
      (∀ p : ℝ × ℂ, p.2 ∈ ({0, 1}ᶜ : Set ℂ) → ∀ i l : Fin 2,
        frameEntry (G p) (G' p) i l (chartFunction B h.1 p) =
          if l = j then Complex.exp (-(k * p.1 : ℝ) * Complex.I) *
            (((y i).1 p.2 + conj ((y' i).1 p.2)) / 2) else 0) ∧
      ∀ p : ℝ × ℂ, p.2 ∈ ({0, 1}ᶜ : Set ℂ) → ∀ (u : ℝ × ℂ) (i l : Fin 2),
        frameEntry (G p) (G' p) i l (chartValue B η.1 u p) =
          if l = j then Complex.exp (-(k * p.1 : ℝ) * Complex.I) *
            ((chartForm α β p.2 u : ℝ) * (-Complex.I * ((y i).1 p.2 - conj ((y' i).1 p.2)) / 2) +
              u.2.re * (((y i).2 p.2 + conj ((y' i).2 p.2)) / 2) +
              u.2.im * (Complex.I * ((y i).2 p.2 - conj ((y' i).2 p.2)) / 2)) else 0 := by
  obtain ⟨h, he⟩ := exists_valuedForm_zero_of_lineKernel B hβ hG hG' k j
    (Q := fun i => (1 / 2 : ℂ) • (y i).1) (Q' := fun i => (1 / 2 : ℂ) • (y' i).1)
    (fun i => Submodule.smul_mem _ _ (hy i).1) fun i => Submodule.smul_mem _ _ (hy' i).1
  obtain ⟨η, hη⟩ := exists_valuedForm_one_of_lineKernel B hβ hG hG' k j
    (P := fun i => (-Complex.I / 2) • (y i).1) (P' := fun i => (-Complex.I / 2) • (y' i).1)
    (Q := fun i => (1 / 2 : ℂ) • (y i).2) (Q' := fun i => (1 / 2 : ℂ) • (y' i).2)
    (fun i => Submodule.smul_mem _ _ (hy i).1) (fun i => Submodule.smul_mem _ _ (hy' i).1)
    (fun i => Submodule.smul_mem _ _ (hy i).2) fun i => Submodule.smul_mem _ _ (hy' i).2
  refine ⟨h, η, fun p hp i l => ?_, fun p hp u i l => ?_⟩
  · rw [he p hp]
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_div₀, map_one, Complex.conj_ofNat]
    split_ifs <;> ring
  · rw [hη p hp]
    split_ifs
    · have hu := Complex.re_add_im u.2
      have hu' : conj u.2 = (u.2.re : ℂ) - u.2.im * Complex.I := by
        rw [Complex.ext_iff]; simp
      simp only [chartForm, _root_.add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Pi.smul_apply, smul_eq_mul,
        map_mul, map_div₀, map_one, map_neg, Complex.conj_I, Complex.conj_ofNat]
      rw [hu']
      linear_combination -(Complex.exp (-(k * p.1 : ℝ) * Complex.I) * (1 / 2 * (y i).2 p.2)) * hu
    · rfl

include hG hG' hf hf' in
/-- An invariant pair with given sections as the entries of its readings. -/
theorem exists_invariant_of_sections (hk : ∀ i, c i - c' j = k)
    {y y' : Fin 2 → (ℂ → ℂ) × (ℂ → ℂ)}
    (hy : ∀ i, y i ∈ lineSpace (entryLine α n n' k i j) β)
    (hy' : ∀ i, y' i ∈ lineSpace (-entryLine α n n' k i j) β) :
    ∃ w ∈ invariantKernel hβ hF hΦ,
      (∀ p : ℝ × ℂ, p.2 ∈ ({0, 1}ᶜ : Set ℂ) → ∀ i l : Fin 2,
        frameEntry (G p) (G' p) i l (densityReading B hβ w.2 p) =
          if l = j then Complex.exp (-(k * p.1 : ℝ) * Complex.I) *
            (((y i).1 p.2 + conj ((y' i).1 p.2)) / 2) else 0) ∧
      ∀ p : ℝ × ℂ, p.2 ∈ ({0, 1}ᶜ : Set ℂ) → ∀ (u : ℝ × ℂ) (i l : Fin 2),
        frameEntry (G p) (G' p) i l (chartValue B w.1.1 u p) =
          if l = j then Complex.exp (-(k * p.1 : ℝ) * Complex.I) *
            ((chartForm α β p.2 u : ℝ) * (-Complex.I * ((y i).1 p.2 - conj ((y' i).1 p.2)) / 2) +
              u.2.re * (((y i).2 p.2 + conj ((y' i).2 p.2)) / 2) +
              u.2.im * (Complex.I * ((y i).2 p.2 - conj ((y' i).2 p.2)) / 2)) else 0 := by
  obtain ⟨h, η, he, eη⟩ := exists_forms_of_sections hβ hG hG' (B := B) hy hy'
  obtain ⟨t, ht⟩ : ∃ t : valuedForms (𝓡 3) M MatrixValues 3,
      ((B.fibreData hβ).circleCalculus hF hΦ).star 3 0 t = h :=
    ⟨_, ((B.fibreData hβ).circleCalculus hF hΦ).star_star 0 3 h rfl⟩
  have eH : ∀ p : ℝ × ℂ, p.2 ∈ ({0, 1}ᶜ : Set ℂ) → ∀ i l : Fin 2,
      frameEntry (G p) (G' p) i l (densityReading B hβ (η, t).2 p) =
        if l = j then Complex.exp (-(k * p.1 : ℝ) * Complex.I) *
          (((y i).1 p.2 + conj ((y' i).1 p.2)) / 2) else 0 := fun p hp i l => by
    subst ht
    exact he p hp i l
  have d := fun i (z : ℂ) (hz : z ∈ ({0, 1}ᶜ : Set ℂ)) =>
    differentiableAt_combinations ((hy i).1.1 z hz).1 ((hy' i).1.1 z hz).1
  have d' := fun i (z : ℂ) (hz : z ∈ ({0, 1}ᶜ : Set ℂ)) =>
    differentiableAt_combinations ((hy i).2.1 z hz).1 ((hy' i).2.1 z hz).1
  refine ⟨(η, t), ⟨liePair_eq_zero_of_entries hβ hG hG' hf hf' hF hΦ
      (fun i z hz => (d i z hz).1) (fun i z hz => (d i z hz).2.1) (fun i z hz => (d' i z hz).1)
      (fun i z hz => (d' i z hz).2.2) eH eη hk,
    horizontalPart_eq_zero_of_entries hβ hG hG' hf hf' hF hΦ
      (fun i z hz => (d i z hz).1) (fun i z hz => (d i z hz).2.1) (fun i z hz => (d' i z hz).1)
      (fun i z hz => (d' i z hz).2.2) eH eη hk fun i z hz => ?_⟩, eH, eη⟩
  simp only [(combinations _ _).1, (combinations _ _).2.1, (combinations _ _).2.2.1,
      (combinations _ _).2.2.2]
  exact ⟨⟨(hy i).1.1 z hz, isCovariantAntiholomorphicAt_conj ((hy' i).1.1 z hz)⟩,
      (hy i).2.1 z hz, isCovariantAntiholomorphicAt_conj ((hy' i).2.1 z hz)⟩

include hG hG' hf hf' in
/-- **Every family of sections occurs.** -/
theorem exists_parts_eq (hk : ∀ i, c i - c' j = k) {y y' : Fin 2 → (ℂ → ℂ) × (ℂ → ℂ)}
    (hy : ∀ i, y i ∈ lineSpace (entryLine α n n' k i j) β)
    (hy' : ∀ i, y' i ∈ lineSpace (-entryLine α n n' k i j) β) :
    ∃ w ∈ invariantKernel hβ hF hΦ,
      holoParts B hβ G G' j w = y ∧ antiParts B hβ G G' j w = y' := by
  obtain ⟨w, hw, eH, eη⟩ := exists_invariant_of_sections hβ hG hG' hf hf' hF hΦ hk hy hy'
  refine ⟨w, hw, ?_⟩
  have hs : ∀ i z, sliceEntry G G' i j (densityReading B hβ w.2) z =
        ((y i).1 z + conj ((y' i).1 z)) / 2 ∧
      sliceEntry G G' i j (valueReading B ((1 : ℝ), 0) w.1) z =
        -Complex.I * ((y i).1 z - conj ((y' i).1 z)) / 2 ∧
      sliceEntry G G' i j (liftReading B 1 w.1) z = ((y i).2 z + conj ((y' i).2 z)) / 2 ∧
      sliceEntry G G' i j (liftReading B Complex.I w.1) z =
        Complex.I * ((y i).2 z - conj ((y' i).2 z)) / 2 := fun i z => by
    by_cases hz : z ∈ ({0, 1}ᶜ : Set ℂ)
    · exact sliceEntry_of_entries (H := fun i z => ((y i).1 z + conj ((y' i).1 z)) / 2)
        (F := fun i z => -Complex.I * ((y i).1 z - conj ((y' i).1 z)) / 2)
        (U := fun i z => ((y i).2 z + conj ((y' i).2 z)) / 2)
        (V := fun i z => Complex.I * ((y i).2 z - conj ((y' i).2 z)) / 2) hβ eH eη hz
    · obtain rfl | rfl : z = 0 ∨ z = 1 := by simpa [or_iff_not_imp_left] using hz
      · simp [sliceEntry_of_notMem G G' i j _ hz, (hy i).1.2.1, (hy' i).1.2.1, (hy i).2.2.1,
          (hy' i).2.2.1]
      · simp [sliceEntry_of_notMem G G' i j _ hz, (hy i).1.2.2.1, (hy' i).1.2.2.1,
          (hy i).2.2.2.1, (hy' i).2.2.2.1]
  refine ⟨funext fun i => Prod.ext (funext fun z => ?_) (funext fun z => ?_),
    funext fun i => Prod.ext (funext fun z => ?_) (funext fun z => ?_)⟩ <;>
    obtain ⟨s1, s2, s3, s4⟩ := hs i z
  · rw [holoParts_fst, s1, s2, (combinations _ _).1]
  · rw [holoParts_snd, s3, s4, (combinations _ _).2.2.1]
  · rw [antiParts_fst, s1, s2, (combinations _ _).2.1, Complex.conj_conj]
  · rw [antiParts_snd, s3, s4, neg_neg, (combinations _ _).2.2.2, Complex.conj_conj]

end Gauge.SeifertFlow

end
