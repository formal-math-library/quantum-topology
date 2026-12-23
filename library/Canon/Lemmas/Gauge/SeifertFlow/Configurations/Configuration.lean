/-
Configurations of two lines with multiples of the twists at the cusps.
-/
import Canon.Lemmas.Gauge.SeifertFlow.Configurations.FrameGauge
import Canon.Lemmas.Gauge.SeifertFlow.Configurations.Moves
import Canon.Lemmas.Gauge.SeifertFlow.MatrixFlow

/-!
# Configurations on the manifold

The chain from the trivial connection to a flat one runs through forms which read as `lineForm` in
a frame of the lines `-(k i).1 α i` and `-(k i).2 α i`. The pairs `k` that have a frame contain
zero and are kept by raising the first entries everywhere and by an exchange at one cusp. Two
forms with one configuration differ by a gauge transformation, and the shift along the fibre shows
the configuration `(k, c)` also as `(k + 1, c + 1)`.

## Main definitions and results

* `Gauge.SeifertFlow.lineInt`: the integers of a pair.
* `Gauge.SeifertFlow.IsConfiguration`: the configurations, with
  `IsConfiguration.exists_gauge` and `IsConfiguration.shift`.
* `Gauge.SeifertFlow.exists_scalarForm`: the scalar multiples of the connection form.
-/

open Set Metric Manifold3.SeifertBlocks
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.SeifertFlow

/-- The integers of the two lines of the pairs `k`. -/
def lineInt (α : Fin 3 → ℤ) (k : Fin 3 → ℤ × ℤ) (i : Fin 3) (j : Fin 2) : ℤ :=
  -((![(k i).1, (k i).2] : Fin 2 → ℤ) j * α i)

/-- The pairs zero have the trivial lines. -/
@[simp]
theorem lineInt_zero (α : Fin 3 → ℤ) : lineInt α 0 = 0 := by
  funext i j
  fin_cases j <;> simp [lineInt]

/-- Raising the first entries everywhere is a shift along the fibre. -/
theorem lineInt_add_one (α : Fin 3 → ℤ) (k : Fin 3 → ℤ × ℤ) :
    lineInt α (fun i => ((k i).1 + 1, (k i).2)) =
      fun i j => lineInt α k i j - (![1, 0] : Fin 2 → ℤ) j * α i := by
  funext i j
  fin_cases j <;> simp [lineInt]
  ring

/-- Exchanging the entries at one cusp exchanges the two lines there. -/
theorem lineInt_update_swap (α : Fin 3 → ℤ) (k : Fin 3 → ℤ × ℤ) (i₀ : Fin 3) :
    lineInt α (Function.update k i₀ (k i₀).swap) = fun i =>
      lineInt α k i ∘ (if i = i₀ then Equiv.swap 0 1 else 1 : Equiv.Perm (Fin 2)).symm := by
  funext i j
  rcases eq_or_ne i i₀ with rfl | h
  · fin_cases j <;> simp [lineInt]
  · simp [lineInt, h, show Equiv.symm (1 : Equiv.Perm (Fin 2)) = 1 from rfl]

variable {α β a b : Fin 3 → ℤ}

/-- The pairs have a frame of their lines. -/
def HasFrame (α β a b : Fin 3 → ℤ) (k : Fin 3 → ℤ × ℤ) : Prop :=
  ∃ g, IsPantsFrame α β a b (lineInt α k) g

/-- The pairs zero have the constant frame. -/
theorem hasFrame_zero : HasFrame α β a b 0 :=
  ⟨fun _ => 1, by rw [lineInt_zero]; exact IsPantsFrame.one⟩

/-- Slides keep the existence of frames. -/
theorem hasFrame_add_one_iff (k : Fin 3 → ℤ × ℤ) :
    HasFrame α β a b (fun i => ((k i).1 + 1, (k i).2)) ↔ HasFrame α β a b k := by
  refine ⟨fun ⟨g, hg⟩ => ⟨fun p => g p * phase fun j => ((![-1, 0] : Fin 2 → ℤ) j : ℝ) * p.1, ?_⟩,
    fun ⟨g, hg⟩ => ⟨fun p => g p * phase fun j => ((![1, 0] : Fin 2 → ℤ) j : ℝ) * p.1, ?_⟩⟩
  · have h := hg.mul_phase ![-1, 0]
    rw [lineInt_add_one] at h
    convert h using 1
    funext i j
    fin_cases j <;> simp
  · rw [lineInt_add_one]
    exact hg.mul_phase ![1, 0]

/-- Exchanges keep the existence of frames. -/
theorem hasFrame_update_swap_iff (hβ : ∀ i, 1 ≤ β i) (k : Fin 3 → ℤ × ℤ) (i₀ : Fin 3) :
    HasFrame α β a b (Function.update k i₀ (k i₀).swap) ↔ HasFrame α β a b k := by
  obtain ⟨S, hS, hSu, hSσ⟩ := exists_exchange i₀
  have key : ∀ l, HasFrame α β a b l → HasFrame α β a b (Function.update l i₀ (l i₀).swap) :=
    fun l ⟨g, hg⟩ => ⟨_, by rw [lineInt_update_swap]; exact hg.mul_plane hβ hS hSu _ hSσ⟩
  refine ⟨fun h => ?_, key k⟩
  have h2 := key _ h
  rwa [Function.update_self, Function.update_idem, Prod.swap_swap, Function.update_eq_self] at h2

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The form reads as the configuration of the pairs `k` and the fibre components `c` in a frame
of their lines. -/
def IsConfiguration (B : Manifold3.SeifertBlocks o α β a b) (k : Fin 3 → ℤ × ℤ) (c : Fin 2 → ℝ)
    (A : skewHermitianForms (𝓡 3) M) : Prop :=
  ∃ g, IsPantsFrame α β a b (lineInt α k) g ∧ HasReading B g (lineForm α β (lineInt α k) c) A.1

variable {B : Manifold3.SeifertBlocks o α β a b}

/-- The configurations do not depend on the fibre coordinate. -/
theorem lineForm_periodic (n : Fin 3 → Fin 2 → ℤ) (c : Fin 2 → ℝ) (φ ψ : ℝ) (z : ℂ) :
    lineForm α β n c (φ, z) = lineForm α β n c (ψ, z) :=
  rfl

/-- In every frame of its lines a configuration is read by some form. -/
theorem exists_hasReading_lineForm (hβ : ∀ i, 1 ≤ β i) {n : Fin 3 → Fin 2 → ℤ}
    {g : ℝ × ℂ → Matrix (Fin 2) (Fin 2) ℂ} (hg : IsPantsFrame α β a b n g) (c : Fin 2 → ℝ) :
    ∃ A : skewHermitianForms (𝓡 3) M, HasReading B g (lineForm α β n c) A.1 := by
  obtain ⟨A, hA, hr⟩ := exists_hasReading B hβ hg (c := c) contDiffOn_lineForm
    (fun φ z _ => lineForm_periodic n c _ _ z) (fun p _ => star_lineForm p)
    (fun _ => ⟨1, one_pos, fun _ _ _ => rfl⟩)
  exact ⟨⟨A, hA⟩, hr⟩

/-- Every pair with a frame has its configurations. -/
theorem HasFrame.exists_isConfiguration (hβ : ∀ i, 1 ≤ β i) {k : Fin 3 → ℤ × ℤ}
    (hk : HasFrame α β a b k) (c : Fin 2 → ℝ) :
    ∃ A : skewHermitianForms (𝓡 3) M, IsConfiguration B k c A := by
  obtain ⟨g, hg⟩ := hk
  obtain ⟨A, hA⟩ := exists_hasReading_lineForm (B := B) hβ hg c
  exact ⟨A, g, hg, hA⟩

/-- Two forms with one configuration differ by a unitary gauge transformation. -/
theorem IsConfiguration.exists_gauge (hβ : ∀ i, 1 ≤ β i) {k : Fin 3 → ℤ × ℤ} {c : Fin 2 → ℝ}
    {A A' : skewHermitianForms (𝓡 3) M} (h : IsConfiguration B k c A)
    (h' : IsConfiguration B k c A') :
    ∃ u w : M → Matrix (Fin 2) (Fin 2) ℂ,
      ContMDiff (𝓡 3) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞ u ∧
      ContMDiff (𝓡 3) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞ w ∧
      (∀ x, u x * w x = 1) ∧ (∀ x, w x * u x = 1) ∧ IsMatrixGauge u w A.1 A'.1 := by
  obtain ⟨g, hg, hA⟩ := h
  obtain ⟨g', hg', hA'⟩ := h'
  obtain ⟨u, hu, hmem, hug⟩ := exists_function_of_frames B hβ hg hg'
  exact ⟨u, fun x => star (u x), hu,
    (starL' ℝ : Matrix (Fin 2) (Fin 2) ℂ ≃L[ℝ] Matrix (Fin 2) (Fin 2) ℂ).contDiff.contMDiff.comp hu,
    fun x => Matrix.mem_unitaryGroup_iff.1 (hmem x),
    fun x => Matrix.mem_unitaryGroup_iff'.1 (hmem x),
    hA.isMatrixGauge hβ hg hg' hA' A.2.1 A'.2.1 hu hug⟩

/-- **Shifts.** The configuration `(k, c)` is also `(k + (1, 0), c + (1, 0))`. -/
theorem IsConfiguration.shift {k : Fin 3 → ℤ × ℤ} {c : Fin 2 → ℝ}
    {A : skewHermitianForms (𝓡 3) M} (h : IsConfiguration B k c A) :
    IsConfiguration B (fun i => ((k i).1 + 1, (k i).2)) (c + ![1, 0]) A := by
  obtain ⟨g, hg, hA⟩ := h
  refine ⟨_, by rw [lineInt_add_one]; exact hg.mul_phase ![1, 0], ?_⟩
  rw [lineInt_add_one]
  convert hA.mul_phase hg ![1, 0] using 2
  congr 1
  funext j
  fin_cases j <;> simp

/-- The configurations of the trivial lines with scalar fibre components are scalar matrices. -/
theorem lineForm_zero_const (c : ℝ) (p v : ℝ × ℂ) :
    lineForm α β 0 (fun _ => c) p v =
      (((c * (v.1 + connectionForm α β p.2 v.2) : ℝ) : ℂ) * Complex.I) • 1 := by
  rw [lineForm_apply, imagDiag_apply, Matrix.smul_one_eq_diagonal]
  congr 1
  funext j
  simp [connectionForm]

/-- **The scalar forms.** The scalar multiples of the connection form are configurations of the
trivial lines, with scalar values. -/
theorem exists_scalarForm (hβ : ∀ i, 1 ≤ β i) (c : ℝ) :
    ∃ s : skewHermitianForms (𝓡 3) M,
      IsScalarForm s.1 ∧ HasReading B (fun _ => 1) (lineForm α β 0 fun _ => c) s.1 ∧
        IsConfiguration B 0 (fun _ => c) s := by
  obtain ⟨s, hs⟩ := exists_hasReading_lineForm (B := B) hβ
    (n := 0) IsPantsFrame.one (fun _ => c)
  refine ⟨s, fun x v => ?_, hs, fun _ => 1, by rw [lineInt_zero]; exact IsPantsFrame.one,
    by rw [lineInt_zero]; exact hs⟩
  -- the values commute with every unitary matrix, by uniqueness of the reading
  have hcomm : ∀ u ∈ Matrix.unitaryGroup (Fin 2) ℂ, u * s.1 x v * star u = s.1 x v := fun u hu => by
    let L : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
      (ContinuousLinearMap.mul ℝ _ u).comp ((ContinuousLinearMap.mul ℝ _).flip (star u))
    let t := compForm (I := 𝓡 3) (fun _ : M => L) 1 s.1
    have ht : ∀ y w, t y w = u * (s.1 y w * star u) := fun _ _ => rfl
    have htu : t = s.1 := HasReading.unique (B := B) hβ (g := fun _ => 1)
      (fun p hp w => by
        rw [ht, hs p hp w, gaugeForm_apply]
        simp only [fderiv_fun_const, Pi.zero_apply, _root_.zero_apply, sub_zero,
          star_one, one_mul, mul_one, lineForm_zero_const, smul_mul_assoc, mul_smul_comm,
          Matrix.mem_unitaryGroup_iff.1 hu])
      hs (Manifold.IsSmoothForm.clm_comp contMDiff_const s.2.1) s.2.1
    rw [mul_assoc, ← ht, htu]
  obtain ⟨D, hD, hD'⟩ : ∃ D E : Matrix (Fin 2) (Fin 2) ℂ,
      (D ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧ E ∈ Matrix.unitaryGroup (Fin 2) ℂ) ∧
      ∀ X, D * X * star D = X → E * X * star E = X → ∃ z : ℂ, X = z • 1 := by
    refine ⟨!![1, 0; 0, -1], !![0, 1; 1, 0], ⟨?_, ?_⟩, fun X h1 h2 => ⟨X 0 0, ?_⟩⟩
    · rw [Matrix.mem_unitaryGroup_iff]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · rw [Matrix.mem_unitaryGroup_iff]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · have e01 := congrFun (congrFun h1 0) 1
      have e10 := congrFun (congrFun h1 1) 0
      have e11 := congrFun (congrFun h2 1) 1
      simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] at e01 e10 e11
      ext i j
      fin_cases i <;> fin_cases j <;> simp
      · exact CharZero.neg_eq_self_iff.mp e01
      · exact CharZero.neg_eq_self_iff.mp e10
      · exact e11.symm
  obtain ⟨⟨hDu, hEu⟩, hX⟩ := hD'
  obtain ⟨z, hz⟩ := hX _ (hcomm _ hDu) (hcomm _ hEu)
  have hskew := congrFun (congrFun (s.2.2 x v) 0) 0
  simp [hz] at hskew
  refine ⟨z.im, hz.trans ?_⟩
  have hre : z.re = 0 := by
    have := congrArg Complex.re hskew
    simp at this
    linarith
  congr 1
  apply Complex.ext <;> simp [hre]

end Gauge.SeifertFlow

end
