/-
The connection form of a vacuum in the frames of a family of flat bundles.
-/
import Canon.Lemmas.FurtherProofs.LaszloSection.Curvature
import Canon.Lemmas.FurtherProofs.LaszloSection.ValueDerivative

/-!
# The connection form of a vacuum in a frame

Along a family of representations over one curve, the derivative of the value of a vacuum at the
words that glue the bundles is given by the form `vacuumForm` of the vacuum and by a one-form that
depends on the words and is proportional to the level.  So the form of the vacuum is the value of a
smooth one-form, whose differential is a residue.

## Main definition

* `FurtherProofs.LaszloSection.frameForm`: the one-form.

## Main results

* `FurtherProofs.LaszloSection.IsFrameSeries.hasLineDerivAt_apply`: the derivative.
* `FurtherProofs.LaszloSection.IsFrameSeries.frameForm_apply`: the one-form gives the form of the
  vacuum.
* `FurtherProofs.LaszloSection.IsFrameSeries.fderiv_frameForm_sub`: its differential.
-/

open FarTopology.ConformalBlocks FlatConnection LaszloLoops LaszloRoute Matrix QuantumRep.SUn
open Filter Topology Set
open scoped ContDiff MatrixGroups

noncomputable section

namespace FurtherProofs.LaszloSection

variable {g N : ℕ} {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- The values of a representation are unitary. -/
theorem Rep.value_mul_star (ρ : Rep g N) (x : Fin g × Fin 2) : ρ.value x * star (ρ.value x) = 1 :=
  congrArg Subtype.val (mul_inv_cancel (ρ.1 (some x)))

variable {h : T → SurfaceGroupExtension g →* SL(2, ℝ)} {ρ : T → Rep g N} {n : WithTop ℕ∞}
  {J : Set T} {L : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × (T → ℂ))}
  {P : T → SpecialLinearGroup (Fin N) (LaurentSeries ℂ)} {t e : T}
  {c : Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ} {K : ℕ}

/-- **The derivative of the value of a vacuum** along a family of representations over one curve. -/
theorem IsFrameSeries.hasLineDerivAt_apply [NeZero N] [FiniteDimensional ℝ T] (hg : 2 ≤ g)
    (hN : 2 ≤ N) (hP : IsFrameSeries h ρ n J L P) (hn : n ≠ 0) (ht : t ∈ J)
    (hh : ∀ᶠ s in 𝓝 t, IsTeichmullerPoint (h s))
    (hs : ∀ x i j, ContDiffAt ℝ ∞ (fun s => (markedGenerator (h s) x).1 i j) t)
    (hρ : ∀ x i j, ContDiffAt ℝ ∞ (fun s => (ρ s).value x i j) t)
    (he : ∀ᶠ τ : ℝ in 𝓝 0, h (t + τ • e) = h t)
    (hc : ∀ x i j, HasLineDerivAt ℝ (fun s => (ρ s).value x i j) ((c x * (ρ t).value x) i j) t e)
    {φ : Module.Dual ℂ (vacuumModule hN K)} (hφ : φ ∈ vacuaFibre hN K (mirrorMarking (h t)))
    {X : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)}
    (hX : IsPeriodExpansion (h t) (ρ t).value c X) :
    HasLineDerivAt ℝ (fun s => φ (loopOrbitVector hN K (wordAt L s)))
      (-gluingForm hN (P t) (wordAt L t) φ (((P t)⁻¹).1 * X * (P t).1) -
        K * transportForm t L (P t) e * φ (loopOrbitVector hN K (wordAt L t))) t e := by
  obtain ⟨J', L', Q, ht', hQ, hQc⟩ := exists_isFrameSeries hg hN hh hs hρ 0
  obtain ⟨P', hP'⟩ := hP.isMatrixFamily.exists_hasMatrixDerivAt hP.isOpen hn ht e
  obtain ⟨Q', hQ'⟩ := hQ.isMatrixFamily.exists_hasMatrixDerivAt hQ.isOpen (by simp) ht' e
  have h1 := hP.hasLineDerivAt_apply_mul hN hn ht hP' φ
  have h2 := gluingForm_eq_mul_of_holomorphic hg hN hh.self_of_nhds (Rep.value_mul_star (ρ t)) hφ
    (hP.isFrameExpansion t ht) hX (hQc e Q' hQ' he c hc) (H := 0) (a := 1)
    (differentiableOn_const _) ⟨fun i j => differentiableOn_const _, fun x z _ => by simp⟩
  rwa [hP.gluingForm_eq hg hN hn ht hh.self_of_nhds hQ ht' he hφ hP' hQ', h2, one_mul] at h1

/-- The derivative of a value that is not zero, through the form of the vacuum. -/
theorem IsFrameSeries.hasLineDerivAt_apply_of_ne_zero [NeZero N] [FiniteDimensional ℝ T]
    (hg : 2 ≤ g) (hN : 2 ≤ N) (hP : IsFrameSeries h ρ n J L P) (hn : n ≠ 0) (ht : t ∈ J)
    (hh : ∀ᶠ s in 𝓝 t, IsTeichmullerPoint (h s))
    (hs : ∀ x i j, ContDiffAt ℝ ∞ (fun s => (markedGenerator (h s) x).1 i j) t)
    (hρ : ∀ x i j, ContDiffAt ℝ ∞ (fun s => (ρ s).value x i j) t)
    (he : ∀ᶠ τ : ℝ in 𝓝 0, h (t + τ • e) = h t)
    (hc : ∀ x i j, HasLineDerivAt ℝ (fun s => (ρ s).value x i j) ((c x * (ρ t).value x) i j) t e)
    {φ : Module.Dual ℂ (vacuumModule hN K)} (hφ : φ ∈ vacuaFibre hN K (mirrorMarking (h t)))
    (h0 : φ (loopOrbitVector hN K (wordAt L t)) ≠ 0) :
    HasLineDerivAt ℝ (fun s => φ (loopOrbitVector hN K (wordAt L s)))
      (-(vacuumForm hN (h t) φ (ρ t).value c + K * transportForm t L (P t) e) *
        φ (loopOrbitVector hN K (wordAt L t))) t e := by
  obtain ⟨J', L', Q, ht', hQ, hQc⟩ := exists_isFrameSeries hg hN hh hs hρ 0
  obtain ⟨Q', hQ'⟩ := hQ.isMatrixFamily.exists_hasMatrixDerivAt hQ.isOpen (by simp) ht' e
  have h1 := hP.hasLineDerivAt_apply hg hN hn ht hh hs hρ he hc hφ (hQc e Q' hQ' he c hc)
  rw [gluingForm_eq_vacuumForm_mul hg hN hh.self_of_nhds (Rep.value_mul_star (ρ t)) hφ
    (hP.isFrameExpansion t ht) (hQc e Q' hQ' he c hc) h0] at h1
  refine (congrArg (HasLineDerivAt ℝ _ · t e) ?_).mp h1
  ring

/-- The residue of two matrices that are holomorphic at the marked point. -/
theorem residueForm_eq_zero {X Y : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)}
    (hX : ∀ i j, CFT.Propagation.VanishesBelow 0 (X i j))
    (hY : ∀ i j, CFT.Propagation.VanishesBelow 0 (Y i j)) : residueForm X Y = 0 := by
  have h1 : ∀ i j, CFT.Propagation.VanishesBelow 1 (eulerMatrix X i j) := fun i j k hk => by
    change (k : ℂ) * (X i j).coeff k = 0
    rcases (show k < 0 ∨ k = 0 by omega) with h | rfl
    · rw [hX i j k h, mul_zero]
    · rw [Int.cast_zero, zero_mul]
  rw [residueForm, Matrix.trace, HahnSeries.coeff_sum]
  exact Finset.sum_eq_zero fun i _ => vanishesBelow_mul h1 hY i i 0 (by norm_num)

/-- The logarithmic differential of a function without zeros is closed. -/
theorem fderiv_inv_smul_fderiv_comm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℂ} {x : E} (hf : ContDiffAt ℝ 2 f x) (h0 : f x ≠ 0)
    (u v : E) : fderiv ℝ (fun y => (f y)⁻¹ • fderiv ℝ f y) x u v =
      fderiv ℝ (fun y => (f y)⁻¹ • fderiv ℝ f y) x v u := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have h2 : HasFDerivAt (fun y => (f y)⁻¹) _ x :=
    (hasFDerivAt_inv' (𝕜 := ℝ) h0).comp x (hf.differentiableAt (by simp)).hasFDerivAt
  have h3 := (hf.isSymmSndFDerivAt (by simp)).eq u v
  rw [(h2.fun_smul h1.hasFDerivAt).fderiv]
  simp [h3]
  ring

/-- The connection form of the vacua `Ψ t` in the frames `P t` of the bundles glued by the words
`L`: less the logarithmic differential of their values at the words and `K` times the transport
form. -/
def frameForm (hN : 2 ≤ N) (Ψ : T → Module.Dual ℂ (vacuumModule hN K))
    (L : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × (T → ℂ)))
    (P : T → SpecialLinearGroup (Fin N) (LaurentSeries ℂ)) (t : T) : T →L[ℝ] ℂ :=
  -((Ψ t (loopOrbitVector hN K (wordAt L t)))⁻¹ •
    fderiv ℝ (fun s => Ψ s (loopOrbitVector hN K (wordAt L s))) t) -
      (K : ℂ) • transportForm t L (P t)

section FrameForm

variable {hN : 2 ≤ N} {Ψ : T → Module.Dual ℂ (vacuumModule hN K)}
  (hP : IsFrameSeries h ρ (n + 1) J L P) (hΨ : ∀ v, ContDiffOn ℝ (n + 1) (fun t => Ψ t v) J)
  (ht : t ∈ J) (h0 : Ψ t (loopOrbitVector hN K (wordAt L t)) ≠ 0)

include hP hΨ ht

/-- The values of the vacua at the words. -/
theorem IsFrameSeries.contDiffAt_apply :
    ContDiffAt ℝ (n + 1) (fun s => Ψ s (loopOrbitVector hN K (wordAt L s))) t :=
  (contDiffOn_apply_family hΨ (loopOrbitVector_mem_finiteFamilies hN K hP.contDiffOn)).contDiffAt
    (hP.isOpen.mem_nhds ht)

include h0

/-- **The connection form in a frame is smooth.** -/
theorem IsFrameSeries.contDiffAt_frameForm : ContDiffAt ℝ n (frameForm hN Ψ L P) t := by
  have h1 := hP.contDiffAt_apply hΨ ht
  exact (((h1.of_le le_self_add).inv h0).smul (h1.fderiv_right le_rfl)).neg.sub
    (((contDiffOn_transportForm hP.isOpen subset_rfl le_rfl hP.contDiffOn
      (hP.isMatrixFamily.mono le_self_add subset_rfl)).contDiffAt
        (hP.isOpen.mem_nhds ht)).const_smul (K : ℂ))

/-- **The connection form in a frame gives the form of the vacuum** in the directions in which the
curve and the vacuum do not move. -/
theorem IsFrameSeries.frameForm_apply [FiniteDimensional ℝ T] (hg : 2 ≤ g)
    (hh : ∀ᶠ s in 𝓝 t, IsTeichmullerPoint (h s))
    (hs : ∀ x i j, ContDiffAt ℝ ∞ (fun s => (markedGenerator (h s) x).1 i j) t)
    (hρ : ∀ x i j, ContDiffAt ℝ ∞ (fun s => (ρ s).value x i j) t)
    (he : ∀ᶠ τ : ℝ in 𝓝 0, h (t + τ • e) = h t ∧ Ψ (t + τ • e) = Ψ t)
    (hc : ∀ x i j, HasLineDerivAt ℝ (fun s => (ρ s).value x i j) ((c x * (ρ t).value x) i j) t e)
    (hφ : Ψ t ∈ vacuaFibre hN K (mirrorMarking (h t))) :
    frameForm hN Ψ L P t e = vacuumForm hN (h t) (Ψ t) (ρ t).value c := by
  have : NeZero N := ⟨by omega⟩
  have h1 := hP.hasLineDerivAt_apply_of_ne_zero hg hN (by simp) ht hh hs hρ
    (he.mono fun _ h => h.1) hc hφ h0
  have h2 := HasDerivAt.unique (((hP.contDiffAt_apply hΨ ht).differentiableAt
    (by simp)).hasFDerivAt.hasLineDerivAt e)
      (HasDerivAt.congr_of_eventuallyEq h1 (he.mono fun τ hτ => by simp [hτ.2]))
  change -((Ψ t (loopOrbitVector hN K (wordAt L t)))⁻¹ * fderiv ℝ (fun s =>
    Ψ s (loopOrbitVector hN K (wordAt L s))) t e) - K * transportForm t L (P t) e = _
  rw [h2]
  field_simp
  ring

/-- **The curvature**: the differential of the connection form in a frame. -/
theorem IsFrameSeries.fderiv_frameForm_sub (hn : 1 ≤ n) {u v : T}
    {Pu Pv : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)}
    (hPu : HasMatrixDerivAt (fun s => (P s).1) Pu t u)
    (hPv : HasMatrixDerivAt (fun s => (P s).1) Pv t v) :
    fderiv ℝ (frameForm hN Ψ L P) t u v - fderiv ℝ (frameForm hN Ψ L P) t v u =
      -(K * residueForm (Pu * ((P t)⁻¹).1) (Pv * ((P t)⁻¹).1)) := by
  have hn2 : (2 : WithTop ℕ∞) ≤ n + 1 := by
    rw [← one_add_one_eq_two]
    exact add_le_add_left hn 1
  have hQ := hP.isMatrixFamily.mul (isMatrixFamily_wordSeries hP.contDiffOn)
  obtain ⟨Qu, hQu⟩ := hQ.exists_hasMatrixDerivAt hP.isOpen (by simp) ht u
  obtain ⟨Qv, hQv⟩ := hQ.exists_hasMatrixDerivAt hP.isOpen (by simp) ht v
  have h1 := fderiv_transportForm_sub hP.isOpen hn2 ht hP.contDiffOn hP.isMatrixFamily hPu hPv hQu
    hQv
  have h2 : ∀ {e : T} {Q' : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)},
      HasMatrixDerivAt (fun q => (P q * wordSeries (wordAt L q)).1) Q' t e → ∀ i j,
        CFT.Propagation.VanishesBelow 0 ((Q' * ((P t * wordSeries (wordAt L t))⁻¹).1) i j) :=
    fun hQ' => vanishesBelow_mul (fun i j => hQ'.vanishesBelow (b := 0) (i := i) (j := j) (by
      filter_upwards [hP.isOpen.mem_nhds ht] with q hq using mem_regularLoops_iff.1
        (hP.isFrameExpansion q hq).mul_wordSeries_mem i j)) (mem_regularLoops_iff.1
          (inv_mem (hP.isFrameExpansion _ ht).mul_wordSeries_mem))
  rw [residueForm_eq_zero (h2 hQu) (h2 hQv), sub_zero] at h1
  have h3 := hP.contDiffAt_apply hΨ ht
  have h4 : DifferentiableAt ℝ (fun s => transportForm s L (P s)) t :=
    ((contDiffOn_transportForm hP.isOpen subset_rfl le_rfl hP.contDiffOn
      (hP.isMatrixFamily.mono le_self_add subset_rfl)).contDiffAt
        (hP.isOpen.mem_nhds ht)).differentiableAt (zero_lt_one.trans_le hn).ne'
  have h5 := (((h3.of_le le_self_add).inv h0).smul (h3.fderiv_right le_rfl)).differentiableAt
    (zero_lt_one.trans_le hn).ne'
  have h6 (x y : T) : fderiv ℝ (frameForm hN Ψ L P) t x y =
      -fderiv ℝ (fun s => (Ψ s (loopOrbitVector hN K (wordAt L s)))⁻¹ •
        fderiv ℝ (fun s => Ψ s (loopOrbitVector hN K (wordAt L s))) s) t x y -
          K * fderiv ℝ (fun s => transportForm s L (P s)) t x y :=
    congrArg (fun A : T →L[ℝ] T →L[ℝ] ℂ => A x y)
      (h5.hasFDerivAt.neg.sub (h4.hasFDerivAt.const_smul (K : ℂ))).fderiv
  rw [h6, h6, fderiv_inv_smul_fderiv_comm (h3.of_le hn2) h0 u, ← h1]
  ring

end FrameForm

end FurtherProofs.LaszloSection
