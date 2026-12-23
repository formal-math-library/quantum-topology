/-
The spectral flow of a flat connection modulo four from the flows of the segments of the chain.
-/
import Canon.Lemmas.Gauge.SeifertFlow.Chain
import Canon.Lemmas.Gauge.SeifertFlow.Configurations.Configuration
import Canon.Lemmas.Gauge.SeifertFlow.MatrixDouble

/-!
# The value modulo four

Let the form `a` of a flat connection read, in a frame of the lines `(u + m, -u)`, as a form
constant along the fibre with fibre components `m / 2` which is a configuration near the cusps.
With `c = (2 m - 1) / 4` the defect of `a` is followed from the scalar form `c` along slides and
exchanges to `a - η / 4`. Changes of horizontal parts cost nothing, a slide costs twice the sum of
its steps, and the last segment to `(a, a)` costs two if the Euler number is positive. So the flow
is congruent modulo four to the sign term plus two floors at each exceptional fibre.

Here these costs are hypotheses, holding near the limit of the stretching.

## Main definitions and results

* `Gauge.SeifertFlow.IsFibreConstant`: forms that read as constant along the fibre.
* `Gauge.SeifertFlow.SegmentFlows`: the costs of the segments.
* `Gauge.SeifertFlow.SegmentFlows.modEq_four`: the value.
-/

open Set Metric Filter Manifold3.SeifertBlocks
open scoped Manifold ContDiff Quaternion Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.SeifertFlow

variable {α β a b : Fin 3 → ℤ}

/-- A form on the chart which is constant along the fibre, has the fibre components `c` and is the
configuration of the lines `n` near the cusps. -/
structure IsFibreConstant (α β : Fin 3 → ℤ) (n : Fin 3 → Fin 2 → ℤ) (c : Fin 2 → ℝ)
    (D : ℝ × ℂ → ℝ × ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ) : Prop where
  /-- The form is smooth on the chart. -/
  contDiffOn : ContDiffOn ℝ ∞ D (univ ×ˢ {0, 1}ᶜ)
  /-- The form does not depend on the fibre coordinate. -/
  invariant : ∀ φ ψ z, z ∈ ({0, 1} : Set ℂ)ᶜ → D (φ, z) = D (ψ, z)
  /-- The values are skew-Hermitian. -/
  skew : ∀ p : ℝ × ℂ, p.2 ∈ ({0, 1} : Set ℂ)ᶜ → ∀ v, star (D p v) = -D p v
  /-- The fibre components are `c`. -/
  fibre : ∀ p : ℝ × ℂ, p.2 ∈ ({0, 1} : Set ℂ)ᶜ → D p (1, 0) = imagDiag c
  /-- Near the cusps it is the configuration. -/
  nearCusp : ∀ i, ∃ s : ℝ, 0 < s ∧ ∀ p : ℝ × ℂ, p.2 ∈ ({0, 1} : Set ℂ)ᶜ →
    cuspRadius i p.2 < s → D p = lineForm α β n c p

/-- A configuration is constant along the fibre. -/
theorem isFibreConstant_lineForm (n : Fin 3 → Fin 2 → ℤ) (c : Fin 2 → ℝ) :
    IsFibreConstant α β n c (lineForm α β n c) where
  contDiffOn := contDiffOn_lineForm
  invariant φ ψ z _ := lineForm_periodic n c φ ψ z
  skew p _ := star_lineForm p
  fibre p _ := lineForm_fibre p
  nearCusp _ := ⟨1, one_pos, fun _ _ _ => rfl⟩

/-- Adding the scalar configuration of the trivial lines adds to the fibre components. -/
theorem IsFibreConstant.add_scalar {n : Fin 3 → Fin 2 → ℤ} {c : Fin 2 → ℝ}
    {D : ℝ × ℂ → ℝ × ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ} (h : IsFibreConstant α β n c D) (d : ℝ) :
    IsFibreConstant α β n (c + fun _ => d) (D + lineForm α β 0 fun _ => d) where
  contDiffOn := h.contDiffOn.add contDiffOn_lineForm
  invariant φ ψ z hz := by
    simp only [Pi.add_apply, h.invariant φ ψ z hz, lineForm_periodic 0 _ φ ψ z]
  skew p hp v := by
    rw [Pi.add_apply, _root_.add_apply, star_add, h.skew p hp v, star_lineForm, neg_add]
  fibre p hp := by
    rw [Pi.add_apply, _root_.add_apply, h.fibre p hp, lineForm_fibre, ← map_add]
  nearCusp i := by
    obtain ⟨s, hs, hD⟩ := h.nearCusp i
    refine ⟨s, hs, fun p hp hps => ContinuousLinearMap.ext fun v => ?_⟩
    rw [Pi.add_apply, _root_.add_apply, hD p hp hps, lineForm_add]
    congr 1
    rw [lineForm_apply]
    congr 1
    funext j
    simp [connectionForm]
    ring

/-- A unitary map of the plane which is a constant permutation near every cusp takes a
configuration with scalar fibre components to a form constant along the fibre. -/
theorem isFibreConstant_exchange {n : Fin 3 → Fin 2 → ℤ} (c : ℝ)
    {T : ℂ → Matrix (Fin 2) (Fin 2) ℂ} (hT : ContDiffOn ℝ ∞ T {0, 1}ᶜ)
    (hTu : ∀ z ∈ ({0, 1} : Set ℂ)ᶜ, T z ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    {σ : Fin 3 → Equiv.Perm (Fin 2)}
    (hTσ : ∀ i, ∃ r : ℝ, 0 < r ∧ ∀ ξ, ξ ≠ 0 → ‖ξ‖ < r → T (cusp i ξ) = (σ i).permMatrix ℂ) :
    IsFibreConstant α β (fun i => n i ∘ (σ i).symm) (fun _ => c)
      (gaugeForm (fun p : ℝ × ℂ => star (T p.2)) (lineForm α β n fun _ => c)) := by
  have hP : IsOpen ((univ : Set ℝ) ×ˢ ({0, 1} : Set ℂ)ᶜ) :=
    isOpen_univ.prod (((finite_singleton _).insert _).isClosed.isOpen_compl)
  have hTs : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => star (T p.2)) (univ ×ˢ {0, 1}ᶜ) :=
    (starL' ℝ : Matrix (Fin 2) (Fin 2) ℂ ≃L[ℝ] Matrix (Fin 2) (Fin 2) ℂ).contDiff.comp_contDiffOn
      (hT.comp contDiff_snd.contDiffOn fun _ hp => hp.2)
  have hd : ∀ p : ℝ × ℂ, p.2 ∈ ({0, 1} : Set ℂ)ᶜ →
      DifferentiableAt ℝ (fun q : ℝ × ℂ => star (T q.2)) p := fun p hp =>
    (hTs.contDiffAt (hP.mem_nhds ⟨mem_univ _, hp⟩)).differentiableAt (by simp)
  have he : ∀ p : ℝ × ℂ, p.2 ∈ ({0, 1} : Set ℂ)ᶜ →
      fderiv ℝ (fun q : ℝ × ℂ => star (T q.2)) p =
        (fderiv ℝ (fun y => star (T y)) p.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ) := fun p hp => by
    have hTz : DifferentiableAt ℝ (fun y => star (T y)) p.2 :=
      ((hT.contDiffAt ((((finite_singleton _).insert _).isClosed.isOpen_compl).mem_nhds
        hp)).differentiableAt (by simp)).star
    exact HasFDerivAt.fderiv (hTz.hasFDerivAt.comp p (hasFDerivAt_snd (p := p)) :)
  refine ⟨contDiffOn_gaugeForm hP hTs contDiffOn_lineForm, fun φ ψ z hz => ?_,
    fun p hp v => star_gaugeForm (hd p hp) ?_ v (star_lineForm p v), fun p hp => ?_,
    fun i => ?_⟩
  · refine ContinuousLinearMap.ext fun v => ?_
    simp only [gaugeForm_apply, he _ (show ((φ, z) : ℝ × ℂ).2 ∈ _ from hz),
      he _ (show ((ψ, z) : ℝ × ℂ).2 ∈ _ from hz), lineForm_periodic _ _ φ ψ z]
  · filter_upwards [hP.mem_nhds (mk_mem_prod (mem_univ p.1) hp)] with q hq
    rw [star_star]
    exact Matrix.mem_unitaryGroup_iff'.1 (hTu _ hq.2)
  · rw [gaugeForm_apply, he p hp, lineForm_fibre]
    have hs : imagDiag (fun _ : Fin 2 => c) = ((c : ℂ) * Complex.I) • 1 := by
      rw [imagDiag_apply, Matrix.smul_one_eq_diagonal]
    rw [hs]
    simp [Matrix.mem_unitaryGroup_iff'.1 (hTu _ hp)]
  · obtain ⟨r, hr, hTr⟩ := hTσ i
    refine ⟨min r 1, lt_min hr one_pos, fun p hp hpr => ?_⟩
    have hev : (fun q : ℝ × ℂ => T q.2) =ᶠ[nhds p] fun _ =>
        (σ i).permMatrix ℂ := by
      have hp' : p.2 ≠ 0 ∧ p.2 ≠ 1 := by simpa using hp
      filter_upwards [((contDiffAt_cuspRadius hp'.1 hp'.2 i).continuousAt.comp
        continuous_snd.continuousAt).eventually_lt continuousAt_const hpr,
        hP.mem_nhds (mk_mem_prod (mem_univ p.1) hp)] with q hq hqP
      have hq' : q.2 ≠ 0 ∧ q.2 ≠ 1 := by simpa using hqP.2
      have hξ : cusp i (cuspCoord i q.2) = q.2 := by
        fin_cases i <;> simp [cusp, cuspCoord]
      rw [← hξ]
      exact hTr _ (contDiffAt_cuspCoord i hq'.1 hq'.2).2
        (by rw [norm_cuspCoord]; exact hq.trans_le (min_le_left _ _))
    rw [gaugeForm_star_permMatrix _ hev rfl]
    refine ContinuousLinearMap.ext fun v => ?_
    have hp' : p.2 ≠ 0 ∧ p.2 ≠ 1 := by simpa using hp
    simp only [lineForm_apply, connectionForm, sum_apply, _root_.smul_apply, Function.comp_apply]
    congr 1
    funext j
    congr 1
    refine Finset.sum_congr rfl fun i' _ => ?_
    rcases eq_or_ne i' i with rfl | hi
    · rfl
    · simp [cuspWeight_eq_zero_of_ne hp'.1 (hpr.trans_le (min_le_right _ _)) hi]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {X : Type*} {S : X → Type*} [∀ x, NormedAddCommGroup (S x)] [∀ x, InnerProductSpace ℝ (S x)]
  {g : X → Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}

/-- The flows of the segments of the chain of the form `A` near the limit of `l`. -/
structure SegmentFlows (B : Manifold3.SeifertBlocks o α β a b) (l : Filter X)
    (R : ∀ x, RegularRealisation MatrixValues (g x) o (S x)) (A : skewHermitianForms (𝓡 3) M)
    (u : Fin 3 → ℕ) (m : ℕ) : Prop where
  /-- Changing horizontal parts at fibre components `(2 m - 1) / 4` costs nothing. -/
  horizontal : ∀ (k : Fin 3 → ℤ × ℤ) (G : ℝ × ℂ → Matrix (Fin 2) (Fin 2) ℂ)
      (D D' : ℝ × ℂ → ℝ × ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ) (f f' : skewHermitianForms (𝓡 3) M),
      IsPantsFrame α β a b (lineInt α k) G →
      IsFibreConstant α β (lineInt α k) (fun _ => (2 * (m : ℝ) - 1) / 4) D →
      IsFibreConstant α β (lineInt α k) (fun _ => (2 * (m : ℝ) - 1) / 4) D' →
      HasReading B G D f.1 → HasReading B G D' f'.1 →
      ∀ᶠ x in l, (R x).family.flow (matrixPair (𝓡 3) M (A, f)) (matrixPair (𝓡 3) M (A, f')) = 0 ∧
        (R x).family.flow (matrixPair (𝓡 3) M (0, f)) (matrixPair (𝓡 3) M (0, f')) = 0
  /-- A slide costs twice the sum of the steps. -/
  slide : ∀ (k : Fin 3 → ℤ × ℤ) (G : ℝ × ℂ → Matrix (Fin 2) (Fin 2) ℂ)
      (f f' : skewHermitianForms (𝓡 3) M), IsPantsFrame α β a b (lineInt α k) G →
      HasReading B G (lineForm α β (lineInt α k) fun _ => (2 * (m : ℝ) - 1) / 4) f.1 →
      HasReading B G (lineForm α β (lineInt α k)
        ((fun _ => (2 * (m : ℝ) - 1) / 4) - ![1, 0])) f'.1 →
      ∀ᶠ x in l, matrixDefect (R x) A f' - matrixDefect (R x) A f =
        2 * ∑ i, slideStep (β i) (-α i) (u i) m (k i).1
  /-- The segment to the end. -/
  ending : ∀ s : skewHermitianForms (𝓡 3) M,
      HasReading B (fun _ => 1) (lineForm α β 0 fun _ => -1 / 4) s.1 →
      ∀ᶠ x in l, (R x).family.flow (matrixPair (𝓡 3) M (A, A + s))
        (matrixPair (𝓡 3) M (A, A)) = if 0 < ∑ i, -(α i : ℚ) / β i then 2 else 0
  /-- The short segments at fibre components `1 / 2`. -/
  short : m = 1 → ∀ (c : ℝ), |c| < 1 / 2 → ∀ s : skewHermitianForms (𝓡 3) M,
      HasReading B (fun _ => 1) (lineForm α β 0 fun _ => c) s.1 →
      ∀ᶠ x in l, (R x).family.flow (matrixPair (𝓡 3) M (A, 0)) (matrixPair (𝓡 3) M (A, s)) = 0

variable {B : Manifold3.SeifertBlocks o α β a b}

/-- In any frame a scalar configuration of the trivial lines reads alike. -/
theorem HasReading.add_scalar {G : ℝ × ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {n : Fin 3 → Fin 2 → ℤ} (hG : IsPantsFrame α β a b n G)
    {D : ℝ × ℂ → ℝ × ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ} {A s : skewHermitianForms (𝓡 3) M} {d : ℝ}
    (hA : HasReading B G D A.1) (hs : HasReading B (fun _ => 1) (lineForm α β 0 fun _ => d) s.1) :
    HasReading B G (D + lineForm α β 0 fun _ => d) (A + s).1 := fun p hp v => by
  rw [Submodule.coe_add, Pi.add_apply, ContinuousAlternatingMap.add_apply, hA p hp v, hs p hp v]
  simp only [gaugeForm_apply, Pi.add_apply, _root_.add_apply, lineForm_zero_const, fderiv_fun_const,
    Pi.zero_apply, _root_.zero_apply, sub_zero, star_one, mul_one, mul_add,
    add_mul, smul_mul_assoc, mul_smul_comm,
    Matrix.mem_unitaryGroup_iff.1 (hG.mem_unitaryGroup p.1 p.2 hp)]
  abel

variable {R : ∀ x, RegularRealisation MatrixValues (g x) o (S x)} {l : Filter X}
  {A : skewHermitianForms (𝓡 3) M} {u : Fin 3 → ℕ} {m : ℕ}

/-- The defect of a configuration does not depend on the form. -/
theorem IsConfiguration.matrixDefect_eq (hβ : ∀ i, 1 ≤ β i) {k : Fin 3 → ℤ × ℤ} {c : Fin 2 → ℝ}
    {f f' : skewHermitianForms (𝓡 3) M} (hb : IsConfiguration B k c f)
    (hb' : IsConfiguration B k c f') (x : X) :
    matrixDefect (R x) A f' = matrixDefect (R x) A f := by
  obtain ⟨v, w, hv, hw, hvw, hwv, h⟩ := hb.exists_gauge hβ hb'
  exact matrixDefect_eq_of_isMatrixGauge (R x) hv hw hvw hwv A h

namespace SegmentFlows

variable (hF : SegmentFlows B l R A u m) (hβ : ∀ i, 1 ≤ β i)
include hF hβ

/-- Forms that are constant along the fibre have the defect of their configuration. -/
theorem eventually_matrixDefect_eq {k : Fin 3 → ℤ × ℤ} {G : ℝ × ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {D : ℝ × ℂ → ℝ × ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ} {f f' : skewHermitianForms (𝓡 3) M}
    (hb : IsConfiguration B k (fun _ => (2 * (m : ℝ) - 1) / 4) f)
    (hG : IsPantsFrame α β a b (lineInt α k) G)
    (hD : IsFibreConstant α β (lineInt α k) (fun _ => (2 * (m : ℝ) - 1) / 4) D)
    (hb' : HasReading B G D f'.1) :
    ∀ᶠ x in l, matrixDefect (R x) A f' = matrixDefect (R x) A f := by
  obtain ⟨f₁, hb₁⟩ := exists_hasReading_lineForm (B := B) hβ hG
    fun _ => (2 * (m : ℝ) - 1) / 4
  filter_upwards [hF.horizontal k G _ D f₁ f' hG (isFibreConstant_lineForm _ _) hD
    hb₁ hb'] with x hx
  have h := matrixDefect_sub (R x) A f₁ f'
  rw [hx.1, hx.2, sub_self, sub_eq_zero] at h
  rw [h]
  exact hb.matrixDefect_eq hβ ⟨G, hG, hb₁⟩ x

/-- An exchange at one cusp keeps the defect. -/
theorem eventually_swap {cfg : (Fin 3 → ℤ × ℤ) → skewHermitianForms (𝓡 3) M}
    (hcfg : ∀ k, HasFrame α β a b k →
      IsConfiguration B k (fun _ => (2 * (m : ℝ) - 1) / 4) (cfg k))
    (k : Fin 3 → ℤ × ℤ) (i₀ : Fin 3) (hk : HasFrame α β a b k) :
    ∀ᶠ x in l, matrixDefect (R x) A (cfg (Function.update k i₀ (k i₀).swap)) =
      matrixDefect (R x) A (cfg k) := by
  obtain ⟨G, hG, hread⟩ := hcfg k hk
  obtain ⟨T, hT, hTu, hTσ⟩ := exists_exchange i₀
  have hG₁ := hG.mul_plane hβ hT hTu _ hTσ
  have hD := isFibreConstant_exchange (α := α) (β := β) (n := lineInt α k)
    ((2 * (m : ℝ) - 1) / 4) hT hTu hTσ
  rw [← lineInt_update_swap] at hG₁ hD
  exact (hF.eventually_matrixDefect_eq hβ (hcfg _ ((hasFrame_update_swap_iff hβ k i₀).mpr hk)) hG₁
    hD (hread.mul_plane hG hT hTu)).mono fun x hx => hx.symm

/-- A slide costs twice the sum of the steps. -/
theorem eventually_slide {cfg : (Fin 3 → ℤ × ℤ) → skewHermitianForms (𝓡 3) M}
    (hcfg : ∀ k, HasFrame α β a b k →
      IsConfiguration B k (fun _ => (2 * (m : ℝ) - 1) / 4) (cfg k))
    (k : Fin 3 → ℤ × ℤ) (hk : HasFrame α β a b k) :
    ∀ᶠ x in l, matrixDefect (R x) A (cfg fun i => ((k i).1 + 1, (k i).2)) =
      matrixDefect (R x) A (cfg k) + 2 * ∑ i, slideStep (β i) (-α i) (u i) m (k i).1 := by
  obtain ⟨G, hG, hread⟩ := hcfg k hk
  obtain ⟨f, hf⟩ := exists_hasReading_lineForm (B := B) hβ hG
    ((fun _ => (2 * (m : ℝ) - 1) / 4) - ![1, 0])
  have hsh := IsConfiguration.shift (k := k) ⟨G, hG, hf⟩
  rw [sub_add_cancel] at hsh
  filter_upwards [hF.slide k G _ f hG hread hf] with x hx
  rw [hsh.matrixDefect_eq hβ (hcfg _ ((hasFrame_add_one_iff k).mpr hk)) x]
  linarith

/-- **The value.** Twice the flow to `A` is congruent to the sign of the Euler number and the
floors at the fibres, so the flow itself is congruent to them modulo four. -/
theorem modEq_four {C : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ)}
    {S' S'' : X → Type*} [∀ x, NormedAddCommGroup (S' x)] [∀ x, InnerProductSpace ℝ (S' x)]
    [∀ x, NormedAddCommGroup (S'' x)] [∀ x, InnerProductSpace ℝ (S'' x)]
    (R' : ∀ x, RegularRealisation ℍ[ℝ] (g x) o (S' x))
    (R₁ : ∀ x, RegularRealisation ℝ (g x) o (S'' x)) (hC : A = connectionMatrixForm C)
    (hm : m ≤ 1) (hv : ∀ i, ¬ β i ∣ (2 * u i + m : ℤ))
    {G : ℝ × ℂ → Matrix (Fin 2) (Fin 2) ℂ} {D : ℝ × ℂ → ℝ × ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ}
    (hG : IsPantsFrame α β a b (lineInt α fun i => ((u i : ℤ) + m, -(u i : ℤ))) G)
    (hD : IsFibreConstant α β (lineInt α fun i => ((u i : ℤ) + m, -(u i : ℤ)))
      (fun _ => (m : ℝ) / 2) D)
    (hA : HasReading B G D A.1) :
    ∀ᶠ x in l, ∀ n : ℤ, SpectralFlow.IsSpectralFlow
      (fun t : ℝ => IsSpectralFlow.oddSignatureOperator (t • C) (g x) o) 0 1 n →
      n ≡ (if 0 < ∑ i, -(α i : ℚ) / β i then 1 else 0) +
        ∑ i, (1 + 2 * (m : ℤ) +
          2 * ((2 * u i + m) * -α i / β i + (2 * u i + m - 1) / β i)) [ZMOD 4] := by
  set c : ℝ := (2 * (m : ℝ) - 1) / 4 with hc
  have hβ0 : ∀ i, 0 < β i := fun i => lt_of_lt_of_le one_pos (hβ i)
  -- the configurations and their defects
  have hex : ∀ k : Fin 3 → ℤ × ℤ, ∃ f : skewHermitianForms (𝓡 3) M,
      HasFrame α β a b k → IsConfiguration B k (fun _ => c) f := fun k => by
    by_cases hk : HasFrame α β a b k
    · obtain ⟨f, hf⟩ := hk.exists_isConfiguration (B := B) hβ fun _ => c
      exact ⟨f, fun _ => hf⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose cfg hcfg using hex
  obtain ⟨-, hchain⟩ := chain_sub_modEq β (fun i => -α i) hβ0
    (fun i => ⟨-(a i), -(b i), by linarith [B.det i]⟩) u m hv l (HasFrame α β a b) hasFrame_zero
    (hasFrame_update_swap_iff hβ) hasFrame_add_one_iff
    (fun k x => matrixDefect (R x) A (cfg k))
    (fun k i₀ => hF.eventually_swap hβ hcfg k i₀)
    (fun k => hF.eventually_slide hβ hcfg k)
  -- the two ends
  obtain ⟨s, hs, hsr, hsc⟩ := exists_scalarForm (B := B) hβ c
  obtain ⟨s', hs', hsr', -⟩ := exists_scalarForm (B := B) hβ (-1 / 4)
  set k₁ : Fin 3 → ℤ × ℤ := fun i => ((u i : ℤ) + m, -(u i : ℤ))
  have hend : ∀ᶠ x in l, matrixDefect (R x) A (A + s') = matrixDefect (R x) A (cfg k₁) := by
    refine hF.eventually_matrixDefect_eq hβ (hcfg k₁ ⟨G, hG⟩) hG ?_ (hA.add_scalar hG hsr')
    have h := hD.add_scalar (-1 / 4)
    convert h using 1
    funext j
    simp only [Pi.add_apply]
    ring
  have hstart : ∀ x, matrixDefect (R x) A s = matrixDefect (R x) A (cfg 0) := fun x =>
    (hcfg 0 hasFrame_zero).matrixDefect_eq hβ hsc x
  have hquat : IsQuaternionicForm A.1 := hC ▸ isQuaternionicForm_connectionMatrixForm C
  have hshort : ∀ᶠ x in l, (8 : ℤ) ∣ matrixDefect (R x) A A -
      ((R x).family.flow (matrixPair (𝓡 3) M (A, A + s')) (matrixPair (𝓡 3) M (A, A)) +
        (matrixDefect (R x) A (A + s') - matrixDefect (R x) A s)) := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl
    · have he : s = s' := Subtype.ext <| by
        refine HasReading.unique hβ hsr (g := fun _ => 1) ?_ s.2.1 s'.2.1
        convert hsr' using 3
        norm_num
      subst he
      exact Eventually.of_forall fun x => eight_dvd_matrixDefect_sub_ends_self (R x) hquat hs
    · filter_upwards [hF.short rfl c (by rw [hc]; norm_num) s hsr,
        hF.short rfl (-1 / 4) (by norm_num) s' hsr'] with x h1 h2
      have h := eight_dvd_matrixDefect_sub_ends (R x) hquat hs hs'
      rwa [h1, h2, add_zero, add_zero] at h
  filter_upwards [hchain, hend, hF.ending s' hsr', hshort] with x hx hxend hxe hxs n hn
  have h2 := eight_dvd_two_mul_sub_matrixDefect (R x) (R' x) (R₁ x) C hn
  rw [← hC] at h2
  rw [hxe, hxend, hstart x] at hxs
  rw [Int.modEq_iff_dvd] at hx ⊢
  split_ifs at hxs ⊢ <;> omega

end SegmentFlows

end Gauge.SeifertFlow

end
