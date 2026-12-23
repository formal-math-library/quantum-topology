/-
A flat connection as a configuration of two lines.
-/
import Canon.Lemmas.Gauge.SeifertFlow.Configurations.FibreTransport
import Canon.Lemmas.Gauge.SeifertFlow.Configurations.FlatCusp

/-!
# The frame of a flat connection

A flat connection of the class `(m, v)`, `v i = 2 u i + m`, has a frame over the chart in which it
does not depend on the fibre coordinate, has the fibre components `m / 2` and is near the cusps
the configuration of the lines `-(u i + m) α i` and `u i α i`: along the fibres the frame is the
transport times `exp (m φ I / 2)`, on the plane it is given near the cusps by the primitives of
the solid tori.

## Main results

* `Gauge.SeifertFlow.exists_flatFrame`: the frame.
-/

open Set Metric Filter Manifold3.SeifertBlocks
open scoped Manifold ContDiff Topology Matrix Matrix.Norms.L2Operator

open Matrix (specialUnitaryGroup)

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.SeifertFlow

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}

variable {A : Connection (𝓡 3) M (specialUnitaryGroup (Fin 2) ℂ)}
  {τ : PathTransport M (specialUnitaryGroup (Fin 2) ℂ)} {c ℓ : ℝ}
  {S : ℂ → Matrix (Fin 2) (Fin 2) ℂ}

/-- The parameters of the phases of a flat connection near a cusp. -/
def cuspPhase (α β a : Fin 3 → ℤ) (i : Fin 3) (ℓ c : ℝ) : ℝ × ℂ →L[ℝ] (Fin 2 → ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight
      (fun j => ![ℓ, -ℓ] j + (![ℓ, -ℓ] j * β i + c) * a i) +
    (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).smulRight
      fun j => (![ℓ, -ℓ] j * β i + c) * α i

/-- The values of the phases. -/
theorem cuspPhase_apply (i : Fin 3) (q : ℝ × ℂ) (j : Fin 2) :
    cuspPhase α β a i ℓ c q j =
      ![ℓ, -ℓ] j * q.1 + (![ℓ, -ℓ] j * β i + c) * ((α i : ℝ) * q.2.im + (a i : ℝ) * q.1) := by
  simp [cuspPhase]
  ring

/-- The points close to the core lie in the chart. -/
theorem torusToChart_mem (hβ : ∀ i, 1 ≤ β i) (i : Fin 3) {q : ℝ × ℂ}
    (hq : Real.exp q.2.re < 1 / 4) :
    (torusToChart α β a b i q).2 ∈ ({0, 1} : Set ℂ)ᶜ := by
  simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
  exact cusp_ne (Complex.exp_ne_zero _)
    (norm_torusCusp_lt hβ b i q.1 q.2.im le_rfl (by linarith)) i

/-- The points of a solid torus in the chart. -/
theorem torus_torusPoint (B : Manifold3.SeifertBlocks o α β a b) (hβ : ∀ i, 0 < β i) (i : Fin 3)
    {q : ℝ × ℂ} (hq : q.2.re ≤ 0) :
    B.torus i (torusPoint q) = B.chart (torusToChart α β a b i q) := by
  have := B.torus_eq_chart hβ i q.1 hq q.2.im
  rwa [Complex.re_add_im] at this

/-- The frame by transport at a cusp at which the map of the plane is given by the primitive of
the solid torus. -/
theorem transportFrame_torusToChart (B : Manifold3.SeifertBlocks o α β a b) (hβ : ∀ i, 1 ≤ β i)
    (hβ' : ∀ i, 0 < β i) (i : Fin 3) {H : ℝ × ℂ → specialUnitaryGroup (Fin 2) ℂ}
    (hpot : ∀ ⦃p q : ℝ × ℂ⦄ (P : Path p q) ⦃x y : M⦄ (Q : Path x y),
      (∀ s, Q s = B.torus i (P s)) → τ.toFun Q = (H p)⁻¹ * H q)
    (hS : ∀ L : ℂ, ‖Complex.exp L‖ < 1 / 4 → S (cusp i (Complex.exp L)) =
      star (H (-(α i : ℝ) * L.im, Complex.exp ((L.re / β i : ℝ) +
          ((a i : ℝ) * L.im : ℝ) * Complex.I)) : Matrix (Fin 2) (Fin 2) ℂ) *
        phase ![ℓ * (-(α i : ℝ) * L.im), -(ℓ * (-(α i : ℝ) * L.im))])
    {q : ℝ × ℂ} (hq : Real.exp q.2.re < 1 / 4) :
    transportFrame B hβ' τ c S (torusToChart α β a b i q) =
      star (H (torusPoint q) : Matrix (Fin 2) (Fin 2) ℂ) * phase (cuspPhase α β a i ℓ c q) := by
  have hq0 : q.2.re ≤ 0 := Real.exp_le_one_iff.1 (by linarith)
  have hdet : (α i : ℝ) * b i - β i * a i = 1 := by exact_mod_cast B.det i
  have hz := torusToChart_mem (α := α) (a := a) (b := b) hβ i hq
  set χ : ℝ := (β i : ℝ) * q.2.im + (b i : ℝ) * q.1 with hχ
  set q₀ : ℝ × ℂ := ((α i : ℝ) * χ, (q.2.re : ℂ) + ((-(a i : ℝ) * χ : ℝ) : ℂ) * Complex.I) with hq₀
  -- the arc of the fibre lifted to the solid torus
  have hseg : ∀ s : ℝ, ((1 - s) • q₀ + s • q).2.re = q.2.re ∧
      torusToChart α β a b i ((1 - s) • q₀ + s • q) =
        (s * (torusToChart α β a b i q).1, (torusToChart α β a b i q).2) := fun s => by
    have e : ((1 - s) • q₀ + s • q).2.re = q.2.re ∧
        ((1 - s) • q₀ + s • q).2.im = (1 - s) * (-(a i : ℝ) * χ) + s * q.2.im ∧
        ((1 - s) • q₀ + s • q).1 = (1 - s) * ((α i : ℝ) * χ) + s * q.1 := by
      simp [hq₀]
      ring
    refine ⟨e.1, Prod.ext ?_ ?_⟩
    · simp only [torusToChart, e.2.1, e.2.2]
      ring
    · simp only [torusToChart, torusCusp, e.1, e.2.1, e.2.2]
      rw [show (β i : ℝ) * ((1 - s) * (-(a i : ℝ) * χ) + s * q.2.im) +
        (b i : ℝ) * ((1 - s) * ((α i : ℝ) * χ) + s * q.1) = β i * q.2.im + b i * q.1 by
          linear_combination ((1 - s) * χ) * hdet + (1 - s) * hχ]
  have hT := hpot ((Path.segment q₀ q).map (f := torusPoint) (by unfold torusPoint; fun_prop))
    (fibreArc B hβ' hz (torusToChart α β a b i q).1) fun s => by
      rw [Path.map_coe, Function.comp_apply, Path.segment_apply, AffineMap.lineMap_apply_module,
        torus_torusPoint B hβ' i ((hseg s).1.trans_le hq0), (hseg s).2]
      rfl
  have hξ : ‖Complex.exp ((((β i : ℝ) * q.2.re : ℝ) : ℂ) - (χ : ℂ) * Complex.I)‖ < 1 / 4 :=
    norm_torusCusp_lt hβ b i q.1 q.2.im (by norm_num) hq
  have hb : (β i : ℝ) ≠ 0 := Int.cast_ne_zero.2 (hβ' i).ne'
  have hL := hS _ hξ
  have him : ((((β i : ℝ) * q.2.re : ℝ) : ℂ) - (χ : ℂ) * Complex.I).im = -χ ∧
      ((((β i : ℝ) * q.2.re : ℝ) : ℂ) - (χ : ℂ) * Complex.I).re = β i * q.2.re := by simp
  have hpt : torusPoint q₀ = (-(α i : ℝ) * (-χ),
      Complex.exp (((β i * q.2.re / β i : ℝ) : ℂ) + ((a i * -χ : ℝ) : ℂ) * Complex.I)) := by
    rw [mul_div_cancel_left₀ _ hb]
    simp [torusPoint, hq₀]
  rw [him.1, him.2, ← hpt] at hL
  have hS' : S (torusToChart α β a b i q).2 = _ := hL
  rw [transportFrame, dif_pos hz, hT, hS']
  simp only [Submonoid.coe_mul, star_mul, coe_inv_specialUnitaryGroup, star_star]
  rw [mul_assoc, mul_assoc, ← mul_assoc (phase _) (star _), phase_const_mul, mul_assoc,
    ← mul_assoc (H (torusPoint q₀) : Matrix (Fin 2) (Fin 2) ℂ),
    Matrix.mem_unitaryGroup_iff.1 (H _).2.1, one_mul, ← phase_add]
  congr 2
  funext j
  rw [cuspPhase_apply]
  fin_cases j <;> simp [hχ, torusToChart]
  · linear_combination (ℓ * q.1) * hdet
  · linear_combination -(ℓ * q.1) * hdet

/-- The connection in the frame by transport at such a cusp. -/
theorem transportForm_torusToChart (B : Manifold3.SeifertBlocks o α β a b) (hβ : ∀ i, 1 ≤ β i)
    (hβ' : ∀ i, 0 < β i) (hA : A.IsFlat) (hτ : IsTransport A τ)
    (hS : ContDiffOn ℝ ∞ S {0, 1}ᶜ)
    (hu : ∀ z ∈ ({0, 1} : Set ℂ)ᶜ, S z ∈ Matrix.unitaryGroup (Fin 2) ℂ) (i : Fin 3)
    {H : ℝ × ℂ → specialUnitaryGroup (Fin 2) ℂ}
    (hH : ∀ p, ContDiffAt ℝ ∞ (fun q => (H q : Matrix (Fin 2) (Fin 2) ℂ)) p ∧
      fderiv ℝ (fun q => (H q : Matrix (Fin 2) (Fin 2) ℂ)) p =
        (ContinuousLinearMap.mul ℝ _ (H p : Matrix (Fin 2) (Fin 2) ℂ)).comp
          (pullbackForm A.toFun (B.torus i) p))
    (hframe : ∀ q : ℝ × ℂ, Real.exp q.2.re < 1 / 4 →
      transportFrame B hβ' τ c S (torusToChart α β a b i q) =
        star (H (torusPoint q) : Matrix (Fin 2) (Fin 2) ℂ) * phase (cuspPhase α β a i ℓ c q))
    {q : ℝ × ℂ} (hq : Real.exp q.2.re < 1 / 4) :
    (transportForm B hβ' A τ c S (torusToChart α β a b i q)).comp
        (fderiv ℝ (torusToChart α β a b i) q) = imagDiag.comp (cuspPhase α β a i ℓ c) := by
  have hev : ∀ᶠ q' in 𝓝 q, Real.exp q'.2.re < 1 / 4 :=
    (show Continuous fun q' : ℝ × ℂ => Real.exp q'.2.re by fun_prop).continuousAt.eventually_lt
      continuousAt_const hq
  have hp := torusToChart_mem (α := α) (a := a) (b := b) hβ i hq
  have htd := (hasFDerivAt_torusPoint q).differentiableAt
  have hmd : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (B.torus i) (torusPoint q) :=
    (B.contMDiff_torus i).mdifferentiableAt (by simp)
  have hpb : (pullbackForm A.toFun B.chart (torusToChart α β a b i q)).comp
      (fderiv ℝ (torusToChart α β a b i) q) =
        pullbackForm A.toFun (B.torus i ∘ torusPoint) q := by
    rw [← pullbackForm_comp ((B.contMDiffAt_chart hβ' hp).mdifferentiableAt (by simp))
      (hasFDerivAt_torusToChart i q).differentiableAt]
    refine (pullbackForm_congr (hev.mono fun q' hq' => ?_)).symm
    exact torus_torusPoint B hβ' i (Real.exp_le_one_iff.1 (by linarith))
  have hHd : DifferentiableAt ℝ (fun q' => (H q' : Matrix (Fin 2) (Fin 2) ℂ)) (torusPoint q) :=
    (hH _).1.differentiableAt (by simp)
  have hd : fderiv ℝ (fun q' => (H (torusPoint q') : Matrix (Fin 2) (Fin 2) ℂ)) q =
      (ContinuousLinearMap.mul ℝ _ (H (torusPoint q) : Matrix (Fin 2) (Fin 2) ℂ)).comp
        (pullbackForm A.toFun (B.torus i ∘ torusPoint) q) := by
    rw [pullbackForm_comp hmd htd, ← ContinuousLinearMap.comp_assoc, ← (hH _).2]
    exact fderiv_comp q hHd htd
  have hx := (cuspPhase α β a i ℓ c).hasFDerivAt (x := q)
  have hg := ((contDiffAt_transportFrame (B := B) (c := c) hβ' hA hτ hS hu hp).differentiableAt
    (by simp)).star
  have key := gaugeForm_comp (g := fun q' => star (transportFrame B hβ' τ c S q'))
    (f := torusToChart α β a b i) (p := q) hg
    (hasFDerivAt_torusToChart i q).differentiableAt (pullbackForm A.toFun B.chart)
  have e1 := gaugeForm_star_of_primitive
    (g := transportFrame B hβ' τ c S ∘ torusToChart α β a b i)
    (G := fun q' => phase (cuspPhase α β a i ℓ c q')) hd (hHd.comp q htd)
    (Matrix.mem_unitaryGroup_iff.1 (H _).2.1)
    ((hasFDerivAt_phase _).comp q hx).differentiableAt (hev.mono fun q' hq' => hframe q' hq')
  have e2 := gaugeForm_star_phase hx.differentiableAt
  have e0 := gaugeForm_congr (g := (fun q' => star (transportFrame B hβ' τ c S q')) ∘
    torusToChart α β a b i) .rfl (D := fun q' => (pullbackForm A.toFun B.chart
      (torusToChart α β a b i q')).comp (fderiv ℝ (torusToChart α β a b i) q'))
    (D' := pullbackForm A.toFun (B.torus i ∘ torusPoint)) hpb
  rw [transportForm, ← key, e0]
  refine e1.trans (e2.trans ?_)
  rw [ContinuousLinearMap.fderiv]

/-- **The frame of a flat connection.** A flat connection of the class `(m, 2 u + m)` reads in a
frame of the lines `-(u i + m) α i`, `u i α i` as a form which does not depend on the fibre
coordinate, has the fibre components `m / 2` and is their configuration near the cusps. -/
theorem exists_flatFrame (B : Manifold3.SeifertBlocks o α β a b) (hβ : ∀ i, 1 ≤ β i)
    (hA : A.IsFlat) {m : ℕ} {u : Fin 3 → ℕ}
    (hd : B.HasFibreData A (m, fun i => 2 * u i + m)) :
    ∃ (g : ℝ × ℂ → Matrix (Fin 2) (Fin 2) ℂ)
      (D : ℝ × ℂ → ℝ × ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ),
      IsPantsFrame α β a b (fun i => ![-((u i : ℤ) + m) * α i, u i * α i]) g ∧
      ContDiffOn ℝ ∞ D (univ ×ˢ {0, 1}ᶜ) ∧
      (∀ φ z, z ∈ ({0, 1} : Set ℂ)ᶜ → D (φ, z) = D (0, z)) ∧
      (∀ p : ℝ × ℂ, p.2 ∈ ({0, 1} : Set ℂ)ᶜ → D p (1, 0) = imagDiag fun _ => (m : ℝ) / 2) ∧
      (∀ p : ℝ × ℂ, p.2 ∈ ({0, 1} : Set ℂ)ᶜ → ∀ v, star (D p v) = -D p v) ∧
      (∀ i, ∃ s : ℝ, 0 < s ∧ ∀ p : ℝ × ℂ, p.2 ∈ ({0, 1} : Set ℂ)ᶜ → cuspRadius i p.2 < s →
        D p = lineForm α β (fun i => ![-((u i : ℤ) + m) * α i, u i * α i])
          (fun _ => (m : ℝ) / 2) p) ∧
      HasReading B g D A.toFun := by
  have hβ' : ∀ i, 0 < β i := fun i => lt_of_lt_of_le one_pos (hβ i)
  obtain ⟨τ, hτ, hfib, hring⟩ := hd
  -- the primitives of the solid tori
  set ℓ : Fin 3 → ℝ := fun i => (2 * u i + m : ℕ) / (2 * β i) with hℓ
  have hv : ∀ i, ℓ i * (2 * β i) = 2 * u i + m := fun i => by
    have : (β i : ℝ) ≠ 0 := Int.cast_ne_zero.2 (hβ' i).ne'
    simp only [hℓ]
    push_cast
    field_simp
  have hcore : ∀ i, Matrix.trace (τ.toFun (B.coreLoop i) : Matrix (Fin 2) (Fin 2) ℂ) =
      (2 * Real.cos (ℓ i * (2 * Real.pi)) : ℝ) := fun i => by
    rw [B.trace_toFun_coreLoop τ i (hβ' i) (m := m) (v := 2 * u i + m) (by omega) (hfib _ _) ?_]
    · simp only [hℓ]
      field_simp
    · rw [hring i, SeifertLeadingTerm.halfTrace]
      have hc : (((β i).toNat : ℕ) : ℝ) = (β i : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (hβ' i).le
      simp [hc]
  clear_value ℓ
  choose H hH hHper hHpot using fun i => exists_corePrimitive B hA hτ i (hcore i)
  have hK : ∀ i, ∃ f : ℂ → Matrix (Fin 2) (Fin 2) ℂ, ContDiffOn ℝ ∞ f {0}ᶜ ∧
      (∀ ξ, ξ ≠ 0 → f ξ ∈ specialUnitaryGroup (Fin 2) ℂ) ∧ ∀ L : ℂ, f (Complex.exp L) =
        star (H i (-(α i : ℝ) * L.im, Complex.exp ((L.re / β i : ℝ) +
            ((a i : ℝ) * L.im : ℝ) * Complex.I)) : Matrix (Fin 2) (Fin 2) ℂ) *
          phase ![ℓ i * (-(α i : ℝ) * L.im), -(ℓ i * (-(α i : ℝ) * L.im))] := fun i => by
    refine exists_cuspMap (α := α i) (β := β i) (a := a i) (K := fun q : ℝ × ℂ =>
      star (H i q : Matrix (Fin 2) (Fin 2) ℂ) * phase ![ℓ i * q.1, -(ℓ i * q.1)])
      (contDiff_iff_contDiffAt.2 fun q => ((starL' ℝ : Matrix (Fin 2) (Fin 2) ℂ ≃L[ℝ]
        Matrix (Fin 2) (Fin 2) ℂ).contDiff.contDiffAt.comp q (hH i q).1).mul
          ((contDiff_phase.comp (contDiff_pi.2 fun j => ?_)).contDiffAt))
      (fun q => mul_mem (H i q)⁻¹.2 (phase_mem_specialUnitaryGroup _)) fun w t => ?_
    · fin_cases j
      · exact contDiff_const.mul contDiff_fst
      · exact (contDiff_const.mul contDiff_fst).neg
    · simp only [hHper i t w, star_mul, mul_assoc]
      congr 1
      rw [show ![ℓ i * (t + 2 * Real.pi), -(ℓ i * (t + 2 * Real.pi))] =
          ![ℓ i * (2 * Real.pi), -(ℓ i * (2 * Real.pi))] + ![ℓ i * t, -(ℓ i * t)] by
            funext j; fin_cases j <;> simp <;> ring,
        phase_add, ← mul_assoc, Matrix.mem_unitaryGroup_iff'.1 (phase_mem_unitaryGroup _), one_mul]
  choose f hf hfm hfe using hK
  obtain ⟨S, hS, hSm, hSf⟩ := exists_planeMap hf hfm
  have hu : ∀ z ∈ ({0, 1} : Set ℂ)ᶜ, S z ∈ Matrix.unitaryGroup (Fin 2) ℂ := fun z hz => (hSm z hz).1
  set n : Fin 3 → Fin 2 → ℤ := fun i => ![-((u i : ℤ) + m) * α i, u i * α i] with hn
  -- the lines
  have hk : ∀ i j, (![ℓ i, -ℓ i] j * β i + (m : ℝ) / 2) * α i = -(n i j : ℝ) := fun i j => by
    fin_cases j <;> simp [hn]
    · linear_combination ((α i : ℝ) / 2) * hv i
    · linear_combination -((α i : ℝ) / 2) * hv i
  have hcusp : ∀ i (q : ℝ × ℂ), Real.exp q.2.re < 1 / 4 →
      transportFrame B hβ' τ ((m : ℝ) / 2) S (torusToChart α β a b i q) =
        star (H i (torusPoint q) : Matrix (Fin 2) (Fin 2) ℂ) *
          phase (cuspPhase α β a i (ℓ i) ((m : ℝ) / 2) q) := fun i q hq =>
    transportFrame_torusToChart B hβ hβ' i (hHpot i)
      (fun L hL => (hSf i _ (Complex.exp_ne_zero L) hL).trans (hfe i L)) hq
  refine ⟨transportFrame B hβ' τ ((m : ℝ) / 2) S, transportForm B hβ' A τ ((m : ℝ) / 2) S,
    ⟨fun p hp => (contDiffAt_transportFrame hβ' hA hτ hS hu hp.2).contDiffWithinAt,
      fun φ z hz => transportFrame_periodic hβ' hA hτ hfib φ hz,
      fun φ z hz => transportFrame_mem_unitaryGroup hβ' hu hz, fun i => ?_⟩,
    contDiffOn_transportForm hβ' hA hτ hS hu,
    fun φ z hz => transportForm_invariant hβ' hA hτ hS hu φ hz,
    fun p hp => transportForm_fibre hβ' hA hτ hS hu hp,
    (transportForm_skew_and_hasReading hβ' hA hτ hS hu).1, fun i => ?_,
    (transportForm_skew_and_hasReading hβ' hA hτ hS hu).2⟩
  · set y : Fin 2 → ℝ := fun j => ![ℓ i, -ℓ i] j + (![ℓ i, -ℓ i] j * β i + (m : ℝ) / 2) * a i
    refine ⟨1 / 4, by norm_num, by norm_num, fun q =>
      star (H i q : Matrix (Fin 2) (Fin 2) ℂ) * phase fun j => y j * q.1, ?_, fun t v θ ht => ?_⟩
    · exact (contDiff_iff_contDiffAt.2 fun q => ((starL' ℝ : Matrix (Fin 2) (Fin 2) ℂ ≃L[ℝ]
        Matrix (Fin 2) (Fin 2) ℂ).contDiff.contDiffAt.comp q (hH i q).1).mul
          ((contDiff_phase.comp (contDiff_pi.2 fun j =>
            contDiff_const.mul contDiff_fst)).contDiffAt)).contDiffOn
    · have h := hcusp i (t, (v : ℂ) + (θ : ℂ) * Complex.I) (by simpa using ht)
      simp only [torusToChart, torusPoint, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add] at h
      rw [h, mul_assoc, ← phase_add]
      congr 2
      funext j
      rw [cuspPhase_apply, Pi.add_apply, ← hk i j]
      simp [y]
      ring
  · refine ⟨Real.exp (β i * Real.log (1 / 4)), Real.exp_pos _, fun p hp hps => ?_⟩
    obtain ⟨q, hq, rfl⟩ := exists_torusToChart_eq hβ B.det i (by norm_num : (0 : ℝ) < 1 / 4)
      hp hps
    refine ContinuousLinearMap.ext fun v => ?_
    obtain ⟨w, rfl⟩ := surjective_fderiv_torusToChart hβ B.det i (p := q) (by linarith) v
    have e1 := DFunLike.congr_fun (transportForm_torusToChart (c := (m : ℝ) / 2) (ℓ := ℓ i) B hβ
      hβ' hA hτ hS hu i (hH i) (hcusp i) hq) w
    have e2 := DFunLike.congr_fun (lineForm_torusToChart (α := α) (a := a) (b := b) (n := n)
      (c := fun _ => (m : ℝ) / 2) hβ i (p := q) (by linarith)) w
    simp only [ContinuousLinearMap.comp_apply] at e1 e2
    rw [e1, e2]
    congr 1
    funext j
    have hb : (β i : ℝ) ≠ 0 := Int.cast_ne_zero.2 (hβ' i).ne'
    have hdet : (α i : ℝ) * b i - β i * a i = 1 := by exact_mod_cast B.det i
    have hj := hk i j
    rw [cuspPhase_apply]
    simp only [ContinuousLinearMap.smulRight_apply, _root_.sub_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', Complex.imCLM_apply,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination 2 * (w.2.im * β i + w.1 * b i) * hj -
      2 * w.1 * ![ℓ i, -ℓ i] j * β i * hdet

end Gauge.SeifertFlow

end
