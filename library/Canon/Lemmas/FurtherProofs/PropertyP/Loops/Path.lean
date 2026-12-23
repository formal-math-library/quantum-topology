/-
Transport round closed paths.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Symmetry
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.TransportDependence
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.TransportFamily

/-!
# Transport round closed paths

For a function of period one the transport over a period depends on the time at which it begins by
a conjugation.  The average over this time of the first variation, paired with a second variation
of the function, is symmetric in the two variations, as the first variation is the gradient of the
real part of the transport over a period.

## Main results

* `FurtherProofs.PropertyP.IsImaginaryPath.transport_comp_add_one`: the transport over a period.
* `FurtherProofs.PropertyP.IsImaginaryPath.integral_inner_transportDeriv_sub`: the symmetry.
* `FurtherProofs.PropertyP.contMDiffAt_transport`,
  `FurtherProofs.PropertyP.contMDiffAt_transportDeriv`: smoothness in parameters on a manifold.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Manifold MeasureTheory Filter Function

noncomputable section

namespace FurtherProofs.PropertyP

namespace IsImaginaryPath

variable {a b c : ℝ → ℍ[ℝ]}

theorem comp_add (hb : IsImaginaryPath b) (s : ℝ) : IsImaginaryPath fun r => b (s + r) :=
  ⟨hb.continuous.comp (continuous_const.add continuous_id), fun _ => hb.re _⟩

/-- The transport that begins at the time `s`. -/
theorem transport_comp_add (hb : IsImaginaryPath b) (s r : ℝ) :
    transport (fun r => b (s + r)) r = transport b (s + r) * star (transport b s) := by
  have h := (hb.comp_add s).eq_transport_mul (u := fun r => transport b (s + r))
    (fun r => (hasDerivAt_transport hb.continuous (s + r)).comp_const_add s r) r
  simp only [add_zero] at h
  rw [h, mul_assoc, hb.transport_mul_star, mul_one]

theorem transport_add_one (hb : IsImaginaryPath b) (hp : Periodic b 1) (s : ℝ) :
    transport b (s + 1) = transport b s * transport b 1 := by
  have h := hb.eq_transport_mul (u := fun r => transport b (r + 1)) (fun r => by
    have h1 := (hasDerivAt_transport hb.continuous (r + 1)).comp_add_const r 1
    rwa [hp r] at h1) s
  simpa using h

/-- **The transport over a period** that begins at the time `s`. -/
theorem transport_comp_add_one (hb : IsImaginaryPath b) (hp : Periodic b 1) (s : ℝ) :
    transport (fun r => b (s + r)) 1 = transport b s * transport b 1 * star (transport b s) := by
  rw [hb.transport_comp_add, hb.transport_add_one hp]

theorem hasDerivAt_transport_comp_add (hb : IsImaginaryPath b) (hp : Periodic b 1) (s : ℝ) :
    HasDerivAt (fun s => transport (fun r => b (s + r)) 1)
      (transport (fun r => b (s + r)) 1 * b s - b s * transport (fun r => b (s + r)) 1) s := by
  simp only [hb.transport_comp_add_one hp]
  refine (((hasDerivAt_transport hb.continuous s).mul_const _).mul
    (hb.hasDerivAt_star_transport s)).congr_deriv ?_
  noncomm_ring

/-- The transport over `n` periods. -/
theorem transport_natCast (hb : IsImaginaryPath b) (hp : Periodic b 1) (n : ℕ) :
    transport b n = transport b 1 ^ n := by
  induction n with
  | zero => simp [transport_zero hb.continuous]
  | succ n ih => rw [Nat.cast_succ, hb.transport_add_one hp, ih, pow_succ]

/-- The transport along a path of another speed. -/
theorem transport_comp_mul (hb : IsImaginaryPath b) (k r : ℝ) :
    transport (fun r => k • b (k * r)) r = transport b (k * r) := by
  have hk : IsImaginaryPath fun r => k • b (k * r) :=
    ⟨(hb.continuous.comp (continuous_const.mul continuous_id)).const_smul k, fun s => by
      simp [hb.re]⟩
  have h := hk.eq_transport_mul (u := fun r => transport b (k * r)) (fun r => by
    have h1 := (hasDerivAt_transport hb.continuous (k * r)).scomp r
      ((hasDerivAt_id r).const_mul k)
    refine h1.congr_deriv ?_
    simp) r
  rw [mul_zero, transport_zero hb.continuous, mul_one] at h
  exact h.symm

/-- The transport of a conjugate. -/
theorem transport_conj (hb : IsImaginaryPath b) {u : ℍ[ℝ]} (hu : u ≠ 0) (s : ℝ) :
    transport (fun s => u * b s * u⁻¹) s = u * transport b s * u⁻¹ := by
  have hb' : IsImaginaryPath fun s => u * b s * u⁻¹ :=
    ⟨(continuous_const.mul hb.continuous).mul continuous_const, fun s => by
      rw [mul_assoc, re_mul_comm, mul_assoc, inv_mul_cancel₀ hu, mul_one, hb.re]⟩
  have h := hb'.eq_transport_mul (u := fun s => u * transport b s * u⁻¹) (fun s => by
    refine (((hasDerivAt_transport hb.continuous s).const_mul u).mul_const u⁻¹).congr_deriv ?_
    have h1 : u⁻¹ * (u * transport b s * u⁻¹) = transport b s * u⁻¹ := by
      rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hu, one_mul]
    rw [mul_assoc (u * b s), h1]
    noncomm_ring) s
  rw [transport_zero hb.continuous, mul_one, mul_inv_cancel₀ hu, mul_one] at h
  exact h.symm

/-- The first variation of the transport of a conjugate. -/
theorem transportDeriv_conj (hb : IsImaginaryPath b) (ha : IsImaginaryPath a) {u : ℍ[ℝ]}
    (hu : u ≠ 0) : transportDeriv (fun s => u * b s * u⁻¹) (fun s => u * a s * u⁻¹) =
      u * transportDeriv b a * u⁻¹ := by
  have hc : ∀ {a : ℝ → ℍ[ℝ]}, IsImaginaryPath a → IsImaginaryPath fun s => u * a s * u⁻¹ :=
    fun ha => ⟨(continuous_const.mul ha.continuous).mul continuous_const, fun s => by
      rw [mul_assoc, re_mul_comm, mul_assoc, inv_mul_cancel₀ hu, mul_one, ha.re]⟩
  refine ((hc hb).hasDerivAt_transport_add_smul (hc ha)).unique ?_
  have h : ∀ r : ℝ, transport ((fun s => u * b s * u⁻¹) + r • fun s => u * a s * u⁻¹) 1 =
      u * transport (b + r • a) 1 * u⁻¹ := fun r => by
    rw [← (hb.add (ha.smul r)).transport_conj hu]
    refine congrArg (transport · 1) (funext fun s => ?_)
    simp only [Pi.add_apply, Pi.smul_apply, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  simp only [h]
  exact ((hb.hasDerivAt_transport_add_smul ha).const_mul u).mul_const u⁻¹

theorem dressed_add_one (hb : IsImaginaryPath b) (hp : Periodic b 1) (ha : Periodic a 1) (s : ℝ) :
    dressed b a (s + 1) = star (transport b 1) * dressed b a s * transport b 1 := by
  rw [dressed, dressed, hb.transport_add_one hp, ha s, star_mul]
  simp only [mul_assoc]

/-- The integral of the dressed function, from zero on. -/
private theorem integral_dressed_add_one (hb : IsImaginaryPath b) (hp : Periodic b 1)
    (ha : IsImaginaryPath a) (hpa : Periodic a 1) (s : ℝ) :
    ∫ r in (0 : ℝ)..(s + 1), dressed b a r = (∫ r in (0 : ℝ)..1, dressed b a r) +
      star (transport b 1) * (∫ r in (0 : ℝ)..s, dressed b a r) * transport b 1 := by
  have hc := (hb.dress ha).continuous
  have h1 := intervalIntegral.integral_comp_add_right (a := 0) (b := s) (dressed b a) 1
  rw [zero_add] at h1
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 1)
    (hc.intervalIntegrable 1 (s + 1)), ← h1]
  simp only [hb.dressed_add_one hp hpa]
  exact congrArg _ ((ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (star (transport b 1))
    (transport b 1)).intervalIntegral_comp_comm (hc.intervalIntegrable 0 s))

/-- The first variation of the transport over the period that begins at the time `s`. -/
private theorem transportDeriv_comp_add (hb : IsImaginaryPath b) (hp : Periodic b 1)
    (ha : IsImaginaryPath a) (hpa : Periodic a 1) (s : ℝ) :
    transportDeriv (fun r => b (s + r)) (fun r => a (s + r)) = -(transport b s *
      (transport b 1 * (∫ r in (0 : ℝ)..1, dressed b a r) +
        (∫ r in (0 : ℝ)..s, dressed b a r) * transport b 1 -
          transport b 1 * ∫ r in (0 : ℝ)..s, dressed b a r) * star (transport b s)) := by
  have hc := (hb.dress ha).continuous
  have h1 : dressed (fun r => b (s + r)) (fun r => a (s + r)) = fun r =>
      transport b s * dressed b a (s + r) * star (transport b s) := funext fun r => by
    rw [dressed, dressed, hb.transport_comp_add, star_mul, star_star]
    simp only [mul_assoc]
  have h2 := intervalIntegral.integral_comp_add_left (a := 0) (b := 1) (dressed b a) s
  rw [add_zero, ← intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable 0 (s + 1))
    (hc.intervalIntegrable 0 s), hb.integral_dressed_add_one hp ha hpa] at h2
  have hs : Continuous fun r => dressed b a (s + r) := hc.comp (continuous_const.add continuous_id)
  have h3 := (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (transport b s)
    (star (transport b s))).intervalIntegral_comp_comm (hs.intervalIntegrable (μ := volume) 0 1)
  have h4 : star (transport b s) * transport b s = 1 := hb.star_mul_transport s
  have h5 : transport b 1 * star (transport b 1) = 1 := hb.transport_mul_star 1
  rw [transportDeriv, h1, hb.transport_comp_add_one hp]
  refine congrArg _ ((congrArg _ h3).trans ?_)
  show transport b s * transport b 1 * star (transport b s) *
    (transport b s * (∫ r in (0 : ℝ)..1, dressed b a (s + r)) * star (transport b s)) = _
  rw [h2]
  set X := ∫ r in (0 : ℝ)..1, dressed b a r
  set Y := ∫ r in (0 : ℝ)..s, dressed b a r
  calc _ = transport b s * transport b 1 * (star (transport b s) * transport b s) *
        (X + star (transport b 1) * Y * transport b 1 - Y) * star (transport b s) := by
          simp only [mul_assoc]
    _ = transport b s * (transport b 1 * X + (transport b 1 * star (transport b 1)) * Y *
          transport b 1 - transport b 1 * Y) * star (transport b s) := by
          rw [h4]
          noncomm_ring
    _ = _ := by rw [h5, one_mul]

/-- **The symmetry**: the first variations of the transports over the periods that begin at all
times are the gradient of one function. -/
theorem integral_inner_transportDeriv_sub (hb : IsImaginaryPath b) (hp : Periodic b 1)
    (ha : IsImaginaryPath a) (hpa : Periodic a 1) (hc : IsImaginaryPath c) (hpc : Periodic c 1) :
    ∫ s in (0 : ℝ)..1, (⟪transportDeriv (fun r => b (s + r)) (fun r => a (s + r)), c s⟫ -
      ⟪a s, transportDeriv (fun r => b (s + r)) (fun r => c (s + r))⟫) = 0 := by
  have hac := (hb.dress ha).continuous
  have hcc := (hb.dress hc).continuous
  have hpair : ∀ {c : ℝ → ℍ[ℝ]} (s : ℝ) (X : ℍ[ℝ]), IsImaginaryPath c →
      ⟪-(transport b s * X * star (transport b s)), c s⟫ = realPart (X * dressed b c s) :=
    fun {c} s X hc => by
      have h1 : star (c s) = -c s := Quaternion.star_eq_neg.2 (hc.re s)
      rw [Quaternion.inner_def, h1, neg_mul_neg, dressed, mul_assoc, mul_assoc, re_mul_comm,
        mul_assoc, mul_assoc, realPart_apply]
  set P : ℝ → ℍ[ℝ] := fun s => ∫ r in (0 : ℝ)..s, dressed b a r with hP
  set Q : ℝ → ℍ[ℝ] := fun s => ∫ r in (0 : ℝ)..s, dressed b c r with hQ
  have hPd : ∀ s, HasDerivAt P (dressed b a s) s := fun s =>
    intervalIntegral.integral_hasDerivAt_right (hac.intervalIntegrable _ _)
      (hac.stronglyMeasurableAtFilter _ _) hac.continuousAt
  have hQd : ∀ s, HasDerivAt Q (dressed b c s) s := fun s =>
    intervalIntegral.integral_hasDerivAt_right (hcc.intervalIntegrable _ _)
      (hcc.stronglyMeasurableAtFilter _ _) hcc.continuousAt
  have hPc : Continuous P := continuous_iff_continuousAt.2 fun s => (hPd s).continuousAt
  have hQc : Continuous Q := continuous_iff_continuousAt.2 fun s => (hQd s).continuousAt
  set h := transport b 1
  set F : ℝ → ℍ[ℝ] := fun s => h * (P 1 * Q s - Q 1 * P s + Q s * P s - P s * Q s) with hF
  set F' : ℝ → ℍ[ℝ] := fun s => h * (P 1 * dressed b c s - Q 1 * dressed b a s +
    (dressed b c s * P s + Q s * dressed b a s) - (dressed b a s * Q s + P s * dressed b c s))
  have hFd : ∀ s, HasDerivAt F (F' s) s := fun s =>
    (((((hQd s).const_mul (P 1)).sub ((hPd s).const_mul (Q 1))).add ((hQd s).mul (hPd s))).sub
      ((hPd s).mul (hQd s))).const_mul h
  have hF'c : Continuous F' := by fun_prop
  have h1 : ∀ s, ⟪transportDeriv (fun r => b (s + r)) (fun r => a (s + r)), c s⟫ -
      ⟪a s, transportDeriv (fun r => b (s + r)) (fun r => c (s + r))⟫ = realPart (F' s) :=
    fun s => by
      rw [hb.transportDeriv_comp_add hp ha hpa, hb.transportDeriv_comp_add hp hc hpc,
        hpair s _ hc, real_inner_comm, hpair s _ ha]
      have hre : ∀ x y z : ℍ[ℝ], realPart (x * (y * z)) = realPart (y * (z * x)) := fun x y z => by
        rw [realPart_apply, realPart_apply, re_mul_comm, mul_assoc]
      simp only [F', sub_mul, add_mul, mul_sub, mul_add, map_add, map_sub, mul_assoc]
      rw [hre (P s), hre (Q s)]
      ring
  have h2 : ∫ s in (0 : ℝ)..1, F' s = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hFd s)
      (hF'c.intervalIntegrable _ _)]
    have h3 : P 0 = 0 := intervalIntegral.integral_same
    have h4 : Q 0 = 0 := intervalIntegral.integral_same
    simp only [hF, h3, h4]
    noncomm_ring
  simp only [h1]
  rw [realPart.intervalIntegral_comp_comm (hF'c.intervalIntegrable _ _), h2, map_zero]

end IsImaginaryPath

universe u

section Space

variable {P : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P] {a b : P → ℝ → ℍ[ℝ]} {z₀ : P}

/-- The first variation is as smooth in the parameters as the families. -/
theorem contDiffAt_transportDeriv (hb : ∀ᶠ z in 𝓝 z₀, IsImaginaryPath (b z))
    (ha : ∀ᶠ z in 𝓝 z₀, IsImaginaryPath (a z))
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ (fun p : P × ℝ => b p.1 p.2) (z₀, s))
    (h' : ∀ s ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ (fun p : P × ℝ => a p.1 p.2) (z₀, s)) :
    ContDiffAt ℝ ∞ (fun z => transportDeriv (b z) (a z)) z₀ := by
  set T : P × ℝ → ℍ[ℝ] := fun w => transport (b w.1 + w.2 • a w.1) 1
  have hT : ContDiffAt ℝ ∞ T (z₀, 0) := contDiffAt_infty.2 fun n => by
    refine contDiffAt_transport n ?_ fun s hs => ContDiffAt.of_le (n := ∞) ?_ (mod_cast le_top)
    · filter_upwards [(continuous_fst.tendsto (z₀, (0 : ℝ))).eventually hb,
        (continuous_fst.tendsto (z₀, (0 : ℝ))).eventually ha] with w h1 h2 using h1.add (h2.smul _)
    · exact ((h s hs).comp ((z₀, (0 : ℝ)), s) (f := fun p : (P × ℝ) × ℝ => (p.1.1, p.2))
        (by fun_prop)).add ((contDiff_snd.comp contDiff_fst).contDiffAt.smul
          ((h' s hs).comp ((z₀, (0 : ℝ)), s) (f := fun p : (P × ℝ) × ℝ => (p.1.1, p.2))
            (by fun_prop)))
  have h1 : ContDiffAt ℝ ∞ (fun z : P => fderiv ℝ T (z, 0) (0, 1)) z₀ :=
    ((hT.fderiv_right (m := ∞) (by simp)).comp z₀ (f := fun z : P => (z, (0 : ℝ)))
      (by fun_prop)).clm_apply contDiffAt_const
  refine h1.congr_of_eventuallyEq ?_
  have hc : Tendsto (fun z : P => (z, (0 : ℝ))) (𝓝 z₀) (𝓝 (z₀, 0)) :=
    (Continuous.prodMk_left (0 : ℝ)).tendsto z₀
  filter_upwards [hb, ha, hc.eventually ((hT.of_le (m := 1) (by simp)).eventually (by simp))]
    with z hbz haz hz
  have h2 : HasDerivAt (fun r : ℝ => T (z, r)) (fderiv ℝ T (z, 0) (0, 1)) 0 :=
    (hz.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_const (0 : ℝ) z).prodMk (hasDerivAt_id (0 : ℝ)))
  exact (hbz.hasDerivAt_transport_add_smul haz).unique h2

end Space

section Manifold

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  {a b : M → ℝ → ℍ[ℝ]} {x : M}

omit [IsManifold I ∞ M] [BoundarylessManifold I M] in
/-- A function which is smooth in a chart. -/
private theorem contMDiffAt_of_comp_symm {f : M → ℍ[ℝ]}
    (h : ContDiffAt ℝ ∞ (f ∘ (extChartAt I x).symm) (extChartAt I x x)) :
    ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ f x := by
  refine (h.contMDiffAt.comp x contMDiffAt_extChartAt).congr_of_eventuallyEq ?_
  filter_upwards [extChartAt_source_mem_nhds (I := I) x] with y hy
  exact congrArg f ((extChartAt I x).left_inv hy).symm

/-- The inverse of a chart is smooth. -/
private theorem contMDiffAt_symm :
    ContMDiffAt 𝓘(ℝ, E) I ∞ (extChartAt I x).symm (extChartAt I x x) :=
  (contMDiffOn_extChartAt_symm x).contMDiffAt (mem_interior_iff_mem_nhds.1
    (ModelWithCorners.isInteriorPoint_iff.1
      (BoundarylessManifold.isInteriorPoint (I := I) (x := x))))

private theorem eventually_symm {p : M → Prop} (h : ∀ᶠ z in 𝓝 x, p z) :
    ∀ᶠ y in 𝓝 (extChartAt I x x), p ((extChartAt I x).symm y) := by
  refine contMDiffAt_symm.continuousAt.eventually ?_
  rwa [extChartAt_to_inv x]

/-- A family in a chart. -/
private theorem contDiffAt_family {s : ℝ}
    (h : ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : M × ℝ => b p.1 p.2) (x, s)) :
    ContDiffAt ℝ ∞ (fun p : E × ℝ => b ((extChartAt I x).symm p.1) p.2) (extChartAt I x x, s) := by
  have h1 : ContMDiffAt 𝓘(ℝ, E × ℝ) I ∞ (fun p : E × ℝ => (extChartAt I x).symm p.1)
      (extChartAt I x x, s) :=
    ContMDiffAt.comp_of_eq (contMDiffAt_symm (I := I) (x := x))
      (contDiff_fst (𝕜 := ℝ) (E := E) (F := ℝ)).contMDiff.contMDiffAt rfl
  have h2 : ContMDiffAt 𝓘(ℝ, E × ℝ) 𝓘(ℝ, ℝ) ∞ (fun p : E × ℝ => p.2) (extChartAt I x x, s) :=
    contDiff_snd.contMDiff.contMDiffAt
  exact (h.comp_of_eq (h1.prodMk h2) (congrArg (·, s) (extChartAt_to_inv x))).contDiffAt

/-- The transport is smooth in parameters on a manifold. -/
theorem contMDiffAt_transport (hb : ∀ᶠ z in 𝓝 x, IsImaginaryPath (b z))
    (h : ∀ s ∈ Icc (0 : ℝ) 1,
      ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : M × ℝ => b p.1 p.2) (x, s)) :
    ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun z => transport (b z) 1) x :=
  contMDiffAt_of_comp_symm (contDiffAt_infty.2 fun n => contDiffAt_transport n (eventually_symm hb)
    fun s hs => (contDiffAt_family (h s hs)).of_le (mod_cast le_top))

/-- The first variation is smooth in parameters on a manifold. -/
theorem contMDiffAt_transportDeriv (hb : ∀ᶠ z in 𝓝 x, IsImaginaryPath (b z))
    (ha : ∀ᶠ z in 𝓝 x, IsImaginaryPath (a z))
    (h : ∀ s ∈ Icc (0 : ℝ) 1,
      ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : M × ℝ => b p.1 p.2) (x, s))
    (h' : ∀ s ∈ Icc (0 : ℝ) 1,
      ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : M × ℝ => a p.1 p.2) (x, s)) :
    ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun z => transportDeriv (b z) (a z)) x :=
  contMDiffAt_of_comp_symm (contDiffAt_transportDeriv (eventually_symm hb) (eventually_symm ha)
    (fun s hs => contDiffAt_family (h s hs)) fun s hs => contDiffAt_family (h' s hs))

end Manifold

end FurtherProofs.PropertyP
