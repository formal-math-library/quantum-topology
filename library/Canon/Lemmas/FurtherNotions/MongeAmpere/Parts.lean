/-
Integration by parts for mixed cofactors of Levi forms.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Hormander.PositiveLine
import Canon.Lemmas.FurtherNotions.MongeAmpere.Cofactor

/-!
# Integration by parts for Levi forms

The mixed cofactors of the Levi forms of two functions of three complex variables have no
divergence.  So the integral of a function against the Levi form of another one and these cofactors
is symmetric in the two functions.

## Main definitions

* `FurtherNotions.MongeAmpere.IsDivergenceFree`

## Main results

* `FurtherNotions.MongeAmpere.isDivergenceFree_mixedCofactor`
* `FurtherNotions.MongeAmpere.IsDivergenceFree.integral_mul_pairing_levi`: integration by parts.
-/

open FurtherTheory.Faithful MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff

noncomputable section

namespace FurtherNotions.MongeAmpere

/-- A smooth field of matrices on `U` without divergence of type `(1, 0)` in the first index and of
type `(0, 1)` in the second one. -/
structure IsDivergenceFree (K : (Fin 3 → ℂ) → Matrix (Fin 3) (Fin 3) ℂ) (U : Set (Fin 3 → ℂ)) :
    Prop where
  contDiffAt : ∀ z ∈ U, ∀ j k, ContDiffAt ℝ ∞ (fun y => K y j k) z
  sum_dHol : ∀ z ∈ U, ∀ k, ∑ j, dHol (Pi.single j 1) (fun y => K y j k) z = 0
  sum_dBar : ∀ z ∈ U, ∀ j, ∑ k, dBar (Pi.single k 1) (fun y => K y j k) z = 0

section Algebra

variable {T : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ} {B : Matrix (Fin 3) (Fin 3) ℂ}

/-- If `T` is symmetric in its first two indices, the entries `(j, k)` of the mixed cofactors of
`T j` and `B` add up to zero over `j`. -/
theorem sum_mixedCofactor_left (hT : ∀ i j k, T i j k = T j i k) (k : Fin 3) :
    ∑ j, mixedCofactor (T j) B j k = 0 := by
  simp only [mixedCofactor, Matrix.of_apply, Fin.sum_univ_three, Fin.reduceAdd]
  rw [hT 1 0, hT 2 0, hT 2 1, hT 1 0, hT 2 0, hT 2 1]
  ring

/-- If `T` is symmetric in its first and last index, the entries `(j, k)` of the mixed cofactors of
`T k` and `B` add up to zero over `k`. -/
theorem sum_mixedCofactor_right (hT : ∀ i j k, T i j k = T k j i) (j : Fin 3) :
    ∑ k, mixedCofactor (T k) B j k = 0 := by
  simp only [mixedCofactor, Matrix.of_apply, Fin.sum_univ_three, Fin.reduceAdd]
  rw [hT 1 _ 0, hT 2 _ 0, hT 2 _ 1, hT 1 _ 0, hT 2 _ 0, hT 2 _ 1]
  ring

end Algebra

variable {U : Set (Fin 3 → ℂ)} {z : Fin 3 → ℂ}

/-- The product rule for mixed cofactors. -/
theorem wirtinger_mixedCofactor {A B : (Fin 3 → ℂ) → Matrix (Fin 3) (Fin 3) ℂ}
    (hA : ∀ j k, DifferentiableAt ℝ (fun y => A y j k) z)
    (hB : ∀ j k, DifferentiableAt ℝ (fun y => B y j k) z) (c : ℂ) (e : Fin 3 → ℂ) (j k : Fin 3) :
    wirtinger c e (fun y => mixedCofactor (A y) (B y) j k) z =
      mixedCofactor (Matrix.of fun j k => wirtinger c e (fun y => A y j k) z) (B z) j k +
        mixedCofactor (Matrix.of fun j k => wirtinger c e (fun y => B y j k) z) (A z) j k := by
  have hm : ∀ {A B : (Fin 3 → ℂ) → Matrix (Fin 3) (Fin 3) ℂ},
      (∀ j k, DifferentiableAt ℝ (fun y => A y j k) z) →
      (∀ j k, DifferentiableAt ℝ (fun y => B y j k) z) → ∀ j k j' k',
        DifferentiableAt ℝ (fun y => A y j k * B y j' k') z := fun hA hB j k j' k' =>
    (hA j k).fun_mul (hB j' k')
  simp only [mixedCofactor, Matrix.of_apply]
  rw [wirtinger_add ((hm hA hB _ _ _ _).fun_sub (hm hA hB _ _ _ _))
      ((hm hB hA _ _ _ _).fun_sub (hm hB hA _ _ _ _)),
    wirtinger_sub (hm hA hB _ _ _ _) (hm hA hB _ _ _ _),
    wirtinger_sub (hm hB hA _ _ _ _) (hm hB hA _ _ _ _), wirtinger_mul (hA _ _) (hB _ _),
    wirtinger_mul (hA _ _) (hB _ _), wirtinger_mul (hB _ _) (hA _ _),
    wirtinger_mul (hB _ _) (hA _ _)]
  ring

variable {α β : (Fin 3 → ℂ) → ℝ}

/-- The entries of the Levi form are smooth. -/
theorem contDiffAt_levi (hα : ContDiffAt ℝ ∞ α z) (j k : Fin 3) :
    ContDiffAt ℝ ∞ (fun y => levi α y j k) z :=
  contDiffAt_wirtinger (contDiffAt_wirtinger (Complex.ofRealCLM.contDiff.contDiffAt.comp z hα)
    _ _) _ _

/-- The third derivatives are symmetric in the first index. -/
theorem dHol_levi (hU : IsOpen U) (hα : ∀ z ∈ U, ContDiffAt ℝ ∞ α z) (hz : z ∈ U) (i j k : Fin 3) :
    dHol (Pi.single i 1) (fun y => levi α y j k) z =
      dHol (Pi.single j 1) (fun y => levi α y i k) z := by
  have h1 : ∀ z ∈ U, ContDiffAt ℝ ∞ (fun y => (α y : ℂ)) z := fun z hz =>
    Complex.ofRealCLM.contDiff.contDiffAt.comp z (hα z hz)
  have h2 : ∀ i j, dHol (Pi.single i 1) (fun y => levi α y j k) z = dBar (Pi.single k 1)
      (dHol (Pi.single i 1) (dHol (Pi.single j 1) fun y => (α y : ℂ))) z := fun i j =>
    wirtinger_comm (contDiffAt_wirtinger (h1 z hz) _ _) _ _ _ _
  rw [h2, h2]
  exact wirtinger_congr (eventually_of_mem (hU.mem_nhds hz) fun y hy =>
    wirtinger_comm (h1 y hy) _ _ _ _)

/-- The third derivatives are symmetric in the second index. -/
theorem dBar_levi (hα : ContDiffAt ℝ ∞ α z) (i j k : Fin 3) :
    dBar (Pi.single i 1) (fun y => levi α y j k) z =
      dBar (Pi.single k 1) (fun y => levi α y j i) z :=
  wirtinger_comm (contDiffAt_wirtinger (Complex.ofRealCLM.contDiff.contDiffAt.comp z hα) _ _)
    _ _ _ _

/-- **The mixed cofactors of Levi forms have no divergence.** -/
theorem isDivergenceFree_mixedCofactor (hU : IsOpen U) (hα : ∀ z ∈ U, ContDiffAt ℝ ∞ α z)
    (hβ : ∀ z ∈ U, ContDiffAt ℝ ∞ β z) :
    IsDivergenceFree (fun y => mixedCofactor (levi α y) (levi β y)) U := by
  have hd : ∀ {γ : (Fin 3 → ℂ) → ℝ}, (∀ z ∈ U, ContDiffAt ℝ ∞ γ z) → ∀ z ∈ U, ∀ j k,
      DifferentiableAt ℝ (fun y => levi γ y j k) z := fun hγ z hz j k =>
    (contDiffAt_levi (hγ z hz) j k).differentiableAt (by simp)
  refine ⟨fun z hz j k => ?_, fun z hz k => ?_, fun z hz j => ?_⟩
  · have h1 := fun j k => contDiffAt_levi (hα z hz) j k
    have h2 := fun j k => contDiffAt_levi (hβ z hz) j k
    exact (((h1 _ _).mul (h2 _ _)).sub ((h1 _ _).mul (h2 _ _))).add
      (((h2 _ _).mul (h1 _ _)).sub ((h2 _ _).mul (h1 _ _)))
  · simp only [wirtinger_mixedCofactor (hd hα z hz) (hd hβ z hz), Finset.sum_add_distrib]
    rw [sum_mixedCofactor_left (T := fun i => Matrix.of fun j k => dHol (Pi.single i 1)
      (fun y => levi α y j k) z) fun i j k => dHol_levi hU hα hz i j k,
      sum_mixedCofactor_left (T := fun i => Matrix.of fun j k => dHol (Pi.single i 1)
      (fun y => levi β y j k) z) fun i j k => dHol_levi hU hβ hz i j k, add_zero]
  · simp only [wirtinger_mixedCofactor (hd hα z hz) (hd hβ z hz), Finset.sum_add_distrib]
    rw [sum_mixedCofactor_right (T := fun i => Matrix.of fun j k => dBar (Pi.single i 1)
      (fun y => levi α y j k) z) fun i j k => dBar_levi (hα z hz) i j k,
      sum_mixedCofactor_right (T := fun i => Matrix.of fun j k => dBar (Pi.single i 1)
      (fun y => levi β y j k) z) fun i j k => dBar_levi (hβ z hz) i j k, add_zero]

section Parts

variable {u : (Fin 3 → ℂ) → ℂ} {W : Fin 3 → (Fin 3 → ℂ) → ℂ}

/-- Integration by parts against a divergence. -/
theorem integral_mul_sum_wirtinger (c : ℂ) (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u)
    (hW : ∀ k, ∀ z ∈ tsupport u, ContDiffAt ℝ ∞ (W k) z) :
    ∫ z, u z * ∑ k, wirtinger c (Pi.single k 1) (W k) z =
      -∫ z, ∑ k, wirtinger c (Pi.single k 1) u z * W k z := by
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ fun k _ => integrable_mul_of_continuousAt _ hu.continuous hc fun z hz =>
      (contDiffAt_wirtinger (hW k z hz) _ _).continuousAt,
    integral_finsetSum _ fun k _ => integrable_mul_of_continuousAt _
      (contDiff_iff_contDiffAt.2 fun z => contDiffAt_wirtinger hu.contDiffAt _ _).continuous
      (hc.mono' ((subset_tsupport _).trans (tsupport_wirtinger_subset _ _ _)))
      fun z hz => (hW k z (tsupport_wirtinger_subset _ _ _ hz)).continuousAt,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ => integral_mul_wirtinger _ hu hc (hW k)

/-- Integration by parts of a divergence against a function. -/
theorem integral_sum_mul_wirtinger (c : ℂ) (hW : ∀ k, ContDiff ℝ ∞ (W k))
    (hc : ∀ k, HasCompactSupport (W k)) (hu : ∀ k, ∀ z ∈ tsupport (W k), ContDiffAt ℝ ∞ u z) :
    ∫ z, ∑ k, W k z * wirtinger c (Pi.single k 1) u z =
      -∫ z, ∑ k, wirtinger c (Pi.single k 1) (W k) z * u z := by
  rw [integral_finsetSum _ fun k _ => integrable_mul_of_continuousAt _ (hW k).continuous (hc k)
      fun z hz => (contDiffAt_wirtinger (hu k z hz) _ _).continuousAt,
    integral_finsetSum _ fun k _ => integrable_mul_of_continuousAt _
      (contDiff_iff_contDiffAt.2 fun z => contDiffAt_wirtinger (hW k).contDiffAt _ _).continuous
      ((hc k).mono' ((subset_tsupport _).trans (tsupport_wirtinger_subset _ _ _)))
      fun z hz => (hu k z (tsupport_wirtinger_subset _ _ _ hz)).continuousAt,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ => integral_mul_wirtinger _ (hW k) (hc k) (hu k)

end Parts

variable {K : (Fin 3 → ℂ) → Matrix (Fin 3) (Fin 3) ℂ} {f a : (Fin 3 → ℂ) → ℝ}

/-- **Integration by parts for Levi forms**: the integral of `f` against the Levi form of `a` and a
field without divergence is symmetric in `f` and `a`. -/
theorem IsDivergenceFree.integral_mul_pairing_levi (hK : IsDivergenceFree K U)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hfU : tsupport f ⊆ U)
    (ha : ∀ z ∈ U, ContDiffAt ℝ ∞ a z) : ∫ z, (f z : ℂ) * pairing (levi a z) (K z) =
      ∫ z, (a z : ℂ) * pairing (levi f z) (K z) := by
  have hr : ∀ {γ : (Fin 3 → ℂ) → ℝ} {z}, ContDiffAt ℝ ∞ γ z →
      ContDiffAt ℝ ∞ (fun y => (γ y : ℂ)) z := fun h =>
    Complex.ofRealCLM.contDiff.contDiffAt.comp _ h
  have hfc : ContDiff ℝ ∞ fun y => (f y : ℂ) := Complex.ofRealCLM.contDiff.comp hf
  have hfs : HasCompactSupport fun y => (f y : ℂ) := hc.comp_left Complex.ofReal_zero
  have hft : tsupport (fun y => (f y : ℂ)) ⊆ tsupport f :=
    closure_mono fun z hz h0 => hz (by simp [h0])
  have hD : ∀ {γ : (Fin 3 → ℂ) → ℂ} {z}, ContDiffAt ℝ ∞ γ z → DifferentiableAt ℝ γ z :=
    fun h => h.differentiableAt (by simp)
  let W (k : Fin 3) (y : Fin 3 → ℂ) : ℂ :=
    ∑ j, dHol (Pi.single j 1) (fun y => (a y : ℂ)) y * K y j k
  let V (j : Fin 3) (y : Fin 3 → ℂ) : ℂ :=
    ∑ k, dBar (Pi.single k 1) (fun y => (f y : ℂ)) y * K y j k
  have hW : ∀ k, ∀ z ∈ U, ContDiffAt ℝ ∞ (W k) z := fun k z hz => ContDiffAt.sum fun j _ =>
    (contDiffAt_wirtinger (hr (ha z hz)) _ _).mul (hK.contDiffAt z hz j k)
  have hV0 : ∀ j, tsupport (V j) ⊆ tsupport f := fun j => by
    refine (closure_minimal (fun z hz => by_contra fun h => hz (Finset.sum_eq_zero fun k _ => ?_))
      (isClosed_tsupport f))
    exact mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport fun h' =>
      h (hft (tsupport_wirtinger_subset _ _ _ h'))) _
  have hV : ∀ j, ContDiff ℝ ∞ (V j) := fun j => (contMDiff_of_tsupport fun z hz =>
    (ContDiffAt.sum fun k _ => (contDiffAt_wirtinger hfc.contDiffAt _ _).mul
      (hK.contDiffAt z (hfU (hV0 j hz)) j k)).contMDiffAt).contDiff
  have h1 : ∀ z, (f z : ℂ) * pairing (levi a z) (K z) =
      (f z : ℂ) * ∑ k, dBar (Pi.single k 1) (W k) z := fun z => by
    by_cases hz : z ∈ tsupport f
    · have hz := hfU hz
      congr 1
      have e : ∀ k, dBar (Pi.single k 1) (W k) z = ∑ j, (levi a z j k * K z j k +
          dHol (Pi.single j 1) (fun y => (a y : ℂ)) z *
            dBar (Pi.single k 1) (fun y => K y j k) z) := fun k => by
        rw [dBar, wirtinger_sum fun j _ => (hD (contDiffAt_wirtinger (hr (ha z hz)) _ _)).fun_mul
          (hD (hK.contDiffAt z hz j k))]
        exact Finset.sum_congr rfl fun j _ => wirtinger_mul
          (hD (contDiffAt_wirtinger (hr (ha z hz)) _ _)) (hD (hK.contDiffAt z hz j k))
      simp only [e, Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun k j => dHol (Pi.single j 1) (fun y => (a y : ℂ)) z * _)]
      simp only [← Finset.mul_sum, hK.sum_dBar z hz, mul_zero, Finset.sum_const_zero, add_zero]
      exact Finset.sum_comm
    · simp [image_eq_zero_of_notMem_tsupport hz]
  have h2 : ∀ z, ∑ k, dBar (Pi.single k 1) (fun y => (f y : ℂ)) z * W k z =
      ∑ j, V j z * dHol (Pi.single j 1) (fun y => (a y : ℂ)) z := fun z => by
    simp only [W, V, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  have h3 : ∀ z, ∑ j, dHol (Pi.single j 1) (V j) z * (a z : ℂ) =
      (a z : ℂ) * pairing (levi f z) (K z) := fun z => by
    rw [← Finset.sum_mul, mul_comm]
    by_cases hz : z ∈ tsupport f
    · have hz := hfU hz
      congr 1
      have e : ∀ j, dHol (Pi.single j 1) (V j) z = ∑ k, (levi f z j k * K z j k +
          dBar (Pi.single k 1) (fun y => (f y : ℂ)) z *
            dHol (Pi.single j 1) (fun y => K y j k) z) := fun j => by
        rw [dHol, wirtinger_sum fun k _ => (hD (contDiffAt_wirtinger hfc.contDiffAt _ _)).fun_mul
          (hD (hK.contDiffAt z hz j k))]
        refine Finset.sum_congr rfl fun k _ => (wirtinger_mul
          (hD (contDiffAt_wirtinger hfc.contDiffAt _ _)) (hD (hK.contDiffAt z hz j k))).trans ?_
        rw [wirtinger_comm hfc.contDiffAt]
        rfl
      simp only [e, Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun j k => dBar (Pi.single k 1) (fun y => (f y : ℂ)) z * _)]
      simp only [← Finset.mul_sum, hK.sum_dHol z hz, mul_zero, Finset.sum_const_zero, add_zero]
      rfl
    · have e1 : ∀ j, dHol (Pi.single j 1) (V j) z = 0 := fun j =>
        image_eq_zero_of_notMem_tsupport fun h => hz (hV0 j (tsupport_wirtinger_subset _ _ _ h))
      have e2 : ∀ j k, levi f z j k = 0 := fun j k => image_eq_zero_of_notMem_tsupport
        (f := dBar (Pi.single k 1) (dHol (Pi.single j 1) fun y => (f y : ℂ))) fun h =>
          hz (hft (tsupport_wirtinger_subset _ _ _ (tsupport_wirtinger_subset _ _ _ h)))
      simp [e1, pairing, e2]
  simp only [h1]
  rw [integral_mul_sum_wirtinger _ hfc hfs fun k z hz => hW k z (hfU (hft hz))]
  simp only [h2]
  rw [integral_sum_mul_wirtinger _ hV (fun j => hc.mono' ((subset_tsupport _).trans (hV0 j)))
    fun j z hz => hr (ha z (hfU (hV0 j hz))), neg_neg]
  simp only [h3]

/-- The pairing of the Levi form with a field without divergence is smooth. -/
theorem IsDivergenceFree.contDiffAt_pairing (hK : IsDivergenceFree K U) (hz : z ∈ U)
    (ha : ContDiffAt ℝ ∞ a z) : ContDiffAt ℝ ∞ (fun z => pairing (levi a z) (K z)) z :=
  ContDiffAt.sum fun j _ => ContDiffAt.sum fun k _ =>
    (contDiffAt_levi ha j k).mul (hK.contDiffAt z hz j k)

/-- Integration by parts for the real parts. -/
theorem IsDivergenceFree.integral_mul_re_pairing_levi (hK : IsDivergenceFree K U)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hfU : tsupport f ⊆ U)
    (ha : ∀ z ∈ U, ContDiffAt ℝ ∞ a z) : ∫ z, f z * (pairing (levi a z) (K z)).re =
      ∫ z, a z * (pairing (levi f z) (K z)).re := by
  have h := congrArg Complex.re (hK.integral_mul_pairing_levi hf hc hfU ha)
  have hfs : HasCompactSupport fun y => (f y : ℂ) := hc.comp_left Complex.ofReal_zero
  have hft : tsupport (fun y => (f y : ℂ)) ⊆ tsupport f :=
    closure_mono fun z hz h0 => hz (by simp [h0])
  have hls : ∀ z ∉ tsupport f, pairing (levi f z) (K z) = 0 := fun z hz =>
    Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ =>
      mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport
        (f := dBar (Pi.single k 1) (dHol (Pi.single j 1) fun y => (f y : ℂ))) fun h =>
          hz (hft (tsupport_wirtinger_subset _ _ _ (tsupport_wirtinger_subset _ _ _ h)))) _
  have hst : tsupport (fun z => (a z : ℂ) * pairing (levi f z) (K z)) ⊆ tsupport f :=
    closure_minimal (fun z hz => by_contra fun h0 => hz (by simp [hls z h0]))
      (isClosed_tsupport f)
  have h1 : Integrable fun z => (f z : ℂ) * pairing (levi a z) (K z) :=
    integrable_mul_of_continuousAt _ (Complex.continuous_ofReal.comp hf.continuous) hfs
      fun z hz => (hK.contDiffAt_pairing (hfU (hft hz)) (ha z (hfU (hft hz)))).continuousAt
  have h2 : Integrable fun z => (a z : ℂ) * pairing (levi f z) (K z) :=
    (continuous_of_tsupport fun z hz => (Complex.continuous_ofReal.continuousAt.comp
      (ha z (hfU (hst hz))).continuousAt).mul (hK.contDiffAt_pairing (hfU (hst hz))
        hf.contDiffAt).continuousAt).integrable_of_hasCompactSupport
      (hc.of_isClosed_subset (isClosed_tsupport _) hst)
  have h3 := (integral_re h1).trans (h.trans (integral_re h2).symm)
  simpa using h3

end FurtherNotions.MongeAmpere

end
