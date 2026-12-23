/-
The frame of a spliced map.
-/
import Canon.Lemmas.HeegaardFloer.SphereSplicing.SphereFrame
import Canon.Lemmas.HeegaardFloer.SphereSplicing.Splice

/-!
# The frame of a spliced map

At a node of `r` let a sphere be spliced in at the scale `ε`.  The complex frame of the sphere for
the structure at the node is carried to the structures nearby, and far out on the sphere by the
frame of `r`; when the scale is small this is invertible, and it continues the frame of `r`.

## Main definitions

* `HeegaardFloer.SphereSplicing.spliceChange`: the change to the structures nearby.

## Main results

* `HeegaardFloer.SphereSplicing.exists_spliceFrame`: the complex frame along the spliced map.
-/

open Set Filter Topology HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open StripRep (distFrom)
open scoped Manifold ContDiff

noncomputable section

namespace HeegaardFloer.SphereSplicing

/-- What intertwines in two ways intertwines in all combinations. -/
theorem mul_smul_add_smul {A : Type*} [Ring A] [Algebra ℝ A] {a b x y : A} (s t : ℝ)
    (hx : a * x = x * b) (hy : a * y = y * b) :
    a * (s • x + t • y) = (s • x + t • y) * b := by
  rw [mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, hx, hy]

/-- A change of complex frames intertwines the structures, in any frame. -/
theorem conjugate_intertwines {A : Type*} [Ring A] {t jq jc fq fc i : A} (ht : IsUnit t)
    (hfc : IsUnit fc) (hq : jq * fq = fq * i) (hc : jc * fc = fc * i) :
    Ring.inverse t * jq * t * (Ring.inverse t * (fq * Ring.inverse fc) * t) =
      Ring.inverse t * (fq * Ring.inverse fc) * t * (Ring.inverse t * jc * t) := by
  have h : ∀ a b : A, Ring.inverse t * a * t * (Ring.inverse t * b * t) =
      Ring.inverse t * (a * b) * t := fun a b => by
    calc _ = Ring.inverse t * a * (t * Ring.inverse t) * b * t := by simp only [mul_assoc]
      _ = _ := by rw [Ring.mul_inverse_cancel _ ht, mul_one]; simp only [mul_assoc]
  rw [h, h, ← mul_assoc jq, hq, mul_assoc fq, mul_assoc fq,
    IndexBridge.mul_ringInverse_of_intertwines hfc hc.symm]

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {Tα Tβ : Set X}
  {x y : X} {φ : WhitneyClass Tα Tβ x y} {r : StripRep d X} {c : ℝ × ℝ} {ρ R R₁ ρ₁ : ℝ}
  {S : ℂ → X} {Θ M : ℂ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {P : ℂ → ℂ}

/-- The change from the structure at `c` to that at `q`, along the sphere and in its frame; far out
it is that of the frames of `r`. -/
def spliceChange (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (r : StripRep d X) (c : ℝ × ℝ) (S : ℂ → X)
    (Θ : ℂ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (u v : ℝ) (a : (ℝ × ℝ) × ℂ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  share u v a.2 • (Ring.inverse (Θ a.2) * (r.frame a.1 * Ring.inverse (r.frame c)) * Θ a.2) +
    (1 - share u v a.2) •
      turn (planeStructure J S Θ (a.1.1, a.2)) (planeStructure J S Θ (c.1, a.2))

/-- Where the map is constant its frame is smooth. -/
theorem contDiffOn_frame (hr : r.IsOver φ) (hc : IsNode J r c ρ) :
    ContDiffOn ℝ ∞ r.frame {q | distFrom c q ≤ ρ} := fun q hq => by
  have hi : ∀ p, distFrom c p ≤ ρ → p ∈ strip := fun p hp =>
    ⟨Ioo_subset_Icc_self (hc.interior p hp).1, mem_univ _⟩
  have hD := isUnit_chartDeriv (d := d) (mem_extChartAt_source (I := 𝓘(ℝ, Fin d → ℂ)) (r.map c))
  have h := (contDiffWithinAt_frameInChart hr (z := r.map c) (hi q hq)
    (hc.map_eq q hq ▸ mem_extChartAt_source _)).1.mono hi
  have he : ∀ p, distFrom c p ≤ ρ →
      r.frame p = Ring.inverse (chartDeriv (r.map c) (r.map c)) * r.frameInChart (r.map c) p :=
    fun p hp => by
    rw [show r.frameInChart (r.map c) p = chartDeriv (r.map c) (r.map c) * r.frame p by
      rw [← hc.map_eq p hp]; rfl, ← mul_assoc, Ring.inverse_mul_cancel _ hD, one_mul]
  exact (contDiffWithinAt_const.clm_mul h).congr he (he q hq)

/-- The change is smooth. -/
theorem contDiffOn_spliceChange (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (hr : r.IsOver φ)
    (hc : IsNode J r c ρ) (hS : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ S)
    (hx₀ : ∀ z, R₁ ≤ ‖z‖ → S z = r.map c)
    (hΘ : ∀ z, ‖z‖ ≤ R → IsUnit (Θ z) ∧ ∀ w, S z ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) w).source →
      ContDiffAt ℝ ∞ (fun z => chartDeriv w (S z) * Θ z) z) {u v : ℝ} (hu0 : 0 < u) (huv : u < v)
    (hu : R₁ < u) :
    ContDiffOn ℝ ∞ (spliceChange J r c S Θ u v) ({q | distFrom c q ≤ ρ} ×ˢ {z | ‖z‖ ≤ R}) := by
  set D : Set ((ℝ × ℝ) × ℂ) := {q | distFrom c q ≤ ρ} ×ˢ {z | ‖z‖ ≤ R} with hD
  have hA := contDiffOn_planeStructure hJ hS hΘ
  have hc0 : c.1 ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self
    (hc.interior c (by simpa [distFrom] using hc.pos.le)).1
  have h1 : ContDiffOn ℝ ∞ (fun a : (ℝ × ℝ) × ℂ => planeStructure J S Θ (a.1.1, a.2)) D :=
    hA.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).contDiffOn fun a ha =>
      ⟨Ioo_subset_Icc_self (hc.interior a.1 ha.1).1, ha.2⟩
  have h2 : ContDiffOn ℝ ∞ (fun a : (ℝ × ℝ) × ℂ => planeStructure J S Θ (c.1, a.2)) D :=
    hA.comp (contDiff_const.prodMk contDiff_snd).contDiffOn fun a ha => ⟨hc0, ha.2⟩
  have h3 : ContDiffOn ℝ ∞ (fun a : (ℝ × ℝ) × ℂ => turn (planeStructure J S Θ (a.1.1, a.2))
      (planeStructure J S Θ (c.1, a.2))) D :=
    (contDiffOn_const.sub (h1.clm_mul h2)).const_smul (1 / 2 : ℝ)
  rintro ⟨q, z⟩ ha
  rcases lt_or_ge ‖z‖ u with hz | hz
  · refine (h3 _ ha).congr_of_eventuallyEq_of_mem (mem_nhdsWithin_of_mem_nhds ?_) ha
    filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds
      (show ‖((q, z) : (ℝ × ℝ) × ℂ).2‖ < u from hz)] with a ha'
    simp only [spliceChange, share_of_le huv (le_of_lt ha')]
    module
  · have hΘz := contDiffAt_planeFrame hx₀ (hu.trans_le hz) (hΘ z ha.2).2
    have hs : ContDiffWithinAt ℝ ∞ (fun a : (ℝ × ℝ) × ℂ => share u v a.2) D (q, z) :=
      ContDiffAt.comp_contDiffWithinAt (g := share u v) (f := Prod.snd) (q, z)
        (contDiffAt_share (norm_pos_iff.1 (hu0.trans_le hz))) contDiffWithinAt_snd
    have h4 : ContDiffWithinAt ℝ ∞ (fun a : (ℝ × ℝ) × ℂ => Θ a.2) D (q, z) :=
      hΘz.comp_contDiffWithinAt (q, z) contDiffWithinAt_snd
    have h5 : ContDiffWithinAt ℝ ∞ (fun a : (ℝ × ℝ) × ℂ => r.frame a.1) D (q, z) :=
      ((contDiffOn_frame hr hc).comp contDiff_fst.contDiffOn fun a ha => ha.1) _ ha
    exact (hs.smul (((contDiffWithinAt_inverse h4 (hΘ z ha.2).1).clm_mul
      (h5.clm_mul contDiffWithinAt_const)).clm_mul h4)).add
        ((contDiffWithinAt_const.sub hs).smul (h3 _ ha))

/-- The frame at a node is complex. -/
theorem flatPath_mul_frame (hr : r.IsOver φ) (hc : IsNode J r c ρ) {q : ℝ × ℝ}
    (hq : distFrom c q ≤ ρ) :
    IsUnit (r.frame q) ∧
      GLUB.flatPath J q.1 (r.map c) * r.frame q = r.frame q * Gauge.mulI d := by
  have hqs : q ∈ strip := ⟨Ioo_subset_Icc_self (hc.interior q hq).1, mem_univ _⟩
  obtain ⟨h1, h2⟩ := hr.2.1 q hqs
  refine ⟨⟨⟨r.frame q, r.coframe q, h1, h2⟩, rfl⟩, ContinuousLinearMap.ext fun w => ?_⟩
  have h3 := congrArg (r.frame q) (hc.complexFrame q hq w)
  rw [← hc.map_eq q hq]
  exact (DFunLike.congr_fun h1 _).symm.trans h3

/-- At the node nothing is changed. -/
theorem spliceChange_self (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (hr : r.IsOver φ)
    (hc : IsNode J r c ρ) {z : ℂ} (hΘ : IsUnit (Θ z)) (u v : ℝ) :
    spliceChange J r c S Θ u v (c, z) = 1 := by
  have hc0 : distFrom c c ≤ ρ := by simpa [distFrom] using hc.pos.le
  have hF := (flatPath_mul_frame hr hc hc0).1
  have h1 := planeStructure_mul_self (S := S) hJ (a := (c.1, z))
    (Ioo_subset_Icc_self (hc.interior c hc0).1) hΘ
  have h2 : turn (planeStructure J S Θ (c.1, z)) (planeStructure J S Θ (c.1, z)) = 1 := by
    rw [turn, h1]
    module
  simp only [spliceChange]
  rw [h2, Ring.mul_inverse_cancel _ hF, mul_one, Ring.inverse_mul_cancel _ hΘ]
  module

/-- The change carries the structure at `c` to that at `q`. -/
theorem planeStructure_mul_spliceChange (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (hr : r.IsOver φ) (hc : IsNode J r c ρ) (hx₀ : ∀ z, R₁ ≤ ‖z‖ → S z = r.map c) {q : ℝ × ℝ}
    (hq : distFrom c q ≤ ρ) {z : ℂ} (hΘ : IsUnit (Θ z)) {u v : ℝ} (huv : u < v) (hu : R₁ < u) :
    planeStructure J S Θ (q.1, z) * spliceChange J r c S Θ u v (q, z) =
      spliceChange J r c S Θ u v (q, z) * planeStructure J S Θ (c.1, z) := by
  have hc0 : distFrom c c ≤ ρ := by simpa [distFrom] using hc.pos.le
  have h1 := mul_turn (planeStructure_mul_self (S := S) hJ (a := (q.1, z))
    (Ioo_subset_Icc_self (hc.interior q hq).1) hΘ) (planeStructure_mul_self (S := S) hJ
      (a := (c.1, z)) (Ioo_subset_Icc_self (hc.interior c hc0).1) hΘ)
  rcases lt_or_ge ‖z‖ u with hz | hz
  · have e : spliceChange J r c S Θ u v (q, z) =
        turn (planeStructure J S Θ (q.1, z)) (planeStructure J S Θ (c.1, z)) := by
      simp only [spliceChange, share_of_le huv hz.le]
      module
    rw [e, h1]
  · have hz₀ := hx₀ z (hu.le.trans hz)
    obtain ⟨hq1, hq2⟩ := flatPath_mul_frame hr hc hq
    obtain ⟨hc1, hc2⟩ := flatPath_mul_frame hr hc hc0
    refine mul_smul_add_smul _ _ ?_ h1
    simp only [planeStructure, hz₀]
    exact conjugate_intertwines hΘ hc1 hq2 hc2

/-- The distance of the plane bounds that of the product. -/
theorem dist_le_distFrom (c q : ℝ × ℝ) : dist q c ≤ distFrom c q := by
  have h := Complex.abs_re_le_norm (Complex.equivRealProd.symm q - Complex.equivRealProd.symm c)
  have h' := Complex.abs_im_le_norm (Complex.equivRealProd.symm q - Complex.equivRealProd.symm c)
  rw [Prod.dist_eq]
  refine max_le ?_ ?_
  · simpa [Real.dist_eq, distFrom] using h
  · simpa [Real.dist_eq, distFrom] using h'

/-- **The frame of a spliced map.**  When the scale is small, the frame of the sphere and that of
`r` together give a complex frame along the map with the sphere spliced in. -/
theorem exists_spliceFrame [NeZero d] (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (hr : r.IsOver φ) (hc : IsNode J r c ρ) (hS : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ S)
    (hx₀ : ∀ z, R₁ ≤ ‖z‖ → S z = r.map c) (h0 : 0 < R) (hR : R₁ < R)
    (hΘ : ∀ z, ‖z‖ ≤ R → IsUnit (Θ z) ∧ ∀ w, S z ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) w).source →
      ContDiffAt ℝ ∞ (fun z => chartDeriv w (S z) * Θ z) z)
    (hM : ContDiffOn ℝ ∞ M {z | ‖z‖ < R})
    (hMu : ∀ z, ‖z‖ < R → IsUnit (M z) ∧
      planeStructure J S Θ (c.1, z) * M z = M z * Gauge.mulI d)
    (hρ₁ : ρ₁ < R) (hP : ∀ z, ρ₁ < ‖z‖ → P z ≠ 0 ∧ ContDiffAt ℝ ∞ P z)
    (hMP : ∀ z, ρ₁ < ‖z‖ → ‖z‖ < R → Θ z * M z * firstScale d (P z) = r.frame c) :
    ∃ ε₀ > 0, ∃ σ ∈ Ioo (max R₁ ρ₁) R, ∀ ε ∈ Ioo 0 ε₀,
      R * ε < ρ ∧ ∃ N : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
      (∀ q, distFrom c q < ρ → IsUnit (N q) ∧
        GLUB.flatPath J q.1 (S (zoom c ε q)) * N q = N q * Gauge.mulI d ∧
        ∀ w, S (zoom c ε q) ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) w).source →
          ContDiffAt ℝ ∞ (fun q => chartDeriv w (S (zoom c ε q)) * N q) q) ∧
      ∀ q, σ * ε < distFrom c q → distFrom c q < ρ →
        N q * firstScale d (P (zoom c ε q)) = r.frame q := by
  set m : ℝ := max R₁ (max ρ₁ 0) with hm
  have hmR : m < R := max_lt hR (max_lt hρ₁ h0)
  have hm0 : 0 ≤ m := (le_max_right _ _).trans (le_max_right _ _)
  set u : ℝ := (2 * m + R) / 3 with hu
  set v : ℝ := (m + 2 * R) / 3 with hv
  have hu0 : 0 < u := by rw [hu]; linarith
  have huv : u < v := by rw [hu, hv]; linarith
  have hvR : v < R := by rw [hv]; linarith
  have hmu : m < u := by rw [hu]; linarith
  have hR₁u : R₁ < u := (le_max_left _ _).trans_lt hmu
  have hρ₁v : ρ₁ < v := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt (hmu.trans huv)
  set T := spliceChange J r c S Θ u v with hT
  have hTs := contDiffOn_spliceChange hJ hr hc hS hx₀ hΘ hu0 huv hR₁u
  have hc0 : distFrom c c ≤ ρ := by simpa [distFrom] using hc.pos.le
  -- near the node the change is invertible
  have hunit : ∀ᶠ q in 𝓝 c, ∀ z ∈ Metric.closedBall (0 : ℂ) R, distFrom c q ≤ ρ ∧ ‖z‖ ≤ R →
      IsUnit (T (q, z)) := by
    refine (isCompact_closedBall (0 : ℂ) R).eventually_forall_of_forall_eventually fun z hz => ?_
    have hzR : ‖z‖ ≤ R := mem_closedBall_zero_iff.1 hz
    have h1 : T (c, z) = 1 := spliceChange_self hJ hr hc (hΘ z hzR).1 u v
    have h2 := (hTs (c, z) ⟨hc0, hzR⟩).continuousWithinAt.eventually_mem
      (Units.isOpen.mem_nhds (show T (c, z) ∈ {A | IsUnit A} from h1 ▸ isUnit_one))
    filter_upwards [eventually_nhdsWithin_iff.1 h2] with a ha using ha
  obtain ⟨δ, hδ, hδu⟩ := Metric.eventually_nhds_iff.1 hunit
  refine ⟨min δ ρ / R, div_pos (lt_min hδ hc.pos) h0, v, ⟨max_lt (hR₁u.trans huv) hρ₁v, hvR⟩,
    fun ε ⟨hε, hεu⟩ => ?_⟩
  rw [lt_div_iff₀ h0, mul_comm, lt_min_iff] at hεu
  obtain ⟨hεδ, hερ⟩ := hεu
  classical
  set ζ : ℝ × ℝ → ℂ := zoom c ε with hζ
  have hn : ∀ q, ‖ζ q‖ = distFrom c q / ε := fun q => norm_zoom c q hε
  set N : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun q =>
    if distFrom c q < R * ε then Θ (ζ q) * T (q, ζ q) * M (ζ q)
    else r.frame q * firstScale d (P (ζ q))⁻¹ with hN
  have hin : ∀ q, distFrom c q < R * ε → ‖ζ q‖ < R ∧ distFrom c q < ρ ∧ IsUnit (T (q, ζ q)) :=
    fun q hq => by
    have h1 : ‖ζ q‖ < R := by rwa [hn, div_lt_iff₀ hε]
    refine ⟨h1, hq.trans hερ, hδu ?_ _ (mem_closedBall_zero_iff.2 h1.le)
      ⟨(hq.trans hερ).le, h1.le⟩⟩
    exact (dist_le_distFrom c q).trans_lt (hq.trans hεδ)
  have hout : ∀ q, v * ε < distFrom c q → distFrom c q < ρ →
      N q = r.frame q * firstScale d (P (ζ q))⁻¹ := fun q hq hqρ => by
    by_cases h : distFrom c q < R * ε
    · refine (if_pos h).trans ?_
      obtain ⟨hz, -, -⟩ := hin q h
      have hzv : v < ‖ζ q‖ := by rwa [hn, lt_div_iff₀ hε]
      have hΘz := (hΘ _ hz.le).1
      have e : T (q, ζ q) =
          Ring.inverse (Θ (ζ q)) * (r.frame q * Ring.inverse (r.frame c)) * Θ (ζ q) := by
        simp only [hT, spliceChange, share_of_ge huv hzv.le]
        module
      have hPz := (hP _ (hρ₁v.trans hzv)).1
      have h1 : Θ (ζ q) * M (ζ q) = r.frame c * firstScale d (P (ζ q))⁻¹ := by
        rw [← hMP _ (hρ₁v.trans hzv) hz, mul_assoc _ (firstScale d _), firstScale_mul,
          mul_inv_cancel₀ hPz, firstScale_one, mul_one]
      rw [e, mul_assoc (Ring.inverse _), ← mul_assoc (Θ (ζ q)), Ring.mul_inverse_cancel _ hΘz,
        one_mul, mul_assoc _ (Θ (ζ q)), h1, mul_assoc (r.frame q), ← mul_assoc (Ring.inverse _),
        Ring.inverse_mul_cancel _ (flatPath_mul_frame hr hc hc0).1, one_mul]
    · exact if_neg h
  refine ⟨hερ, N, fun q hq => ?_, fun q hq hqρ => ?_⟩
  · rcases lt_or_ge (distFrom c q) (R * ε) with h | h
    · obtain ⟨hz, -, hTu⟩ := hin q h
      have e : N q = Θ (ζ q) * T (q, ζ q) * M (ζ q) := if_pos h
      have hΘz := (hΘ _ hz.le).1
      obtain ⟨hMz, hMJ⟩ := hMu _ hz
      refine ⟨e ▸ (hΘz.mul hTu).mul hMz, ?_, fun w hw => ?_⟩
      · have h1 : GLUB.flatPath J q.1 (S (ζ q)) * Θ (ζ q) =
            Θ (ζ q) * planeStructure J S Θ (q.1, ζ q) := by
          simp only [planeStructure]
          rw [← mul_assoc, ← mul_assoc, Ring.mul_inverse_cancel _ hΘz, one_mul]
        have h2 : planeStructure J S Θ (q.1, ζ q) * T (q, ζ q) =
            T (q, ζ q) * planeStructure J S Θ (c.1, ζ q) :=
          planeStructure_mul_spliceChange hJ hr hc hx₀ hq.le hΘz huv hR₁u
        rw [e, ← mul_assoc, ← mul_assoc, h1, mul_assoc (Θ _), h2, ← mul_assoc,
          mul_assoc _ _ (M _), hMJ]
        simp only [mul_assoc]
      · have hD : {q | distFrom c q ≤ ρ} ×ˢ {z | ‖z‖ ≤ R} ∈ 𝓝 (q, ζ q) := prod_mem_nhds
          (mem_of_superset ((isOpen_lt (continuous_distFrom c) continuous_const).mem_nhds hq)
            fun x (hx : distFrom c x < ρ) => hx.le)
          (mem_of_superset ((isOpen_lt continuous_norm continuous_const).mem_nhds hz)
            fun x (hx : ‖x‖ < R) => hx.le)
        have h1 : ContDiffAt ℝ ∞ (fun q => T (q, ζ q)) q :=
          ContDiffAt.comp (g := T) (f := fun q => (q, ζ q)) q (hTs.contDiffAt hD)
            (contDiffAt_id.prodMk (contDiff_zoom c ε).contDiffAt)
        have h2 : ContDiffAt ℝ ∞ (fun q => M (ζ q)) q :=
          ContDiffAt.comp (g := M) (f := ζ) q (hM.contDiffAt
            ((isOpen_lt continuous_norm continuous_const).mem_nhds hz))
            (contDiff_zoom c ε).contDiffAt
        have h3 : ContDiffAt ℝ ∞ (fun q => chartDeriv w (S (ζ q)) * Θ (ζ q)) q :=
          ContDiffAt.comp (g := fun z => chartDeriv w (S z) * Θ z) (f := ζ) q
            ((hΘ _ hz.le).2 w hw) (contDiff_zoom c ε).contDiffAt
        refine ((h3.clm_mul h1).clm_mul h2).congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_lt (continuous_distFrom c) continuous_const).mem_nhds h] with x hx
        rw [show N x = Θ (ζ x) * T (x, ζ x) * M (ζ x) from if_pos hx]
        simp only [mul_assoc]
    · have hvq : v * ε < distFrom c q := (mul_lt_mul_of_pos_right hvR hε).trans_le h
      have hz : R ≤ ‖ζ q‖ := by rwa [hn, le_div_iff₀ hε]
      have hPz := (hP _ (hρ₁.trans_le hz)).1
      obtain ⟨hF, hFJ⟩ := flatPath_mul_frame hr hc hq.le
      have e := hout q hvq hq
      refine ⟨e ▸ hF.mul (isUnit_firstScale (inv_ne_zero hPz)), ?_, fun w hw => ?_⟩
      · rw [e, hx₀ _ (hR.le.trans hz), ← mul_assoc, hFJ, mul_assoc, mul_assoc,
          (commute_firstScale_mulI _).eq]
      · have h1 : ContDiffAt ℝ ∞ r.frame q := (contDiffOn_frame hr hc).contDiffAt
          (mem_of_superset ((isOpen_lt (continuous_distFrom c) continuous_const).mem_nhds hq)
            fun x (hx : distFrom c x < ρ) => hx.le)
        have h2 : ContDiffAt ℝ ∞ (fun q => firstScale d (P (ζ q))⁻¹) q :=
          ContDiffAt.comp (g := firstScale d) (f := fun q => (P (ζ q))⁻¹) q
            (contDiff_firstScale contDiff_id).contDiffAt
            ((ContDiffAt.comp (g := P) (f := ζ) q (hP _ (hρ₁.trans_le hz)).2
              (contDiff_zoom c ε).contDiffAt).inv hPz)
        refine ((contDiffAt_const (c := chartDeriv w (r.map c))).clm_mul
          (h1.clm_mul h2)).congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_lt (continuous_distFrom c) continuous_const).mem_nhds hq,
          (isOpen_lt continuous_const (continuous_distFrom c)).mem_nhds hvq] with x hx hx'
        rw [hout x hx' hx, hx₀ (zoom c ε x) (by
          rw [norm_zoom c x hε, le_div_iff₀ hε]
          exact (mul_le_mul_of_nonneg_right (hR₁u.trans huv).le hε.le).trans (le_of_lt hx'))]
  · rw [hout q hq hqρ, mul_assoc, firstScale_mul, inv_mul_cancel₀, firstScale_one, mul_one]
    exact (hP _ (by rw [hn, lt_div_iff₀ hε]; exact (mul_lt_mul_of_pos_right hρ₁v hε).trans hq)).1

end HeegaardFloer.SphereSplicing
