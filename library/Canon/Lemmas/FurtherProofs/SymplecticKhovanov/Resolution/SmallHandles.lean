import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.HandleExact
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.SideTrace
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.Steps
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.StrandCharts

/-!
# Small handles

Three points that are close together give handles that lie near the double locus.  There a potential
is, up to a factor, that of a metric for which the handles are exact.

## Main results

* `SymplecticKhovanov.eventually_exists_isTrace_handleSet`
-/

open EmbeddedKahler Filter FurtherTheory.SymplecticKhovanov Function Metric Polynomial
open FurtherProofs.SeidelSmith SeidelSmith Set Topology
open scoped ContDiff Matrix.Norms.Frobenius

noncomputable section

namespace SymplecticKhovanov

/-- The matrices of small spheres and handles are small. -/
theorem eventually_norm_sideMatrix_lt {E : Type*} [TopologicalSpace E] {A : Set E}
    (hA : IsCompact A) {P : E → Matrix (Fin 2) (Fin 2) ℂ} (hP : Continuous P)
    (hPA : ∀ Q ∈ A, (P Q).trace = 1 ∧ (P Q).det = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ ε, ∀ Q ∈ A, ∀ v ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ‖sideMatrix ε η (P Q) v‖ < δ ∧ ∀ {H}, IsHandle η H → ∀ t,
        H.cap (splitEntry (P Q) v) ≤ t ^ 2 + 1 → ‖handleMatrix ε η H (P Q) v t‖ < δ := by
  have h1 : Continuous fun z : (ℂ × ℂ × ℂ) × E × EuclideanSpace ℝ (Fin 3) =>
      crossMatrix (P z.2.1) (splitPauli (P z.2.1) z.2.2) z.1.1 z.1.2.1 z.1.2.2 :=
    contDiff_crossMatrix.continuous.comp ((hP.comp continuous_snd.fst).prodMk
      (continuous_snd.snd.prodMk continuous_fst))
  have h2 : ∀ P' N : Matrix (Fin 2) (Fin 2) ℂ, crossMatrix P' N 0 0 0 = 0 := fun P' N => by
    simp [crossMatrix]
  obtain ⟨ρ, hρ, h3⟩ := Metric.eventually_nhds_iff.1
    ((hA.prod (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 3))
      1)).eventually_forall_of_forall_eventually (x₀ := (0 : ℂ × ℂ × ℂ)) (P := fun w x =>
        ‖crossMatrix (P x.1) (splitPauli (P x.1) x.2) w.1 w.2.1 w.2.2‖ < δ) fun x _ =>
          h1.norm.continuousAt.eventually_lt continuousAt_const (by simpa [h2] using hδ))
  filter_upwards [Ioo_mem_nhdsGT (lt_min hρ one_half_pos)] with η hη ε Q hQ v hv
  obtain ⟨h4, h5⟩ := hPA Q hQ
  have h6 := abs_le.1 (splitEntry_spec h4 h5 (mem_sphere_zero_iff_norm.1 hv)).2
  have h7 := hη.2.trans_le (min_le_left _ _)
  have h8 := hη.2.trans_le (min_le_right _ _)
  -- it is enough that the three numbers are small
  have h9 : ∀ {a e q : ℂ}, ‖a‖ ≤ η → ‖e‖ ≤ 2 * η ^ 2 → ‖q‖ ≤ η →
      ‖crossMatrix (P Q) (splitPauli (P Q) v) a e q‖ < δ := fun {a e q} ha he hq => by
    refine h3 (y := (a, e, q)) ?_ (Q, v) ⟨hQ, hv⟩
    rw [dist_zero_right, Prod.norm_def, Prod.norm_def]
    exact max_lt (ha.trans_lt h7) (max_lt (he.trans_lt (by nlinarith [hη.1])) (hq.trans_lt h7))
  have h10 : ∀ z : ℂ, ‖(if ε then 1 else -1) * z‖ = ‖z‖ := fun z => by cases ε <;> simp
  have h11 : ∀ z : ℂ, ‖(if ε then 1 else Complex.I) * z‖ = ‖z‖ := fun z => by cases ε <;> simp
  refine ⟨h9 ?_ ?_ ?_, fun {H} hH t ht => ?_⟩
  · rw [norm_neg, h10, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [hη.1]
  · have h12 : 0 ≤ η / 2 * (1 + splitEntry (P Q) v) := by nlinarith [hη.1]
    have h13 : η / 2 * (1 + splitEntry (P Q) v) ≤ η := by nlinarith [hη.1]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [hη.1]
  · rw [h11, Complex.norm_of_nonneg (sideBlock_pos hη.1 _).le]
    refine le_of_sq_le_sq ?_ hη.1.le
    rw [sq_sideBlock hη.1 h6.1]
    have h12 : η ^ 3 ≤ η ^ 2 := by nlinarith [sq_nonneg η]
    nlinarith [pow_pos hη.1 3]
  · obtain ⟨h12, h13⟩ := hH.norm_le _ h6 t ht
    refine h9 ((h10 _).trans_le h12) ?_ ((h11 _).trans_le h13)
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, norm_pow, Complex.norm_of_nonneg hη.1.le]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) h12 2]

variable {n : ℕ} {c : Fin (2 * n) → ℂ} {k : Fin (2 * n)}

/-- **Small handles and small spheres.**  For three close points there are potentials for which all
handles, and the bundles of spheres over both segments, are exact over sets of a given size that are
exact for the flat potential. -/
theorem eventually_exists_isTrace_handleSet (hn : 1 ≤ n) (hc : Injective c) (hk : c k = 0) (R : ℝ)
    {c' : ℝ → Fin (2 * (n + 1)) → ℂ} (hc' : Continuous c') (hcc : ∀ η, ∏ l, (X - C (c' η l)) =
      X * (X ^ 2 - C ((η : ℂ) ^ 2)) * ∏ l ∈ Finset.univ.erase k, (X - C (c l))) :
    ∀ᶠ η : ℝ in 𝓝[>] 0, ∃ (Φ : Slice (n + 1) → ℝ) (N₁ : ℝ), 0 < N₁ ∧
      IsPotentialFamily (fibreEquation (n + 1)) (fun _ : ℝ => c' η) (Icc 0 1) 1 (fun _ => Φ) ∧
      ∀ {N : ℕ} {K : Set (Slice n)} {L : (Fin N → Bool) → Set (Slice n)}
        {V : Set (PlaneSpace (Slice n) N)} {r : ℝ}, IsTrace (2 * n) K L V r →
        V ⊆ overPlanes (fibre n c) N → IsExactFor (fun p => ‖p‖ ^ 2 / 4) V →
        (∀ p ∈ V, ‖p.fst‖ ≤ R) → (∀ H, IsHandle η H → ∀ ε,
          handleSet ε η H (strandProjection c k) (strandChart c k) V ⊆
            overPlanes (fibre (n + 1) (c' η)) (N + 1) ∧
          IsExactFor (fun q => Φ q.fst + N₁ * (‖q.snd‖ ^ 2 / 4))
            (handleSet ε η H (strandProjection c k) (strandChart c k) V) ∧
          ∃ r', IsTrace (2 * (n + 1)) (arcBundle c k (-η ^ 2) 0 (turnedArc ε H.arc) K)
            (fun S => arcBundle c k (-η ^ 2) 0 (sideArc (S (Fin.last N) == ε) η)
              (L fun l => S l.castSucc))
            (handleSet ε η H (strandProjection c k) (strandChart c k) V) r') ∧
        ∀ ε, arcPlanes c k (-η ^ 2) 0 (sideArc ε η) V ⊆ overPlanes (fibre (n + 1) (c' η)) N ∧
          IsExactFor (fun q => Φ q.fst + N₁ * (‖q.snd‖ ^ 2 / 4))
            (arcPlanes c k (-η ^ 2) 0 (sideArc ε η) V) ∧
          IsTrace (2 * (n + 1)) (arcBundle c k (-η ^ 2) 0 (sideArc ε η) K)
            (fun S => arcBundle c k (-η ^ 2) 0 (sideArc ε η) (L S))
            (arcPlanes c k (-η ^ 2) 0 (sideArc ε η) V) r := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hP : ContDiff ℝ ∞ (strandProjection c k) :=
    (contDiff_strandProjection.restrict_scalars ℝ).of_le le_top
  have hP' := fun {Q} => strandProjection_spec (Q := Q) hn hc hk
  have hΨ : ContDiff ℝ ∞ (strandChart c k) :=
    (contDiff_strandChart.restrict_scalars ℝ).of_le le_top
  have hd : Differentiable ℂ (strandChart c k) := contDiff_strandChart.differentiable (by simp)
  have hg : IsMetricFamily fun x : ℝ × (Slice n × Matrix (Fin 2) (Fin 2) ℂ) =>
      splitMetric 1 (strandProjection c k x.2.1) := by
    refine ⟨?_, fun _ => posDef_splitMetric one_pos _⟩
    have h := contDiff_splitMetric.comp ((contDiff_const (c := (1 : ℝ))).prodMk
      (hP.comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := Slice n × Matrix (Fin 2) (Fin 2) ℂ)).fst))
    exact h
  have hA := (isCompact_fibre hn (isCompact_singleton (x := (0 : ℝ))) (continuous_const (y := c))
    R).image continuous_snd
  obtain ⟨δ, hδ, hT, H⟩ := (isCoreChart_strandChart hn hc hk).exists_isPotentialFamily hn
    contDiff_const (c' := fun p => c' p.2) (hc'.comp continuous_snd) (fun _ _ => by
      rw [hcc, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k), hk]
      simp only [Complex.ofReal_zero, zero_pow two_ne_zero, C_0]
      ring) hg R
  have hi : InjOn (strandChart c k) (coreTube (fun _ => c) R δ 0) := hT.injOn 0 h01
  have hid : ∀ z ∈ coreTube (fun _ => c) R δ 0, Injective (fderiv ℂ (strandChart c k) z) :=
    hT.injective_fderiv 0 h01
  filter_upwards [H, eventually_norm_sideMatrix_lt hA hP.continuous (by
    rintro _ ⟨x, hx, rfl⟩
    exact hP' hx.2.1) hδ, self_mem_nhdsWithin] with η ⟨Φ, hΦ, N₁, hN, hN'⟩ h1 hη
  have hηpos : 0 < η := hη
  obtain ⟨R', hR'⟩ := hΦ.flat
  have hΦ0 : ContDiff ℝ ∞ (Φ 0) := hΦ.contDiff.comp (contDiff_prodMk_right 0)
  have hΦd := hΦ0.differentiable (by simp)
  -- the matrices with the entries of the three points give points of the fibre
  have hf : ∀ {Q v} {a e q : ℂ}, Q ∈ fibre n c → ‖v‖ = 1 → e = a ^ 2 - η ^ 2 →
      q ^ 2 * (1 - (splitEntry (strandProjection c k Q) v : ℂ) ^ 2) = a * (a ^ 2 - η ^ 2) →
        strandChart c k (Q, crossMatrix (strandProjection c k Q)
          (splitPauli (strandProjection c k Q) v) a e q) ∈ fibre (n + 1) (c' η) :=
    fun {Q v a e q} hQ hv he hq => by
      obtain ⟨h3, h4⟩ := hP' hQ
      refine strandChart_mem_fibre hn hc hk hQ (p := -(η : ℂ) ^ 2) (q := 0) ?_ ?_ ?_
      · rw [(trace_mul_crossMatrix h3 h4).1, (trace_mul_crossMatrix h3 h4).2, he]
        ring
      · rw [det_crossMatrix h3 h4 hv, hq, he]
        ring
      · rw [hcc]
        simp only [C_0, C_neg]
        ring
  refine ⟨Φ 0, N₁, hN, ⟨hΦ0.comp contDiff_snd, fun _ _ => hΦ.levi_pos 0 h01, one_pos, R',
    fun _ _ => hR' 0 h01⟩, fun {N K L V r} hV hVF he hVR => ⟨fun H hH ε => ?_, fun ε => ?_⟩⟩
  · have h2 : ∀ p ∈ V, ∀ v ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ∀ t,
        H.cap (splitEntry (strandProjection c k p.fst) v) ≤ t ^ 2 + 1 →
          (p.fst, handleMatrix ε η H (strandProjection c k p.fst) v t) ∈
            coreTube (fun _ => c) R δ 0 := fun p hp v hv t ht =>
      ⟨hVF hp, hVR p hp, (h1 ε _ ⟨(0, p.fst), ⟨rfl, hVF hp, hVR p hp⟩, rfl⟩ v hv).2 hH t ht⟩
    have h3 : ∀ p ∈ V, ∀ v ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ∀ t,
        H.cap (splitEntry (strandProjection c k p.fst) v) ≤ t ^ 2 + 1 →
          strandChart c k (p.fst, handleMatrix ε η H (strandProjection c k p.fst) v t) ∈
            fibre (n + 1) (c' η) := fun p hp v hv t ht => by
      obtain ⟨h3, h4⟩ := hP' (hVF hp)
      have hv' := mem_sphere_zero_iff_norm.1 hv
      obtain ⟨-, h5⟩ := hH.sq_block _ (abs_le.1 (splitEntry_spec h3 h4 hv').2) t ht
      refine hf (hVF hp) hv' (by cases ε <;> simp) ?_
      rw [mul_pow, mul_assoc]
      rw [h5]
      cases ε <;> simp
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨p, hp, v, hv, s, t, ⟨hu, hs⟩, rfl⟩
      exact h3 p hp v hv t (hs ▸ le_add_of_nonneg_right (hH.isEvenProfile.nonneg s))
    · exact hH.isExactFor_handleSet hV hVF he contDiff_strandProjection (fun Q hQ => hP' hQ) hd hΨ
        hi hid h2 hΦd fun p hp v hv t ht => hN' 0 h01 _ (h2 p hp v hv t ht) (h3 p hp v hv t ht)
    · exact hH.isTrace_handleSet hη hV hVF hP (fun Q hQ => hP' hQ) hΨ hi (fun z hz =>
        (congrArg (fun L : _ →L[ℝ] _ => Injective L)
          ((hd z).hasFDerivAt.restrictScalars ℝ).fderiv).mpr (hid z hz)) h2
  · have h2 : ∀ x ∈ V ×ˢ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        sidePoint ε η (strandProjection c k) x ∈ coreTube (fun _ => c) R δ 0 := fun x hx => by
      have h2 : x.1.fst ∈ fibre n c := hVF hx.1
      have h3 := hVR x.1 hx.1
      exact ⟨h2, h3, (h1 ε _ ⟨(0, x.1.fst), ⟨rfl, h2, h3⟩, rfl⟩ x.2 hx.2).1⟩
    have h3 : ∀ x ∈ V ×ˢ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        strandChart c k (sidePoint ε η (strandProjection c k) x) ∈ fibre (n + 1) (c' η) :=
      fun x hx => by
        obtain ⟨h3, h4⟩ := hP' (hVF hx.1)
        have hv := mem_sphere_zero_iff_norm.1 hx.2
        have h5 := sq_sideBlock hηpos (abs_le.1 (splitEntry_spec h3 h4 hv).2).1
        refine hf (hVF hx.1) hv (by push_cast; cases ε <;> simp) ?_
        have h6 : (sideBlock η (splitEntry (strandProjection c k x.1.fst) x.2) : ℂ) ^ 2 =
            η ^ 3 / 8 * (3 + splitEntry (strandProjection c k x.1.fst) x.2) := by
          exact_mod_cast h5
        rw [mul_pow, h6]
        push_cast
        cases ε
        · simp only [Bool.false_eq_true, if_false, Complex.I_sq]
          ring
        · simp only [if_true]
          ring
    have hc : IsSideChart ε η (strandProjection c k) (strandChart c k) V :=
      { pos := hηpos
        contDiff_projection := hP
        projection := fun p hp => hP' (hVF hp)
        contDiff_chart := hΨ
        injOn := hi.mono (forall_mem_image.2 fun x hx => h2 x hx)
        immersive := fun x hx => (congrArg (fun L : _ →L[ℝ] _ => Injective L)
          ((hd _).hasFDerivAt.restrictScalars ℝ).fderiv).mpr (hid _ (h2 x hx)) }
    have h4 : arcPlanes c k (-η ^ 2) 0 (sideArc ε η) V =
        sideMap ε η (strandProjection c k) (strandChart c k) '' V ×ˢ sphere 0 1 :=
      ext fun _ => hc.mem_image_sideMap_iff.symm
    rw [h4]
    refine ⟨?_, ?_, hc.isTrace hV⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact h3 x hx
    · exact hc.isExactFor hV.isSubmanifold hV.isClosed hV.isBounded hVF (fun Q hQ => hP' hQ) he
        contDiff_strandProjection hd hΦd fun x hx => hN' 0 h01 _ (h2 x hx) (h3 x hx)

end SymplecticKhovanov
