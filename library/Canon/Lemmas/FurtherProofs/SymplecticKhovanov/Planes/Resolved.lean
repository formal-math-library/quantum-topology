/-
Resolutions as submanifolds of the product of a manifold with planes.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.SuspendedFrames
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.AmbientFields
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Planes.Embedding
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Planes.Setting

/-!
# Resolutions in the manifold

A resolution lies in the product of a Hermitian space with planes.  Its preimage in the product of
the embedded manifold with planes has the properties that the shift along the diagonals needs.

## Main results

* `SymplecticKhovanov.IsResolution.isResolved`
-/

open Set Filter EmbeddedKahler HeegaardFloer SeidelSmith FloerAnalysis
open HeegaardFloer.PathCoefficients
open scoped Manifold ContDiff Topology

noncomputable section

namespace SymplecticKhovanov

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {d N : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {ι : M → E} {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {K : Set E} {a : E → ℝ} {L : (Fin N → Bool) → Set E}
  {b : (Fin N → Bool) → E → ℝ} {V : Set (PlaneSpace E N)} {θ : PlaneSpace E N → ℝ} {r : ℝ}

omit [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] in
/-- Far out the points of a resolution move along the axes of all planes. -/
theorem IsResolution.mul_mem {Y : Set E} (h : IsResolution (d := d) Y η K a L b V θ r) {y : E}
    {ζ : Fin N → ℂ} (hy : planePoint y ζ ∈ V) {c : Fin N → ℝ}
    (hc : ∀ k, c k = 1 ∨ r ≤ ‖ζ k‖ ∧ r ≤ ‖c k * ζ k‖) :
    planePoint y (fun k => c k * ζ k) ∈ V := by
  suffices h1 : ∀ s : Finset (Fin N),
      planePoint y (fun k => if k ∈ s then c k * ζ k else ζ k) ∈ V by
    simpa using h1 Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using hy
  | insert k s hk ih =>
    set ξ : Fin N → ℂ := fun i => if i ∈ s then c i * ζ i else ζ i with hξ
    have hξk : ξ k = ζ k := if_neg hk
    have h1 : (fun i => if i ∈ insert k s then c i * ζ i else ζ i) =
        Function.update ξ k (c k * ξ k) := funext fun i => by
      by_cases hi : i = k
      · subst hi
        simp [hξk]
      · simp [hi, hξ]
    rw [h1]
    rcases hc k with h2 | ⟨h2, h3⟩
    · rwa [h2, Complex.ofReal_one, one_mul, Function.update_eq_self]
    · rw [← hξk] at h2 h3
      exact h.update_mem _ ih k h2 (c k) h3

/-- **Resolutions in the manifold.** -/
theorem IsResolution.isResolved [FiniteDimensional ℂ E] (hι : IsKahlerEmbedding (d := d) ι)
    (h : IsResolution (range ι) η K a L b V θ r) :
    IsResolved (d := d) (fun S => ι ⁻¹' L S) (planesEmbedding (2 * r) N ι ⁻¹' V) := by
  have hr : 0 < 2 * r := by linarith [h.pos]
  have hj := isKahlerEmbedding_planesEmbedding (N := N) hr hι
  have hVj : V ⊆ range (planesEmbedding (2 * r) N ι) := by
    rw [range_planesEmbedding hr.ne']
    exact h.isGradedLagrangian.1
  have hinj := injective_mfderiv_of_isKahlerEmbedding hj
  have : FiniteDimensional ℝ (PlaneSpace E N) := by
    have := FiniteDimensional.complexToReal (PlaneSpace E N)
    infer_instance
  have hflat : GLUB.IsFlattened (d := d + N) (planesEmbedding (2 * r) N ι ⁻¹' V) := fun x hx => by
    obtain ⟨P, A, hP, -⟩ := exists_isParametrised_preimage hj.1.isEmbedding hj.1.contMDiff hinj
      h.isGradedLagrangian.2.1 hVj hx
    obtain ⟨χ, hχ, hxχ, -, hT⟩ := hP.exists_chart
    exact ⟨χ, hχ, hxχ, hT⟩
  have hnorm : ∀ z : ℂ, ‖(2 * r) • z‖ = 2 * r * ‖z‖ := fun z => by
    rw [norm_smul, Real.norm_of_nonneg hr.le]
  refine ⟨h.isClosed.preimage hj.1.contMDiff.continuous, hflat, ?_, fun p hp k => ?_,
    fun p hp k hk c hc => ?_, fun S m => ?_, fun k => ?_⟩
  · refine ⟨ι ⁻¹' (WithLp.fst '' (V ∩ {p | ∀ k, ‖p.snd k‖ ≤ r})), ?_, fun p hp => ?_⟩
    · refine Topology.IsClosedEmbedding.isCompact_preimage ⟨hι.1.isEmbedding, hι.2.1⟩ ?_
      obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 h.isBounded
      have := FiniteDimensional.proper ℂ E
      have h1 := ((isCompact_closedBall (0 : E) C).prod
        (isCompact_closedBall (0 : Fin N → ℂ) r)).image (planesEquiv N E one_ne_zero).continuous
      refine (h1.of_isClosed_subset (h.isClosed.inter ?_) fun q hq => ?_).image
        (WithLp.prod_continuous_ofLp 2 E (EuclideanSpace ℂ (Fin N))).fst
      · simp only [ofPred_forall]
        exact isClosed_iInter fun k => isClosed_le (by fun_prop) continuous_const
      · refine ⟨(q.fst, q.snd.ofLp), ⟨?_, ?_⟩, ?_⟩
        · simpa using hC _ (mem_image_of_mem _ hq.1)
        · rw [mem_closedBall_zero_iff]
          exact (pi_norm_le_iff_of_nonneg h.pos.le).2 hq.2
        · exact congrArg (planePoint q.fst) (one_smul ℝ _)
    · let ζ : Fin N → ℂ := (2 * r) • p.2
      let c (k : Fin N) : ℝ := if ‖ζ k‖ ≤ r then 1 else r / ‖ζ k‖
      have hc : ∀ k, r < ‖ζ k‖ → ‖(c k : ℂ) * ζ k‖ = r := fun k hk => by
        have h1 : 0 < ‖ζ k‖ := h.pos.trans hk
        rw [show c k = r / ‖ζ k‖ from if_neg hk.not_ge, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity [h.pos]), div_mul_cancel₀ _ h1.ne']
      refine ⟨_, ⟨h.mul_mem (ζ := ζ) hp (c := c) fun k => ?_, fun k => ?_⟩, rfl⟩
      · rcases le_or_gt ‖ζ k‖ r with hk | hk
        · exact .inl (if_pos hk)
        · exact .inr ⟨hk.le, (hc k hk).ge⟩
      · show ‖(c k : ℂ) * ζ k‖ ≤ r
        rcases le_or_gt ‖ζ k‖ r with hk | hk
        · rwa [show c k = 1 from if_pos hk, Complex.ofReal_one, one_mul]
        · exact (hc k hk).le
  · have h1 := h.mem_quadrants _ hp k
    have h2 := h.mem_axes _ hp k
    have h3 : (planesEmbedding (2 * r) N ι p).snd k = (2 * r) • p.2 k := rfl
    rw [h3] at h1 h2
    rw [hnorm] at h2
    simp only [Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul] at h1 h2
    refine ⟨?_, fun h4 => ?_⟩
    · have h4 : 2 * r * (p.2 k).re * (2 * r * (p.2 k).im) =
          (2 * r) ^ 2 * ((p.2 k).re * (p.2 k).im) := by ring
      rw [h4] at h1
      exact nonneg_of_mul_nonneg_right h1 (by positivity)
    · rcases h2 (by nlinarith [h.pos]) with h5 | h5
      · rw [(mul_eq_zero.1 h5).resolve_left hr.ne', zero_mul]
      · rw [(mul_eq_zero.1 h5).resolve_left hr.ne', mul_zero]
  · have h1 := h.update_mem _ hp k (by
      show r ≤ ‖(2 * r) • p.2 k‖
      rw [hnorm]
      nlinarith [h.pos]) c (by
      show r ≤ ‖(c : ℂ) * (2 * r) • p.2 k‖
      rw [mul_smul_comm, hnorm]
      nlinarith [h.pos])
    refine (congrArg (fun ζ : Fin N → ℂ => planePoint (ι p.1) ζ) (funext fun i => ?_)).subst
      (motive := (· ∈ V)) h1
    by_cases hi : i = k
    · subst hi
      simp only [Function.update_self, Pi.smul_apply]
      exact mul_smul_comm (2 * r) (c : ℂ) (p.2 i)
    · simp only [Function.update_of_ne hi, Pi.smul_apply]
      rfl
  · have h1 : ∀ k, ‖corner r S k‖ = r := fun k => by
      unfold corner
      split_ifs <;> simp [abs_of_pos h.pos]
    have h2 : (2 * r) • corner 2 S = fun k => ((4 : ℝ) : ℂ) * corner r S k := funext fun k => by
      simp only [Pi.smul_apply, corner, Complex.real_smul]
      split_ifs <;> (push_cast; ring)
    refine Iff.trans ?_ (h.mem_corner_iff S (ι m))
    show planePoint (ι m) ((2 * r) • corner 2 S) ∈ V ↔ _
    rw [h2]
    have h3 : ∀ k, ‖((4 : ℝ) : ℂ) * corner r S k‖ = 4 * r := fun k => by
      rw [norm_mul, h1, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    refine ⟨fun h4 => ?_, fun h4 => h.mul_mem h4 (c := fun _ => 4) fun k =>
      .inr ⟨(h1 k).ge, by linarith [h3 k, h.pos]⟩⟩
    have h5 : (fun k => ((1 / 4 : ℝ) : ℂ) * (((4 : ℝ) : ℂ) * corner r S k)) = corner r S :=
      funext fun k => by
        push_cast
        ring
    have h6 := h.mul_mem h4 (c := fun _ => 1 / 4) fun k =>
      .inr ⟨by linarith [h3 k, h.pos], (congrFun h5 k).symm ▸ (h1 k).ge⟩
    rwa [h5] at h6
  · have hT : ∀ x, planesEmbedding (2 * r) N ι x ∈ V →
        (tangent V (planesEmbedding (2 * r) N ι x) : Set (PlaneSpace E N)) =
          differentialAt (d := d + N) (planesEmbedding (2 * r) N ι) x ''
            tangentVectors (d := d + N) (planesEmbedding (2 * r) N ι ⁻¹' V) x := fun x hx => by
      have h1 := tangent_image_eq hj hflat (m := x) hx
      rwa [image_preimage_eq_of_subset hVj] at h1
    obtain ⟨A, hA, hAV⟩ := exists_field_of_local hj.1.isEmbedding hj.1.contMDiff hinj h.isClosed hVj
      (τ := fun q => tangent V q)
      (c := fun q v => {w | w ∈ tangent V q ∧ w.snd = EuclideanSpace.single k (v.snd k)})
      (fun q v w hw w' hw' a b _ _ hab => ⟨add_mem (Submodule.smul_mem _ _ hw.1)
        (Submodule.smul_mem _ _ hw'.1), by
          show a • w.snd + b • w'.snd = _
          rw [hw.2, hw'.2, ← add_smul, hab, one_smul]⟩)
      (fun x hx v _ w hw => by
        obtain ⟨w', -, hw'⟩ := (hT x hx).subset hw.1
        exact ⟨w', hw'⟩) fun p hp => h.exists_splitting p hp k
    refine ⟨A, fun x₀ => (hA x₀).mono (prod_mono (subset_univ _) Subset.rfl), fun p hp v hv => ?_⟩
    obtain ⟨h1, h2⟩ := hAV p hp v ((hT p hp).superset (mem_image_of_mem _ hv))
    obtain ⟨w, hw, hwA⟩ := (hT p hp).subset h1
    have h3 : w = A p v := hinj p hwA
    refine ⟨h3 ▸ hw, ?_⟩
    have h4 : ∀ (u : Fin (d + N) → ℂ) i, (differentialAt (d := d + N)
        (planesEmbedding (2 * r) N ι) p u).snd i = (2 * r) • ((joinEquiv d N).symm u).2 i :=
      fun u i => by
        obtain ⟨u, rfl⟩ := (joinEquiv d N).surjective u
        rw [differentialAt_planesEmbedding hr.ne' hι.1.contMDiff,
          ContinuousLinearEquiv.symm_apply_apply]
        rfl
    funext i
    have h5 := congrFun (congrArg WithLp.ofLp h2) i
    have h6 := (h4 (A p v) i).symm.trans h5
    have h7 : (differentialAt (d := d + N) (planesEmbedding (2 * r) N ι) p v).snd k =
      (2 * r) • ((joinEquiv d N).symm v).2 k := h4 v k
    have h8 : (EuclideanSpace.single k ((differentialAt (d := d + N)
        (planesEmbedding (2 * r) N ι) p v).snd k)) i =
        (2 * r) • (Pi.single k (((joinEquiv d N).symm v).2 k) : Fin N → ℂ) i := by
      rw [h7]
      by_cases hi : i = k
      · subst hi
        simp
      · simp [hi]
    exact smul_right_injective ℂ hr.ne' (h6.trans h8)

end SymplecticKhovanov
