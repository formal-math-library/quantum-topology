/-
An arc between the two new points of a capped surface is that of a dual circle.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.DualArcs
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.StraightDual

/-!
# Dual circles from arcs

A smooth embedded arc of the capped surface between the two new points, which is a ray of one angle
near both of them, is closed up across the strip of the cut to a dual circle.

## Main results

* `FurtherProofs.FloerNaturality.Cut.exists_dual_along_arc`: the dual circle with its formula;
* `FurtherProofs.FloerNaturality.Cut.exists_dual_of_arc`: the dual circle.
-/

noncomputable section

open Set Filter Topology Canon
open scoped Manifold ContDiff

namespace FurtherProofs.FloerNaturality

open BasedSurface

/-- A curve with non-zero velocity in a local chart has non-zero velocity. -/
theorem mfderiv_comp_ne_zero {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M] {f : ℝ × ℝ → M}
    {a : ℝ → ℝ × ℝ} {t : ℝ} (hf : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ f (a t))
    (ha : DifferentiableAt ℝ a t) (hd : deriv a t ≠ 0) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun t => f (a t)) t ≠ 0 := fun h0 => by
  let A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f (a t)
  have hA : Function.Injective A := (bijective_differential hf (by simp)).1
  have h1 := (hf.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt.comp t
    ha.hasFDerivAt.hasMFDerivAt
  have h2 : A (deriv a t) = 0 := DFunLike.congr_fun (h1.mfderiv.symm.trans h0) (1 : ℝ)
  exact hd (hA (h2.trans (map_zero A).symm))

variable {F : BasedSurface}

section

variable (K : Cut F) {α : ℝ → K.base} {θ : ℝ}
  (hα : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) ∞ α (Ioo (-1) 1))
  (hα' : ∀ t ∈ Ioo (-1 : ℝ) 1, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) α t ≠ 0) (hinj : InjOn α (Ioo (-1) 1))
  (hoff : ∀ t ∈ Ioo (-1 : ℝ) 1, α t ∉ insert K.base.point K.cap.centres)
  (h₁ : ∀ᶠ r in 𝓝[>] 0, α (r - 1) = K.cap.disc₁ (turnPolar (θ, r)))
  (h₂ : ∀ᶠ r in 𝓝[>] 0, α (1 - r) = K.cap.disc₂ (turnPolar (θ, r)))
include hα hα' hinj hoff h₁ h₂

/-- **A dual circle along an arc** that is a ray of the same angle near both new points. -/
theorem Cut.exists_dual_along_arc : ∃ e : K.Dual, e.arc = K.cap.centres ∪ α '' Ioo (-1) 1 ∧
    e.curve 0 ∈ K.curve.range ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, e.curve t = K.cap.invFun (α (2 * t - 1)) := by
  classical
  set x : ℝ → ℝ := fun t => 2 * Int.fract t - 1 with hx
  set γ : ℝ → F := fun t =>
    if Int.fract t = 0 then K.cap.band (θ, 0) else K.cap.invFun (α (x t)) with hγ
  have hmem : ∀ {t}, Int.fract t ≠ 0 → x t ∈ Ioo (-1 : ℝ) 1 := fun {t} ht => by
    have h1 := Int.fract_lt_one t
    have h2 := (Int.fract_nonneg t).lt_of_ne' ht
    constructor <;> simp only [hx] <;> linarith
  have hc : ∀ {t}, Int.fract t ≠ 0 → α (x t) ∈ K.cap.centresᶜ := fun {t} ht h =>
    hoff _ (hmem ht) (Or.inr h)
  have hγ1 : ∀ {t}, Int.fract t ≠ 0 → γ t = K.cap.invFun (α (x t)) := fun {t} ht => if_neg ht
  have hγ0 : ∀ {t}, Int.fract t = 0 → γ t = K.cap.band (θ, 0) := fun {t} ht => if_pos ht
  have hto : ∀ {t}, Int.fract t ≠ 0 → K.cap.toFun (γ t) = α (x t) := fun {t} ht => by
    rw [hγ1 ht]
    exact K.cap.rightInvOn (hc ht)
  have hnot : ∀ {t}, Int.fract t ≠ 0 → γ t ∉ K.curve.range := fun {t} ht => by
    rw [hγ1 ht]
    exact K.cap.mapsTo_invFun (hc ht)
  -- near an integer the curve is a line of the strip
  have hstrip : ∀ n : ℤ, γ =ᶠ[𝓝 (n : ℝ)] K.cap.band ∘ fun t => (θ, 2 * (t - n)) := fun n => by
    obtain ⟨ε, hε, h₁⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.1 (h₁.and h₂)
    have hinv : ∀ s : ℝ, s ≠ 0 → K.cap.invFun (K.cap.toFun (K.cap.band (θ, s))) =
        K.cap.band (θ, s) := fun s hs => K.cap.leftInvOn (K.band_notMem hs)
    filter_upwards [Ioo_mem_nhds (a := n - min 1 (ε / 2)) (b := n + min 1 (ε / 2))
      (sub_lt_self _ (by positivity)) (lt_add_of_pos_right _ (by positivity))] with s hs
    have h3 := min_le_left 1 (ε / 2)
    have h4 := min_le_right 1 (ε / 2)
    rcases lt_trichotomy s n with h | rfl | h
    · have hfl : Int.fract s = s - n + 1 := Int.fract_eq_iff.2
        ⟨by linarith [hs.1], by linarith, n - 1, by push_cast; ring⟩
      have hr := (h₁ (x := 2 * (n - s)) ⟨by linarith, by linarith [hs.1]⟩).2
      rw [hγ1 (by rw [hfl]; linarith [hs.1]), hx]
      simp only [hfl]
      rw [show 2 * (s - n + 1) - 1 = 1 - 2 * (n - s) by ring, hr,
        show 2 * (n - s) = -(2 * (s - n)) by ring]
      exact (congrArg K.cap.invFun (K.cap.toFun_band_neg (θ, 2 * (s - n))
        (by simp only; linarith)).symm).trans (hinv _ (by linarith))
    · simp [hγ0]
    · have hfl : Int.fract s = s - n := Int.fract_eq_iff.2
        ⟨by linarith, by linarith [hs.2], n, by ring⟩
      have hr := (h₁ (x := 2 * (s - n)) ⟨by linarith, by linarith [hs.2]⟩).1
      rw [hγ1 (by rw [hfl]; linarith), hx]
      simp only [hfl]
      rw [hr]
      exact (congrArg K.cap.invFun (K.cap.toFun_band_pos (θ, 2 * (s - n))
        (by simp only; linarith)).symm).trans (hinv _ (by linarith))
  -- elsewhere it is the arc
  have harc : ∀ t, Int.fract t ≠ 0 → ∀ᶠ s in 𝓝 t, Int.fract s ≠ 0 ∧
      x s = 2 * (s - ⌊t⌋) - 1 := fun t ht => by
    filter_upwards [Ioo_mem_nhds (a := (⌊t⌋ : ℝ)) (b := ⌊t⌋ + 1)
      ((Int.floor_le t).lt_of_ne fun h => ht (by rw [Int.fract, h, sub_self]))
      (Int.lt_floor_add_one t)] with s hs
    have h : Int.fract s = s - ⌊t⌋ := by rw [Int.fract, Int.floor_eq_iff.2 ⟨hs.1.le, hs.2⟩]
    exact ⟨by rw [h]; linarith [hs.1], by rw [hx, ← h]⟩
  have he := K.cap.isAnnularBand_band
  have hline : ∀ n : ℤ, HasDerivAt (fun t : ℝ => (θ, 2 * (t - n))) (0, 2) (n : ℝ) := fun n => by
    simpa using (hasDerivAt_const (n : ℝ) θ).prodMk
      (((hasDerivAt_id (n : ℝ)).sub_const _).const_mul 2)
  have hsm : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ := fun t => by
    by_cases ht : Int.fract t = 0
    · obtain ⟨n, rfl⟩ := Int.fract_eq_zero_iff.1 ht
      refine ContMDiffAt.congr_of_eventuallyEq ?_ (hstrip n)
      exact he.contMDiff.contMDiffAt.comp _ (ContDiff.contMDiff (by fun_prop)).contMDiffAt
    · have hx' : ContDiff ℝ ∞ fun s : ℝ => 2 * (s - ⌊t⌋) - 1 := by fun_prop
      have hxt := (harc t ht).self_of_nhds.2
      refine ContMDiffAt.congr_of_eventuallyEq
        (f := K.cap.invFun ∘ α ∘ fun s => 2 * (s - ⌊t⌋) - 1) ?_ ?_
      · refine ContMDiffAt.comp t (K.cap.contMDiffOn_invFun.contMDiffAt ?_)
          (ContMDiffAt.comp t (hα.contMDiffAt ?_) hx'.contMDiff.contMDiffAt)
        · refine (Set.toFinite _).isClosed.isOpen_compl.mem_nhds ?_
          show α (2 * (t - ⌊t⌋) - 1) ∈ _
          exact hxt ▸ hc ht
        · exact isOpen_Ioo.mem_nhds (hxt ▸ hmem ht)
      · filter_upwards [harc t ht] with s hs
        rw [hγ1 hs.1, hs.2]
        rfl
  have hvel : ∀ n : ℤ, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ n (1 : ℝ) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) K.cap.band (θ, 0) (0, 2) := fun n => by
    have h := ((he.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt.comp (n : ℝ)
      (hline n).hasFDerivAt.hasMFDerivAt).congr_of_eventuallyEq (hstrip n)
    rw [h.mfderiv]
    show mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) K.cap.band (θ, 2 * ((n : ℝ) - n)) ((1 : ℝ) • (0, 2)) = _
    rw [sub_self, mul_zero]
    exact congrArg _ (one_smul ℝ ((0, 2) : ℝ × ℝ))
  let δ : SimpleClosedCurve (𝓡 2) F :=
    { toFun := γ
      contMDiff_toFun := hsm
      periodic := fun t => by simp only [hγ, hx, Int.fract_add_one]
      injective_mod := fun s t h => by
        suffices h : Int.fract t = Int.fract s by
          obtain ⟨n, hn⟩ := Int.fract_eq_fract.1 h
          exact ⟨n, by linarith⟩
        by_cases hs : Int.fract s = 0 <;> by_cases ht : Int.fract t = 0
        · rw [hs, ht]
        · exact (hnot ht (h ▸ hγ0 hs ▸ ⟨θ, (K.cap.band_core θ).symm⟩)).elim
        · exact (hnot hs (h ▸ hγ0 ht ▸ ⟨θ, (K.cap.band_core θ).symm⟩)).elim
        · have := hinj (hmem ht) (hmem hs)
            ((hto ht).symm.trans ((congrArg _ h.symm).trans (hto hs)))
          simp only [hx] at this
          linarith
      immersion := fun t h => by
        by_cases ht : Int.fract t = 0
        · obtain ⟨n, rfl⟩ := Int.fract_eq_zero_iff.1 ht
          have := (he.bijective_mfderiv (θ, 0)).1 (((hvel n).symm.trans h).trans (map_zero _).symm)
          exact two_ne_zero (congrArg Prod.snd this)
        · have h1 : K.cap.toFun ∘ γ =ᶠ[𝓝 t] α ∘ fun s => 2 * (s - ⌊t⌋) - 1 := by
            filter_upwards [harc t ht] with s hs
            rw [Function.comp_apply, hto hs.1, hs.2]
            rfl
          have h2 : HasDerivAt (fun s : ℝ => 2 * (s - ⌊t⌋) - 1) 2 t := by
            simpa using (((hasDerivAt_id t).sub_const (⌊t⌋ : ℝ)).const_mul 2).sub_const 1
          have hxt := (harc t ht).self_of_nhds.2
          have h3 := ((hα.contMDiffAt (isOpen_Ioo.mem_nhds (hxt ▸ hmem ht))).mdifferentiableAt
            (by simp)).hasMFDerivAt.comp t h2.hasFDerivAt.hasMFDerivAt
          have h4 := ((K.cap.contMDiffOn_toFun.contMDiffAt
            (K.curve.isCompact_range.isClosed.isOpen_compl.mem_nhds (hnot ht))).mdifferentiableAt
            (by simp)).hasMFDerivAt.comp t (hsm.mdifferentiableAt (by simp)).hasMFDerivAt
          have h5 := DFunLike.congr_fun
            (hasMFDerivAt_unique h3 (h4.congr_of_eventuallyEq h1.symm)) (1 : ℝ)
          set D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ) (𝓡 2) α (2 * (t - ⌊t⌋) - 1)
          have h6 : D ((1 : ℝ) • 2) = 0 := h5.trans ((congrArg
            (mfderiv (𝓡 2) (𝓡 2) K.cap.toFun (γ t)) h).trans (ContinuousLinearMap.map_zero _))
          refine hα' _ (hxt ▸ hmem ht) (ContinuousLinearMap.ext_ring (f := D) ?_)
          rw [one_smul, ← mul_one (2 : ℝ), ← smul_eq_mul, map_smul] at h6
          exact (smul_eq_zero.1 h6).resolve_left two_ne_zero }
  have hcore : K.cap.band (θ, 0) ∈ K.curve.range := ⟨θ, (K.cap.band_core θ).symm⟩
  refine ⟨⟨δ, ?_, ?_, K.cap.band (θ, 0), ?_⟩, congrArg _ (ext fun y => ⟨?_, ?_⟩),
    (hγ0 Int.fract_zero).symm ▸ hcore, fun t ht => ?_⟩
  · rintro ⟨t, ht : γ t = F.point⟩
    by_cases h0 : Int.fract t = 0
    · exact K.notMem (ht ▸ hγ0 h0 ▸ hcore)
    · exact hoff _ (hmem h0) (Or.inl ((hto h0).symm.trans (congrArg _ ht)))
  · intro s t (hst : K.curve s = γ t)
    have h0 : Int.fract t = 0 := not_not.1 fun h0 => hnot h0 (hst ▸ ⟨s, rfl⟩)
    obtain ⟨n, rfl⟩ := Int.fract_eq_zero_iff.1 h0
    obtain ⟨-, m, hm : θ = s + m⟩ := he.injective_mod (s, 0) (θ, 0)
      ((K.cap.band_core s).trans (hst.trans (hγ0 h0)))
    have h1 := velocity_eq_of_band he (γ := K.curve) (t := s) (c := fun u => (u + m, 0))
      (.of_forall fun u => ((K.cap.band_core _).trans
        (mul_one (m : ℝ) ▸ K.curve.periodic.int_mul m u)).symm)
      (((hasDerivAt_id s).add_const (m : ℝ)).prodMk (hasDerivAt_const s 0))
    rw [show δ.velocity n = _ from hvel n, h1, ← hm]
    set D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) K.cap.band (θ, 0)
    refine eq_top_iff.2 fun v _ => ?_
    obtain ⟨⟨a, b⟩, rfl⟩ : ∃ w, D w = v := (he.bijective_mfderiv (θ, 0)).2 v
    refine Submodule.mem_span_pair.2 ⟨a, b / 2, ?_⟩
    show a • D (1, 0) + (b / 2) • D (0, 2) = D (a, b)
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  · ext y
    constructor
    · rintro ⟨hy, t, rfl⟩
      by_contra h
      exact hnot (fun h0 => h (hγ0 h0)) hy
    · rintro rfl
      exact ⟨hcore, 0, hγ0 Int.fract_zero⟩
  · rintro ⟨-, ⟨⟨t, rfl⟩, ht⟩, rfl⟩
    have h0 : Int.fract t ≠ 0 := fun h0 => ht ((hγ0 h0).symm ▸ hcore : γ t ∈ K.curve.range)
    exact ⟨x t, hmem h0, (hto h0).symm⟩
  · rintro ⟨r, hr, rfl⟩
    have h0 : Int.fract ((r + 1) / 2) = (r + 1) / 2 :=
      Int.fract_eq_self.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have h1 : Int.fract ((r + 1) / 2) ≠ 0 := by rw [h0]; linarith [hr.1]
    refine ⟨γ ((r + 1) / 2), ⟨⟨_, rfl⟩, hnot h1⟩, (hto h1).trans (congrArg α ?_)⟩
    simp only [hx, h0]
    ring
  · have h0 : Int.fract t = t := Int.fract_eq_self.2 ⟨ht.1.le, ht.2⟩
    refine (hγ1 (h0.symm ▸ ht.1.ne')).trans ?_
    simp only [hx, h0]

/-- **A dual circle from an arc** that is a ray of the same angle near both new points. -/
theorem Cut.exists_dual_of_arc : ∃ e : K.Dual, e.arc = K.cap.centres ∪ α '' Ioo (-1) 1 :=
  (K.exists_dual_along_arc hα hα' hinj hoff h₁ h₂).imp fun _ h => h.1

end

end FurtherProofs.FloerNaturality

end
