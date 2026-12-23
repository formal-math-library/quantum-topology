/-
A small push of a Lagrangian by a Morse function.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.MorseFunction
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.ShortTimes
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.SmallAngles
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Small pushes of a Lagrangian

The Hamiltonian flow of a function `f` moves a Lagrangian `V` in a regular fibre.  If the critical
points of `f` on `V` are finitely many, not degenerate, and critical in the whole space, then for a
short time the image meets `V` in exactly these points, transversely, and the degree of such a point
is its index.

## Main results

* `SymplecticKhovanov.IsMorseOn.eventually_push`: the Lagrangian and its image.
-/

open Set Filter Function Module EmbeddedKahler HigherBord SeidelSmith
open FurtherTheory.SymplecticKhovanov
open scoped ContDiff InnerProductSpace Topology

noncomputable section

namespace SymplecticKhovanov

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {d : ℕ}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] {G : E → W}
  {Y V P : Set E} {f : E → ℝ} {i : E → ℕ} {Φ : ℝ × E → E}

/-- **The push by a Morse function.** -/
theorem IsMorseOn.eventually_push (hf : IsMorseOn V f P i) (hY : IsRegularFibre G Y) (hVY : V ⊆ Y)
    (hV : IsSubmanifold d V) (hVc : IsClosed V)
    (hω : ∀ y ∈ V, ∀ v ∈ tangent V y, ∀ w ∈ tangent V y, symplecticForm v w = 0)
    (hΦ : ContDiff ℝ ∞ Φ) (h0 : ∀ y, Φ (0, y) = y)
    (hadd : ∀ s t y, Φ (s + t, y) = Φ (s, Φ (t, y)))
    (hX : ∀ y ∈ Y, fderiv ℝ Φ (0, y) (1, 0) = hamiltonianField G y (fderiv ℝ f y)) {K : Set E}
    (hK : IsCompact K) (hVK : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ y ∈ V, Φ (t, y) ∈ V → y ∈ K) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), V ∩ (fun y => Φ (t, y)) '' V = P ∧
      (∀ p ∈ P, tangent V p ⊓ tangent ((fun y => Φ (t, y)) '' V) p = ⊥) ∧
      ∀ p ∈ P, ∀ (a b : ℝ) (k : ℤ), |b - a| < 1 / 2 →
        HasMaslovDegree Y p (tangent V p) a (tangent ((fun y => Φ (t, y)) '' V) p) b k →
          k = i p := by
  have hinv : ∀ t y, Φ (-t, Φ (t, y)) = y := fun t y => by rw [← hadd, neg_add_cancel, h0]
  -- the fixed points
  have hP : ∀ p ∈ P, ∀ t, Φ (t, p) = p := fun p hp t => by
    have hd : ∀ s, HasDerivAt (fun s => Φ (s, p)) 0 s := fun s => by
      have h1 : HasDerivAt (fun r => Φ (r, p)) 0 0 := by
        have h2 := ((hΦ.differentiable (by simp) (0, p)).hasFDerivAt).comp_hasDerivAt (0 : ℝ)
          ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) p))
        rwa [hX p (hVY (hf.subset hp)), hf.fderiv_eq_zero p hp, map_zero] at h2
      have h3 : HasFDerivAt (fun y => Φ (s, y)) (fderiv ℝ (fun y => Φ (s, y)) p) (Φ (0, p)) := by
        rw [h0]
        exact ((hΦ.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) p).hasFDerivAt
      have h4 := h3.comp_hasDerivAt (0 : ℝ) h1
      rw [map_zero] at h4
      have h5 := HasDerivAt.comp_sub_const (f := fun r => Φ (s + r, p)) s s (by
        simp only [hadd, sub_self]
        exact h4)
      simpa using h5
    have h1 := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
      (fun s => (hd s).deriv) t 0
    rw [h1, h0]
  -- the derivative of the velocity and the second derivative of the function
  have hVt : ∀ y ∈ V, ∀ v ∈ tangent V y, fderiv ℂ G y v = 0 := fun y hy v hv =>
    (hY.mem_tangent_iff (hVY hy)).1 (Submodule.span_mono (tangentConeAt_mono hVY) hv)
  have hXs : ContDiff ℝ ∞ fun y => fderiv ℝ Φ (0, y) (1, 0) :=
    ((hΦ.fderiv_right (m := ∞) (by simp)).comp (contDiff_const.prodMk contDiff_id)).clm_apply
      contDiff_const
  have hS : ∀ p ∈ P, ∀ v ∈ tangent V p, ∀ w ∈ tangent V p, symplecticForm
      (fderiv ℝ (fun y => fderiv ℝ Φ (0, y) (1, 0)) p v) w = fderiv ℝ (fderiv ℝ f) p v w :=
    fun p hp v hv w hw => by
      have hpV := hf.subset hp
      have h1 := ((hY.contDiffOn_hamiltonianField.contDiffAt (hY.isOpen_regular.mem_nhds
        (hY.surjective p (hVY hpV)))).differentiableAt (by simp)).hasFDerivAt.clm_apply
          ((hf.contDiff.fderiv_right (m := ∞) (by simp)).differentiable (by simp) p).hasFDerivAt
      rw [hY.fderiv_apply_congr (hXs.differentiable (by simp) p) h1.differentiableAt
        (eventually_mem_nhdsWithin.mono fun y hy => hX y hy) (hVY hpV) (hVt p hpV v hv), h1.fderiv,
        hf.fderiv_eq_zero p hp]
      simpa [symplecticForm] using im_inner_hamiltonianField (ℓ := fderiv ℝ (fderiv ℝ f) p v)
        (hVt p hpV w hw)
  have hXP : ∀ y ∈ V, fderiv ℝ Φ (0, y) (1, 0) ∈ tangent V y → y ∈ P := fun y hy h =>
    hf.mem_of_forall y hy fun v hv' => by
      have hv : v ∈ tangent V y := Submodule.subset_span hv'
      rw [← im_inner_hamiltonianField (ℓ := fderiv ℝ f y) (hVt y hy v hv), ← hX y (hVY hy)]
      exact hω y hy _ h v hv
  have hSP : ∀ p ∈ P, ∀ v ∈ tangent V p,
      fderiv ℝ (fun y => fderiv ℝ Φ (0, y) (1, 0)) p v ∈ tangent V p → v = 0 := by
    intro p hp v hv h
    obtain ⟨A, N, hAN, -, hA, hN⟩ := hf.hasIndex p hp
    rw [← tangent] at hAN
    obtain ⟨a, ha, n, hn, rfl⟩ := Submodule.mem_sup.1 (hAN ▸ hv)
    have hw : a - n ∈ tangent V p :=
      hAN ▸ sub_mem (Submodule.mem_sup_left ha) (Submodule.mem_sup_right hn)
    have h1 := (hS p hp _ hv _ hw).symm.trans (hω p (hf.subset hp) _ h _ hw)
    have h2 : fderiv ℝ (fderiv ℝ f) p a n = fderiv ℝ (fderiv ℝ f) p n a :=
      (hf.contDiff.contDiffAt (x := p)).isSymmSndFDerivAt
        (by simpa using WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)) a n
    simp only [map_add, map_sub, add_apply, h2] at h1
    by_cases ha0 : a = 0
    · by_cases hn0 : n = 0
      · rw [ha0, hn0, add_zero]
      · have h3 := hN n hn hn0
        simp only [ha0, map_zero] at h1
        linarith
    · have h3 := hA a ha ha0
      by_cases hn0 : n = 0
      · simp only [hn0, map_zero, zero_apply] at h1
        linarith
      · linarith [hN n hn hn0]
  have hmap : ∀ (t : ℝ) (L : Set E), ∀ p ∈ P, ∀ v ∈ tangent L p,
      fderiv ℝ (fun y => Φ (t, y)) p v ∈ tangent ((fun y => Φ (t, y)) '' L) p := by
    intro t L p hp v hv
    have h1 : HasFDerivWithinAt (fun y => Φ (t, y)) (fderiv ℝ (fun y => Φ (t, y)) p) L p :=
      ((hΦ.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
        p).hasFDerivAt.hasFDerivWithinAt
    have h2 : tangent L p ≤ (tangent ((fun y => Φ (t, y)) '' L) p).comap
        (fderiv ℝ (fun y => Φ (t, y)) p : E →ₗ[ℝ] E) := Submodule.span_le.2 fun w hw => by
      have h3 := h1.mapsTo_tangent_cone hw
      rw [hP p hp t] at h3
      exact Submodule.subset_span h3
    exact h2 hv
  have e1 := (eventually_forall_mem hΦ h0 hV hVc hXP hP hSP hK).filter_mono
    (nhdsWithin_le_nhds (s := Ioi 0))
  have e2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ p ∈ P, -t ≠ 0 → ∀ v ∈ tangent V p,
      fderiv ℝ (fun y => Φ (-t, y)) p v ∈ tangent V p → v = 0 :=
    (hf.finite.eventually_all.2 fun p hp => (continuous_neg.tendsto' (0 : ℝ) 0 neg_zero).eventually
      (eventually_eq_zero_of_mem hΦ h0 (hP p hp) hV (hf.subset hp) (hSP p hp))).filter_mono
        nhdsWithin_le_nhds
  have e3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ p ∈ P, ∀ (Y : Set E) (y : E) (Λ : Submodule ℝ E) (a b : ℝ)
      (k : ℤ), (∀ v ∈ tangent V p, fderiv ℝ (fun y => Φ (t, y)) p v ∈ Λ) → |b - a| < 1 / 2 →
        HasMaslovDegree Y y (tangent V p) a Λ b k → k = i p := by
    refine hf.finite.eventually_all.2 fun p hp => ?_
    obtain ⟨A, N, hAN, hi, hA, hN⟩ := hf.hasIndex p hp
    rw [← tangent] at hAN
    rw [← hi]
    have hAT : A ≤ tangent V p := hAN ▸ le_sup_left
    have hNT : N ≤ tangent V p := hAN ▸ le_sup_right
    have hd : Disjoint A N := Submodule.disjoint_def.2 fun v hv hv' => by
      by_contra h
      exact (hA v hv h).not_gt (hN v hv' h)
    refine eventually_eq_finrank (fun ε hε => eventually_norm_fderiv_sub_le hΦ h0 (hP p hp) hε)
      hAT hNT ?_ (fun v hv h => ?_) fun v hv h => ?_
    · have h1 := Submodule.finrank_sup_add_finrank_inf_eq A N
      rw [hd.eq_bot, finrank_bot, add_zero, hAN] at h1
      exact h1.symm
    · rw [hS p hp v (hAT hv) v (hAT hv)]
      exact hA v hv h
    · rw [hS p hp v (hNT hv) v (hNT hv)]
      exact hN v hv h
  filter_upwards [e1, e2, e3, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)] with t e1 e2 e3 ht ht1
  rw [mem_Ioi] at ht
  refine ⟨Subset.antisymm ?_ fun p hp => ⟨hf.subset hp, p, hf.subset hp, hP p hp t⟩, fun p hp => ?_,
    fun p hp a b k h hk => e3 p hp Y p _ a b k (hmap t V p hp) h hk⟩
  · rintro _ ⟨hy, y, hyV, rfl⟩
    have h1 := e1 y (hVK t ⟨ht, ht1.le⟩ y hyV hy) ht.ne' hyV hy
    exact (congrArg (· ∈ P) (hP y h1 t)).mpr h1
  · refine (Submodule.eq_bot_iff _).2 fun v hv => ?_
    have h1 := hmap (-t) _ p hp v hv.2
    rw [image_image] at h1
    simp only [hinv, image_id'] at h1
    exact e2 p hp (neg_ne_zero.2 ht.ne') v hv.1 h1

end SymplecticKhovanov
