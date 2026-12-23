/-
The fibre of a map to the circle without one of its sheets.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Splitting
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Proofs.Levels
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.Sheets

/-!
# A fibre without one of its sheets

Let the fibre of `G` have one more sheet than that of `B`, parallel to the fibre of `A`.  Then `G`
is homotopic to the product of `A` and `B`, the complexities add up, and the fibre of `B` is regular
and connected if that of `G` is.  The fibres of `A` and `B` meet in one closed curve, so the label
has an odd product with a map on the fibre of `B`.

## Main results

* `FurtherProofs.PropertyP.HasMoreSheet.exists_eq_mul_exp`
* `FurtherProofs.PropertyP.HasMoreSheet.complexity_eq`
* `FurtherProofs.PropertyP.HasMoreSheet.isConnected`
* `FurtherProofs.PropertyP.HasMoreSheet.exists_odd`
-/

open scoped Manifold ContDiff ComplexConjugate
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP.HasMoreSheet

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  {b A B G : N → ℂ} {J : S × ℝ → N} {ρ : ℝ} {g : S → ℂ} {μ ν : ℝ → ℝ}
  (h : HasMoreSheet b A B G J ρ g μ ν) (hA : IsCircleMap A)

include h hA

/-- **The map with more sheets is a product**, up to homotopy. -/
theorem exists_eq_mul_exp : ∃ φ : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ φ ∧
    ∀ x, G x = A x * B x * Complex.exp (φ x * Complex.I) := by
  have h0 : ∀ t ≤ -(ρ / 2), ν t - μ t = 0 := fun t ht => sub_eq_zero.2 (h.eq_of_le ht)
  have h1 : ∀ t ≥ ρ / 2, ν t - μ t = 2 * Real.pi * (1 : ℕ) := fun t ht => by
    rw [h.eq_of_ge ht]
    simp
  obtain ⟨φ, hφ, hφA⟩ := hA.exists_eq_pow_mul_exp h.lt_pi (h.contDiff_more.sub h.contDiff) h0 h1
  refine ⟨φ, hφ, fun x => ?_⟩
  have h2 : G x = B x * Complex.exp ((ν (A x).arg - μ (A x).arg : ℝ) * Complex.I) := by
    rcases lt_or_ge |(A x).arg| ρ with hx | hx
    · obtain ⟨s, hs⟩ := h.isCollar.exists_eq x hx
      have h3 := h.apply_collar s (abs_lt.1 hx)
      have h4 := h.more_collar s (abs_lt.1 hx)
      rw [hs] at h3 h4
      rw [h3, h4, mul_assoc, ← Complex.exp_add]
      push_cast
      ring_nf
    · have hρ := h.isCollar.pos
      rw [h.eq_off x (by linarith)]
      rcases le_abs.1 hx with h3 | h3
      · rw [h1 _ (by linarith)]
        simp
      · rw [h0 _ (by linarith)]
        simp
  rw [h2, hφA, pow_one]
  ring

/-- **The fibre of the map with fewer sheets is connected.** -/
theorem isConnected [IsManifold (𝓡 2) ∞ S] [CompactSpace S] (hc : IsConnected {x | G x = 1}) :
    IsConnected {x | B x = 1} := by
  have hρ := h.isCollar.pos
  have h1 := h.lt_left
  have h2 := h.lt_right
  have h3 := Real.pi_pos
  refine h.isCollar.isConnected_of_turn hA h.lt_pi h.isCrossing h.contDiff_more h.contDiff
    h.deriv_more_pos h.deriv_pos ?_ (by linarith) (fun s _ => h.more_collar s)
    (fun s _ => h.apply_collar s) (fun x hx => (h.eq_off x hx).symm) hc
  rw [h.eq_of_le (by linarith), h.eq_of_ge (by linarith)]
  linarith

variable (hG : IsCircleMap G)

include hG

theorem isCircleMap : IsCircleMap B := by
  obtain ⟨φ, hφ, hφG⟩ := h.exists_eq_mul_exp hA
  have hL := hA.mul (.exp hφ)
  convert hG.mul hL.star using 2 with x
  have h1 := Complex.mul_conj (A x * Complex.exp (φ x * Complex.I))
  rw [Complex.normSq_eq_norm_sq, hL.norm_eq_one, one_pow, Complex.ofReal_one] at h1
  rw [hφG]
  linear_combination -B x * h1

section Regular

variable (hr : ∀ x, G x = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℂ) G x ≠ 0)

include hr

theorem mfderiv_ne_zero {x : N} (hx : B x = 1) : mfderiv (𝓡 3) 𝓘(ℝ, ℂ) B x ≠ 0 :=
  h.isCollar.mfderiv_ne_zero_of_turn hA h.isCrossing.norm_eq_one (h.isCircleMap hA hG) h.contDiff
    h.deriv_pos (fun s _ => h.apply_collar s) (fun x hx => (h.eq_off x hx).symm) hr hx

/-- **The complexities add up.** -/
theorem complexity_eq [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] [IsManifold (𝓡 2) ∞ S]
    [T2Space S] [CompactSpace S] [ConnectedSpace S] :
    complexity G = complexity A + complexity B := by
  rw [h.isCollar.complexity_eq_sub h.isCrossing hG (h.isCircleMap hA hG) hr
    (fun x => h.mfderiv_ne_zero hA hG hr) h.contDiff_more h.contDiff h.deriv_more_pos h.deriv_pos
    (fun t ht => (h.eq_of_le ht).symm) (j := 1) (fun t ht => by rw [h.eq_of_ge ht]; simp)
    (fun s _ => h.more_collar s) (fun s _ => h.apply_collar s) (fun x hx => (h.eq_off x hx).symm),
    h.isCollar.complexity_eq]
  simp
  ring

end Regular

omit h hA hG in
/-- The derivative along the surface of a collar. -/
private theorem mfderiv_surface {E : N → ℂ} (hE : IsCircleMap E)
    (hJ : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ J) {s : S} {x : N} (hx : J (s, 0) = x)
    (v : EuclideanSpace ℝ (Fin 2)) :
    (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (fun s => E (J (s, 0))) s : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ) v =
      (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) E x : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ)
        ((mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) J (s, 0) :
          EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (v, 0)) := by
  subst hx
  have h1 := ((hE.contMDiff.mdifferentiableAt (x := J (s, 0)) (by simp)).hasMFDerivAt.comp (s, 0)
    (hJ.mdifferentiableAt (by simp)).hasMFDerivAt).comp s
      (hasMFDerivAt_id s |>.prodMk (hasMFDerivAt_const (0 : ℝ) s))
  exact DFunLike.congr_fun h1.mfderiv v

/-- The fibres of `A` and `B` are transverse. -/
private theorem mfderiv_fibre_ne_zero {S' : Type} [TopologicalSpace S']
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S'] {J' : S' × ℝ → N} {ρ' : ℝ} (hJ : IsCollar B J' ρ')
    {s : S'} (hs : A (J' (s, 0)) = 1) :
    mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (fun s => A (J' (s, 0))) s ≠ 0 := by
  intro h1
  have hB := h.isCircleMap hA hG
  have h0 : (0 : ℝ) ∈ Ioo (-ρ) ρ := ⟨neg_lt_zero.2 h.isCollar.pos, h.isCollar.pos⟩
  have h0' : (0 : ℝ) ∈ Ioo (-ρ') ρ' := ⟨neg_lt_zero.2 hJ.pos, hJ.pos⟩
  have hx : |(A (J' (s, 0))).arg| < ρ := by
    rw [hs, Complex.arg_one, abs_zero]
    exact h.isCollar.pos
  obtain ⟨r, hr⟩ := h.isCollar.exists_eq _ hx
  rw [hs, Complex.arg_one] at hr
  let DA : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ := mfderiv (𝓡 3) 𝓘(ℝ, ℂ) A (J' (s, 0))
  let DB : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ := mfderiv (𝓡 3) 𝓘(ℝ, ℂ) B (J' (s, 0))
  let D : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) J (r, 0)
  let D' : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) J' (s, 0)
  have hconst : ∀ {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
      {f : X → ℂ} {z : ℂ} (x : X), (∀ x, f x = z) → mfderiv (𝓡 2) 𝓘(ℝ, ℂ) f x = 0 :=
    fun {X _ _ f z} x hf => by
      rw [show f = fun _ => z from funext hf]
      exact mfderiv_const
  have hA' : ∀ v, DA (D' (v, 0)) = 0 := fun v =>
    (mfderiv_surface hA hJ.contMDiff rfl v).symm.trans (DFunLike.congr_fun h1 v)
  have hB' : ∀ v, DB (D' (v, 0)) = 0 := fun v =>
    (mfderiv_surface hB hJ.contMDiff rfl v).symm.trans (DFunLike.congr_fun (hconst s fun s => by
      rw [hJ.apply_eq s 0 h0', Complex.ofReal_zero, zero_mul, Complex.exp_zero]) v)
  have hA0 : ∀ v, DA (D (v, 0)) = 0 := fun v =>
    (mfderiv_surface hA h.isCollar.contMDiff hr v).symm.trans
      (DFunLike.congr_fun (hconst r fun s => by
        rw [h.isCollar.apply_eq s 0 h0, Complex.ofReal_zero, zero_mul, Complex.exp_zero]) v)
  have hsurj : Function.Surjective D' :=
    ((hJ.isLocalDiffeomorphAt s 0 h0').mfderivToContinuousLinearEquiv (by simp)).surjective
  have hDA : DA ≠ 0 := h.isCollar.mfderiv_ne_zero_of_lt (g := fun _ => 1) (μ := id) (by simp) hA
    contDiff_id (by simp) (fun s t ht => by rw [one_mul]; exact h.isCollar.apply_eq s t ht) hx
  -- the derivative of `B` along the surface vanishes
  have hB0 : ∀ v, DB (D (v, 0)) = 0 := fun v => by
    obtain ⟨⟨w, τ⟩, hw⟩ := hsurj (D (v, 0))
    have hsplit : ∀ w τ, D' (w, τ) = D' (w, 0) + τ • D' (0, 1) := fun w τ => by
      rw [← map_smul, ← map_add]
      simp
    have hτ : τ = 0 := by
      by_contra hτ
      refine hDA (ContinuousLinearMap.ext fun y => ?_)
      have h2 := hA0 v
      rw [← hw, hsplit, map_add, hA', zero_add, map_smul, smul_eq_zero] at h2
      obtain ⟨⟨w', τ'⟩, rfl⟩ := hsurj y
      rw [hsplit, map_add, hA', map_smul, h2.resolve_left hτ, smul_zero, add_zero, zero_apply]
    rw [← hw, hτ, hB']
  have hBg : g = -fun s => B (J (s, 0)) := funext fun s => by
    rw [Pi.neg_apply, h.apply_collar s h0, h.apply_zero, mul_neg_one, neg_neg]
  refine h.isCrossing.mfderiv_ne_zero r ?_ ?_
  · rw [hBg, Pi.neg_apply, hr, hJ.apply_eq s 0 h0']
    norm_num
  · rw [hBg, mfderiv_neg]
    exact neg_eq_zero.2 (ContinuousLinearMap.ext fun v =>
      (mfderiv_surface hB h.isCollar.contMDiff hr v).trans (hB0 v))

/-- **The label has an odd product on the fibre** with one more map to the circle. -/
theorem exists_odd (hb : IsCircleMap b) {S' : Type} [TopologicalSpace S']
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S'] [IsManifold (𝓡 2) ∞ S'] [T2Space S'] [T2Space N]
    [CompactSpace S'] {J' : S' × ℝ → N} {ρ' : ℝ} (hJ : IsCollar B J' ρ')
    (o : Manifold.Orientation (𝓡 2) S') : ∃ (u : S' → ℂ) (m : ℤ), ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ u ∧
      (∀ s, ‖u s‖ = 1) ∧ Odd m ∧ circlePairing o u (fun s => b (J' (s, 0))) = m := by
  have h0 : (0 : ℝ) ∈ Ioo (-ρ) ρ := ⟨neg_lt_zero.2 h.isCollar.pos, h.isCollar.pos⟩
  have h0' : (0 : ℝ) ∈ Ioo (-ρ') ρ' := ⟨neg_lt_zero.2 hJ.pos, hJ.pos⟩
  have hι : ContMDiff (𝓡 2) (𝓡 3) ∞ fun s => J' (s, 0) :=
    hJ.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
  have hinj : Function.Injective fun s => J' (s, 0) := fun s s' h =>
    congrArg Prod.fst (hJ.injOn ⟨mem_univ _, h0'⟩ ⟨mem_univ _, h0'⟩ h)
  have hemb := hι.continuous.isClosedEmbedding hinj
  obtain ⟨c, hc, hci, hcr, θ, hθ, hθ1, hθb⟩ := h.isCrossing.exists_curve
  -- the fibres meet in the curve
  have hB : ∀ s, B (J (s, 0)) = 1 ↔ g s = -1 := fun s => by
    rw [h.apply_collar s h0, h.apply_zero, mul_neg_one, neg_eq_iff_eq_neg]
  have hex : ∀ t, ∃ s, J' (s, 0) = J (c t, 0) := fun t => by
    have h1 : B (J (c t, 0)) = 1 := (hB _).2 (hc.mem t)
    obtain ⟨s, hs⟩ := hJ.exists_eq _ (by rw [h1, Complex.arg_one, abs_zero]; exact hJ.pos)
    exact ⟨s, by rwa [h1, Complex.arg_one] at hs⟩
  choose c' hc' using hex
  let u : S' → ℂ := fun s => -A (J' (s, 0))
  have hu : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ u := (contDiff_neg.contMDiff.comp hA.contMDiff).comp hι
  have hu1 : ∀ s, ‖u s‖ = 1 := fun s => by rw [norm_neg, hA.norm_eq_one]
  have hA0 : ∀ s, A (J (s, 0)) = 1 := fun s => by
    rw [h.isCollar.apply_eq s 0 h0, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  have hmem : ∀ t, u (c' t) = -1 := fun t => by simp only [u, hc', hA0]
  have h2 := abs_circlePairing_eq o hu hu1 (hb.contMDiff.comp hι) (fun s => hb.norm_eq_one _)
    (c := c') (n := 1) (fun s hs h1 => ?_) ⟨?_, fun t => ?_, hmem⟩ (fun t ht t' ht' htt => ?_) ?_
    ⟨θ, hθ, hθ1, fun t => ?_⟩
  · rw [Int.cast_one, abs_one, abs_eq zero_le_one] at h2
    rcases h2 with h2 | h2
    · exact ⟨u, 1, hu, hu1, odd_one, by rw [Int.cast_one]; exact h2⟩
    · exact ⟨u, -1, hu, hu1, odd_neg_one, by rw [Int.cast_neg, Int.cast_one]; exact h2⟩
  · rw [show u = -fun s => A (J' (s, 0)) from rfl, mfderiv_neg] at h1
    exact h.mfderiv_fibre_ne_zero hA hG hJ (neg_injective hs) (neg_eq_zero.1 h1)
  · rw [hemb.isEmbedding.continuous_iff]
    exact (h.isCollar.contMDiff.continuous.comp (hc.continuous.prodMk continuous_const)).congr
      fun t => (hc' t).symm
  · refine hinj ?_
    simp only [hc', hc.periodic t]
  · refine hci ht ht' ?_
    exact congrArg Prod.fst (h.isCollar.injOn (x₁ := (c t, 0)) ⟨mem_univ _, h0⟩ (x₂ := (c t', 0))
      ⟨mem_univ _, h0⟩ (by rw [← hc', ← hc', htt]))
  · refine Subset.antisymm (range_subset_iff.2 hmem) fun s hs => ?_
    have h1 : A (J' (s, 0)) = 1 := neg_injective hs
    obtain ⟨r, hr⟩ := h.isCollar.exists_eq _ (by
      rw [h1, Complex.arg_one, abs_zero]; exact h.isCollar.pos)
    rw [h1, Complex.arg_one] at hr
    have h3 : B (J (r, 0)) = 1 := by
      rw [hr, hJ.apply_eq s 0 h0', Complex.ofReal_zero, zero_mul, Complex.exp_zero]
    obtain ⟨t, rfl⟩ : r ∈ range c := hcr ▸ (hB r).1 h3
    exact ⟨t, hinj ((hc' t).trans hr)⟩
  · simp only [Function.comp_apply, hc', hθb]

end FurtherProofs.PropertyP.HasMoreSheet
