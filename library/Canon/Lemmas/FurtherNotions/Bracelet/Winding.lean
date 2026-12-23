/-
A loop that runs several times round an annulus.
-/
import Canon.Lemmas.FurtherNotions.Bracelet.TautLoop
import Canon.Lemmas.Surface.OpenBand
import Canon.Skein.Bracelet.Chain

/-!
# Loops that wind round an annulus

A simple loop on an oriented surface is the core of an embedded annulus.  In the annulus there is a
smooth loop that runs `k` times round it, with transverse double points only.

## Main results

* `FurtherNotions.Bracelet.exists_windingLoop`: a diagram of one loop that is freely homotopic to a
  given simple loop run through `k` times.
-/

open Set Function Real
open Manifold (velocity)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.Bracelet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {P : Finset S}
  {e : ℝ × ℝ → S} {k : ℕ} {a b : ℝ}

/-- The position in the annulus of the loop that runs `k` times round it. -/
def windingPos (k : ℕ) (θ : ℝ) : ℝ × ℝ := (k * θ, cos (2 * π * θ))

theorem hasDerivAt_windingPos (k : ℕ) (θ : ℝ) :
    HasDerivAt (windingPos k) ((k : ℝ), -(2 * π * sin (2 * π * θ))) θ := by
  have h1 : HasDerivAt (fun θ : ℝ => (k : ℝ) * θ) k θ := by
    simpa using (hasDerivAt_id θ).const_mul (k : ℝ)
  have h2 : HasDerivAt (fun θ : ℝ => cos (2 * π * θ)) (-(2 * π * sin (2 * π * θ))) θ := by
    have h3 : HasDerivAt (fun θ : ℝ => 2 * π * θ) (2 * π) θ := by
      simpa using (hasDerivAt_id θ).const_mul (2 * π)
    convert h3.cos using 1
    ring
  exact h1.prodMk h2

theorem contDiff_windingPos (k : ℕ) : ContDiff ℝ ∞ (windingPos k) :=
  (contDiff_const.mul contDiff_id).prodMk (contDiff_cos.comp (contDiff_const.mul contDiff_id))

/-- Places with the same height are opposite. -/
theorem exists_add_eq_intCast (h : cos (2 * π * a) = cos (2 * π * b))
    (hne : Int.fract a ≠ Int.fract b) : ∃ n : ℤ, a + b = n := by
  obtain ⟨n, hn | hn⟩ := cos_eq_cos_iff.1 h
  · refine absurd (Int.fract_eq_fract.2 ⟨-n, ?_⟩) hne
    have h1 : 2 * π * (a - b) = 2 * π * (-n) := by linarith
    rw [mul_left_cancel₀ (by positivity) h1]
    push_cast
    ring
  · refine ⟨n, mul_left_cancel₀ (by positivity : (2 * π) ≠ 0) ?_⟩
    linarith

omit [TopologicalSpace S] in
/-- Turns round the annulus do not matter. -/
theorem apply_add_intCast (hper : ∀ s t, e (s + 1, t) = e (s, t)) (s t : ℝ) (m : ℤ) :
    e (s + m, t) = e (s, t) := by
  have h : Periodic (fun s => e (s, t)) 1 := fun s => hper s t
  simpa using h.int_mul m s

/-- The differential of the annulus does not depend on the turn. -/
theorem mfderiv_add_intCast (he : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ e)
    (hper : ∀ s t, e (s + 1, t) = e (s, t)) (s t : ℝ) (m : ℤ) (v : ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) I e (s + m, t) v : E) = mfderiv 𝓘(ℝ, ℝ × ℝ) I e (s, t) v := by
  set τ : ℝ × ℝ → ℝ × ℝ := fun p => p + ((m : ℝ), (0 : ℝ))
  have h1 : e ∘ τ = e := funext fun p => by
    have h2 : τ p = (p.1 + m, p.2) := Prod.ext rfl (add_zero _)
    rw [comp_apply, h2, apply_add_intCast hper]
  have h3 : HasFDerivAt τ (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (s, t) :=
    (hasFDerivAt_id _).add_const _
  have h4 := mfderiv_comp (s, t) (he.mdifferentiable (by simp) (τ (s, t)))
    h3.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv, h3.fderiv, h1] at h4
  have h5 : τ (s, t) = (s + m, t) := Prod.ext rfl (add_zero _)
  rw [← h5, h4]
  rfl

/-- The velocity of the loop that winds round the annulus. -/
theorem velocity_winding (he : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ e) (k : ℕ) (θ : ℝ) :
    velocity I (fun θ => e (windingPos k θ)) θ = (mfderiv 𝓘(ℝ, ℝ × ℝ) I e (windingPos k θ)
      ((k : ℝ), -(2 * π * sin (2 * π * θ))) : E) := by
  have h1 := mfderiv_comp θ (he.mdifferentiable (by simp) (windingPos k θ))
    (hasDerivAt_windingPos k θ).differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv] at h1
  have h2 : fderiv ℝ (windingPos k) θ 1 = ((k : ℝ), -(2 * π * sin (2 * π * θ))) :=
    (hasDerivAt_windingPos k θ).deriv
  rw [← h2]
  exact DFunLike.congr_fun h1 (1 : ℝ)

/-- **The loop that winds round an annulus.**  It crosses itself transversally, finitely often. -/
theorem isLoopCurve_winding (he : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ e)
    (hper : ∀ s t, e (s + 1, t) = e (s, t))
    (hinj : ∀ p q, e p = e q → p.2 = q.2 ∧ ∃ m : ℤ, q.1 = p.1 + m)
    (hd : ∀ p, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I e p)) (hP : ∀ p, e p ∈ I.interior S \ (P : Set S))
    (hk : 0 < k) : IsLoopCurve I P (fun θ => e (windingPos k θ)) ∧
      (doublePoints fun θ => e (windingPos k θ)).Finite := by
  have hk' : (k : ℝ) ≠ 0 := by positivity
  have hp : Periodic (fun θ => e (windingPos k θ)) 1 := fun θ => by
    have h1 : windingPos k (θ + 1) = (k * θ + (k : ℤ), (windingPos k θ).2) :=
      Prod.ext (by simp [windingPos, mul_add]) (by
        simp only [windingPos]
        rw [mul_add, mul_one, cos_add_two_pi])
    show e (windingPos k (θ + 1)) = _
    rw [h1, apply_add_intCast hper]
    rfl
  have key : ∀ {a b}, Int.fract a ≠ Int.fract b → e (windingPos k a) = e (windingPos k b) →
      (∃ n : ℤ, a + b = n) ∧ ∃ m : ℤ, k * b = k * a + m := fun hne h =>
    ⟨exists_add_eq_intCast (hinj _ _ h).1 hne, (hinj _ _ h).2⟩
  refine ⟨⟨he.comp (contDiff_windingPos k).contMDiff, fun θ h0 => ?_, hp, fun θ => hP _,
    fun a b d hab had => ?_, fun a b hne hab => ?_⟩, ?_⟩
  · rw [velocity_winding he] at h0
    exact hk' (congrArg Prod.fst (hd _ (h0.trans (map_zero _).symm)))
  · by_contra! h
    obtain ⟨n, hn⟩ := (key h.1 hab).1
    obtain ⟨m, hm⟩ := (key h.2.1 had).1
    exact h.2.2 (Int.fract_eq_fract.2 ⟨n - m, by push_cast; linarith⟩)
  · obtain ⟨⟨n, hn⟩, m, hm⟩ := key hne hab
    have hb : b = n - a := by linarith
    have h1 : windingPos k b = ((windingPos k a).1 + m, (windingPos k a).2) :=
      Prod.ext hm (hinj _ _ hab).1.symm
    have hs : sin (2 * π * b) = -sin (2 * π * a) := by
      rw [hb, show 2 * π * (n - a) = n * (2 * π) - 2 * π * a by ring, sin_int_mul_two_pi_sub]
    have hs0 : sin (2 * π * a) ≠ 0 := fun h0 => by
      obtain ⟨j, hj⟩ := sin_eq_zero_iff.1 h0
      refine hne (Int.fract_eq_fract.2 ⟨j - n, ?_⟩)
      have h2 : 2 * a = j := mul_left_cancel₀ pi_ne_zero (by linarith)
      push_cast
      linarith
    let L : ℝ × ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ × ℝ) I e (windingPos k a)
    have v1 : velocity I (fun θ => e (windingPos k θ)) a = L (k, -(2 * π * sin (2 * π * a))) :=
      velocity_winding he k a
    have v2 : velocity I (fun θ => e (windingPos k θ)) b = L (k, -(2 * π * -sin (2 * π * a))) := by
      rw [velocity_winding he, h1, mfderiv_add_intCast he hper, hs]
      rfl
    rw [v1, v2]
    refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
    have h2 : x • ((k : ℝ), -(2 * π * sin (2 * π * a))) +
        y • ((k : ℝ), -(2 * π * -sin (2 * π * a))) = 0 :=
      hd (windingPos k a) ((map_add L _ _).trans (by
        rw [map_smul, map_smul]
        exact hxy.trans (map_zero L).symm))
    have h3 : x * k + y * k = 0 := congrArg Prod.fst h2
    have h4 : x * -(2 * π * sin (2 * π * a)) + y * -(2 * π * -sin (2 * π * a)) = 0 :=
      congrArg Prod.snd h2
    have h5 : x + y = 0 := (mul_eq_zero.1 (by linarith : (x + y) * k = 0)).resolve_right hk'
    have h6 : x - y = 0 := (mul_eq_zero.1 (by linarith :
      (x - y) * (2 * π * sin (2 * π * a)) = 0)).resolve_right (by positivity)
    exact ⟨by linarith, by linarith⟩
  · refine ((Finset.range (2 * k)).finite_toSet.image
      fun j : ℕ => e (windingPos k (j / (2 * k)))).subset ?_
    rintro x ⟨a, b, hne, ha, hb⟩
    obtain ⟨⟨n, hn⟩, m, hm⟩ := key hne (ha.trans hb.symm)
    have hk2 : (0 : ℤ) < 2 * k := by positivity
    obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg (k * n - m : ℤ) hk2.ne')
    have h1 : (j : ℝ) + 2 * k * ((k * n - m : ℤ) / (2 * k : ℤ) : ℤ) = (k * n - m : ℤ) := by
      have h2 := Int.emod_add_mul_ediv (k * n - m : ℤ) (2 * k)
      rw [hj] at h2
      exact_mod_cast h2
    refine ⟨j, by simpa using (by have := Int.emod_lt_of_pos (k * n - m : ℤ) hk2; omega :
      j < 2 * k), ?_⟩
    have h3 : a = j / (2 * k) + ((k * n - m : ℤ) / (2 * k : ℤ) : ℤ) := by
      push_cast at h1
      field_simp
      rw [h1, ← hn]
      linarith
    rw [← ha, h3]
    exact ((hp.int_mul _ _).symm.trans (by rw [mul_one]))

/-- **Winding loops.**  On an oriented surface a diagram of one loop without crossings, run through
`k` times, is freely homotopic off the marked points to a diagram of one loop. -/
theorem exists_windingLoop [Fact (Module.finrank ℝ E = 2)] [FiniteDimensional ℝ E] [T2Space S]
    [IsManifold I ∞ S] (o : Manifold.Orientation I S) {L : CurveDiagram I S P} (hL : L.IsLoop)
    (hs : L.cross = ∅) (hk : 0 < k) :
    ∃ D : CurveDiagram I S P, D.IsLoop ∧
      ∀ j : Fin D.nL, L.IsPowerPath k fun s => D.path (.inr j) s := by
  let i : Fin L.nL := ⟨0, hL.2 ▸ one_pos⟩
  obtain ⟨hc, hc0⟩ := isLoopCurve_path hL i
  set d := L.path (.inr i)
  have hloop : Skein.KCF.IsLoop I d := ⟨hc.contMDiff, hc.periodic,
    fun t h => hc.velocity_ne_zero t (by rw [velocity, h]; rfl), fun t t' h => by
      by_contra! h1
      have h2 : Int.fract t ≠ Int.fract t' := fun h3 => by
        obtain ⟨m, hm⟩ := Int.fract_eq_fract.1 h3.symm
        exact h1 m (by linarith)
      exact (hs ▸ hc0 ▸ ⟨t, t', h2, rfl, h.symm⟩ : d t ∈ (∅ : Set S)), fun t => (hc.mem t).1⟩
  obtain ⟨e, he, hper, hinj, hd, -, hcore, hU⟩ := Surface.exists_openBand_subset Fact.out o
    ((I.isOpen_interior (n := ∞) (by simp)).sdiff P.finite_toSet.isClosed) hloop
    (range_subset_iff.2 hc.mem)
  have hP : ∀ p, e p ∈ I.interior S \ (P : Set S) := fun p => hU (mem_range_self p)
  obtain ⟨h1, h2⟩ := isLoopCurve_winding he hper hinj (fun p => (hd p).1) hP hk
  obtain ⟨D, hD, hDp⟩ := h1.exists_diagram h2
  refine ⟨D, hD, fun j => ⟨hL, i, fun p => e (k * p.2, (1 - p.1) * cos (2 * π * p.2)),
    he.continuous.comp (by fun_prop), fun s => ?_, fun s => ?_, fun t => ?_, fun p => (hP _).2⟩⟩
  · rw [hDp]
    simp [windingPos]
  · refine Eq.trans ?_ (hcore (k * s))
    simp
  · have h3 := apply_add_intCast hper 0 ((1 - t) * cos (2 * π * 1)) k
    simpa using h3.symm

end FurtherNotions.Bracelet
