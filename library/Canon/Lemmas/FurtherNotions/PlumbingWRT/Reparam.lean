/-
Bands of links read in new parameters along their cores.
-/
import Canon.Knot.Basic
import Canon.Lemmas.Skein.Fibred.Cores
import Canon.Lemmas.Skein.Fibred.Reparam
import Canon.Skein.Threading

/-!
# Bands in new parameters

A band whose core has the image of a knot can be read so that its core is the knot.  The threading
along a family of bands does not depend on the parameters along the cores.

## Main results

* `FurtherNotions.PlumbingWRT.thread_reparam`: the threading in new parameters.
* `FurtherNotions.PlumbingWRT.exists_band_reparam`: a band along a knot.
-/

open Set Polynomial Skein
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.PlumbingWRT

section Reparam

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {R : Type*} [CommRing R]

/-- Reading the bands in new parameters along the cores does not change the threading. -/
theorem thread_reparam (o : Manifold.Orientation I M) (A : Rˣ) {n : ℕ} (P : Fin n → R[X])
    {b : Fin n → ℝ × ℝ → M} (hper : ∀ i s t, b i (s + 1, t) = b i (s, t)) {θ : Fin n → ℝ → ℝ}
    (hsurj : ∀ i u, ∃ s, ∃ k : ℤ, θ i s = u + k) :
    threadFamily o A P (fun i q => b i (θ i q.1, q.2)) = threadFamily o A P b := by
  unfold threadFamily
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 2
  unfold cable
  congr 1
  ext x
  constructor
  · rintro ⟨i, s, t, ht, rfl⟩
    exact ⟨i, θ i s, t, ht, rfl⟩
  · rintro ⟨i, u, t, ht, rfl⟩
    obtain ⟨s, m, hs⟩ := hsurj i u
    refine ⟨i, s, t, ht, ?_⟩
    show b i (θ i s, t) = _
    rw [hs]
    exact apply_add_int_of_periodic (hper i) m _ t

end Reparam

/-- The components of a link, in period one, are a system of core curves. -/
theorem isCoreSystem_link {n : ℕ} (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    Fibred.IsCoreSystem (𝓡 3) fun (i : Fin n) (s : ℝ) => K i (2 * Real.pi * s) := by
  have hpi := Real.two_pi_pos
  refine ⟨fun i => ((K.contDiff i).comp (contDiff_const.mul contDiff_id)).contMDiff,
    fun i s => ?_, fun i s => ?_, fun i j s s' h => ?_,
    fun _ _ => BoundarylessManifold.isInteriorPoint⟩
  · simp only [mul_add, mul_one]
    exact K.periodic i _
  · have hd : HasDerivAt (fun s : ℝ => K i (2 * Real.pi * s))
        ((2 * Real.pi) • deriv (K i) (2 * Real.pi * s)) s := by
      have h := ((K.contDiff i).differentiable (by simp) (2 * Real.pi * s)).hasDerivAt.scomp s
        ((hasDerivAt_id s).const_mul (2 * Real.pi))
      simpa [Function.comp_def] using h
    rw [mfderiv_eq_fderiv, hd.hasFDerivAt.fderiv]
    intro (v : ℝ) (v' : ℝ) hv
    have hv' : v • ((2 * Real.pi) • deriv (K i) (2 * Real.pi * s)) =
        v' • ((2 * Real.pi) • deriv (K i) (2 * Real.pi * s)) := hv
    exact smul_left_injective ℝ (smul_ne_zero hpi.ne' (K.deriv_ne_zero i _)) hv'
  · obtain ⟨hij, k, hk⟩ := K.injective h
    refine ⟨hij, -k, ?_⟩
    have h1 : 2 * Real.pi * (s - s') = 2 * Real.pi * k := by linarith
    have h2 := mul_left_cancel₀ hpi.ne' h1
    push_cast
    linarith

/-- **A band along a knot.**  If the core of a band of space has the image of a knot, then the band
can be read in a new parameter along the core in which the core is the knot. -/
theorem exists_band_reparam {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {R₀ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hR : IsBandFamily (𝓡 3) fun _ : Fin 1 => R₀)
    (h : K.carrier = range fun s => R₀ (s, 0)) :
    ∃ θ : ℝ → ℝ, IsBandFamily (𝓡 3) (fun (_ : Fin 1) (q : ℝ × ℝ) => R₀ (θ q.1, q.2)) ∧
      (∀ u, ∃ s, ∃ k : ℤ, θ s = u + k) ∧ ∀ s, K 0 (2 * Real.pi * s) = R₀ (θ s, 0) := by
  have hpi := Real.two_pi_pos
  have hc := Fibred.isCoreSystem_of_isBandFamily hR
  have hc' := isCoreSystem_link K
  have hU : (⋃ _ : Fin 1, range fun s : ℝ => R₀ (s, 0)) =
      ⋃ i : Fin 1, range fun s : ℝ => K i (2 * Real.pi * s) := by
    rw [iUnion_const, ← h]
    refine iUnion_congr fun i => ?_
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t / (2 * Real.pi), congrArg (K i) (mul_div_cancel₀ _ hpi.ne')⟩
    · rintro ⟨s, rfl⟩
      exact ⟨_, rfl⟩
  obtain ⟨τ, θ, hθ, hθ', hval, hsub⟩ := hc.exists_reparam hc' hU
  have hper : ∀ s, ∃ k : ℤ, θ 0 (s + 1) = θ 0 s + k := fun s => by
    exact (hc.2.2.2.1 0 0 _ _
      ((hval 0 s).symm.trans ((hc'.2.1 0 s).symm.trans (hval 0 (s + 1))))).2
  have hinj : ∀ s s', (∃ k : ℤ, θ 0 s' = θ 0 s + k) → ∃ k : ℤ, s' = s + k := fun s s' hk => by
    obtain ⟨k, hk⟩ := hk
    refine (hc'.2.2.2.1 0 0 _ _ ((hval 0 s).trans (Eq.trans ?_ (hval 0 s').symm))).2
    rw [hk]
    exact (apply_add_int_of_periodic (hR.2.1 0) k _ 0).symm
  refine ⟨θ 0, Fibred.isBandFamily_reparam hR (Equiv.refl (Fin 1)) (θ := fun _ => θ 0)
    (fun _ => hθ 0) (fun _ => hθ' 0) (fun _ => hper) (fun _ => hinj), fun u => ?_, hval 0⟩
  obtain ⟨s, hs⟩ := hsub 0 ⟨u, rfl⟩
  exact ⟨s, (hc.2.2.2.1 0 0 _ _ (hs.symm.trans (hval 0 s))).2⟩

end FurtherNotions.PlumbingWRT
