import Canon.Lemmas.Links2.Proofs.Skein.BandPath
import Canon.Lemmas.Links2.Proofs.Skein.GlideCurves
import Canon.Lemmas.Skein.SameBands.MoebiusCore

/-!
# Framed curves in a tube along a Möbius band

A tube along a Möbius band is a map `N` of three variables that is invariant under the glide
`(s, u, v) ↦ (s + 2π, -u, -v)`. A space curve `(γ, h)` that goes once around it, with a horizontal
field `ν` along it that the glide reverses, gives a framed closed curve of the manifold.

## Main results

* `Published2.Links.BandLink.isBandPath_tube`: smooth families of such curves and fields.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Published2.Links.BandLink

open Canon (negVector)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The area spanned by two vectors of the plane. -/
def area (a b : ℝ × ℝ) : ℝ :=
  a.1 * b.2 - a.2 * b.1

/-- A vector of space and a horizontal one are independent when the first is not horizontal and
the second is not zero, or when their shadows span an area. -/
theorem linearIndependent_horizontal {x n : ℝ × ℝ} {z : ℝ} (h : (z ≠ 0 ∧ n ≠ 0) ∨ area x n ≠ 0) :
    LinearIndependent ℝ ![((x.1, x.2, z) : ℝ × ℝ × ℝ), (n.1, n.2, 0)] := by
  rw [LinearIndependent.pair_iff]
  intro a b hab
  simp only [Prod.smul_mk, smul_eq_mul, mul_zero, Prod.mk_add_mk, add_zero, Prod.mk_eq_zero] at hab
  obtain ⟨h1, h2, h3⟩ := hab
  rcases h with ⟨hz, hn⟩ | h
  · obtain rfl : a = 0 := (mul_eq_zero.1 h3).resolve_right hz
    refine ⟨rfl, ?_⟩
    by_contra hb
    refine hn (Prod.ext ?_ ?_)
    · simpa [hb] using h1
    · simpa [hb] using h2
  · constructor
    · have : a * area x n = 0 := by
        unfold area
        linear_combination n.2 * h1 - n.1 * h2
      exact (mul_eq_zero.1 this).resolve_right h
    · have : b * area x n = 0 := by
        unfold area
        linear_combination x.1 * h2 - x.2 * h1
      exact (mul_eq_zero.1 this).resolve_right h

section Tube

variable {V : Set M} {l : ℝ} {N : ℝ × ℝ × ℝ → M} (hN : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ N)
  (hglide : ∀ s u v, N (s + 2 * Real.pi, -u, -v) = N (s, u, v))
  (himm : ∀ s u v, |u| ≤ l → |v| ≤ l → Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I N (s, u, v)) ∧
    I.IsInteriorPoint (N (s, u, v)) ∧ N (s, u, v) ∈ V)
  (hinj : ∀ s u v s' u' v', |u| ≤ l → |v| ≤ l → |u'| ≤ l → |v'| ≤ l →
    N (s, u, v) = N (s', u', v') →
    ∃ k : ℤ, s' = s + k * (2 * Real.pi) ∧ u' = (-1) ^ k * u ∧ v' = (-1) ^ k * v)

include hN hglide in
omit [IsManifold I ∞ M] in
/-- The tube map on a vector carried along the glide and reversed. -/
theorem pushVector_glide (s u v x y z : ℝ) :
    pushVector I N (s + 2 * Real.pi, -u, -v) (-x, y, z) =
      negVector I (pushVector I N (s, u, v) (x, y, z)) := by
  let L : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    ((-(ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      (-(ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
  have hL : ∀ p, L p = (p.1, -p.2.1, -p.2.2) := fun _ => rfl
  let g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p => L p + (2 * Real.pi, 0, 0)
  have hg : ∀ p, g p = (p.1 + 2 * Real.pi, -p.2.1, -p.2.2) := fun p => by simp [g, hL]
  have hd : HasFDerivAt g L (s, u, v) := L.hasFDerivAt.add_const _
  have e : N ∘ g = N := funext fun p => by
    rw [comp_apply, hg]
    exact hglide _ _ _
  have h := mfderiv_comp (s, u, v) (hN.mdifferentiableAt (x := g (s, u, v)) (by simp))
    hd.differentiableAt.mdifferentiableAt
  rw [e, mfderiv_eq_fderiv, hd.fderiv, hg] at h
  refine Bundle.TotalSpace.ext (hglide s u v) (heq_of_eq ?_)
  have h1 : (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I N (s, u, v) (x, y, z) : E) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I N (s + 2 * Real.pi, -u, -v) (x, -y, -z) :=
    DFunLike.congr_fun h (x, y, z)
  have h2 : ((-x, y, z) : ℝ × ℝ × ℝ) = -(x, -y, -z) := by simp
  show (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I N (s + 2 * Real.pi, -u, -v) (-x, y, z) : E) =
    -(mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I N (s, u, v) (x, y, z) : E)
  rw [h1, h2]
  exact map_neg (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I N (s + 2 * Real.pi, -u, -v)) _

include hN hglide himm hinj

/-- **Framed curves in a tube along a Möbius band.** -/
theorem isBandPath_tube {γ ν : ℝ → ℝ → ℝ × ℝ} {h : ℝ → ℝ → ℝ}
    (hγ : ContDiff ℝ ∞ fun q : ℝ × ℝ => γ q.1 q.2) (hν : ContDiff ℝ ∞ fun q : ℝ × ℝ => ν q.1 q.2)
    (hh : ContDiff ℝ ∞ fun q : ℝ × ℝ => h q.1 q.2)
    (hγ1 : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t, γ r (t + 1) = ((γ r t).1 + 2 * Real.pi, -(γ r t).2))
    (hν1 : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t, ν r (t + 1) = (-(ν r t).1, (ν r t).2))
    (hh1 : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t, h r (t + 1) = -h r t)
    (hγl : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t, |(γ r t).2| ≤ l)
    (hhl : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t, |h r t| ≤ l)
    (hi : ∀ r ∈ Icc (0 : ℝ) 1, Injective fun t => (γ r t, h r t))
    (hd : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1,
      (deriv (h r) t ≠ 0 ∧ ν r t ≠ 0) ∨ area (deriv (γ r) t) (ν r t) ≠ 0) :
    IsBandPath V
      (fun t => pushVector I N ((γ 0 t).1, (γ 0 t).2, h 0 t) ((ν 0 t).1, (ν 0 t).2, 0))
      fun t => pushVector I N ((γ 1 t).1, (γ 1 t).2, h 1 t) ((ν 1 t).1, (ν 1 t).2, 0) := by
  refine isBandPath_comp hN (Γ := fun r t => ((γ r t).1, (γ r t).2, h r t))
    (ν := fun r t => ((ν r t).1, (ν r t).2, 0))
    ((contDiff_fst.comp hγ).prodMk ((contDiff_snd.comp hγ).prodMk hh))
    ((contDiff_fst.comp hν).prodMk ((contDiff_snd.comp hν).prodMk contDiff_const))
    (fun r hr t => ⟨(himm _ _ _ (hγl r hr t) (hhl r hr t)).1,
      (himm _ _ _ (hγl r hr t) (hhl r hr t)).2.2⟩) (fun r hr => .inr fun t => ?_)
    (fun r hr t t' htt' => ?_) fun r hr t => ?_
  · simp only [hγ1 r hr, hν1 r hr, hh1 r hr]
    exact pushVector_glide hN hglide _ _ _ _ _ _
  · obtain ⟨k, hk1, hk2, hk3⟩ := hinj _ _ _ _ _ _ (hγl r hr _) (hhl r hr _) (hγl r hr _)
      (hhl r hr _) htt'
    have e1 := Skein.apply_add_int_of_add_one (g := fun t => (γ r t).1) (c := 2 * Real.pi)
      (fun t => by rw [hγ1 r hr]) k t
    have e2 := Skein.apply_add_int_of_neg (g := fun t => (γ r t).2) (fun t => by rw [hγ1 r hr]) k t
    have e3 := Skein.apply_add_int_of_neg (g := h r) (hh1 r hr) k t
    exact ⟨k, hi r hr (Prod.ext (Prod.ext (hk1.trans e1.symm) (hk2.trans e2.symm))
      (hk3.trans e3.symm))⟩
  · have hγr : ContDiff ℝ ∞ (γ r) := hγ.comp (contDiff_const.prodMk contDiff_id)
    have hhr : ContDiff ℝ ∞ (h r) := hh.comp (contDiff_const.prodMk contDiff_id)
    have hv : ∀ t, deriv (fun t => (((γ r t).1, (γ r t).2, h r t) : ℝ × ℝ × ℝ)) t =
        ((deriv (γ r) t).1, (deriv (γ r) t).2, deriv (h r) t) := fun t => by
      have d1 := (hγr.differentiable (by simp) t).hasDerivAt
      exact (((hasFDerivAt_fst (𝕜 := ℝ) (p := γ r t)).comp_hasDerivAt t d1).prodMk
        (((hasFDerivAt_snd (𝕜 := ℝ) (p := γ r t)).comp_hasDerivAt t d1).prodMk
          (hhr.differentiable (by simp) t).hasDerivAt)).deriv
    rw [hv]
    refine linearIndependent_horizontal ?_
    -- going around changes only signs
    have hp : Periodic (fun t => (deriv (h r) t ≠ 0 ∧ ν r t ≠ 0) ∨
        area (deriv (γ r) t) (ν r t) ≠ 0) 1 := fun t => by
      have e1 := deriv_add_one_of_glide (hγr.differentiable (by simp)) (hγ1 r hr) t
      have e2 := Skein.deriv_add_one_of_neg (hh1 r hr) t
      have e3 : area (deriv (γ r) (t + 1)) (ν r (t + 1)) = area (deriv (γ r) t) (ν r t) := by
        rw [e1, hν1 r hr]
        simp only [area]
        ring
      have e4 : ν r (t + 1) = 0 ↔ ν r t = 0 := by
        rw [hν1 r hr, Prod.ext_iff, Prod.ext_iff]
        simp
      simp only [ne_eq, e2, e3, e4, neg_eq_zero]
    have h1 := hp.sub_int_mul_eq (x := t) ⌊t⌋
    simp only [mul_one, Int.self_sub_floor] at h1
    exact h1.mp (hd r hr _ ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩)

end Tube

end Published2.Links.BandLink
