/-
The critical connections of split circles in a row are flat.
-/
import Canon.Lemmas.FurtherProofs.SplitCircles.Holonomy
import Canon.Lemmas.FurtherProofs.SplitCircles.Planar
import Canon.Lemmas.FurtherProofs.SplitCircles.PlanarFrame
import Canon.Lemmas.FurtherProofs.SplitCircles.Plane
import Canon.Lemmas.FurtherProofs.SplitCircles.Square

/-!
# Critical connections of split circles

The curvature of a critical connection of split circles in a row is a multiple of the imaginary
part of the holonomies of the loops through the discs.  These holonomies are `1` or `-1`, so the
connection is flat, and it has a frame which is parallel in all directions.

## Main results

* `FurtherProofs.SplitCircles.IsRow.im_eq_zero`: the holonomies are real.
* `FurtherProofs.SplitCircles.IsCritical.exists_isFlatFrame`: the parallel frame.
-/

open scoped ContDiff Quaternion Topology
open Set Filter MeasureTheory SingularInstanton

namespace FurtherProofs.SplitCircles

variable {K : Set ℝ} {r R : ℝ} {ψ : ℝ × ℝ → ℝ}

/-- The holonomies of the loops through the discs are real. -/
theorem IsRow.im_eq_zero (hK : IsRow K r R) (hψ : Continuous ψ) (hψD : tsupport ψ ⊆ discs K r)
    (hψ0 : ∀ c ∈ K, ∫ x in disc c r, ψ x ≠ 0) (hψπ : ∀ c ∈ K, |∫ x in disc c r, ψ x| < Real.pi)
    {α : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℍ[ℝ]} (hα : ContDiff ℝ ∞ α) (hre : ∀ x v, (α x v).re = 0)
    {u v : ℝ × ℝ → ℍ[ℝ]} (hu : Continuous u) (hv : Continuous v) (hu1 : ∀ x, ‖u x‖ = 1)
    (hv1 : ∀ x, ‖v x‖ = 1) {i : ℍ[ℝ]} (hi : ‖i‖ = 1) (hi0 : i.re = 0)
    (hh : Intertwines (discs K r) α α fun x => star (u x) * v x)
    (hb : Intertwines (closure (discs K r))ᶜ α α fun x => star (u x) * i * v x)
    (hb0 : ∀ x ∉ closure (discs K r), (star (u x) * i * v x).re = 0)
    (hF : ∀ x, curvature α x (1, 0) (0, 1) = ψ x • (star (u x) * v x).im) {x : ℝ × ℝ}
    (hx : x ∈ discs K r) : (star (u x) * v x).im = 0 := by
  obtain ⟨c, hc, hx⟩ := mem_iUnion₂.1 hx
  have hr := hK.pos
  have hR := hK.lt
  have hx' {x : ℝ × ℝ} (hx : x ∈ square c R) : |x.1 - c| ≤ R :=
    abs_le.2 ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩
  have hU : square c R \ closure (disc c r) ⊆ (closure (discs K r))ᶜ := fun x hx =>
    hK.notMem_closure_of_lt hc (hx' hx.1) (not_le.1 fun h => hx.2 ((mem_closure_disc hr).2 h))
  have hn (x : ℝ × ℝ) : ‖star (u x) * v x‖ = 1 ∧ ‖star (u x) * i * v x‖ = 1 := by
    simp [norm_mul, hu1, hv1, hi]
  refine im_eq_zero_of_square hr hR hα.contDiffOn (fun x _ => hre x) hψ
    (fun x hx => hK.mem_disc hc (hψD hx.1) (hx' hx.2)) (hψ0 c hc) (hψπ c hc)
    (hh.mono (subset_biUnion_of_mem (u := (disc · r)) hc)) (fun x _ => (hn x).1) (hb.mono hU)
    (fun x hx => ⟨(hn x).2, hb0 x (hU hx)⟩) ?_ (fun x _ => hF x) x hx
  have h : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      (star (u p.1) * i * v p.1 * star (star (u p.2) * v p.2)).re :=
    Quaternion.continuous_re.comp (by fun_prop)
  have h := h.tendsto ((c - r, 0), (c - r, 0))
  rw [nhds_prod_eq] at h
  have h0 (a b : ℍ[ℝ]) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
      (star a * i * b * star (star a * b)).re = 0 := by
    rw [star_mul, star_star, mul_assoc, ← mul_assoc b, mul_star_of_norm_eq_one hb, one_mul,
      re_mul_comm, ← mul_assoc, mul_star_of_norm_eq_one ha, one_mul, hi0]
  rw [h0 _ _ (hu1 _) (hv1 _)] at h
  exact h.mono_left (prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds)

/-- **The critical connections are flat**, with holonomies `1` or `- 1` through the discs. -/
theorem IsCritical.exists_isFlatFrame (hK : IsRow K r R) (hψ : Continuous ψ)
    (hψD : tsupport ψ ⊆ discs K r) (hψ0 : ∀ c ∈ K, ∫ x in disc c r, ψ x ≠ 0)
    (hψπ : ∀ c ∈ K, |∫ x in disc c r, ψ x| < Real.pi)
    {A : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ →L[ℝ] ℍ[ℝ]} (hA : IsCritical (discs K r) ψ A) :
    ∃ w, IsFlatFrame (discs K r) A w ∧
      ∀ c ∈ K, ∃ s : ℤˣ, ∀ x ∈ disc c r, holonomy w x = ((s : ℤ) : ℍ[ℝ]) := by
  have hA' := hA.toIsConnection
  obtain ⟨w, hw, hw1, hwA, hh, hb, hwj⟩ := hA'.exists_isFrame (isOpen_discs K r)
    fun p hp => hA.curvature_eq_zero hp
  obtain ⟨i, hi⟩ : ∃ i : ℍ[ℝ], i = ⟨0, 1, 0, 0⟩ := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j : ℍ[ℝ], j = ⟨0, 0, 1, 0⟩ := ⟨_, rfl⟩
  have hi1 : ‖i‖ = 1 := hi ▸ norm_imUnit 0
  have hj1 : ‖j‖ = 1 := hj ▸ norm_imUnit 1
  have hij : j * i * star j = -i := by
    have h : i * j = -(j * i) := by
      rw [hi, hj]
      exact Quaternion.imI_mul_imJ
    rw [neg_eq_iff_eq_neg.1 h.symm, neg_mul, mul_assoc, mul_star_of_norm_eq_one hj1, mul_one]
  have h0 : (0 : ℝ) ∈ Icc 0 (2 * Real.pi) := ⟨le_rfl, by positivity⟩
  have h2 : 2 * Real.pi ∈ Icc 0 (2 * Real.pi) := ⟨by positivity, le_rfl⟩
  have hc {t : ℝ} (ht : t ∈ Icc 0 (2 * Real.pi)) : Continuous fun x => w (t, x) :=
    hw.continuousOn.comp_continuous (by fun_prop) fun x => ⟨ht, mem_univ x⟩
  replace hwj : ∀ t ∈ Icc 0 (2 * Real.pi), ∀ y z,
      w (t, y + 2 * Real.pi, z) = star j * w (t, y, z) * j := hj ▸ hwj
  have htw (w : ℝ × ℝ × ℝ → ℍ[ℝ]) (x : ℝ × ℝ) :
      twistedHolonomy w x = star (w (0, x)) * i * w (2 * Real.pi, x) := hi ▸ rfl
  have hbj (y z : ℝ) : twistedHolonomy w (y + 2 * Real.pi, z) =
      -(star j * twistedHolonomy w (y, z) * j) := by
    rw [htw, htw, hwj 0 h0, hwj _ h2]
    calc _ = star j * star (w (0, y, z)) * (j * i * star j) * w (2 * Real.pi, y, z) * j := by
          simp only [star_mul, star_star, mul_assoc]
      _ = _ := by rw [hij]; simp only [mul_neg, neg_mul, mul_assoc]
  have hb0 (x) (hx : x ∉ closure (discs K r)) := hK.re_eq_zero hb hj1 hbj hx
  have hF (x : ℝ × ℝ) : curvature (planar A) x (1, 0) (0, 1) = ψ x • (holonomy w x).im := by
    rw [hA'.curvature_planar, hA.curvature_eq hw (mem_slab x), hw1]
    simp
  have him (x) (hx : x ∈ discs K r) : (holonomy w x).im = 0 := by
    refine hK.im_eq_zero hψ hψD hψ0 hψπ hA'.contDiff_planar hA'.re_planar (hc h0) (hc h2)
      (fun x => hw.norm x h0) (fun x => hw.norm x h2) hi1 (hi ▸ rfl) hh ?_ ?_ hF hx
    · exact hi ▸ hb
    · exact hi ▸ hb0
  obtain ⟨v, hv1, hv, hvj, hvi⟩ := hK.exists_intertwines hA'.contDiff_planar hA'.re_planar
    (fun x => by
      rw [hF]
      by_cases hx : x ∈ discs K r
      · simp [him x hx]
      · simp [image_eq_zero_of_notMem_tsupport fun h => hx (hψD h)])
    hi hj (fun y z a => hj ▸ hA'.planar_add y z a) hb
    (fun x => by simp [htw, norm_mul, hw.norm _ h0, hw.norm _ h2, hi1]) hbj
  have hv2 : Intertwines univ (fun p : ℝ × ℝ × ℝ => planar A p.2 ∘L .snd ℝ ℝ (ℝ × ℝ)) 0
      fun p => v p.2 := fun p _ => by
    have h := hv p.2 (mem_univ _)
    have h1 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => v p.2) _ p := h.1.hasFDerivAt.comp p hasFDerivAt_snd
    exact ⟨h1.differentiableAt, fun a => by simp [h1.fderiv, h.2]⟩
  refine ⟨fun p => w p * v p.2, ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
  · exact hw.continuousOn.mul (continuous_iff_continuousAt.2 fun p =>
      (hv2 p (mem_univ p)).1.continuousAt).continuousOn
  · intro t x ht
    simp [norm_mul, hw.norm x ht, hv1]
  · intro t x ht
    exact ((hw.hasDerivAt x ht).mul_const (v x)).congr_deriv (by simp [mul_assoc])
  · exact hwA.mul (hv2.mono (subset_univ _))
  · intro x hx
    rw [← hi, ← hvi x hx, htw, htw]
    simp only [star_mul, mul_assoc]
  · intro t y z ht
    rw [← hj]
    calc w (t, y + 2 * Real.pi, z) * v (y + 2 * Real.pi, z)
        = star j * w (t, y, z) * (j * star j) * v (y, z) * j := by
          rw [hwj t ht, hvj]
          simp only [mul_assoc]
      _ = _ := by
          rw [mul_star_of_norm_eq_one hj1, mul_one]
          simp only [mul_assoc]
  · intro c hc'
    have hD : disc c r ⊆ discs K r := subset_biUnion_of_mem (u := (disc · r)) hc'
    obtain ⟨σ, hσ⟩ := (hh.mono hD).exists_units (isOpen_disc c r)
      (convex_disc c r).isPreconnected
      (fun x _ => by simp [holonomy, norm_mul, hw.norm _ h0, hw.norm _ h2])
      fun x hx => him x (hD hx)
    refine ⟨σ, fun x hx => ?_⟩
    calc _ = star (v x) * holonomy w x * v x := by simp only [holonomy, star_mul, mul_assoc]
      _ = _ := by
        rw [hσ x hx, mul_assoc, (Int.cast_commute _ _).eq, ← mul_assoc,
          star_mul_of_norm_eq_one (hv1 x), one_mul]

end FurtherProofs.SplitCircles
