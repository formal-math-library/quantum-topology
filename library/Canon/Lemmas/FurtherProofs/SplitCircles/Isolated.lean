/-
Flat connections off split circles are isolated.
-/
import Canon.Lemmas.FurtherProofs.SplitCircles.Classes
import Canon.Lemmas.FurtherProofs.SplitCircles.Frame
import Canon.Lemmas.FurtherProofs.SplitCircles.Periods

/-!
# Flat connections are isolated

A form which keeps a flat connection off split circles critical, to first order, is the derivative
of a gauge transformation, if its periods vanish in the discs without weight.  In a parallel frame
the form is closed up to a multiple of its periods, so it has a twisted primitive.

## Main definitions and results

* `FurtherProofs.SplitCircles.inFrame`: a form in a frame.
* `FurtherProofs.SplitCircles.IsFlatFrame.exists_isTwisted`: the gauge transformation.
-/

open MeasureTheory Set Filter
open scoped ContDiff Quaternion Topology Interval

noncomputable section

namespace FurtherProofs.SplitCircles

local instance : StarModule ℝ ℍ[ℝ] :=
  ⟨fun s q => by rw [star_trivial s]; exact Quaternion.star_smul s q⟩

section Frame

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {w : V → ℍ[ℝ]}
  {A a : V → V →L[ℝ] ℍ[ℝ]} {p : V}

/-- The form `a` in the frame `w`. -/
def inFrame (w : V → ℍ[ℝ]) (a : V → V →L[ℝ] ℍ[ℝ]) (p : V) : V →L[ℝ] ℍ[ℝ] :=
  ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (star (w p)) (w p) ∘L a p

/-- The values of a form in a frame. -/
theorem inFrame_apply (v : V) : inFrame w a p v = star (w p) * a p v * w p := rfl

/-- Forms with imaginary values stay so in a frame. -/
theorem re_inFrame (ha : ∀ v, (a p v).re = 0) (v : V) : (inFrame w a p v).re = 0 := by
  rw [← Quaternion.star_eq_neg, inFrame_apply, star_mul, star_mul, star_star,
    Quaternion.star_eq_neg.2 (ha v)]
  noncomm_ring

/-- A frame of length one does not change the length of a form. -/
theorem norm_inFrame_le (hw : ‖w p‖ = 1) : ‖inFrame w a p‖ ≤ ‖a p‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (a p).opNorm_nonneg fun v => by
    rw [inFrame_apply, norm_mul, norm_mul, norm_star, hw, one_mul, mul_one]
    exact (a p).le_opNorm v

/-- Smooth forms in smooth frames are smooth. -/
theorem contDiffOn_inFrame {n : WithTop ℕ∞} {s : Set V} (hw : ContDiffOn ℝ n w s)
    (ha : ContDiffOn ℝ n a s) : ContDiffOn ℝ n (inFrame w a) s := by
  have h : ContDiffOn ℝ n (fun x => ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (star (w x))) s :=
    (ContinuousLinearMap.contDiff _).comp_contDiffOn
      ((starL' ℝ (A := ℍ[ℝ])).contDiff.comp_contDiffOn hw)
  exact (h.clm_apply hw).clm_comp ha

/-- Continuous forms in continuous frames are continuous. -/
theorem continuousOn_inFrame {s : Set V} (hw : ContinuousOn w s) (ha : ContinuousOn a s) :
    ContinuousOn (inFrame w a) s :=
  (((ContinuousLinearMap.continuous _).comp_continuousOn hw.star).clm_apply hw).clm_comp ha

/-- A form and a frame which are conjugated by a quaternion of length one. -/
theorem inFrame_conj {i : ℍ[ℝ]} (hi : i * star i = 1) {q v : V} (h1 : w q = star i * w p * i)
    (h2 : a q v = star i * a p v * i) : inFrame w a q v = star i * inFrame w a p v * i := by
  have h (x : ℍ[ℝ]) : i * (star i * x) = x := by rw [← mul_assoc, hi, one_mul]
  simp only [inFrame_apply, h1, h2, star_mul, star_star, mul_assoc, h]

/-- Conjugation by a quaternion of length one respects products. -/
theorem conj_mul_star {i : ℍ[ℝ]} (hi : i * star i = 1) (p q : ℍ[ℝ]) :
    star i * p * i * (star i * q * i) * star (star i * p * i) = star i * (p * q * star p) * i := by
  have h (x : ℍ[ℝ]) : i * (star i * x) = x := by rw [← mul_assoc, hi, one_mul]
  simp only [star_mul, star_star, mul_assoc, h]

/-- The derivative of the form `a` in a frame which is parallel for `A`. -/
theorem fderiv_inFrame_sub (hw : DifferentiableAt ℝ w p)
    (hw' : ∀ v, fderiv ℝ w p v = -(A p v * w p)) (hA : ∀ v, (A p v).re = 0)
    (ha : DifferentiableAt ℝ a p) (u v : V) :
    fderiv ℝ (inFrame w a) p u v - fderiv ℝ (inFrame w a) p v u =
      star (w p) * curvatureDeriv A a p u v * w p := by
  have hd : DifferentiableAt ℝ (inFrame w a) p :=
    DifferentiableAt.clm_comp (((ContinuousLinearMap.mulLeftRight ℝ
      ℍ[ℝ]).differentiableAt.comp p hw.star).clm_apply hw) ha
  have h (u v : V) : fderiv ℝ (inFrame w a) p u v = star (w p) * fderiv ℝ a p u v * w p +
      star (w p) * (A p u * a p v - a p v * A p u) * w p := by
    have h1 := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const v p))
    have h2 := ((hw.hasFDerivAt.star.mul' (ha.hasFDerivAt.clm_apply (hasFDerivAt_const v p))).mul'
      hw.hasFDerivAt)
    have h3 := DFunLike.congr_fun (h1.unique h2) u
    simp [hw', Quaternion.star_eq_neg.2 (hA _)] at h3
    rw [h3]
    noncomm_ring
  rw [h, h, curvatureDeriv]
  noncomm_ring

end Frame

/-- An alternating form on the space of the coordinates which vanishes with the first angle. -/
theorem sub_flip_apply {B : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ →L[ℝ] ℍ[ℝ]} {q : ℍ[ℝ]}
    (h0 : ∀ v, B (1, 0) (0, v) - B (0, v) (1, 0) = 0)
    (h1 : B (0, 1, 0) (0, 0, 1) - B (0, 0, 1) (0, 1, 0) = q) (u v : ℝ × ℝ × ℝ) :
    B u v - B v u = (u.2.1 * v.2.2 - u.2.2 * v.2.1) • q := by
  have hu (u : ℝ × ℝ × ℝ) : u = u.1 • (1, 0) + (u.2.1 • (0, 1, 0) + u.2.2 • (0, 0, 1)) := by
    ext <;> simp
  have h2 := h0 (1, 0)
  have h3 := h0 (0, 1)
  rw [hu u, hu v]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_add, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, Prod.fst_zero, Prod.snd_zero, smul_eq_mul, mul_one, mul_zero,
    add_zero, zero_add]
  linear_combination (norm := module) (u.1 * v.2.1 - u.2.1 * v.1) • h2 +
    (u.1 * v.2.2 - u.2.2 * v.1) • h3 + (u.2.1 * v.2.2 - u.2.2 * v.2.1) • h1

namespace IsFlatFrame

variable {D : Set (ℝ × ℝ)} {A a : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ →L[ℝ] ℍ[ℝ]} {w : ℝ × ℝ × ℝ → ℍ[ℝ]}
  (hw : IsFlatFrame D A w)

include hw

/-- The frame is parallel. -/
theorem fderiv_apply {p : ℝ × ℝ × ℝ} (hp : p ∈ slab) (v : ℝ × ℝ × ℝ) :
    fderiv ℝ w p v = -(A p v * w p) := by
  simpa using (hw.intertwines p hp).2 v

/-- Flat frames are continuously differentiable. -/
theorem contDiffOn (hA : IsConnection D A) : ContDiffOn ℝ 1 w slab := by
  have hd : DifferentiableOn ℝ w slab := fun p hp => (hw.intertwines p hp).1.differentiableWithinAt
  rw [← zero_add 1, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_slab]
  refine ⟨hd, by simp, contDiffOn_zero.2 ?_⟩
  refine ContinuousOn.congr (f := fun p => -((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (w p) ∘L A p))
    ?_ fun p hp => ContinuousLinearMap.ext fun v => hw.fderiv_apply hp v
  exact (((ContinuousLinearMap.continuous _).comp_continuousOn hd.continuousOn).clm_comp
    hA.contDiffOn.continuousOn).neg

/-- In the frame a connection repeats over the discs with real holonomies. -/
theorem inFrame_end_of_mem (ha : IsConnection D a) {x : ℝ × ℝ} (hx : x ∈ D) {s : ℤˣ}
    (hs : holonomy w x = ((s : ℤ) : ℍ[ℝ])) :
    inFrame w a (2 * Real.pi, x) = inFrame w a (0, x) := by
  refine ContinuousLinearMap.ext fun v => ?_
  have := (ha.isTwisted v).add_of_mem (t := 0) hx
  rw [zero_add] at this
  rw [inFrame_apply, inFrame_apply, hw.eq_mul_holonomy, hs, this, star_mul]
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp

/-- In the frame a connection repeats outside up to `i`. -/
theorem inFrame_end_of_notMem (ha : IsConnection D a) {x : ℝ × ℝ} (hx : x ∉ closure D)
    (v : ℝ × ℝ × ℝ) :
    inFrame w a (2 * Real.pi, x) v = star unitI * inFrame w a (0, x) v * unitI :=
  inFrame_conj unitI_mul_star (hw.eq_of_notMem hx)
    (by rw [← zero_add (2 * Real.pi)]; exact (ha.isTwisted v).add_of_notMem hx)

/-- In the frame a connection repeats after a turn of the second angle up to `j`. -/
theorem inFrame_turn (ha : IsConnection D a) {t y z : ℝ} (ht : t ∈ Icc 0 (2 * Real.pi))
    (h : (t, y, z) ∈ wide D) (v : ℝ × ℝ × ℝ) :
    inFrame w a (t, y + 2 * Real.pi, z) v = star unitJ * inFrame w a (t, y, z) v * unitJ :=
  inFrame_conj unitJ_mul_star (hw.turn y z ht) ((ha.isTwisted v).turn h)

end IsFlatFrame

/-- **Forms which keep a flat connection critical**, to first order.  In a parallel frame their
periods in the discs have no part in the direction of `i`.  If the periods vanish in the discs where
the integral of the weight is zero, the form is the derivative of a gauge transformation. -/
theorem IsFlatFrame.exists_isTwisted {K : Set ℝ} {r R : ℝ} (hK : IsRow K r R) {ψ : ℝ × ℝ → ℝ}
    (hψD : tsupport ψ ⊆ discs K r) {A a : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ →L[ℝ] ℍ[ℝ]}
    (hA : IsConnection (discs K r) A) (ha : IsConnection (discs K r) a) {w : ℝ × ℝ × ℝ → ℍ[ℝ]}
    (hw : IsFlatFrame (discs K r) A w)
    (hs : ∀ c ∈ K, ∃ s : ℤˣ, ∀ x ∈ disc c r, holonomy w x = ((s : ℤ) : ℍ[ℝ]))
    (h0 : ∀ p ∈ slab, ∀ v, curvatureDeriv A a p (1, 0) (0, v) = 0)
    (h1 : ∀ p ∈ slab, curvatureDeriv A a p (0, 1, 0) (0, 0, 1) = -(ψ p.2 • (w p *
      (holonomy w p.2 * ∫ t in 0..2 * Real.pi, inFrame w a (t, p.2) (1, 0)) * star (w p)))) :
    (∀ x ∈ discs K r, (∫ t in 0..2 * Real.pi, inFrame w a (t, x) (1, 0)).re = 0 ∧
      (∫ t in 0..2 * Real.pi, inFrame w a (t, x) (1, 0)).imI = 0) ∧
    ((∀ c ∈ K, ∫ x in disc c r, ψ x = 0 →
      ∃ x ∈ disc c r, ∫ t in 0..2 * Real.pi, inFrame w a (t, x) (1, 0) = 0) →
    ∃ f, IsTwisted (discs K r) f ∧ (∀ p ∈ wide (discs K r), (f p).re = 0) ∧
      ∀ p ∈ wide (discs K r), ∀ v, a p v = fderiv ℝ f p v + (A p v * f p - f p * A p v)) := by
  set e := inFrame w a
  have hwc := hw.contDiffOn hA
  have hac := ha.contDiffOn.of_le (m := 1) (by simp)
  have he : ContDiffOn ℝ 1 e slab := contDiffOn_inFrame hwc hac
  have hre (p) (hp : p ∈ slab) (v : ℝ × ℝ × ℝ) : (e p v).re = 0 :=
    re_inFrame (fun v => ha.re (.inl hp) v) v
  have hw1 {p : ℝ × ℝ × ℝ} (hp : p ∈ slab) : star (w p) * w p = 1 :=
    hw.star_mul_self (Ioo_subset_Icc_self hp.1) p.2
  have hde (p) (hp : p ∈ slab) (u v : ℝ × ℝ × ℝ) :
      fderiv ℝ e p u v - fderiv ℝ e p v u = (u.2.1 * v.2.2 - u.2.2 * v.2.1) •
        -(ψ p.2 • (holonomy w p.2 * ∫ t in 0..2 * Real.pi, e (t, p.2) (1, 0))) := by
    have h (u v : ℝ × ℝ × ℝ) := fderiv_inFrame_sub (A := A) (hw.intertwines p hp).1
      (hw.fderiv_apply hp) (fun v => hA.re (.inl hp) v)
      ((hac.contDiffAt (isOpen_slab.mem_nhds hp)).differentiableAt one_ne_zero) u v
    refine sub_flip_apply (fun v => by rw [h, h0 p hp, mul_zero, zero_mul]) ?_ u v
    have hq (q : ℍ[ℝ]) : star (w p) * -(ψ p.2 • (w p * q * star (w p))) * w p = -(ψ p.2 • q) := by
      rw [mul_neg, mul_smul_comm, neg_mul, smul_mul_assoc, mul_assoc (w p), ← mul_assoc,
        ← mul_assoc, hw1 hp, one_mul, mul_assoc, hw1 hp, mul_one]
    rw [h, h1 p hp, hq]
  have hb (C : Set (ℝ × ℝ)) (hC : IsCompact C) : ∃ M, ∀ t ∈ Ioo 0 (2 * Real.pi), ∀ x ∈ C,
      ‖e (t, x)‖ ≤ M * ((√t)⁻¹ + (√(2 * Real.pi - t))⁻¹) := by
    obtain ⟨M, hM⟩ := ha.norm_le hC
    exact ⟨M, fun t ht x hx =>
      (norm_inFrame_le (hw.norm x (Ioo_subset_Icc_self ht))).trans (hM t ht x hx)⟩
  have hec : ContinuousOn e (Icc 0 (2 * Real.pi) ×ˢ (frontier (discs K r))ᶜ) := by
    refine continuousOn_inFrame (hw.continuousOn.mono (prod_mono_right (subset_univ _)))
      (ContinuousOn.mono (s := wide (discs K r)) ?_ fun p hp => .inr hp.2)
    exact continuousOn_clm_apply.2 fun v => (ha.isTwisted v).contDiffOn.continuousOn
  have hD1 (x) (hx : x ∈ discs K r) : e (2 * Real.pi, x) = e (0, x) := by
    obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 hx
    obtain ⟨s, hs⟩ := hs c hc
    exact hw.inFrame_end_of_mem ha hx (hs x hxc)
  have hD2 (x) (hx : x ∉ closure (discs K r)) (v) := hw.inFrame_end_of_notMem ha hx v
  have hturn (t) (ht : t ∈ Ioo 0 (2 * Real.pi)) (y z : ℝ) (v) :=
    hw.inFrame_turn ha (Ioo_subset_Icc_self ht) (y := y) (z := z) (.inl ⟨ht, trivial⟩) v
  have hη1 {c : ℝ} (hc : c ∈ K) {x : ℝ × ℝ} (hx : x ∈ disc c r) := period_of_mem_disc hK hψD hs he
    hec hre hb (fun x => rfl) hde hD1 hD2 hturn hc hx
  refine ⟨fun x hx => ?_, fun hη0 => ?_⟩
  · obtain ⟨c, hc, hx⟩ := mem_iUnion₂.1 hx
    exact ⟨(hη1 hc hx).2.1, (hη1 hc hx).2.2.1⟩
  have hη {x : ℝ × ℝ} (hx : x ∈ discs K r) : ∫ t in 0..2 * Real.pi, e (t, x) (1, 0) = 0 := by
    obtain ⟨c, hc, hx⟩ := mem_iUnion₂.1 hx
    by_cases hψ0 : ∫ x in disc c r, ψ x = 0
    · obtain ⟨y, hy, hy0⟩ := hη0 c hc hψ0
      exact ((hη1 hc hx).1 y hy).symm.trans hy0
    · exact (hη1 hc hx).2.2.2 hψ0
  have hp (y : ℝ) : (y, r + 1) ∉ closure (discs K r) := hK.notMem_closure.2 fun c _ => by
    nlinarith [hK.pos, sq_nonneg (y - c)]
  have hsymm (p) (hp : p ∈ slab) (u v : ℝ × ℝ × ℝ) : fderiv ℝ e p u v = fderiv ℝ e p v u := by
    rw [← sub_eq_zero, hde p hp]
    by_cases hpD : p.2 ∈ discs K r
    · rw [hη hpD, mul_zero, smul_zero, neg_zero, smul_zero]
    · rw [image_eq_zero_of_notMem_tsupport fun h => hpD (hψD h), zero_smul, neg_zero, smul_zero]
  obtain ⟨m, hmc, hmre, hm, hmD, hmD', hmj⟩ := exists_twisted_primitive hK.isPreconnected_compl hp
    (he.differentiableOn one_ne_zero) hec hre hb hsymm (fun x hx => hη hx) hD2 hturn
  -- the gauge transformation on the slab
  set f : ℝ × ℝ × ℝ → ℍ[ℝ] := fun p => w p * m p * star (w p)
  have hfre (p) : star (f p) = -f p := by
    simp [f, Quaternion.star_eq_neg.2 (hmre p), mul_assoc]
  have hfc : ContinuousOn f (closure slab) := by
    rw [closure_slab]
    exact (hw.continuousOn.mul hmc.continuousOn).mul hw.continuousOn.star
  have hf' (p) (hp : p ∈ slab) : HasFDerivAt f (mapDeriv A A a f p) p := by
    have hw' := (hw.intertwines p hp).1.hasFDerivAt
    refine ((hw'.mul' (hm p hp)).mul' hw'.star).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    have hA' : star (A p v) = -A p v := Quaternion.star_eq_neg.2 (hA.re (.inl hp) v)
    change w p * m p * star (fderiv ℝ w p v) + (w p * (star (w p) * a p v * w p) +
      fderiv ℝ w p v * m p) * star (w p) = _
    have hw2 : w p * star (w p) = 1 := hw.mul_star_self (Ioo_subset_Icc_self hp.1) p.2
    have h : w p * m p * -(star (w p) * -A p v) + (w p * (star (w p) * a p v * w p) +
        -(A p v * w p) * m p) * star (w p) = w p * star (w p) * a p v * (w p * star (w p)) +
          f p * A p v - A p v * f p := by
      simp only [f]
      noncomm_ring
    rw [hw.fderiv_apply hp, mapDeriv_apply, star_neg, star_mul, hA', h, hw2, one_mul, mul_one]
  have h₀ (x) (hx : x ∉ frontier (discs K r)) : f (2 * Real.pi, x) =
      star (turnUnit (discs K r) x) * f (0, x) * turnUnit (discs K r) x := by
    by_cases hxD : x ∈ discs K r
    · obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 hxD
      obtain ⟨s, hs⟩ := hs c hc
      rw [turnUnit_of_mem hxD, star_one, one_mul, mul_one]
      simp only [f, hw.eq_mul_holonomy, hs x hxc, hmD x hxD]
      rcases Int.units_eq_one_or s with rfl | rfl <;> simp
    · have hx' := notMem_closure (isOpen_discs K r) hx hxD
      rw [turnUnit_of_notMem hxD]
      simp only [f, hw.eq_of_notMem hx', hmD' x hx']
      exact conj_mul_star unitI_mul_star _ _
  have hj (t) (ht : t ∈ Ico 0 (2 * Real.pi)) (y z) :
      f (t, y + 2 * Real.pi, z) = star unitJ * f (t, y, z) * unitJ := by
    have h : w (t, y + 2 * Real.pi, z) = star unitJ * w (t, y, z) * unitJ :=
      hw.turn y z (Ico_subset_Icc_self ht)
    simp only [f, h, hmj t (Ico_subset_Icc_self ht)]
    exact conj_mul_star unitJ_mul_star _ _
  have hD := isOpen_discs K r
  refine ⟨twistedExtension (discs K r) f, isTwisted_twistedExtension hD hA.isTwisted hA.isTwisted
    ha.isTwisted (fun y z => hK.add_mem_discs_iff) hfc hf' h₀ hj, fun p hp => ?_, fun p hp v => ?_⟩
  · rw [← Quaternion.star_eq_neg, twistedExtension]
    simp only [star_mul, star_star, hfre, mul_neg, neg_mul, mul_assoc]
  · have h := hasFDerivAt_twistedExtension hD hA.isTwisted hA.isTwisted ha.isTwisted hfc hf' h₀ hp
    rw [h.fderiv, mapDeriv_apply]
    abel

end FurtherProofs.SplitCircles
