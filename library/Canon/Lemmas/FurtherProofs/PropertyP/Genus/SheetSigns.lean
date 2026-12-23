/-
The signs of flat connections on the sheets of a covering of the plane.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.EndFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.PlaneTime
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.RootSigns
import Mathlib.Analysis.Convex.Contractible

/-!
# Signs on the sheets of a covering of the plane

On the product of a torus and a covering of the plane a flat connection has a sign on each sheet far
out.  If its signs on the ends at the zeros are positive, then the number of the negative signs far
out is even.

## Main result

* `FurtherProofs.PropertyP.PuncturedPlane.prod_sign_eq_one`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

namespace SurfaceEnd

variable {P : Type} [TopologicalSpace P] [ChartedSpace ℂ P]
  {v : Fin 2 → (p : P) → TangentSpace 𝓘(ℝ, ℂ) p} [IsManifold 𝓘(ℝ, ℂ) ∞ P] [T2Space P]
  [SigmaCompactSpace P] (E : SurfaceEnd v) (n : Fin 2 → ℤ) (hv : IsLocalFrameOn 𝓘(ℝ, ℂ) ℂ ∞ v univ)

/-- The coordinates over a point of the torus. -/
theorem logEnd_log {s : ℂ} (hs : 0 < s.re) :
    E.logEnd n hv (Real.log s.re, Pi.single 2 s.im) = productPoint n hv (E.toFun s, 0) := by
  have h1 : endTorus (Real.exp (Real.log s.re), Pi.single 2 s.im) = 0 := PiLp.ext fun i => by
    fin_cases i <;> simp [endTorus_apply]
  have h2 : endPlane (Real.exp (Real.log s.re), Pi.single 2 s.im) = s := by
    rw [endPlane_apply, Real.exp_log hs]
    exact Complex.ext rfl (by simp)
  exact congrArg₂ (fun s y => productPoint n hv (E.toFun s, y)) h2 h1

variable {E n hv} {A : Fin 4 → torusPiece n hv → ℍ[ℝ]} {σ : ℤˣ} {a : ℝ × (Fin 3 → ℝ) → ℍ[ℝ]}

/-- Parallel frames over a point of the torus. -/
theorem IsEndFrame.productPoint_eq (h : E.IsEndFrame A σ a) (hA : IsConnection (𝓡 4) pairTwist A)
    {w : torusPiece n hv → ℍ[ℝ]} (hw : IsTwisted pairTwist w)
    (hw' : ∀ p, IsFrameAlong (.id ℝ (EuclideanSpace ℝ (Fin 2))) (formPullback
      (torusPiece n hv).isLocalFrameOn (fun s => productPoint n hv (p, s)) A) univ
        fun s => w (productPoint n hv (p, s))) {s : ℂ} (hs : 0 < s.re) :
    w (productPoint n hv (E.toFun s, 0)) = a (Real.log s.re, Pi.single 2 s.im) ∨
      w (productPoint n hv (E.toFun s, 0)) = -a (Real.log s.re, Pi.single 2 s.im) := by
  rw [← E.logEnd_log n hv hs]
  exact h.eq_or_eq_neg hA hw hw' _

/-- They are continuous. -/
theorem IsEndFrame.continuousAt_log (h : E.IsEndFrame A σ a) {s : ℂ} (hs : 0 < s.re) :
    ContinuousAt (fun s : ℂ => a (Real.log s.re, Pi.single 2 s.im)) s :=
  (contDiffOn_univ.1 h.isFrameAlong.contDiffOn).continuous.continuousAt.comp
    ((Complex.continuous_re.continuousAt.log hs.ne').prodMk
      ((continuous_single 2).comp Complex.continuous_im).continuousAt)

end SurfaceEnd

namespace PuncturedPlane

variable {k : ℕ} [NeZero k] (Z : PuncturedPlane k)

/-- The coordinates of the ends at the zeros are open. -/
theorem map_nhds_innerEnd (l : Fin Z.card) {s : ℂ} (hs : 0 < s.re) :
    map (Z.innerEnd l).toFun (𝓝 s) = 𝓝 ((Z.innerEnd l).toFun s) := by
  have h1 : ContinuousAt (Z.innerEnd l).toFun s := ((Z.innerEnd l).contMDiffOn_toFun.contMDiffAt
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs)).continuousAt
  have h2 : RootSpace.proj ∘ (Z.innerEnd l).toFun =ᶠ[𝓝 s] Z.innerPoint l := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with z hz
    exact Z.proj_innerEnd hz l
  have h3 : map (Z.innerPoint l) (𝓝 s) = 𝓝 (Z.innerPoint l s) := by
    have h3 : Differentiable ℂ (Z.innerPoint l) := fun s =>
      (Z.hasDerivAt_innerPoint l s).differentiableAt
    refine ((h3.analyticAt s).hasStrictDerivAt).map_nhds_eq ?_
    have h4 : Z.scale l ≠ 0 := norm_ne_zero_iff.1 (by simp [Z.norm_scale])
    rw [(Z.hasDerivAt_innerPoint l s).deriv]
    simp [h4, Z.innerRoot_ne_zero, NeZero.ne k, Real.pi_ne_zero]
  obtain ⟨φ, hp, h4⟩ := RootSpace.isLocalHomeomorph_proj (k := k) (F := Z.toFun)
    ((Z.innerEnd l).toFun s)
  have h5 := φ.open_source.mem_nhds hp
  refine (map_eq_map_iff_of_injOn (h1 h5) h5 φ.injOn).1 ?_
  rw [← h4, map_map, map_congr h2, h3, RootSpace.isLocalHomeomorph_proj.map_nhds_eq,
    Z.proj_innerEnd hs]

/-- Near a zero the covering is an end. -/
theorem exists_eventually_innerEnd_eq {z : ℂ} (hz : Z.toFun z = 0) :
    ∃ l, ∀ᶠ y in 𝓝 z, (Z.toFun y = 0 → y = z) ∧ ∀ p : RootSpace k Z.toFun, p.proj = y →
      ∃ s : ℂ, 0 < s.re ∧ (Z.innerEnd l).toFun s = p := by
  obtain ⟨l, w, hw, hwz⟩ := Z.exists_eq z (by simpa [hz] using Z.radius_pos)
  have hw0 : w = 0 := by
    rw [← hwz, Z.apply_eq l w hw] at hz
    exact (map_eq_zero _).1 hz
  rw [hw0, mul_zero, add_zero] at hwz
  have h4 : Z.scale l ≠ 0 := norm_ne_zero_iff.1 (by simp [Z.norm_scale])
  have h5 : Tendsto (fun y => (y - z) / Z.scale l) (𝓝 z) (𝓝 0) := by
    have h5 : Continuous fun y => (y - z) / Z.scale l := by fun_prop
    simpa using h5.tendsto z
  refine ⟨l, ?_⟩
  have h6 : ‖Z.toFun z‖ < ‖Z.innerRoot 0‖ ^ k := by
    rw [hz, norm_zero]
    exact pow_pos (norm_pos_iff.2 (Z.innerRoot_ne_zero 0)) k
  filter_upwards [h5.norm.eventually_lt_const (by simpa using Z.radius_pos),
    (Z.toFun.continuous.norm.tendsto z).eventually_lt_const h6] with y hy hy'
  have h7 : Z.zero l + Z.scale l * ((y - z) / Z.scale l) = y := by
    rw [mul_div_cancel₀ _ h4, hwz]
    ring
  have h8 := Z.apply_eq l _ hy
  rw [h7] at h8
  refine ⟨fun h0 => ?_, fun p hp => ?_⟩
  · rw [h8, map_eq_zero, div_eq_zero_iff, sub_eq_zero] at h0
    exact h0.resolve_right h4
  · obtain ⟨s, hs⟩ := Z.exists_innerRoot_eq ((map_ne_zero (Z.branch l)).2 p.root_ne_zero)
    have h9 : ‖Z.innerRoot s‖ < ‖Z.innerRoot 0‖ := by
      refine lt_of_pow_lt_pow_left₀ k (norm_nonneg _) ?_
      rwa [hs, norm_branch, ← norm_pow, p.root_pow, hp]
    have h10 : 0 < s.re := by
      rw [norm_innerRoot, norm_innerRoot, mul_lt_mul_iff_right₀ Z.radius_pos, Real.exp_lt_exp,
        neg_lt_neg_iff, mul_lt_mul_iff_right₀ Real.two_pi_pos] at h9
      simpa using h9
    refine ⟨s, h10, RootSpace.ext ?_ ?_⟩
    · rw [Z.proj_innerEnd h10, innerPoint, hs, ← map_pow, p.root_pow, hp, h8, branch_branch, h7]
    · rw [Z.root_innerEnd h10, hs, branch_branch]

open scoped Classical in
/-- The sign which carries a vector to the vector or its opposite. -/
private theorem ite_smul_eq {V : Type*} [AddCommGroup V] {x y : V} (h : x = y ∨ x = -y) :
    ((if x = y then 1 else -1 : ℤˣ) : ℤ) • x = y := by
  split_ifs with h1
  · simpa using h1
  · simp [h.resolve_left h1]

variable {Z} {n : Fin 2 → ℤ} {A : Fin 4 → torusPiece n Z.isLocalFrameOn_frame → ℍ[ℝ]}
  {w : torusPiece n Z.isLocalFrameOn_frame → ℍ[ℝ]} {b : Fin Z.card → ℝ × (Fin 3 → ℝ) → ℍ[ℝ]}

/-- The signs of a double-valued gauge transformation on the covering of the plane. -/
theorem exists_isSignChoice_productPoint
    (hw : IsDoubleGauge (torusPiece n Z.isLocalFrameOn_frame).frame pairTwist w A 0)
    (p : RootSpace k Z.toFun) :
    ∃ τ, IsSignChoice (fun p => w (productPoint n Z.isLocalFrameOn_frame (p, 0))) τ p := by
  have h1 : Continuous fun p : RootSpace k Z.toFun =>
      productPoint n Z.isLocalFrameOn_frame (p, 0) :=
    (isLocalDiffeomorph_productPoint n _).contMDiff.continuous.comp (Continuous.prodMk_left 0)
  obtain ⟨u, hu, hwu, -⟩ := hw.exists_contMDiffAt (productPoint n Z.isLocalFrameOn_frame (p, 0))
  refine isSignChoice_of_eventually (u := fun p => u (productPoint n _ (p, 0))) ?_
    (h1.continuousAt.eventually hwu)
  filter_upwards [h1.continuousAt.eventually
    ((contMDiffAt_iff_contMDiffAt_nhds (n := 0) (by simp)).1 (hu.of_le bot_le))] with q hq
  exact hq.continuousAt.comp (f := fun p => productPoint n _ (p, 0)) h1.continuousAt

open scoped Classical in
/-- If the sign on the end at a zero is positive, then the signs can be chosen around the zero. -/
theorem exists_eventually_isSignChoice (hA : IsConnection (𝓡 4) pairTwist A)
    (hw : IsTwisted pairTwist w) (hw' : ∀ p, IsFrameAlong (.id ℝ (EuclideanSpace ℝ (Fin 2)))
      (formPullback (torusPiece n Z.isLocalFrameOn_frame).isLocalFrameOn
        (fun s => productPoint n Z.isLocalFrameOn_frame (p, s)) A) univ
          fun s => w (productPoint n Z.isLocalFrameOn_frame (p, s)))
    (hb : ∀ l, (Z.innerEnd l).IsEndFrame A 1 (b l)) {z : ℂ} (hz : Z.toFun z = 0) :
    ∃ τ, ∀ᶠ y in 𝓝 z, (Z.toFun y = 0 → y = z) ∧ ∀ p : RootSpace k Z.toFun, p.proj = y →
      IsSignChoice (fun p => w (productPoint n Z.isLocalFrameOn_frame (p, 0))) τ p := by
  let f (p : RootSpace k Z.toFun) : ℍ[ℝ] := w (productPoint n Z.isLocalFrameOn_frame (p, 0))
  obtain ⟨l, hl⟩ := Z.exists_eventually_innerEnd_eq hz
  let c (s : ℂ) : ℍ[ℝ] := b l (Real.log s.re, Pi.single 2 s.im)
  let τ (p : RootSpace k Z.toFun) : ℤˣ :=
    if ∃ s : ℂ, 0 < s.re ∧ (Z.innerEnd l).toFun s = p ∧ f p = c s then 1 else -1
  have hτ {s : ℂ} (hs : 0 < s.re) :
      (τ ((Z.innerEnd l).toFun s) : ℤ) • f ((Z.innerEnd l).toFun s) = c s := by
    by_cases h : ∃ t : ℂ, 0 < t.re ∧ (Z.innerEnd l).toFun t = (Z.innerEnd l).toFun s ∧
      f ((Z.innerEnd l).toFun s) = c t
    · obtain ⟨t, ht, hts, h3⟩ := h
      obtain ⟨m, hm⟩ := ((Z.innerEnd l).toFun_eq_iff t s ht hs).1 hts
      have h4 : Function.Periodic (fun θ => b l (Real.log s.re, Pi.single 2 θ)) 1 := fun θ => by
        have h5 := ((hb l).isSignedTurn (Real.log s.re)).add_single (Pi.single 2 θ)
        rwa [← Pi.single_add, Units.val_one, one_smul] at h5
      have h5 : c t = c s := by
        have h5 := h4.int_mul m s.im
        simpa [c, hm] using h5
      have h6 : τ ((Z.innerEnd l).toFun s) = 1 := if_pos ⟨t, ht, hts, h3⟩
      rw [h6, Units.val_one, one_smul, h3, h5]
    · have h6 : τ ((Z.innerEnd l).toFun s) = -1 := if_neg h
      have h7 : f ((Z.innerEnd l).toFun s) = -c s :=
        ((hb l).productPoint_eq hA hw hw' hs).resolve_left fun h3 => h ⟨s, hs, rfl, h3⟩
      rw [h6, h7, Units.val_neg, Units.val_one, neg_one_smul, neg_neg]
  refine ⟨τ, hl.mono fun y hy => ⟨hy.1, fun p hp => ?_⟩⟩
  obtain ⟨s, hs, rfl⟩ := hy.2 p hp
  have hre {s : ℂ} (hs : 0 < s.re) : ∀ᶠ t : ℂ in 𝓝 s, 0 < t.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs
  rw [IsSignChoice, ← Z.map_nhds_innerEnd l hs, eventually_map]
  filter_upwards [hre hs] with t ht
  rw [ContinuousAt, ← Z.map_nhds_innerEnd l ht, tendsto_map'_iff]
  exact (hτ ht).symm ▸ ((hb l).continuousAt_log ht).congr'
    ((hre ht).mono fun t ht => (hτ ht).symm)

/-- **The signs of a flat connection** far out, if its signs on the ends at the zeros are
positive. -/
theorem prod_sign_eq_one [Fintype (rootsOfUnity k ℂ)] (hA : IsConnection (𝓡 4) pairTwist A)
    (hF : ∀ i j x, curvature (torusPiece n Z.isLocalFrameOn_frame).isLocalFrameOn A i j x = 0)
    {σ : rootsOfUnity k ℂ → ℤˣ} {a : rootsOfUnity k ℂ → ℝ × (Fin 3 → ℝ) → ℍ[ℝ]}
    (ha : ∀ ζ, (Z.outerEnd ζ).IsEndFrame A (σ ζ) (a ζ))
    (hb : ∀ l, (Z.innerEnd l).IsEndFrame A 1 (b l)) : ∏ ζ, σ ζ = 1 := by
  classical
  obtain ⟨w, hw, hwt, hwf⟩ := exists_isTwisted_isDoubleGauge_zero hA hF
  let f (p : RootSpace k Z.toFun) : ℍ[ℝ] := w (productPoint n Z.isLocalFrameOn_frame (p, 0))
  let γ (θ : ℝ) : RootSpace k Z.toFun := (Z.outerEnd 1).toFun ⟨2, θ⟩
  let c (ζ : rootsOfUnity k ℂ) (θ : ℝ) : ℍ[ℝ] := a ζ (Real.log 2, Pi.single 2 θ)
  have hγζ (ζ : rootsOfUnity k ℂ) (θ : ℝ) : ζ • γ θ = (Z.outerEnd ζ).toFun ⟨2, θ⟩ := by
    refine RootSpace.ext ?_ ?_
    · rw [RootSpace.proj_smul, Z.proj_outerEnd two_pos, Z.proj_outerEnd two_pos]
    · rw [RootSpace.root_smul, Z.root_outerEnd two_pos, Z.root_outerEnd two_pos]
      simp
  have hγ : Continuous γ := (Z.outerEnd 1).contMDiffOn_toFun.continuousOn.comp_continuous
    (Complex.equivRealProdCLM.symm.continuous.comp (Continuous.prodMk_right 2)) fun _ =>
      (two_pos : (0 : ℝ) < 2)
  have hγ1 : γ 0 = γ 1 := ((Z.outerEnd 1).toFun_eq_iff _ _ two_pos two_pos).2
    ⟨-1, by simp [Complex.ext_iff]⟩
  let τ (ζ : rootsOfUnity k ℂ) (θ : ℝ) : ℤˣ := if f (ζ • γ θ) = c ζ θ then 1 else -1
  have hτ (ζ : rootsOfUnity k ℂ) (θ : ℝ) : (τ ζ θ : ℤ) • f (ζ • γ θ) = c ζ θ :=
    ite_smul_eq (by
      rw [hγζ]
      exact (ha ζ).productPoint_eq hA hwt hwf two_pos)
  have hc (ζ : rootsOfUnity k ℂ) : Continuous (c ζ) :=
    (contDiffOn_univ.1 (ha ζ).isFrameAlong.contDiffOn).continuous.comp
      ((Continuous.prodMk_right _).comp (continuous_single (A := fun _ => ℝ) 2))
  have h3 := RootSpace.prod_sign_eq (fun p => hw.ne_zero _) (exists_isSignChoice_productPoint hw)
    (fun _ => exists_eventually_isSignChoice hA hwt hwf hb) hγ (σ := τ)
    (fun ζ => (hc ζ).congr fun θ => (hτ ζ θ).symm) hγ1
  have h4 (ζ : rootsOfUnity k ℂ) : τ ζ 1 = σ ζ * τ ζ 0 := by
    have h4 := ((ha ζ).isSignedTurn (Real.log 2)).add_single (Pi.single 2 0)
    rw [← Pi.single_add, zero_add] at h4
    have h5 : ((τ ζ 1 : ℤ) : ℝ) • f (ζ • γ 0) = ((σ ζ * τ ζ 0 : ℤˣ) : ℤ) • f (ζ • γ 0) := by
      rw [Int.cast_smul_eq_zsmul, Units.val_mul, mul_smul, hτ, hγ1, hτ]
      exact h4
    rw [← Int.cast_smul_eq_zsmul ℝ] at h5
    exact Units.ext (Int.cast_injective (smul_left_injective ℝ (hw.ne_zero _) h5))
  simp only [h4, Finset.prod_mul_distrib] at h3
  exact mul_eq_right.1 h3.symm

end PuncturedPlane

end FurtherProofs.PropertyP
