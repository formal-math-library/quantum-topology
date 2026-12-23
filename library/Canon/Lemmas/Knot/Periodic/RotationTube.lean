/-
A tube of the fixed circle of a map of finite order in which the map is a rotation of the discs.
-/
import Canon.Lemmas.Knot.Periodic.RotationFrame
import Canon.Lemmas.Manifold.InverseDiffeomorph
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Equivariant tubes

Let `g` be a smooth orientation-preserving map of exact order `p` of a 3-manifold whose fixed
set is a knot `K`.  The averages over the powers of `g` of the circle coordinate of a tube and of
its disc coordinate, the latter read in the frame of `Knot.Tube.exists_rotation_frame`, are an
invariant circle coordinate and a disc coordinate that `g` multiplies by a root of unity.  Their
inverse near `K` is a tube in which `g` is that rotation of the discs.

## Main results

* `Knot.Tube.exists_equivariant`: the equivariant tube.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Knot.Tube

/-- The standard open solid torus about the circle of radius two, with values in `ℂ × ℝ`. -/
private def torusPoint (q : ℝ × ℂ) : ℂ × ℝ :=
  (((2 + q.2.re : ℝ) : ℂ) * Complex.exp ((q.1 : ℂ) * Complex.I), q.2.im)

private theorem contDiff_torusPoint : ContDiff ℝ ∞ torusPoint :=
  ((Complex.ofRealCLM.contDiff.comp
    (contDiff_const.add (Complex.reCLM.contDiff.comp contDiff_snd))).mul
    (Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul
      contDiff_const))).prodMk (Complex.imCLM.contDiff.comp contDiff_snd)

private theorem torusPoint_add_two_pi (t : ℝ) (v : ℂ) :
    torusPoint (t + 2 * Real.pi, v) = torusPoint (t, v) := by
  simp only [torusPoint]
  congr 2
  push_cast
  rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

private theorem torusPoint_injective {s t : ℝ} {v w : ℂ} (hv : ‖v‖ < 1) (hw : ‖w‖ < 1)
    (h : torusPoint (s, v) = torusPoint (t, w)) :
    v = w ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have h1 := congrArg Prod.fst h
  have h2 : v.im = w.im := congrArg Prod.snd h
  simp only [torusPoint] at h1
  have hp : ∀ z : ℂ, ‖z‖ < 1 → 0 < 2 + z.re := fun z hz => by
    have := abs_lt.1 ((Complex.abs_re_le_norm z).trans_lt hz)
    linarith
  have h3 := congrArg norm h1
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (hp v hv).le,
    Real.norm_of_nonneg (hp w hw).le, Complex.norm_exp_ofReal_mul_I,
    Complex.norm_exp_ofReal_mul_I, mul_one, mul_one] at h3
  refine ⟨Complex.ext (by linarith) h2, ?_⟩
  rw [h3] at h1
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1
    (mul_left_cancel₀ (by exact_mod_cast (hp w hw).ne') h1)
  refine ⟨k, ?_⟩
  have h4 : ((s - t : ℝ) : ℂ) * Complex.I = ((k * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
    push_cast
    linear_combination hk
  exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero h4

private theorem injective_fderiv_torusPoint {q : ℝ × ℂ} (hq : ‖q.2‖ < 1) :
    Injective (fderiv ℝ torusPoint q) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  have hpos : (2 + q.2.re : ℝ) ≠ 0 := by
    have := abs_lt.1 ((Complex.abs_re_le_norm q.2).trans_lt hq)
    linarith
  have h1 : HasDerivAt (fun r : ℝ => (q.1 + r * u.1, q.2 + r • u.2)) u 0 := by
    have a : HasDerivAt (fun r : ℝ => q.1 + r * u.1) u.1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const u.1).const_add q.1
    have b : HasDerivAt (fun r : ℝ => q.2 + r • u.2) u.2 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u.2).const_add q.2
    exact a.prodMk b
  have h2 : HasDerivAt (fun r : ℝ => torusPoint (q.1 + r * u.1, q.2 + r • u.2))
      (fderiv ℝ torusPoint q u) 0 := by
    refine HasFDerivAt.comp_hasDerivAt (l := torusPoint)
      (f := fun r : ℝ => (q.1 + r * u.1, q.2 + r • u.2)) 0 ?_ h1
    simpa using (contDiff_torusPoint.differentiable (by simp) q).hasFDerivAt
  have ha : HasDerivAt (fun r : ℝ => ((2 + (q.2 + r • u.2).re : ℝ) : ℂ)) (u.2.re : ℂ) 0 := by
    have b := ((hasDerivAt_id (0 : ℝ)).smul_const u.2).const_add q.2
    have c := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) b).const_add (2 : ℝ)
    have d := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) c
    simpa [Function.comp_def] using d
  have hb : HasDerivAt (fun r : ℝ => Complex.exp (((q.1 + r * u.1 : ℝ) : ℂ) * Complex.I))
      (Complex.exp ((q.1 : ℂ) * Complex.I) * ((u.1 : ℂ) * Complex.I)) 0 := by
    have a := ((hasDerivAt_id (0 : ℝ)).mul_const u.1).const_add q.1
    have c := ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) a).mul_const Complex.I).cexp
    simpa [Function.comp_def] using c
  have hc : HasDerivAt (fun r : ℝ => (q.2 + r • u.2).im) u.2.im 0 := by
    have b := ((hasDerivAt_id (0 : ℝ)).smul_const u.2).const_add q.2
    have d := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) b
    simpa [Function.comp_def] using d
  have h3 := h2.unique (show HasDerivAt (fun r : ℝ => torusPoint (q.1 + r * u.1, q.2 + r • u.2)) _ 0
    from HasDerivAt.prodMk (ha.fun_mul hb) hc)
  rw [hu] at h3
  simp only [zero_smul, add_zero, zero_mul] at h3
  have h4 : (0 : ℂ) = u.2.re * Complex.exp (q.1 * Complex.I) + ((2 + q.2.re : ℝ) : ℂ) *
      (Complex.exp (q.1 * Complex.I) * (u.1 * Complex.I)) := by
    simpa using congrArg Prod.fst h3
  have h5 : (u.2.re : ℂ) + ((2 + q.2.re : ℝ) : ℂ) * u.1 * Complex.I = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_left (Complex.exp_ne_zero ((q.1 : ℂ) * Complex.I))
    linear_combination -h4
  have h6 := congrArg Complex.re h5
  have h7 := congrArg Complex.im h5
  simp at h6 h7
  have h8 : (0 : ℝ) = u.2.im := by simpa using congrArg Prod.snd h3
  exact Prod.ext (h7.resolve_left hpos) (Complex.ext h6 h8.symm)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {K : Link (𝓡 3) M 1} {g : M → M} {p : ℕ}

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [T2Space M] in
/-- A sum over the powers of a map of order `p` of a function with a character is equivariant. -/
theorem sum_iterate_apply (hper : g^[p] = id) {z : ℂ} (hz : z ^ p = 1) (f : M → ℂ) (y : M) :
    z * ∑ j ∈ Finset.range p, z ^ j * f (g^[j] (g y)) =
      ∑ j ∈ Finset.range p, z ^ j * f (g^[j] y) := by
  have h1 := Finset.sum_range_succ (fun j => z ^ j * f (g^[j] y)) p
  have h2 := Finset.sum_range_succ' (fun j => z ^ j * f (g^[j] y)) p
  rw [h1, hz, hper] at h2
  simp only [id, one_mul, pow_zero, iterate_zero] at h2
  rw [add_left_inj] at h2
  rw [h2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [pow_succ', mul_assoc, iterate_succ_apply]

/-- **Equivariant tubes.**  A knot that is the fixed set of an orientation-preserving map of finite
order has a tube in which the map turns every disc by one primitive root of unity. -/
theorem exists_equivariant [PreconnectedSpace M] (T : Tube K)
    (hg : ContMDiff (𝓡 3) (𝓡 3) ∞ g) (hp : 1 < p) (hper : g^[p] = id)
    (hmin : ∀ j, 0 < j → j < p → g^[j] ≠ id)
    (hdet : ∀ y, g y = y → ∀ A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3),
      (∀ v, A v = mfderiv (𝓡 3) (𝓡 3) g y v) → 0 < LinearMap.det A.toLinearMap)
    (hfix : fixedPoints g = K.carrier) :
    ∃ (T' : Tube K) (ζ : ℂ), IsPrimitiveRoot ζ p ∧
      ∀ t w, g (T' 0 (t, w)) = T' 0 (t, ζ * w) := by
  classical
  obtain ⟨ζ, Λ, hζ, hΛper, hΛd, hΛ0, hΛL⟩ := T.exists_rotation_frame hg hp hper hmin hdet hfix
  have hfixK : ∀ x ∈ K.carrier, g x = x := fun x hx => hfix.ge hx
  have hgT : ∀ j (t : ℝ), g^[j] (T 0 (t, 0)) = T 0 (t, 0) := fun j t =>
    iterate_fixed (hfixK _ ((T.mem_carrier_iff_snd_eq_zero _).2 rfl)) j
  -- the averaged coordinates
  set c : ℝ × ℂ → ℂ := fun q => Complex.exp ((q.1 : ℂ) * Complex.I) with hc
  have hcper : ∀ t w, c (t + 2 * Real.pi, w) = c (t, w) := fun t w => by
    simp only [hc]
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hcd : ContDiff ℝ ∞ c :=
    Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const)
  set Sm : M → ℂ := fun y => ∑ j ∈ Finset.range p, (1 : ℂ) ^ j * T.descend c (g^[j] y) with hSm
  set av : M → ℂ := fun y => ∑ j ∈ Finset.range p, ζ⁻¹ ^ j * T.descend Λ (g^[j] y) with hω
  set u : M → ℂ := fun y => ((‖Sm y‖⁻¹ : ℝ) : ℂ) * Sm y with hu
  set Ω : M → ℂ × ℝ := fun y => (((2 + (av y).re : ℝ) : ℂ) * u y, (av y).im) with hΩ
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (Nat.ne_zero_of_lt hp)
  have hωg : ∀ y, av (g y) = ζ * av y := fun y => by
    have h := sum_iterate_apply (z := ζ⁻¹) hper (by rw [inv_pow, hζ.pow_eq_one, inv_one])
      (T.descend Λ) y
    simp only [hω]
    rw [← h, ← mul_assoc, mul_inv_cancel₀ hζ0, one_mul]
  have hSg : ∀ y, Sm (g y) = Sm y := fun y => by
    have h := sum_iterate_apply (z := (1 : ℂ)) hper (one_pow _) (T.descend c) y
    rwa [one_mul] at h
  -- the values on the core
  have hω0 : ∀ t, av (T 0 (t, 0)) = 0 := fun t => Finset.sum_eq_zero fun j _ => by
    rw [hgT, T.descend_apply hΛper, hΛ0, mul_zero]
  have hS0 : ∀ t, Sm (T 0 (t, 0)) = (p : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := fun t => by
    simp only [hSm, hgT, one_pow, one_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [T.descend_apply hcper]
  have hu0 : ∀ t, u (T 0 (t, 0)) = Complex.exp ((t : ℂ) * Complex.I) := fun t => by
    simp only [hu, hS0, norm_mul, Complex.norm_natCast, Complex.norm_exp_ofReal_mul_I, mul_one]
    push_cast
    rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast Nat.ne_zero_of_lt hp), one_mul]
  have hΩ0 : ∀ t, Ω (T 0 (t, 0)) = torusPoint (t, 0) := fun t => by
    simp [hΩ, torusPoint, hω0, hu0]
  -- the domain of the averaged coordinates
  set V₁ : Set M := ⋂ j ∈ Finset.range p, g^[j] ⁻¹' range (T 0) with hV₁
  have hV₁o : IsOpen V₁ := isOpen_biInter_finset fun j _ =>
    (T.isOpenMap 0).isOpen_range.preimage (contMDiff_iterate hg j).continuous
  have hV₁mem : ∀ y ∈ V₁, ∀ j ∈ Finset.range p, g^[j] y ∈ range (T 0) := fun y hy j hj =>
    mem_iInter₂.1 hy j hj
  have hterm : ∀ (φ : ℝ × ℂ → ℂ), (∀ t w, φ (t + 2 * Real.pi, w) = φ (t, w)) →
      ∀ y, ∀ j, (∀ q, T 0 q = g^[j] y → ContDiffAt ℝ ∞ φ q) → g^[j] y ∈ range (T 0) →
        ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ (fun z => T.descend φ (g^[j] z)) y := by
    rintro φ hφ y j hd ⟨q, hq⟩
    have h := T.contMDiffAt_descend hφ (hd q hq)
    rw [hq] at h
    exact h.comp y (contMDiff_iterate hg j y)
  have hSd : ∀ y ∈ V₁, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ Sm y := fun y hy =>
    contMDiffAt_finsetSum fun j hj =>
      (ContinuousLinearMap.mul ℝ ℂ ((1 : ℂ) ^ j)).contMDiff.contMDiffAt.comp y
        (hterm c hcper y j (fun q _ => hcd.contDiffAt) (hV₁mem y hy j hj))
  have hωd : ∀ y ∈ V₁, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ av y := fun y hy =>
    contMDiffAt_finsetSum fun j hj =>
      (ContinuousLinearMap.mul ℝ ℂ (ζ⁻¹ ^ j)).contMDiff.contMDiffAt.comp y
        (hterm Λ hΛper y j (fun q _ => hΛd.contDiffAt) (hV₁mem y hy j hj))
  set V₀ : Set M := V₁ ∩ (fun y => (Sm y, av y)) ⁻¹' ({0}ᶜ ×ˢ {z | 0 < 2 + z.re}) with hV₀
  have hV₀o : IsOpen V₀ := ContinuousOn.isOpen_inter_preimage
    (fun y hy => ((hSd y hy).continuousAt.prodMk (hωd y hy).continuousAt).continuousWithinAt)
    hV₁o (isOpen_compl_singleton.prod
      (isOpen_lt continuous_const (continuous_const.add Complex.continuous_re)))
  have hV₀core : ∀ t, T 0 (t, 0) ∈ V₀ := fun t => by
    refine ⟨mem_iInter₂.2 fun j _ => by rw [mem_preimage, hgT]; exact mem_range_self _, ?_, ?_⟩
    · show Sm (T 0 (t, 0)) ≠ 0
      rw [hS0]
      exact mul_ne_zero (by exact_mod_cast Nat.ne_zero_of_lt hp) (Complex.exp_ne_zero _)
    · show 0 < 2 + (av (T 0 (t, 0))).re
      simp [hω0]
  have hunorm : ∀ y ∈ V₀, ‖u y‖ = 1 := fun y hy => by
    simp only [hu, norm_mul, Complex.norm_real, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.2 hy.2.1)
  have hΩd : ∀ y ∈ V₀, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ Ω y := fun y hy => by
    have hd : ContDiffAt ℝ ∞ (fun r : ℂ × ℂ =>
        ((((2 + r.1.re : ℝ) : ℂ) * (((‖r.2‖⁻¹ : ℝ) : ℂ) * r.2)), r.1.im)) (av y, Sm y) := by
      refine ((Complex.ofRealCLM.contDiff.contDiffAt.comp _ (contDiffAt_const.add
        (Complex.reCLM.contDiff.contDiffAt.comp _ contDiffAt_fst))).mul
          ((Complex.ofRealCLM.contDiff.contDiffAt.comp _ ?_).mul contDiffAt_snd)).prodMk
            (Complex.imCLM.contDiff.contDiffAt.comp _ contDiffAt_fst)
      exact ((contDiffAt_norm ℝ (show Sm y ≠ 0 from hy.2.1)).comp (av y, Sm y)
        contDiffAt_snd).inv (norm_ne_zero_iff.2 hy.2.1)
    exact hd.contMDiffAt.comp y ((hωd y hy.1).prodMk_space (hSd y hy.1))
  -- the averaged coordinates read in the tube
  set O₀ : Set (ℝ × ℂ) := T 0 ⁻¹' V₀ with hO₀
  have hO₀o : IsOpen O₀ := hV₀o.preimage (T.continuous 0)
  set F : ℝ × ℂ → ℂ × ℝ := fun q => Ω (T 0 q) with hF
  have hFd : ∀ q ∈ O₀, ContDiffAt ℝ ∞ F q := fun q hq =>
    contMDiffAt_iff_contDiffAt.1 ((hΩd _ hq).comp q (T.contMDiff_self 0 q))
  have hFcore : ∀ t, Injective (fderiv ℝ F (t, 0)) := by
    intro t
    have hFt := (hFd (t, 0) (hV₀core t)).differentiableAt (by simp)
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, v⟩ hav
    have hline : HasDerivAt (fun s : ℝ => (s, (0 : ℂ))) (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t _)
    -- the differential of the averaged disc coordinate
    set om : ℝ × ℂ → ℂ := fun q => av (T 0 q) with hom
    have homd : ∀ j a v, HasFDerivAt (fun q => T.descend Λ (g^[j] (T 0 q)))
        (fderiv ℝ (fun q => T.descend Λ (g^[j] (T 0 q))) (t, 0)) (t, 0) ∧
        ∀ L : ℂ →L[ℝ] ℂ, (∀ w, Λ (t, w) = L w) →
          (∀ j a w, L (fderiv ℝ (fun q => T.descend Prod.snd (g^[j] (T 0 q))) (t, 0) (a, w)) =
            ζ ^ j * L w) →
          fderiv ℝ (fun q => T.descend Λ (g^[j] (T 0 q))) (t, 0) (a, v) = ζ ^ j * L v := by
      intro j a v
      obtain ⟨σ, hσ0, hσd, hσ⟩ := Manifold.exists_contMDiffAt_rightInverse (n := ∞) (by simp)
        (T.contMDiff_self 0 (t, 0)) (T.mfderiv_self_bijective 0 (t, 0))
      set G : ℝ × ℂ → ℝ × ℂ := fun q => σ (g^[j] (T 0 q)) with hG
      have hx : g^[j] (T 0 (t, 0)) = T 0 (t, 0) := hgT j t
      have hG0 : G (t, 0) = (t, 0) := by simp only [hG, hx, hσ0]
      have hGd : DifferentiableAt ℝ G (t, 0) := by
        have h : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ × ℂ) ∞ σ (g^[j] (T 0 (t, 0))) := by rw [hx]; exact hσd
        exact (contMDiffAt_iff_contDiffAt.1 (h.comp (t, (0 : ℂ)) (f := fun q => g^[j] (T 0 q))
          (((contMDiff_iterate hg j).comp (T.contMDiff_self 0)) _))).differentiableAt (by simp)
      have hev : ∀ᶠ q in 𝓝 (t, (0 : ℂ)), T 0 (G q) = g^[j] (T 0 q) := by
        have h : Tendsto (fun q => g^[j] (T 0 q)) (𝓝 (t, 0)) (𝓝 (T 0 (t, 0))) := by
          have := (((contMDiff_iterate hg j).comp (T.contMDiff_self 0)).continuous.tendsto
            (t, (0 : ℂ)))
          rwa [comp_apply, hx] at this
        exact h.eventually hσ
      have hΛt : DifferentiableAt ℝ Λ (t, 0) := hΛd.differentiable (by simp) _
      have h1 : HasFDerivAt (fun q => T.descend Λ (g^[j] (T 0 q)))
          ((fderiv ℝ Λ (t, 0)).comp (fderiv ℝ G (t, 0))) (t, 0) := by
        refine (HasFDerivAt.comp (g := Λ) (f := G) (t, (0 : ℂ)) ?_
          hGd.hasFDerivAt).congr_of_eventuallyEq ?_
        · rw [hG0]; exact hΛt.hasFDerivAt
        · filter_upwards [hev] with q hq
          show T.descend Λ (g^[j] (T 0 q)) = Λ (G q)
          rw [← hq, T.descend_apply hΛper]
      refine ⟨h1.differentiableAt.hasFDerivAt, fun L hL hcomm => ?_⟩
      have h2 : fderiv ℝ (fun q => T.descend Prod.snd (g^[j] (T 0 q))) (t, 0) =
          (ContinuousLinearMap.snd ℝ ℝ ℂ).comp (fderiv ℝ G (t, 0)) := by
        refine (HasFDerivAt.congr_of_eventuallyEq
          ((ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt.comp _ hGd.hasFDerivAt) ?_).fderiv
        filter_upwards [hev] with q hq
        show T.descend Prod.snd (g^[j] (T 0 q)) = (G q).2
        rw [← hq, T.descend_apply (fun _ _ => rfl)]
      have h3 : ∀ b w, fderiv ℝ Λ (t, 0) (b, w) = L w := by
        intro b w
        have ha : fderiv ℝ Λ (t, 0) (1, 0) = 0 :=
          (hΛt.hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, (0 : ℂ))) t hline).unique (by
              simpa [Function.comp_def, hΛ0] using hasDerivAt_const t (0 : ℂ))
        have hb : fderiv ℝ Λ (t, 0) (0, w) = L w := by
          have e1 : HasFDerivAt (fun w : ℂ => Λ (t, w))
              ((fderiv ℝ Λ (t, 0)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) 0 :=
            HasFDerivAt.comp (g := Λ) (f := fun w : ℂ => (t, w)) 0 hΛt.hasFDerivAt
              (hasFDerivAt_prodMk_right t 0)
          have e2 : HasFDerivAt (fun w : ℂ => Λ (t, w)) L 0 := by
            rw [show (fun w : ℂ => Λ (t, w)) = L from funext hL]; exact L.hasFDerivAt
          exact ContinuousLinearMap.ext_iff.1 (e1.unique e2) w
        rw [show ((b, w) : ℝ × ℂ) = b • (1, 0) + (0, w) by simp, map_add, map_smul, ha, hb,
          smul_zero, zero_add]
      have h4 := hcomm j a v
      rw [h2] at h4
      rw [h1.fderiv, ContinuousLinearMap.comp_apply,
        show fderiv ℝ G (t, 0) (a, v) =
          ((fderiv ℝ G (t, 0) (a, v)).1, (fderiv ℝ G (t, 0) (a, v)).2) from rfl, h3]
      exact h4
    obtain ⟨L, hLi, hL, hLc⟩ := hΛL t
    have homdd : HasFDerivAt om (∑ j ∈ Finset.range p, (ζ⁻¹ ^ j) •
        fderiv ℝ (fun q => T.descend Λ (g^[j] (T 0 q))) (t, 0)) (t, 0) :=
      HasFDerivAt.fun_sum fun j _ => ((homd j 0 0).1).const_smul (ζ⁻¹ ^ j)
    have hsum : fderiv ℝ om (t, 0) (a, v) = (p : ℂ) * L v := by
      rw [homdd.fderiv, sum_apply]
      have hterm' : ∀ j ∈ Finset.range p,
          ((ζ⁻¹ ^ j) • fderiv ℝ (fun q => T.descend Λ (g^[j] (T 0 q))) (t, 0)) (a, v) = L v := by
        intro j _
        rw [smul_apply, (homd j a v).2 L hL hLc, smul_eq_mul, ← mul_assoc,
          ← mul_pow, inv_mul_cancel₀ hζ0, one_pow, one_mul]
      rw [Finset.sum_congr rfl hterm', Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    -- the radius and height recover the averaged disc coordinate
    have hzero : fderiv ℝ om (t, 0) (a, v) = 0 := by
      have hne0 : (F (t, 0)).1 ≠ 0 := by
        simp [hF, hΩ0, torusPoint, Complex.exp_ne_zero]
      let G : ℂ × ℝ → ℂ := fun r => ((‖r.1‖ - 2 : ℝ) : ℂ) + (r.2 : ℂ) * Complex.I
      have hGd : DifferentiableAt ℝ G (F (t, 0)) :=
        (Complex.ofRealCLM.differentiableAt.comp _
          ((((contDiffAt_norm ℝ hne0 (n := 1)).differentiableAt (by simp)).comp _
            differentiableAt_fst).sub_const 2)).add
          ((Complex.ofRealCLM.differentiableAt.comp _ differentiableAt_snd).mul_const _)
      have hGF : (fun q => G (F q)) =ᶠ[𝓝 (t, (0 : ℂ))] om := by
        filter_upwards [hO₀o.mem_nhds (hV₀core t)] with q hq'
        have hq : 0 < 2 + (av (T 0 q)).re := hq'.2.2
        simp only [G, hF, hΩ, norm_mul, Complex.norm_real, hunorm _ hq', mul_one,
          Real.norm_of_nonneg hq.le]
        apply Complex.ext <;> simp [hom]
      have hGFd : HasFDerivAt (fun q => G (F q)) ((fderiv ℝ G (F (t, 0))).comp (fderiv ℝ F (t, 0)))
          (t, 0) := hGd.hasFDerivAt.comp _ hFt.hasFDerivAt
      rw [← hGF.fderiv_eq, hGFd.fderiv, ContinuousLinearMap.comp_apply, hav, map_zero]
    have hv : v = 0 := by
      rw [hsum, mul_eq_zero] at hzero
      exact hLi ((hzero.resolve_left (by exact_mod_cast Nat.ne_zero_of_lt hp)).trans
        (map_zero L).symm)
    subst hv
    have h1 : HasDerivAt (fun s : ℝ => F (s, 0)) (fderiv ℝ F (t, 0) (1, 0)) t :=
      hFt.hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, (0 : ℂ))) t hline
    have h2 : HasDerivAt (fun s : ℝ => F (s, 0)) (fderiv ℝ torusPoint (t, 0) (1, 0)) t := by
      rw [show (fun s : ℝ => F (s, 0)) = fun s => torusPoint (s, 0) from funext fun s => hΩ0 s]
      exact ((contDiff_torusPoint.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt
        (f := fun s : ℝ => (s, (0 : ℂ))) t hline
    have h3 : fderiv ℝ torusPoint (t, 0) (a, 0) = 0 := by
      rw [show ((a, 0) : ℝ × ℂ) = a • (1, 0) by simp, map_smul, ← h1.unique h2, ← map_smul,
        show a • ((1, 0) : ℝ × ℂ) = (a, 0) by simp, hav]
    exact injective_fderiv_torusPoint (q := (t, (0 : ℂ))) (by simp) (h3.trans (map_zero _).symm)
  -- where the averaged coordinates are a local diffeomorphism
  have hdim : Module.finrank ℝ (ℝ × ℂ) = Module.finrank ℝ (ℂ × ℝ) := by
    simp [Complex.finrank_real_complex]
  set O₁ : Set (ℝ × ℂ) := O₀ ∩ fderiv ℝ F ⁻¹'
    range ((↑) : ((ℝ × ℂ) ≃L[ℝ] ℂ × ℝ) → (ℝ × ℂ) →L[ℝ] ℂ × ℝ) with hO₁
  have hO₁o : IsOpen O₁ := ContinuousOn.isOpen_inter_preimage
    (fun q hq => ((hFd q hq).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt)
    hO₀o ContinuousLinearEquiv.isOpen
  have hO₁core : ∀ t, (t, (0 : ℂ)) ∈ O₁ := fun t => ⟨hV₀core t,
    ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.2 (hFcore t))
      (LinearMap.range_eq_top.2
        ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 (hFcore t))),
    ContinuousLinearMap.ext fun w => rfl⟩
  have hΩbij : ∀ q ∈ O₁, Bijective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ × ℝ) Ω (T 0 q)) := by
    rintro q ⟨hq, e, he⟩
    have h := fun w => mfderiv_comp_apply (g := Ω) (f := T 0) q
      ((hΩd _ hq).mdifferentiableAt (by simp)) ((T.contMDiff_self 0).mdifferentiableAt (by simp)) w
    refine (Function.Bijective.of_comp_iff _ (T.mfderiv_self_bijective 0 q)).1 ?_
    rw [show ⇑(mfderiv (𝓡 3) 𝓘(ℝ, ℂ × ℝ) Ω (T 0 q)) ∘ mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) q =
      ⇑(fderiv ℝ F q) from funext fun w => (h w).symm.trans (by rw [mfderiv_eq_fderiv]; rfl), ← he]
    exact e.bijective
  -- injectivity near the core
  have hKrange : K.carrier = range fun t : ℝ => T 0 (t, 0) := by
    ext y
    refine ⟨fun hy => ?_, fun ⟨t, ht⟩ => ht ▸ (T.mem_carrier_iff_snd_eq_zero _).2 rfl⟩
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hy
    exact ⟨t, by rw [Subsingleton.elim i 0]; exact T.core 0 t⟩
  have hKc : IsCompact K.carrier := by
    rw [show K.carrier = range (K 0) from ciSup_unique,
      ← (K.periodic 0).image_Icc Real.two_pi_pos 0]
    exact isCompact_Icc.image (K.contMDiff 0).continuous
  have hinjK : InjOn Ω K.carrier := by
    rw [hKrange]
    rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ h
    simp only [hΩ0] at h
    obtain ⟨-, k, hk⟩ := torusPoint_injective (by simp) (by simp) h
    exact T.apply_eq_iff.2 ⟨rfl, rfl, k, hk⟩
  obtain ⟨U₀, hU₀o, hKU₀, hU₀inj⟩ := hinjK.exists_isOpen_superset hKc
    (by rw [hKrange]; rintro _ ⟨t, rfl⟩; exact (hΩd _ (hV₀core t)).continuousAt)
    (by
      rw [hKrange]
      rintro _ ⟨t, rfl⟩
      obtain ⟨e, he⟩ := (hO₁core t).2
      have hs : HasStrictFDerivAt F (e : ℝ × ℂ →L[ℝ] ℂ × ℝ) (t, 0) := by
        rw [he]; exact (hFd _ (hV₀core t)).hasStrictFDerivAt (by simp)
      refine ⟨T 0 '' (hs.toOpenPartialHomeomorph F).source, (T.isOpenMap 0).image_mem_nhds
        ((hs.toOpenPartialHomeomorph F).open_source.mem_nhds
          hs.mem_toOpenPartialHomeomorph_source), ?_⟩
      rintro _ ⟨q, hq, rfl⟩ _ ⟨r, hr, rfl⟩ h
      rw [(hs.toOpenPartialHomeomorph F).injOn hq hr (by
        simpa [hs.toOpenPartialHomeomorph_coe] using h)])
  -- an invariant domain
  set U : Set M := U₀ ∩ T 0 '' O₁ with hU
  have hUo : IsOpen U := hU₀o.inter (T.isOpenMap 0 _ hO₁o)
  set U' : Set M := ⋂ j ∈ Finset.range p, g^[j] ⁻¹' U with hU'
  have hU'o : IsOpen U' :=
    isOpen_biInter_finset fun j _ => hUo.preimage (contMDiff_iterate hg j).continuous
  have hU'sub : U' ⊆ U := fun y hy => mem_iInter₂.1 hy 0 (Finset.mem_range.2 (by omega))
  have hU'g : MapsTo g U' U' := by
    intro y hy
    refine mem_iInter₂.2 fun j hj => ?_
    rw [mem_preimage, ← iterate_succ_apply]
    rcases (Nat.succ_le_of_lt (Finset.mem_range.1 hj)).lt_or_eq with hj' | hj'
    · exact mem_iInter₂.1 hy (j + 1) (Finset.mem_range.2 hj')
    · rw [hj', hper]
      exact mem_iInter₂.1 hy 0 (Finset.mem_range.2 (by omega))
  have hU'K : ∀ t, T 0 (t, 0) ∈ U' := fun t => mem_iInter₂.2 fun j _ => by
    rw [mem_preimage, hgT]
    exact ⟨hKU₀ ((T.mem_carrier_iff_snd_eq_zero _).2 rfl), _, hO₁core t, rfl⟩
  have hU'd : ∀ y ∈ U', ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ Ω y ∧
      Bijective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ × ℝ) Ω y) := fun y hy => by
    obtain ⟨q, hq, rfl⟩ := (hU'sub hy).2
    exact ⟨hΩd _ hq.1, hΩbij q hq⟩
  have : Nonempty M := ⟨T 0 (0, 0)⟩
  have hΩopen : IsOpenMap (U'.domRestrict Ω) := by
    refine IsOpenMap.of_nhds_le fun y => le_of_eq ?_
    show 𝓝 (Ω y) = map (Ω ∘ Subtype.val) (𝓝 y)
    rw [← Filter.map_map, hU'o.isOpenEmbedding_subtypeVal.map_nhds_eq,
      Manifold.map_nhds_eq_of_bijective_mfderiv ((hU'd y y.2).1.of_le (by simp)) (hU'd y y.2).2]
  let e : OpenPartialHomeomorph M (ℂ × ℝ) := OpenPartialHomeomorph.ofContinuousOpenRestrict
    ((hU₀inj.mono fun y hy => (hU'sub hy).1).toPartialEquiv Ω U')
    (fun y hy => (hU'd y hy).1.continuousAt.continuousWithinAt) hΩopen hU'o
  have hecoe : ⇑e = Ω := rfl
  have hesrc : e.source = U' := rfl
  obtain ⟨ε₀, hε₀, hball⟩ := ThinTube.exists_pos_forall_mem contDiff_torusPoint.continuous
    torusPoint_add_two_pi e.open_target fun t => by
      rw [← hΩ0 t, ← hecoe]; exact e.map_source (hU'K t)
  set ε := min ε₀ 1 with hε
  have hεpos : 0 < ε := lt_min hε₀ one_pos
  set ψ := OpenPartialHomeomorph.univBall (0 : ℂ) ε with hψ
  have hψlt : ∀ w, ‖ψ w‖ < ε := fun w =>
    mem_ball_zero_iff.1 (ThinTube.univBall_mem_ball hεpos w)
  set P : ℝ × ℂ → ℂ × ℝ := fun q => torusPoint (q.1, ψ q.2) with hP
  have hPd : ContDiff ℝ ∞ P := contDiff_torusPoint.comp
    (contDiff_fst.prodMk (OpenPartialHomeomorph.contDiff_univBall.comp contDiff_snd))
  have hPt : ∀ q, P q ∈ e.target := fun q =>
    hball _ _ ((hψlt q.2).trans_le (min_le_left _ _))
  set τ : ℝ × ℂ → M := fun q => e.symm (P q) with hτ
  have hτU : ∀ q, τ q ∈ U' := fun q => e.map_target (hPt q)
  have hΩτ : ∀ q, Ω (τ q) = P q := fun q => e.right_inv (hPt q)
  have hτd : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ τ := fun q =>
    (e.contMDiffAt_symm_of_bijective_mfderiv (hPt q) (by simp) (hU'd _ (hτU q)).1
      (hU'd _ (hτU q)).2).comp q hPd.contMDiff.contMDiffAt
  refine ⟨{
    toFun := fun _ => τ
    contMDiff' := fun _ => by rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]; exact hτd
    periodic' := fun _ t w => congrArg e.symm (torusPoint_add_two_pi t _)
    mfderiv_injective' := fun _ q => by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      intro (x : ℝ × ℂ) (y : ℝ × ℂ) hxy
      have hd : fderiv ℝ P q = (fderiv ℝ torusPoint (q.1, ψ q.2)).comp
          ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
            ((fderiv ℝ ψ q.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) := by
        refine (HasFDerivAt.comp (g := torusPoint) (f := fun q : ℝ × ℂ => (q.1, ψ q.2)) q
          (contDiff_torusPoint.differentiable (by simp) _).hasFDerivAt ?_).fderiv
        exact hasFDerivAt_fst.prodMk
          (((OpenPartialHomeomorph.contDiff_univBall (n := 1)).differentiable (by norm_num)
            q.2).hasFDerivAt.comp q hasFDerivAt_snd)
      have h1 : ∀ w, fderiv ℝ P q w = mfderiv (𝓡 3) 𝓘(ℝ, ℂ × ℝ) Ω (τ q)
          (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) τ q w) := fun w => by
        rw [← mfderiv_eq_fderiv, show P = Ω ∘ τ from funext fun r => (hΩτ r).symm]
        exact mfderiv_comp_apply q ((hU'd _ (hτU q)).1.mdifferentiableAt (by simp))
          (hτd.mdifferentiableAt (by simp)) w
      have h2 : fderiv ℝ P q x = fderiv ℝ P q y := by
        rw [h1 x, h1 y]; exact congrArg _ hxy
      rw [hd] at h2
      have h3 := injective_fderiv_torusPoint (q := (q.1, ψ q.2))
        ((hψlt q.2).trans_le (min_le_right _ _)) h2
      exact Prod.ext (by simpa using congrArg Prod.fst h3)
        (ThinTube.injective_fderiv_univBall hεpos q.2 (by simpa [hψ] using congrArg Prod.snd h3))
    injective' := fun i j s t w w' h => by
      have h' : P (s, w) = P (t, w') := by rw [← hΩτ, ← hΩτ]; exact congrArg Ω h
      obtain ⟨hw, hk⟩ := torusPoint_injective ((hψlt w).trans_le (min_le_right _ _))
        ((hψlt w').trans_le (min_le_right _ _)) h'
      exact ⟨Subsingleton.elim i j, ThinTube.injective_univBall hw, hk⟩
    core' := fun i t => by
      rw [Subsingleton.elim i 0, ← T.core]
      refine e.injOn (hτU _) (hU'K t) ?_
      show Ω (τ (t, 0)) = Ω (T 0 (t, 0))
      rw [hΩτ, hΩ0, hP]
      simp [hψ] }, ζ, hζ, fun t w => ?_⟩
  -- equivariance
  refine e.injOn (hU'g (hτU (t, w))) (hτU (t, ζ * w)) ?_
  show Ω (g (τ (t, w))) = Ω (τ (t, ζ * w))
  have hψζ : ψ (ζ * w) = ζ * ψ w := by
    have hn : ‖ζ‖ = 1 := hζ.norm'_eq_one (Nat.ne_zero_of_lt hp)
    simp only [hψ, OpenPartialHomeomorph.univBall, dif_pos hεpos]
    show ε • ((√(1 + ‖ζ * w‖ ^ 2))⁻¹ • (ζ * w)) +ᵥ (0 : ℂ) =
      ζ * (ε • ((√(1 + ‖w‖ ^ 2))⁻¹ • w) +ᵥ (0 : ℂ))
    rw [norm_mul, hn, one_mul, vadd_eq_add, vadd_eq_add, add_zero, add_zero, mul_smul_comm,
      mul_smul_comm]
  -- the averaged disc coordinate of a point of the tube
  have hpos : 0 < 2 + (ψ w).re := by
    have := abs_lt.1 ((Complex.abs_re_le_norm (ψ w)).trans_lt
      ((hψlt w).trans_le (min_le_right _ _)))
    linarith
  have hy := hΩτ (t, w)
  set y := τ (t, w) with hydef
  have hyV : y ∈ V₀ := by
    obtain ⟨q, hq, hqy⟩ := (hU'sub (hτU (t, w))).2
    have hyq : T 0 q = y := hqy
    rw [← hyq]
    exact hq.1
  have h1 := congrArg (fun r : ℂ × ℝ => ‖r.1‖) hy
  simp only [hΩ, hP, torusPoint, norm_mul, hunorm y hyV, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_of_nonneg hpos.le, Real.norm_eq_abs] at h1
  have h2 : (av y).im = (ψ w).im := congrArg Prod.snd hy
  -- the radius gives the real part
  have hre : (av y).re = (ψ w).re := by
    rw [abs_of_pos (show 0 < 2 + (av y).re from hyV.2.2)] at h1
    linarith
  have hωy : av y = ψ w := Complex.ext hre h2
  have huy : u y = Complex.exp ((t : ℂ) * Complex.I) := by
    have h := congrArg Prod.fst hy
    simp only [hΩ, hP, torusPoint, hre] at h
    exact mul_left_cancel₀ (by exact_mod_cast hpos.ne') h
  rw [hΩτ]
  simp only [hΩ, hP, torusPoint, hωg, hωy, hψζ]
  have : u (g y) = u y := by simp only [hu, hSg]
  rw [this, huy]

end Knot.Tube

end
