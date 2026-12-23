/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Knot.AxisPower
import Canon.Lemmas.Skein.CoverRegular

/-!
# General position relative to the rotations about the vertical axis

A link off the vertical axis is isotopic, through lifted shears, which commute with the rotations
of order dividing `p`, to a link with regular vertical projection.  The shears are found
downstairs, on the image under `(z, h) ↦ (z ^ p, h)`, and lifted.

## Main results

* `Knot.RegularProjection.regular_shear_family`: a shear along a regular direction puts a family
  of curves in general position.
* `Knot.exists_isotopic_rootShear_regular`: equivariant general position.
-/

open scoped Manifold ContDiff

namespace Knot

namespace RegularProjection

/-- **The shear along a regular direction of a family of curves.**  The sheared curves are
immersed under the vertical projection, their double points that are not common points are
transversal, and of three sheared points with one projection two are equal. -/
theorem regular_shear_family {ι : Type*} {γ : ι → ℝ → EuclideanSpace ℝ (Fin 3)}
    {v : EuclideanSpace ℝ (Fin 3)} (hv : v 2 ≠ 0)
    (hd : ∀ i, Differentiable ℝ (γ i)) (hne : ∀ i t, deriv (γ i) t ≠ 0)
    (hv1 : ∀ i t, deriv (γ i) t ≠ 0 → deriv (γ i) t ∉ Submodule.span ℝ {v})
    (hv2 : ∀ i j s t, ∀ r : ℝ, r ≠ 0 → γ i s - γ j t = r • v →
      LinearIndependent ℝ ![deriv (γ i) s, deriv (γ j) t, v])
    (hv3 : ∀ i j k s t u, ∀ a b : ℝ, a ≠ 0 → b ≠ 0 → a + b ≠ 0 → γ i s - γ j t = a • v →
      γ j t - γ k u ≠ b • v)
    {Q : ι → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hQ : ∀ i, Q i = fun t => shear !₂[v 0 / v 2, v 1 / v 2, 0] 1 (γ i t)) :
    (∀ i t, Diagram.vertProj (deriv (Q i) t) ≠ 0) ∧
      (∀ i j s t, Diagram.vertProj (Q i s) = Diagram.vertProj (Q j t) → Q i s ≠ Q j t →
        LinearIndependent ℝ
          ![Diagram.vertProj (deriv (Q i) s), Diagram.vertProj (deriv (Q j) t)]) ∧
      ∀ i j k s t u, Diagram.vertProj (Q i s) = Diagram.vertProj (Q j t) →
        Diagram.vertProj (Q j t) = Diagram.vertProj (Q k u) →
        Q i s = Q j t ∨ Q j t = Q k u ∨ Q i s = Q k u := by
  set w : EuclideanSpace ℝ (Fin 3) := !₂[v 0 / v 2, v 1 / v 2, 0] with hw
  have hw2 : w 2 = 0 := by simp [hw]
  have hzero : ∀ p : EuclideanSpace ℝ (Fin 3), Diagram.vertProj (shear w 1 p) = 0 →
      p = (p 2 / v 2) • v := by
    intro p hp
    have h := sub_eq_smul_of_vertProj_shear_eq hv (p := p) (q := 0) (by
      rw [← hw, hp, map_zero]
      ext k
      fin_cases k <;> simp [Diagram.vertProj])
    simpa using h
  have hderiv : ∀ i t, deriv (Q i) t = shear w 1 (deriv (γ i) t) := fun i t => by
    rw [hQ]
    exact deriv_shear_comp w 1 (hd i t)
  have hpair : ∀ i j s t, Diagram.vertProj (Q i s) = Diagram.vertProj (Q j t) → Q i s ≠ Q j t →
      ∃ r : ℝ, r ≠ 0 ∧ γ i s - γ j t = r • v := by
    intro i j s t h hsp
    rw [hQ i, hQ j] at h hsp
    have h1 := sub_eq_smul_of_vertProj_shear_eq hv h
    refine ⟨_, fun h0 => hsp ?_, h1⟩
    rw [h0, zero_smul, sub_eq_zero] at h1
    exact congrArg (shear w 1) h1
  refine ⟨fun i t h0 => ?_, fun i j s t h hsp => ?_, fun i j k s t u h h' => ?_⟩
  · rw [hderiv] at h0
    exact hv1 i t (hne i t) (Submodule.mem_span_singleton.2 ⟨_, (hzero _ h0).symm⟩)
  · obtain ⟨r, hr, hrv⟩ := hpair i j s t h hsp
    have hli := hv2 i j s t r hr hrv
    rw [hderiv, hderiv, LinearIndependent.pair_iff]
    intro a b hab
    have h1 : Diagram.vertProj (shear w 1 (a • deriv (γ i) s + b • deriv (γ j) t)) = 0 := by
      rw [map_add, map_smul, map_smul, ← hab]
      ext k
      fin_cases k <;> simp [Diagram.vertProj]
    have h2 := hzero _ h1
    rw [Fintype.linearIndependent_iff] at hli
    have h3 := hli ![a, b, -((a • deriv (γ i) s + b • deriv (γ j) t) 2 / v 2)] (by
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, neg_smul]
      rw [← h2]
      abel)
    exact ⟨by simpa using h3 0, by simpa using h3 1⟩
  · by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2, h3⟩ := hcon
    obtain ⟨a, ha, hav⟩ := hpair i j s t h h1
    obtain ⟨b, hb, hbv⟩ := hpair j k t u h' h2
    obtain ⟨c, hc, hcv⟩ := hpair i k s u (h.trans h') h3
    refine hv3 i j k s t u a b ha hb (fun h0 => hc ?_) hav hbv
    have h4 : c • v = (a + b) • v := by
      rw [add_smul, ← hav, ← hbv, ← hcv]
      abel
    rw [h0, zero_smul, smul_eq_zero] at h4
    exact h4.resolve_right fun hv0 => hv (by simp [hv0])

end RegularProjection

open RegularProjection

/-- Equal vertical projections are equal horizontal coordinates. -/
theorem horiz_eq_iff_vertProj_eq {x y : EuclideanSpace ℝ (Fin 3)} :
    horiz x = horiz y ↔ Diagram.vertProj x = Diagram.vertProj y := by
  constructor <;> intro h
  · have h0 := congrArg Complex.re h
    have h1 := congrArg Complex.im h
    rw [horiz_re, horiz_re] at h0
    rw [horiz_im, horiz_im] at h1
    ext k
    fin_cases k <;> simpa [Diagram.vertProj]
  · apply Complex.ext
    · simpa [Diagram.vertProj] using congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) h
    · simpa [Diagram.vertProj] using congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) h

/-- The height over the `p`th power of the horizontal coordinate is bounded on a link off the
axis. -/
theorem exists_bound_height_div {n : ℕ} (p : ℕ)
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hL : ∀ i t, horiz (L i t) ≠ 0) :
    ∃ C : ℝ, ∀ i t, ‖(L i t 2 : ℂ) / horiz (L i t) ^ p‖ ≤ C := by
  have hb : ∀ i, ∃ C : ℝ, ∀ t, ‖(L i t 2 : ℂ) / horiz (L i t) ^ p‖ ≤ C := by
    intro i
    have hc : Continuous fun t => ‖(L i t 2 : ℂ) / horiz (L i t) ^ p‖ := by
      have h1 := (L.contDiff i).continuous
      exact ((Complex.continuous_ofReal.comp ((EuclideanSpace.proj (2 : Fin 3) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp h1)).div
        ((horiz.continuous.comp h1).pow p) fun t => pow_ne_zero _ (hL i t)).norm
    have hper : Function.Periodic (fun t => ‖(L i t 2 : ℂ) / horiz (L i t) ^ p‖)
        (2 * Real.pi) := fun t => by simp only [L.periodic i t]
    obtain ⟨C, hC⟩ := (hper.compact_of_continuous (by positivity) hc).bddAbove
    exact ⟨C, fun t => hC ⟨t, rfl⟩⟩
  choose C hC using hb
  obtain ⟨D, hD⟩ := Finite.exists_le C
  exact ⟨D, fun i t => (hC i t).trans (hD i)⟩

/-- A dense set meets the directions with a small slope. -/
theorem exists_mem_small_slope (C : ℝ) {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : Dense S) :
    ∃ v ∈ S, v 2 ≠ 0 ∧ C * ‖horiz !₂[v 0 / v 2, v 1 / v 2, 0]‖ < 1 := by
  have hp2 : Continuous fun v : EuclideanSpace ℝ (Fin 3) => v 2 :=
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous
  have hcw : ContinuousOn (fun v : EuclideanSpace ℝ (Fin 3) =>
      C * ‖horiz !₂[v 0 / v 2, v 1 / v 2, 0]‖) {v | v 2 ≠ 0} := by
    refine (continuousOn_const (c := C)).mul ((horiz.continuous.comp_continuousOn ?_).norm)
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun k => ?_)
    fin_cases k
    · exact ((EuclideanSpace.proj (0 : Fin 3) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.continuousOn).div hp2.continuousOn
        fun v hv => hv
    · exact ((EuclideanSpace.proj (1 : Fin 3) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.continuousOn).div hp2.continuousOn
        fun v hv => hv
    · exact continuousOn_const
  obtain ⟨v, hvS, hvU⟩ := hS.exists_mem_open
    (hcw.isOpen_inter_preimage (isOpen_ne_fun hp2 continuous_const) (isOpen_gt' 1))
    ⟨EuclideanSpace.single 2 1, by simp, by simp [horiz]⟩
  exact ⟨v, hvS, hvU⟩

/-- The lifted shears along the small multiples of `w` are an isotopy of a link off the axis. -/
theorem exists_isotopic_rootShear {n p : ℕ} (hp : p ≠ 0)
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hL : ∀ i t, horiz (L i t) ≠ 0) {w : ℂ}
    (hw : ∀ i t, ‖(L i t 2 : ℂ) * w / horiz (L i t) ^ p‖ < 1) :
    ∃ F : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      (∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
        fun q : ℝ × ℝ => F q.1 i q.2) ∧ F 0 = L ∧
      (∀ i t, F 1 i t = rootShear p w (L i t)) ∧
      ∀ u, ∃ a : ℂ, ∀ i t, F u i t = rootShear p a (L i t) ∧
        ‖(L i t 2 : ℂ) * a / horiz (L i t) ^ p‖ < 1 := by
  set r : ℝ → ℝ := Real.smoothTransition with hr
  have hsmall : ∀ u i t, ‖(L i t 2 : ℂ) * (r u * w) / horiz (L i t) ^ p‖ < 1 := by
    intro u i t
    rw [show (L i t 2 : ℂ) * (r u * w) / horiz (L i t) ^ p =
      r u * ((L i t 2 : ℂ) * w / horiz (L i t) ^ p) by ring, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.smoothTransition.nonneg u)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one u)).trans_lt
      (hw i t)
  set Γ : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun u i t => rootShear p (r u * w) (L i t) with hΓ
  have hq : ∀ u i t, axisPow p (Γ u i t) =
      RegularProjection.shear (ofHoriz (w, 0)) (r u) (axisPow p (L i t)) := by
    intro u i t
    refine eq_of_horiz_eq ?_ ?_
    · rw [hΓ, horiz_axisPow, horiz_rootShear_pow hp _ (hL i t), RegularProjection.shear_apply,
        map_sub, map_smul, map_smul, horiz_axisPow, axisPow_apply_two, horiz_ofHoriz]
      simp only [Complex.real_smul]
      ring
    · simp [hΓ, RegularProjection.shear_apply, axisPow_apply_two, rootShear_apply_two]
  have hinj : ∀ u i j s t, Γ u i s = Γ u j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
    intro u i j s t h
    have h1 : axisPow p (L i s) = axisPow p (L j t) :=
      RegularProjection.shear_injective (w := ofHoriz (w, 0)) (ofHoriz_apply_two w 0) (r u)
        ((hq u i s).symm.trans ((congrArg (axisPow p) h).trans (hq u j t)))
    exact L.injective (eq_of_horiz_rootShear_eq (w := (r u : ℂ) * w) (hL i s) (hsmall u i s) h1
      (congrArg horiz h))
  have hsm : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => Γ q.1 i q.2 := fun i =>
    contDiff_iff_contDiffAt.2 fun q => contDiffAt_rootShear
      (((Complex.ofRealCLM.contDiff.comp
        (Real.smoothTransition.contDiff.comp contDiff_fst)).mul contDiff_const).contDiffAt)
      ((L.contDiff i).comp contDiff_snd).contDiffAt (hL i _) (hsmall q.1 i q.2)
  have hone : ∀ u i, ContDiff ℝ ∞ (Γ u i) := fun u i =>
    ContDiff.comp (g := fun q : ℝ × ℝ => Γ q.1 i q.2) (f := fun x : ℝ => (u, x)) (hsm i)
      (contDiff_const.prodMk contDiff_id)
  have hne : ∀ u i t, deriv (Γ u i) t ≠ 0 := by
    intro u i t h0
    have h1 := (hasDerivAt_axisPow_comp p
      (((hone u i).differentiable (by simp) t).hasDerivAt)).deriv
    have hd : DifferentiableAt ℝ (fun x => axisPow p (L i x)) t :=
      ((contDiff_axisPow p).comp (L.contDiff i)).differentiable (by simp) t
    rw [show (fun x => axisPow p (Γ u i x)) = fun x =>
        RegularProjection.shear (ofHoriz (w, 0)) (r u) (axisPow p (L i x)) from funext (hq u i),
      RegularProjection.deriv_shear_comp _ _ hd, h0] at h1
    simp only [map_zero, mul_zero, PiLp.zero_apply, Prod.mk_zero_zero] at h1
    refine ofHoriz_axisPow_deriv_ne_zero hp (hL i t) (L.deriv_ne_zero i t) ?_
    rw [← (hasDerivAt_axisPow_comp p
      (((L.contDiff i).differentiable (by simp) t).hasDerivAt)).deriv]
    exact RegularProjection.shear_injective (ofHoriz_apply_two w 0) _
      (h1.trans (map_zero _).symm)
  have hper : ∀ u i, Function.Periodic (Γ u i) (2 * Real.pi) := fun u i t => by
    simp only [hΓ, L.periodic i t]
  refine ⟨fun u => Link.ofContDiff (Γ u) (hone u) (hper u) (hne u) (hinj u),
    fun i => Link.contMDiff_prod_iff_contDiff.2 (hsm i),
    Link.ext fun i t => by simp [hΓ, hr, Real.smoothTransition.zero, rootShear_zero],
    fun i t => by simp [hΓ, hr, Real.smoothTransition.one],
    fun u => ⟨r u * w, fun i t => ⟨rfl, hsmall u i t⟩⟩⟩

/-- **Equivariant general position.**  A link off the vertical axis is isotopic to its image under
a lifted shear, which commutes with the rotations of order dividing `p`, such that the vertical
projection of the image is regular. -/
theorem exists_isotopic_rootShear_regular {n p : ℕ} (hp : p ≠ 0)
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hL : ∀ i t, horiz (L i t) ≠ 0) :
    ∃ (w : ℂ) (L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n),
      (∃ F : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
        (∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
          fun q : ℝ × ℝ => F q.1 i q.2) ∧ F 0 = L ∧ F 1 = L' ∧
        ∀ u, ∃ a : ℂ, ∀ i t, F u i t = rootShear p a (L i t) ∧
          ‖(L i t 2 : ℂ) * a / horiz (L i t) ^ p‖ < 1) ∧
      (∀ i t, L' i t = rootShear p w (L i t)) ∧
      (∀ i t, horiz (L' i t) ≠ 0) ∧
      (∀ i t, Diagram.vertProj (deriv (L' i) t) ≠ 0) ∧
      (∀ i j s t, Diagram.vertProj (L' i s) = Diagram.vertProj (L' j t) →
        ¬ Diagram.SameParam i j s t →
        LinearIndependent ℝ
          ![Diagram.vertProj (deriv (L' i) s), Diagram.vertProj (deriv (L' j) t)]) ∧
      ∀ i j k s t u, Diagram.vertProj (L' i s) = Diagram.vertProj (L' j t) →
        Diagram.vertProj (L' j t) = Diagram.vertProj (L' k u) →
        Diagram.SameParam i j s t ∨ Diagram.SameParam j k t u ∨ Diagram.SameParam i k s u := by
  set γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3) := fun i t => axisPow p (L i t) with hγdef
  have hγ : ∀ i, ContDiff ℝ ∞ (γ i) := fun i => (contDiff_axisPow p).comp (L.contDiff i)
  have hLd : ∀ i t, HasDerivAt (L i) (deriv (L i) t) t := fun i t =>
    ((L.contDiff i).differentiable (by simp) t).hasDerivAt
  have hγne : ∀ i t, deriv (γ i) t ≠ 0 := fun i t => by
    rw [(hasDerivAt_axisPow_comp p (hLd i t)).deriv]
    exact ofHoriz_axisPow_deriv_ne_zero hp (hL i t) (L.deriv_ne_zero i t)
  obtain ⟨C, hC⟩ := exists_bound_height_div p L hL
  obtain ⟨v, hvS, hv2', hvC⟩ := exists_mem_small_slope C
    (dense_regular_directions_of_countable (γ := γ) fun i =>
      (hγ i).of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)))
  obtain ⟨hv1, hv2, hv3⟩ := hvS
  set wv : EuclideanSpace ℝ (Fin 3) := !₂[v 0 / v 2, v 1 / v 2, 0] with hwv
  set w : ℂ := horiz wv with hw
  have h1w : ∀ i t, ‖(L i t 2 : ℂ) * w / horiz (L i t) ^ p‖ < 1 := fun i t => by
    rw [mul_div_right_comm, norm_mul]
    exact (mul_le_mul_of_nonneg_right (hC i t) (norm_nonneg _)).trans_lt hvC
  obtain ⟨F, hF, hF0, hF1, hFu⟩ := exists_isotopic_rootShear hp L hL h1w
  have hL'app : ∀ i t, F 1 i t = rootShear p w (L i t) := hF1
  have hoff : ∀ i t, horiz ((F 1) i t) ≠ 0 := fun i t => by
    rw [hL'app]
    exact horiz_rootShear_ne_zero (hL i t) (h1w i t)
  have hwv2 : wv 2 = 0 := by simp [hwv]
  have hQ : ∀ i, (fun x => axisPow p ((F 1) i x)) = fun x => shear wv 1 (γ i x) := by
    intro i
    funext x
    refine eq_of_horiz_eq ?_ ?_
    · rw [hL'app, horiz_axisPow, horiz_rootShear_pow hp _ (hL i x), shear_apply, map_sub,
        map_smul, map_smul, hγdef, horiz_axisPow, axisPow_apply_two, one_smul, ← hw]
      simp only [Complex.real_smul]
    · simp [hwv, shear_apply, hγdef, axisPow_apply_two, rootShear_apply_two, hL'app]
  obtain ⟨r1, r2, r3⟩ := regular_shear_family hv2' (fun i => (hγ i).differentiable (by simp))
    hγne hv1 hv2 hv3 hQ
  have hd : ∀ i t, horiz (deriv (fun x => axisPow p ((F 1) i x)) t) =
      p * horiz ((F 1) i t) ^ (p - 1) * horiz (deriv ((F 1) i) t) := fun i t => by
    rw [(hasDerivAt_axisPow_comp p
      ((((F 1).contDiff i).differentiable (by simp) t).hasDerivAt)).deriv, horiz_ofHoriz]
  have hdown : ∀ {i j s t}, Diagram.vertProj ((F 1) i s) = Diagram.vertProj ((F 1) j t) →
      Diagram.vertProj (axisPow p ((F 1) i s)) = Diagram.vertProj (axisPow p ((F 1) j t)) := by
    intro i j s t h
    rw [← horiz_eq_iff_vertProj_eq, horiz_axisPow, horiz_axisPow,
      horiz_eq_iff_vertProj_eq.2 h]
  have hsame : ∀ {i j s t}, Diagram.vertProj ((F 1) i s) = Diagram.vertProj ((F 1) j t) →
      axisPow p ((F 1) i s) = axisPow p ((F 1) j t) → Diagram.SameParam i j s t := by
    intro i j s t h he
    refine L.injective (eq_of_horiz_rootShear_eq (hL i s) (h1w i s) ?_ ?_)
    · exact shear_injective hwv2 1 ((congrFun (hQ i) s).symm.trans (he.trans (congrFun (hQ j) t)))
    · rw [← hL'app, ← hL'app, horiz_eq_iff_vertProj_eq.2 h]
  refine ⟨w, F 1, ⟨F, hF, hF0, rfl, hFu⟩, hL'app, hoff, fun i t h0 => r1 i t ?_, fun i j s t h hsp => ?_,
    fun i j k s t u h h' => ?_⟩
  · have h1 : horiz (deriv ((F 1) i) t) = horiz 0 :=
      horiz_eq_iff_vertProj_eq.2 (h0.trans (by ext k; fin_cases k <;> simp [Diagram.vertProj]))
    refine (horiz_eq_iff_vertProj_eq.1 (?_ : _ = horiz 0)).trans
      (by ext k; fin_cases k <;> simp [Diagram.vertProj])
    rw [hd, h1, map_zero, mul_zero]
  · have hli := r2 i j s t (hdown h) fun he => hsp (hsame h he)
    rw [LinearIndependent.pair_iff] at hli ⊢
    intro a b hab
    refine hli a b ?_
    have hlin : ∀ x y : EuclideanSpace ℝ (Fin 3),
        a • Diagram.vertProj x + b • Diagram.vertProj y = Diagram.vertProj (a • x + b • y) := by
      intro x y
      ext k
      fin_cases k <;> simp [Diagram.vertProj]
    have hz : Diagram.vertProj (0 : EuclideanSpace ℝ (Fin 3)) = 0 := by
      ext k
      fin_cases k <;> simp [Diagram.vertProj]
    rw [hlin, ← hz, ← horiz_eq_iff_vertProj_eq, map_add, map_smul, map_smul, map_zero] at hab
    rw [hlin, ← hz, ← horiz_eq_iff_vertProj_eq, map_add, map_smul, map_smul, map_zero, hd, hd,
      horiz_eq_iff_vertProj_eq.2 h, ← mul_smul_comm, ← mul_smul_comm, ← mul_add, hab, mul_zero]
  · rcases r3 i j k s t u (hdown h) (hdown h') with he | he | he
    exacts [Or.inl (hsame h he), Or.inr (Or.inl (hsame h' he)),
      Or.inr (Or.inr (hsame (h.trans h') he))]

end Knot
