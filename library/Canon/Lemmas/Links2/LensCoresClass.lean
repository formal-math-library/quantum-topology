/-
The skein classes of the turning bands around the core of the solid torus.
-/
import Canon.Lemmas.Links2.LensCores
import Canon.Lemmas.Skein.CoreTwistChebyshev

/-!
# The skein classes of the turning bands

A band around the core of the solid torus which turns `n` times is isotopic to the band over the
curve of slope `(1, -n)` of the torus around the core.  So threading the Chebyshev polynomial `S_e`
along it is `((-1) ^ e A ^ (e (e + 2))) ^ n` times threading `S_e` along the band which does not
turn.

## Main results

* `Published2.LensCores.thread_turning`: threading along a turning band.
* `Published2.LensCores.thread_turning_chebyshevS`: the effect of the framing.
* `Published2.LensCores.mk_cores`: the class of the link of the cores of two glued solid tori.
-/

open Skein Skein.Lens Real Set Polynomial QuantumTorus
open scoped Manifold ContDiff

namespace Published2.LensCores

/-- The shell on the band over the curve of slope `(1, -n)`. -/
theorem shell_torusSlopeBand (n : ℤ) (x : ℝ × ℝ) :
    shell (torusSlopeBand 1 (-n) x) =
      solidCover (2 * π) (KCF.radialBand (fun p => Real.exp p.2) (direction n (-(π / 2))) x) := by
  have h : 2 * π * ((-n : ℤ) : ℝ) * x.1 = -(2 * π * n * x.1) := by push_cast; ring
  rw [solidCover_radialBand, ← sub_eq_add_neg, sin_sub_pi_div_two, cos_sub_pi_div_two,
    torusSlopeBand, shell_exp, h]
  simp

/-- The turning band is isotopic to the band over the curve of slope `(1, -n)` of the shell. -/
theorem exists_isotopic_turning (n : ℤ) :
    ∃ L L' : FramedLink (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ((Circle × ℝ) × ℝ),
      (L : Set ((Circle × ℝ) × ℝ)) = bandSet (fun _ : Fin 1 => turning n) ∧
      (L' : Set ((Circle × ℝ) × ℝ)) =
        bandSet (fun (_ : Fin 1) x => shell (torusSlopeBand 1 (-n) x)) ∧ L.IsotopicB L' := by
  set F : ℝ → Fin 1 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun v _ =>
    KCF.radialBand (fun p => (1 - v) * (p.2 / 2) + v * Real.exp p.2) (direction n (-(v * (π / 2))))
    with hF
  have hsm : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => F p.1 i p.2 := by
    intro i
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => direction n (-(p.1 * (π / 2))) p.2.1 :=
      ContDiff.comp (g := fun q : ℝ × ℝ => direction n q.1 q.2)
        (f := fun p : ℝ × ℝ × ℝ => (-(p.1 * (π / 2)), p.2.1)) (contDiff_direction n) (by fun_prop)
    have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ =>
        (1 - p.1) * (p.2.2 / 2) + p.1 * Real.exp p.2.2 := by fun_prop
    have h3 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.1 := by fun_prop
    exact (h3.smul contDiff_const).add (h2.smul h1)
  have hfam : ∀ v ∈ Icc (0 : ℝ) 1, IsBandFamilyMod KCF.axisLattice (F v) := by
    intro v hv
    refine isBandFamilyMod_direction (by fun_prop) (fun _ _ => rfl) (fun s t => ?_) n _
    have d : HasDerivAt (fun r : ℝ => (1 - v) * (r / 2) + v * Real.exp r)
        ((1 - v) * (1 / 2) + v * Real.exp t) t :=
      (((hasDerivAt_id t).div_const 2).const_mul _).add ((Real.hasDerivAt_exp t).const_mul _)
    change 0 < deriv (fun r : ℝ => (1 - v) * (r / 2) + v * Real.exp r) t
    rw [d.deriv]
    have h1 := Real.exp_pos t
    rcases le_or_gt v (1 / 2) with h | h
    · have := mul_nonneg hv.1 h1.le
      nlinarith
    · have := mul_pos (by linarith : 0 < v) h1
      nlinarith [hv.2]
  have hπ := Homfly.FramedAnnulus.isLatticeCover_solidCover
  have h0 := hfam 0 (left_mem_Icc.2 zero_le_one)
  have h1 := hfam 1 (right_mem_Icc.2 zero_le_one)
  refine ⟨hπ.link h0, hπ.link h1, ?_, ?_, (hπ.bandIsotopic hsm hfam rfl rfl).isotopic⟩
  · rw [hπ.coe_link, ← bandSet_comp]
    congr 1
    funext i x
    simp only [hF, solidCover_radialBand, turning]
    norm_num
  · rw [hπ.coe_link, ← bandSet_comp]
    congr 1
    funext i x
    rw [shell_torusSlopeBand]
    simp only [hF, solidCover_radialBand]
    norm_num

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- **Threading along a turning band** of the solid torus is threading along the curve of slope
`(1, -n)` of the torus around the core. -/
theorem thread_turning (n : ℤ) (P : R[X]) :
    threadFamily (thickenedOrientation annulusOrientation) A (fun _ : Fin 1 => P)
        (fun _ => turning n) =
      SkeinModule.map (thickenedOrientation Surface.torusOrientation)
        (thickenedOrientation annulusOrientation) R A shell
        (aeval (torusThreaded R A (1, -n)) P) := by
  have hn : IsCoprime (1 : ℤ) (-n) := isCoprime_one_left
  obtain ⟨L, L', hL, hL', h⟩ := exists_isotopic_turning n
  rw [← thread_torusSlopeBand_eq_aeval A hn, SkeinModule.map_thread_comp contMDiff_shell
    injective_shell preserves_shell _ (isBandFamily_torusSlopeBand hn)]
  exact thread_knot_eq_of_isotopicB _ A (isBandFamily_turning n)
    ((isBandFamily_torusSlopeBand hn).comp_of_preserves contMDiff_shell injective_shell
      preserves_shell) hL hL' h P

/-- **The effect of the framing.**  Threading the Chebyshev polynomial `S_e` along the band which
turns `n` times is `((-1) ^ e A ^ (e (e + 2))) ^ n` times threading it along the band which does
not turn. -/
theorem thread_turning_chebyshevS (n : ℤ) (e : ℕ) :
    threadFamily (thickenedOrientation annulusOrientation) A (fun _ : Fin 1 => Chebyshev.S R e)
        (fun _ => turning n) =
      ((((-1) ^ e * A ^ (e * (e + 2))) ^ n : Rˣ) : R) •
        threadFamily (thickenedOrientation annulusOrientation) A
          (fun _ : Fin 1 => Chebyshev.S R e) (fun _ => turning 0) := by
  obtain ⟨⟨Υ, ⟨-, hΥ⟩, -⟩, -⟩ := exists_algEquiv_symmetricSubalgebra_detForm_of_span
    (span_repFamily_torusThreaded_eq_top _ _ (span_curveClass_torus_eq_top _ _)) R A
  obtain ⟨Φ, hΦ⟩ := Lens.exists_linearEquiv_solidTorusSkein R A Υ hΥ
  have key : ∀ m : ℤ, SkeinModule.map (thickenedOrientation Surface.torusOrientation)
      (thickenedOrientation annulusOrientation) R A shell
      (aeval (torusThreaded R A (1, m)) (Chebyshev.S R e)) =
        Φ (solidTorusClass R A (aeval (threaded A detForm (1, m)) (Chebyshev.S R e))) := fun m => by
    rw [← hΦ, ← Polynomial.aeval_algHom_apply Υ, hΥ]
    rfl
  rw [thread_turning, thread_turning, key, key, neg_zero,
    solidTorusClass_aeval_threaded_one_chebyshevS R A (-n), map_smul, neg_neg]

/-! ### The cores of both solid tori -/

section Cores

/-- The band over a curve of coprime slope of the torus, at the heights from `m - 1` to `m + 1`, has
the class of the curve. -/
theorem exists_mk_eq_torusThreaded {c d : ℤ} (hc : IsCoprime c d) (m : ℝ) :
    ∃ L : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ),
      (L : Set ((Circle × Circle) × ℝ)) = torusCurve c d ×ˢ Icc (m - 1) (m + 1) ∧
        SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A L =
          torusThreaded R A (c, d) := by
  have hne : c ≠ 0 ∨ d ≠ 0 := by
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    rw [hcon.1, hcon.2] at hc
    exact not_isCoprime_zero_zero hc
  have hb : IsBandFamily (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) fun _ : Fin 1 =>
      verticalBand (Torus.slopeParam c d) (fun _ => m) 1 :=
    isBandFamily_verticalBand_const (γ := fun _ : Fin 1 => Torus.slopeParam c d)
      (m := fun _ => m) (r := fun _ => 1) (fun _ => one_pos)
      (fun _ => Torus.contMDiff_slopeParam c d) (fun _ => Torus.periodic_slopeParam c d)
      (fun _ t => Torus.mfderiv_slopeParam_ne_zero hne t)
      (fun _ t t' e => (Torus.slopeParam_eq_iff hc).1 e)
      (fun i j hij => absurd (Subsingleton.elim i j) hij)
      (fun _ _ => BoundarylessManifold.isInteriorPoint)
  refine ⟨cable _ (fun _ : Fin 1 => verticalBand (Torus.slopeParam c d) (fun _ => m) 1) fun _ => 1,
    ?_, ?_⟩
  · rw [coe_cable_one hb, bandSet_verticalBand_const_const (fun _ : Fin 1 => Torus.slopeParam c d) m
      one_pos, iUnion_const, range_slopeParam_eq_torusCurve]
  · have key := thread_verticalBand_const Surface.torusOrientation A
      (Torus.contMDiff_slopeParam c d) (Torus.periodic_slopeParam c d)
      (fun t => Torus.mfderiv_slopeParam_ne_zero hne t)
      (fun t t' e => (Torus.slopeParam_eq_iff hc).1 e)
      (fun _ => BoundarylessManifold.isInteriorPoint) m one_pos (X : R[X])
    rw [thread_knot, sum_X_index (by simp), one_smul, aeval_X, range_slopeParam_eq_torusCurve,
      ← torusThreaded_of_isCoprime R A hc] at key
    exact key

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {i₁ i₂ : (Circle × ℝ) × ℝ → M} {a b p q : ℤ}

/-- The band of the solid torus which moves, for `v` from `0` to `1`, from the core annulus to a
band over the longitude of the shell, at distance less than `1` from the core. -/
noncomputable def moving (v : ℝ) (x : ℝ × ℝ) : (Circle × ℝ) × ℝ :=
  solidCover (2 * π) (KCF.radialBand (fun p => (1 - v) * (p.2 / 2) + v * Real.exp (p.2 - 2))
    (direction 0 (-(v * (π / 2)))) x)

theorem moving_zero : moving 0 = turning 0 := by
  funext x
  simp only [moving, solidCover_radialBand, turning]
  norm_num

theorem moving_one (x : ℝ × ℝ) :
    moving 1 x = shell ((Circle.exp (2 * π * x.1), 1), x.2 - 2) := by
  have h := shell_exp (2 * π * x.1) 0 (x.2 - 2)
  rw [Circle.exp_zero] at h
  rw [h, moving, solidCover_radialBand]
  simp

theorem contMDiff_moving :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞
      fun p : ℝ × ℝ × ℝ => moving p.1 p.2 := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => direction 0 (-(p.1 * (π / 2))) p.2.1 :=
    ContDiff.comp (g := fun q : ℝ × ℝ => direction 0 q.1 q.2)
      (f := fun p : ℝ × ℝ × ℝ => (-(p.1 * (π / 2)), p.2.1)) (contDiff_direction 0) (by fun_prop)
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ =>
      (1 - p.1) * (p.2.2 / 2) + p.1 * Real.exp (p.2.2 - 2) := by fun_prop
  have h3 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.1 := by fun_prop
  exact (contMDiff_solidCover (2 * π)).comp
    ((h3.smul contDiff_const).add (h2.smul h1)).contMDiff

theorem isBandFamily_moving {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) fun _ : Fin 1 => moving v := by
  refine Homfly.FramedAnnulus.isLatticeCover_solidCover.isBandFamily
    (isBandFamilyMod_direction (by fun_prop) (fun _ _ => rfl) (fun s t => ?_) 0 _)
  have d : HasDerivAt (fun r : ℝ => (1 - v) * (r / 2) + v * Real.exp (r - 2))
      ((1 - v) * (1 / 2) + v * (Real.exp (t - 2) * 1)) t :=
    (((hasDerivAt_id t).div_const 2).const_mul _).add
      ((((hasDerivAt_id t).sub_const 2).exp).const_mul _)
  change 0 < deriv (fun r : ℝ => (1 - v) * (r / 2) + v * Real.exp (r - 2)) t
  rw [d.deriv, mul_one]
  have h1 := Real.exp_pos (t - 2)
  rcases le_or_gt v (1 / 2) with h | h
  · have := mul_nonneg hv.1 h1.le
    nlinarith
  · have := mul_pos (by linarith : 0 < v) h1
    nlinarith [hv.2]

theorem moving_near_core {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) {x : ℝ × ℝ} (hx : |x.2| ≤ 1) :
    (moving v x).1.2 ^ 2 + (moving v x).2 ^ 2 < 1 := by
  rw [moving, solidCover_radialBand]
  set r := (1 - v) * (x.2 / 2) + v * Real.exp (x.2 - 2) with hr
  have h1 := abs_le.1 hx
  have h2 : Real.exp (x.2 - 2) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have h3 := Real.exp_pos (x.2 - 2)
  have h4 : |r| < 1 := by
    rw [abs_lt]
    rcases eq_or_lt_of_le hv.2 with h | h
    · subst h
      constructor <;> nlinarith
    · have h5 := mul_nonneg hv.1 h3.le
      have h6 : v * Real.exp (x.2 - 2) ≤ v := mul_le_of_le_one_right hv.1 h2.le
      constructor <;> nlinarith
  have h5 := sin_sq_add_cos_sq (2 * π * (0 : ℤ) * x.1 + -(v * (π / 2)))
  have h6 : r ^ 2 < 1 := by rwa [sq_lt_one_iff_abs_lt_one]
  simp only
  nlinarith

/-- The longitude of the second solid torus is a curve of slope `(-q, b)` of the torus around the
core of the first. -/
theorem second_shell_longitude (h : FurtherNotions.IsTorusGluing o i₁ i₂ a b p q) (l : Circle) (t : ℝ) :
    i₂ (shell ((l, 1), t)) = i₁ (shell ((l ^ (-q), l ^ b), -t)) := by
  have e1 : -q * a + b * p = 1 := by linarith [h.det]
  have e2 : -q * b + b * q = 0 := by ring
  have e : FurtherNotions.torusFlip a p b q ((l ^ (-q), l ^ b), -t) = ((l, 1), t) := by
    simp only [FurtherNotions.torusFlip, Torus.linMap, ← zpow_mul, ← zpow_add, e1, e2, zpow_one,
      zpow_zero, neg_neg]
  rw [h.glue, e]

/-- **The class of the cores of the two solid tori.**  A framed link made of the core annuli of the
two glued solid tori has the class of the product of two curves of the torus between them: the
longitude of the second solid torus, of slope `(-q, b)` for the first, and the longitude of the
first. -/
theorem mk_cores [T2Space M] (h : FurtherNotions.IsTorusGluing o i₁ i₂ a b p q) {L : FramedLink I M}
    (hL : (L : Set M) = i₁ '' {x | x.1.2 = 0 ∧ |x.2| ≤ 1 / 2} ∪
      i₂ '' {x | x.1.2 = 0 ∧ |x.2| ≤ 1 / 2}) :
    SkeinModule.mk o R A L =
      SkeinModule.map (thickenedOrientation Surface.torusOrientation) o R A (i₁ ∘ shell)
        (torusThreaded R A (-q, b) * torusThreaded R A (1, 0)) := by
  have hc : IsCoprime (-q) b := ⟨a, p, by linarith [h.det]⟩
  obtain ⟨L₁, hL₁, hm₁⟩ := exists_mk_eq_torusThreaded (R := R) A hc 2
  obtain ⟨L₂, hL₂, hm₂⟩ := exists_mk_eq_torusThreaded (R := R) A
    (isCoprime_one_left : IsCoprime (1 : ℤ) 0) (-2)
  have hd : Disjoint (L₁ : Set ((Circle × Circle) × ℝ)) L₂ := by
    rw [hL₁, hL₂, Set.disjoint_left]
    rintro x ⟨-, hx⟩ ⟨-, hx'⟩
    have := hx.1
    have := hx'.2
    linarith
  have hsh : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) I ∞ (i₁ ∘ shell) :=
    h.contMDiff₁.comp contMDiff_shell
  have hin : Function.Injective (i₁ ∘ shell) := h.injective₁.comp injective_shell
  have hpr : (thickenedOrientation Surface.torusOrientation).Preserves o (i₁ ∘ shell) := fun x =>
    Manifold.Orientation.PreservesAt.comp (h.preserves₁ _) (preserves_shell x)
      (h.contMDiff₁.mdifferentiableAt (by simp)) (contMDiff_shell.mdifferentiableAt (by simp))
  -- the isotopy
  have hdef : IsBandDeformation I fun v => Fin.append (fun (_ : Fin 1) x => i₁ (moving v x))
      fun (_ : Fin 1) x => i₂ (moving v x) := by
    refine IsBandDeformation.append
      ⟨fun _ => h.contMDiff₁.comp contMDiff_moving, fun v hv =>
        (isBandFamily_moving hv).comp_of_preserves h.contMDiff₁ h.injective₁ h.preserves₁⟩
      ⟨fun _ => h.contMDiff₂.comp contMDiff_moving, fun v hv =>
        (isBandFamily_moving hv).comp_of_preserves h.contMDiff₂ h.injective₂ h.preserves₂⟩
      fun v hv => ?_
    rw [Set.disjoint_left]
    rintro _ ⟨i, s, t, ht, rfl⟩ ⟨j, s', t', ht', hxy⟩
    exact ne_of_near_core h (moving_near_core hv (x := (s, t)) ht)
      (moving_near_core hv (x := (s', t')) ht') hxy.symm
  have h1 := hdef.2 1 (right_mem_Icc.2 zero_le_one)
  have e0 : (L : Set M) = bandSet (Fin.append (fun (_ : Fin 1) x => i₁ (moving 0 x))
      fun (_ : Fin 1) x => i₂ (moving 0 x)) := by
    rw [hL, ← (isBandFamily_cores h).2, moving_zero]
  have hiso := (hdef.bandIsotopic (K₁ := ⟨_, _, _, h1, rfl⟩) e0 rfl).isotopic
  rw [SkeinModule.mk_eq_of_isotopic o R A hiso, ← hm₁, ← hm₂,
    SkeinAlgebra.mk_mul_mk_of_above Surface.torusOrientation R A (U := L₁.union L₂) ?_
      (FramedLink.coe_union hd)]
  · refine (SkeinModule.map_mk_of_coe_eq hsh hin hpr ?_).symm
    change bandSet _ = _
    rw [bandSet_append, FramedLink.coe_union hd, hL₁, hL₂, image_union, union_comm]
    congr 1
    · ext y
      constructor
      · rintro ⟨i, s, t, ht, rfl⟩
        have ht' := abs_le.1 ht
        refine ⟨((Circle.exp (2 * π * s) ^ (-q), Circle.exp (2 * π * s) ^ b), -(t - 2)),
          ⟨⟨_, rfl⟩, by simp only; linarith, by simp only; linarith⟩, ?_⟩
        change i₁ (shell _) = i₂ (moving 1 (s, t))
        rw [moving_one, second_shell_longitude h]
      · rintro ⟨⟨-, t⟩, ⟨⟨l, rfl⟩, ht⟩, rfl⟩
        obtain ⟨θ, rfl⟩ := Circle.exp_surjective l
        refine ⟨0, θ / (2 * π), 2 - t, abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
        change i₂ (moving 1 (θ / (2 * π), 2 - t)) = i₁ (shell _)
        rw [moving_one, second_shell_longitude h, mul_div_cancel₀ _ two_pi_pos.ne']
        congr 3
        ring
    · ext y
      constructor
      · rintro ⟨i, s, t, ht, rfl⟩
        have ht' := abs_le.1 ht
        refine ⟨((Circle.exp (2 * π * s) ^ (1 : ℤ), Circle.exp (2 * π * s) ^ (0 : ℤ)), t - 2),
          ⟨⟨_, rfl⟩, by simp only; linarith, by simp only; linarith⟩, ?_⟩
        change i₁ (shell _) = i₁ (moving 1 (s, t))
        rw [moving_one, zpow_one, zpow_zero]
      · rintro ⟨⟨-, t⟩, ⟨⟨l, rfl⟩, ht⟩, rfl⟩
        obtain ⟨θ, rfl⟩ := Circle.exp_surjective l
        refine ⟨0, θ / (2 * π), t + 2, abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
        change i₁ (moving 1 (θ / (2 * π), t + 2)) = i₁ (shell _)
        rw [moving_one, mul_div_cancel₀ _ two_pi_pos.ne']
        simp
  · rintro ⟨x, t⟩ hx ⟨y, t'⟩ hy -
    rw [hL₁] at hx
    rw [hL₂] at hy
    have := hx.2.1
    have := hy.2.2
    simp only at *
    linarith

end Cores

end Published2.LensCores
