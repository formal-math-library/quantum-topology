/-
Moser's theorem for potentials that need not be flat far out.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Potential.MoserPath
import Canon.Lemmas.SymplecticKhovanov.Potential.LyapunovFlow

/-!
# Moser's theorem for slow paths of potentials

Two Kähler potentials on a complex vector space, which may grow differently, give symplectic forms
on its closed complex submanifolds.  These forms differ by diffeomorphisms and differentials if a
path joins the potentials so slowly that Moser's vector fields have solutions for all times.

## Main definition and result

* `SeidelSmith.IsSlowPath`
* `SeidelSmith.IsSlowPath.exists_isMoserFamily`: the diffeomorphisms, for the members of a family.
-/

open EmbeddedKahler Function Set Topology SeidelSmith.Transport
open scoped ContDiff InnerProductSpace

noncomputable section

namespace SeidelSmith

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The functions `Φ t` are potentials on a complex vector space, at least one and together proper,
that change slowly: the derivative of `Φ t`, the velocity and the derivative of the velocity are
bounded in terms of the size and the Levi form of `Φ t`. -/
structure IsSlowPath (Φ : ℝ → E → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ (uncurry Φ)
  levi_pos : ∀ t y v, v ≠ 0 → 0 < levi (Φ t) y v
  one_le : ∀ t y, 1 ≤ Φ t y
  exists_norm_le : ∀ a, ∃ R, ∀ t y, Φ t y ≤ a → ‖y‖ ≤ R
  exists_bound : ∃ C, ∀ t y, |deriv (fun s => Φ s y) t| ≤ C * Φ t y * (1 + Real.log (Φ t y)) ∧
    ∀ v, fderiv ℝ (Φ t) y v ^ 2 ≤ C * Φ t y * levi (Φ t) y v ∧
      deriv (fun s => fderiv ℝ (Φ s) y v) t ^ 2 ≤
        C * Φ t y * (1 + Real.log (Φ t y)) ^ 2 * levi (Φ t) y v

/-- Constants do not change the form of a potential. -/
theorem potentialForm_add_const (Φ : E → ℝ) (c : ℝ) (y w : E) :
    potentialForm (fun z => Φ z + c) y w = potentialForm Φ y w := by
  rw [potentialForm, fderiv_add_const, potentialForm]

variable {P B W : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℂ E]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] {Φ : ℝ → E → ℝ}

/-- **Moser's field for a slow path.**  The velocity of the forms of the potentials is, on the
members of a family, the product with a smooth field along which the potentials grow slowly. -/
theorem IsSlowPath.exists_field (hΦ : IsSlowPath Φ) {G : B × E → W} {O : Set B}
    (h : IsTameFamily G O) {b : P → B} (hb : ContDiff ℝ ∞ b) {S : Set P} (hS : IsClosed S)
    (hbS : MapsTo b S O) {η : ℝ × E → E →L[ℝ] ℝ} (hη : ContDiff ℝ ∞ η)
    (hηΦ : ∀ t y v, η (t, y) v = potentialForm (Φ t) y v)
    (hηl : ∀ t y v, fderiv ℝ η (t, y) (0, v) (Complex.I • v) -
        fderiv ℝ η (t, y) (0, Complex.I • v) v = levi (Φ t) y v) :
    ∃ (X : ℝ × P × E → E) (C : ℝ), ContDiff ℝ ∞ X ∧
      (∀ t p y, slope G (b p, y) (X (t, p, y)) = 0) ∧
      (∀ t p y, |fderiv ℝ (Φ t) y (X (t, p, y))| ≤ C * Φ t y * (1 + Real.log (Φ t y))) ∧
      ∀ t, ∀ p ∈ S, ∀ y ∈ level G (b p), ∀ w, slope G (b p, y) w = 0 →
        fderiv ℝ η (t, y) (0, X (t, p, y)) w - fderiv ℝ η (t, y) (0, w) (X (t, p, y)) =
          -fderiv ℝ η (t, y) (1, 0) w := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have hA : ContDiff ℝ ∞ fun q : ℝ × P × E => slope G (b q.2.1, q.2.2) :=
    (contDiff_slope h.contDiff h.differentiable).comp
      ((hb.comp contDiff_snd.fst).prodMk contDiff_snd.snd)
  have hdη : ContDiff ℝ ∞ fun q : ℝ × P × E => fderiv ℝ η (q.1, q.2.2) :=
    (hη.fderiv_right (m := ∞) (by simp)).comp (contDiff_fst.prodMk contDiff_snd.snd)
  -- the two-forms and the one-forms
  obtain ⟨Ω, hΩ, hΩv⟩ : ∃ Ω : ℝ × P × E → E →L[ℝ] E →L[ℝ] ℝ, ContDiff ℝ ∞ Ω ∧ ∀ q v w,
      Ω q v w = fderiv ℝ η (q.1, q.2.2) (0, v) w - fderiv ℝ η (q.1, q.2.2) (0, w) v := by
    let D : ℝ × P × E → E →L[ℝ] E →L[ℝ] ℝ := fun q =>
      (fderiv ℝ η (q.1, q.2.2)).comp (ContinuousLinearMap.inr ℝ ℝ E)
    have hD : ContDiff ℝ ∞ D := hdη.clm_comp contDiff_const
    refine ⟨fun q => D q - (D q).flip, ?_, fun q v w => rfl⟩
    refine contDiff_clm_apply_iff.2 fun v => contDiff_clm_apply_iff.2 fun w => ?_
    have h1 : ∀ v w, ContDiff ℝ ∞ fun q => D q v w := fun v w =>
      (hD.clm_apply contDiff_const).clm_apply contDiff_const
    exact (h1 v w).sub (h1 w v)
  have hΩl : ∀ q v, Ω q v (Complex.I • v) = levi (Φ q.1) q.2.2 v := fun q v => by rw [hΩv, ← hηl]
  let Z : Set (ℝ × P × E) := {q | q.2.1 ∈ S ∧ q.2.2 ∈ level G (b q.2.1)}
  have hZ : IsClosed Z := (hS.preimage continuous_snd.fst).inter
    (isClosed_eq (h.contDiff.continuous.comp ((hb.continuous.comp continuous_snd.fst).prodMk
      continuous_snd.snd)) continuous_const)
  obtain ⟨U, X, hU, hZU, hX, hXA⟩ := exists_fibreField hA hΩ
    (hdη.clm_apply (contDiff_const (c := ((1 : ℝ), (0 : E))))).neg (K := Z)
    (fun q hq => h.surjective _ (hbS hq.1) _ hq.2) fun q _ v _ hv => by
      rw [hΩl]
      exact hΦ.levi_pos _ _ _ hv
  -- the derivative of the one-forms in the time
  have hdt : ∀ t y v, fderiv ℝ η (t, y) (1, 0) (Complex.I • v) =
      deriv (fun s => fderiv ℝ (Φ s) y v) t := fun t y v => by
    have h1 : HasDerivAt (fun s => η (s, y)) (fderiv ℝ η (t, y) (1, 0)) t :=
      (hη.differentiable (by simp) (t, y)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))
    have h2 : HasDerivAt (fun s => η (s, y) (Complex.I • v))
        (fderiv ℝ η (t, y) (1, 0) (Complex.I • v)) t := by
      simpa using h1.clm_apply (hasDerivAt_const t (Complex.I • v))
    rw [← h2.deriv]
    simp [hηΦ, potentialForm, smul_smul]
  obtain ⟨C, hC⟩ := hΦ.exists_bound
  have hXb : ∀ q ∈ U, |fderiv ℝ (Φ q.1) q.2.2 (X q)| ≤
      |C| * Φ q.1 q.2.2 * (1 + Real.log (Φ q.1 q.2.2)) := fun q hq => by
    obtain ⟨h1, h2⟩ := hXA q hq
    have h3 := h2 (Complex.I • X q) (by rw [map_smul, h1, smul_zero])
    obtain ⟨h5, h6⟩ := (hC q.1 q.2.2).2 (X q)
    have h7 := hΦ.one_le q.1 q.2.2
    have h8 := Real.log_nonneg h7
    rw [hΩl, neg_apply, hdt] at h3
    rcases eq_or_ne (X q) 0 with h0 | h0
    · rw [h0, map_zero, abs_zero]
      positivity
    have hL := hΦ.levi_pos q.1 q.2.2 _ h0
    set F := Φ q.1 q.2.2
    set L := levi (Φ q.1) q.2.2 (X q)
    set ℓ := 1 + Real.log F
    have hCL : C * F * L ≤ |C| * F * L := by
      gcongr
      exact le_abs_self C
    -- the size of the field in the Levi form
    have h9 : L ≤ |C| * F * ℓ ^ 2 := le_of_mul_le_mul_right (by
      calc L * L = deriv (fun s => fderiv ℝ (Φ s) q.2.2 (X q)) q.1 ^ 2 := by rw [h3]; ring
        _ ≤ C * F * L * ℓ ^ 2 := h6.trans_eq (by ring)
        _ ≤ |C| * F * L * ℓ ^ 2 := by gcongr
        _ = |C| * F * ℓ ^ 2 * L := by ring) hL
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    calc fderiv ℝ (Φ q.1) q.2.2 (X q) ^ 2 ≤ |C| * F * L := h5.trans hCL
      _ ≤ |C| * F * (|C| * F * ℓ ^ 2) := by gcongr
      _ = (|C| * F * ℓ) ^ 2 := by ring
  obtain ⟨χ, hχ, hχr, hχ0, M, -, hZM, -, hχ1⟩ := exists_closed_cutoff hZ hU hZU
  refine ⟨fun q => χ q • X q, |C|, contDiff_cutoff_smul hχ hχ0 fun q hq =>
    hX.contDiffAt (hU.mem_nhds hq), fun t p y => ?_, fun t p y => ?_, fun t p hp y hy w hw => ?_⟩
  · change slope G (b p, y) (χ (t, p, y) • X (t, p, y)) = 0
    by_cases hq : (t, p, y) ∈ U
    · rw [← Complex.coe_smul, map_smul, (hXA _ hq).1, smul_zero]
    · rw [(hχ0 _ hq).self_of_nhds, Pi.zero_apply, zero_smul, map_zero]
  · have h7 := hΦ.one_le t y
    have h8 := Real.log_nonneg h7
    rw [map_smul, smul_eq_mul, abs_mul, abs_of_nonneg (hχr _).1]
    by_cases hq : (t, p, y) ∈ U
    · exact (mul_le_of_le_one_left (abs_nonneg _) (hχr _).2).trans (hXb _ hq)
    · rw [(hχ0 _ hq).self_of_nhds, Pi.zero_apply, zero_mul]
      positivity
  · have hq : (t, p, y) ∈ Z := ⟨hp, hy⟩
    have h1 := (hXA _ (hZU hq)).2 w hw
    rw [hΩv] at h1
    simp only [hχ1 _ (hZM hq), one_smul]
    exact h1

/-- **Moser's theorem for slow paths.**  Let a slow path of potentials begin with a flat one.  Then
the members of a family have diffeomorphisms that carry the flat form to the forms of the potentials
of the path, up to differentials; they depend smoothly on the time of the path and on the parameter
of the family and begin with the identity. -/
theorem IsSlowPath.exists_isMoserFamily {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] (hΦ : IsSlowPath Φ) {N c : ℝ}
    (h0 : ∀ y, Φ 0 y = N * ‖y‖ ^ 2 / 4 + c) {G : B × E → W} {O : Set B} (h : IsTameFamily G O)
    {b : P → B} (hb : ContDiff ℝ ∞ b) {S : Set P} (hS : IsClosed S) (hbS : MapsTo b S O) :
    ∃ g g' : ℝ × P → E → E,
      IsMoserFamily G (fun q => b q.2) (univ ×ˢ S) N (fun q => Φ q.1) g g' ∧
        ∀ p y, g (0, p) y = y := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  obtain ⟨η, hη, hηΦ, hηl⟩ := exists_potentialForm hΦ.contDiff
  obtain ⟨X, C, hX, hXA, hXb, hXe⟩ := hΦ.exists_field h hb hS hbS hη hηΦ hηl
  -- the field has solutions for all times
  obtain ⟨Θ, hΘ, hΘ0, hΘd, hΘt⟩ := exists_evolution_of_lyapunov hX
    (ρ := fun q => Φ q.1 q.2.2) ((hΦ.contDiff.comp (contDiff_fst.prodMk
      contDiff_snd.snd)).differentiable (by simp)) (fun q => hΦ.one_le q.1 q.2.2)
    (fun p T a => by
      obtain ⟨R, hR⟩ := hΦ.exists_norm_le a
      exact isBounded_iff_forall_norm_le.2 ⟨R, fun y ⟨t, _, hy⟩ => hR t y hy⟩) fun p T => by
    obtain ⟨C', hC'⟩ := hΦ.exists_bound
    refine ⟨C' + C, fun t y _ => ?_⟩
    have hd := (hΦ.contDiff.differentiable (by simp) (t, y)).hasFDerivAt
    have h1 : HasFDerivAt (fun q : ℝ × P × E => Φ q.1 q.2.2) _ (t, p, y) :=
      HasFDerivAt.comp (g := uncurry Φ) (f := fun q : ℝ × P × E => (q.1, q.2.2)) (t, p, y) hd
        (hasFDerivAt_fst.prodMk hasFDerivAt_snd.snd)
    have h2 : HasDerivAt (fun s => Φ s y) (fderiv ℝ (uncurry Φ) (t, y) (1, 0)) t :=
      HasFDerivAt.comp_hasDerivAt (f := fun s => (s, y)) t hd
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))
    have h3 : fderiv ℝ (Φ t) y (X (t, p, y)) = fderiv ℝ (uncurry Φ) (t, y) (0, X (t, p, y)) :=
      fderiv_section (F := uncurry Φ) hd.differentiableAt _
    have h4 : fderiv ℝ (fun q : ℝ × P × E => Φ q.1 q.2.2) (t, p, y) (1, 0, X (t, p, y)) =
        deriv (fun s => Φ s y) t + fderiv ℝ (Φ t) y (X (t, p, y)) := by
      rw [h1.fderiv, h2.deriv, h3, ← map_add]
      simp
    rw [h4, add_mul, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hC' t y).1 (hXb t p y))
  -- the members are kept
  have hlev : ∀ s t p y, G (b p, Θ s t p y) = G (b p, y) := fun s t p y => by
    have h1 : ∀ r, HasDerivAt (fun r => G (b p, Θ s r p y)) 0 r := fun r =>
      ((h.differentiable (b p) _).hasFDerivAt.restrictScalars ℝ |>.comp_hasDerivAt r
        (hΘd s r p y)).congr_deriv (hXA r p _)
    have h2 := is_const_of_deriv_eq_zero (fun r => (h1 r).differentiableAt) (fun r => (h1 r).deriv)
      t s
    rwa [hΘ0] at h2
  have hΘ' : ∀ {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {s t : Z → ℝ} {p : Z → P}
      {y : Z → E}, ContDiff ℝ ∞ s → ContDiff ℝ ∞ t → ContDiff ℝ ∞ p → ContDiff ℝ ∞ y →
      ContDiff ℝ ∞ fun z => Θ (s z) (t z) (p z) (y z) := fun hs ht hp hy =>
    hΘ.comp (hs.prodMk (ht.prodMk (hp.prodMk hy)))
  -- the form along the moving points
  let u : ((ℝ × P) × E) × ℝ → E := fun z => Θ 0 (z.2 * z.1.1.1) z.1.1.2 z.1.2
  have hu : ContDiff ℝ ∞ u := hΘ' contDiff_const (by fun_prop) (by fun_prop) (by fun_prop)
  let H : ((ℝ × P) × E) × ℝ → E →L[ℝ] ℝ := fun z => η (z.2 * z.1.1.1, u z)
  have hH : ContDiff ℝ ∞ H := hη.comp (ContDiff.prodMk (by fun_prop) hu)
  have hI : ContDiff ℝ ∞ fun q : (ℝ × P) × E =>
      ∫ t in (0 : ℝ)..1, H (q, t) (fderiv ℝ u (q, t) (0, 1)) :=
    contDiff_iff_contDiffAt.2 fun q => FurtherTheory.Faithful.contDiffAt_integral
      (f := fun z => H z (fderiv ℝ u z (0, 1))) fun t _ => (hH.clm_apply
        ((hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)).contDiffAt
  refine ⟨fun q => Θ 0 q.1 q.2, fun q => Θ q.1 0 q.2,
    ⟨hΘ' contDiff_const (by fun_prop) (by fun_prop) (by fun_prop),
      hΘ' (by fun_prop) contDiff_const (by fun_prop) (by fun_prop),
      fun q y => (hΘt 0 q.1 0 q.2 y).trans (hΘ0 0 q.2 y),
      fun q y => (hΘt q.1 0 q.1 q.2 y).trans (hΘ0 q.1 q.2 y),
      fun q _ y hy => (hlev 0 q.1 q.2 y).trans hy, fun q _ y hy => (hlev q.1 0 q.2 y).trans hy,
      fun q y => ∫ t in (0 : ℝ)..1, H ((q, y), t) (fderiv ℝ u ((q, y), t) (0, 1)), hI, ?_⟩,
    fun p => hΘ0 0 p⟩
  rintro ⟨r, p⟩ ⟨-, hp⟩ y hy v hv
  have hud := hu.differentiable (by simp)
  have hgd : ∀ t, Differentiable ℝ (Θ 0 t p) := fun t =>
    (hΘ' contDiff_const contDiff_const contDiff_const contDiff_id).differentiable (by simp)
  have huv : ∀ t, fderiv ℝ u (((r, p), y), t) ((0, v), 0) = fderiv ℝ (Θ 0 (t * r) p) y v :=
    fun t => by
      rw [FurtherTheory.Faithful.fderiv_left (hud _)]
      exact (fderiv_section (F := fun q => u (q, t))
        (DifferentiableAt.comp (g := u) ((r, p), y) (hud _) (by fun_prop)) v).symm
  have h1 := oneForm_sub_eq_fderiv_integral (p := ((r, p), y)) (w := (0, v))
    (fun _ _ => hH.contDiffAt) (fun _ _ => hu.contDiffAt) fun t _ => by
    set x := Θ 0 (t * r) p y
    have hut : fderiv ℝ u (((r, p), y), t) (0, 1) = r • X (t * r, p, x) := by
      have h2 : HasDerivAt (fun s => u (((r, p), y), s)) (fderiv ℝ u (((r, p), y), t) (0, 1)) t :=
        HasFDerivAt.comp_hasDerivAt (l := u) t (hud _).hasFDerivAt
          ((hasDerivAt_const t ((r, p), y)).prodMk (hasDerivAt_id t))
      refine h2.unique ((HasDerivAt.scomp (g₁ := fun s => Θ 0 s p y) t (hΘd 0 (t * r) p y)
        ((hasDerivAt_id t).mul_const r)).congr_deriv ?_)
      rw [one_mul]
    have hw : slope G (b p, x) (fderiv ℝ (Θ 0 (t * r) p) y v) = 0 :=
      (h.isRegularFibre (hbS hp)).fderiv_map_eq_zero (h.isRegularFibre (hbS hp)) (hgd _ y)
        (eventually_nhdsWithin_of_forall fun z hz => (hlev 0 _ p z).trans hz) hy hv
    have h3 : HasFDerivAt H _ (((r, p), y), t) :=
      ((hη.differentiable (by simp) (t * r, x)).hasFDerivAt.comp (((r, p), y), t)
        ((hasFDerivAt_snd.mul hasFDerivAt_fst.fst.fst).prodMk (hud _).hasFDerivAt))
    have h4 := hXe (t * r) p hp x ((hlev 0 _ p y).trans hy) _ hw
    have h5 : ((r, r • X (t * r, p, x)) : ℝ × E) = r • ((1, 0) + (0, X (t * r, p, x))) := by simp
    rw [h3.fderiv, hut, huv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, add_apply,
      smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Prod.fst_zero,
      smul_eq_mul, mul_zero, mul_one, zero_add, add_zero, hut, huv, map_smul]
    rw [h5, map_smul, map_add, smul_apply, add_apply, smul_eq_mul]
    linear_combination r * h4
  have hH1 : ∀ w, H (((r, p), y), 1) w = potentialForm (Φ r) (Θ 0 r p y) w := fun w => by
    simp only [H, u, one_mul, hηΦ]
  have hH0 : ∀ w, H (((r, p), y), 0) w = potentialForm (Φ 0) y w := fun w => by
    simp only [H, u, zero_mul, hΘ0, hηΦ]
  rw [huv, huv, ← fderiv_section (hI.differentiable (by simp) _), hH1, hH0, one_mul, zero_mul,
    show Θ 0 0 p = id from funext (hΘ0 0 p), fderiv_id, ContinuousLinearMap.id_apply,
    funext h0, potentialForm_add_const, potentialForm_flat, sub_eq_iff_eq_add'] at h1
  exact h1

end SeidelSmith
