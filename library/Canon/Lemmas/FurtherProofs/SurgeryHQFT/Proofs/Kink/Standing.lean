/-
Isotopies that keep swept loops of configurations braided at all times, with a box at rest.
-/
import Canon.Lemmas.FurtherProofs.SurgeryHQFT.Kink.Following
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Proofs.Present.BoxRest

/-!
# Braided moves with a box at rest

A homotopy of loops of configurations with standing strands is realised by an isotopy of space
that fixes the box about them at all times and at each time carries the swept strands onto those
of a loop of configurations.  In particular no moved strand is ever vertical.

## Main definitions

* `FieldTheoryResults.SurgeryHQFT.restBox g hi`: the box about the standing strands.
* `FieldTheoryResults.SurgeryHQFT.IsBraidedMove π r z r' z' K ψ`: the isotopy.

## Main results

* `FieldTheoryResults.SurgeryHQFT.exists_braidedMove_of_restHomotopic`: the isotopy of a homotopy.
* `FieldTheoryResults.SurgeryHQFT.exists_shift_outwards`: the translation of the radii at all times.
* `FieldTheoryResults.SurgeryHQFT.deriv_sweep_horizontal`: swept strands are nowhere vertical.
-/

open Set Function
open Braid Braid.ClosedBraid IsotopyExtension FieldTheoryResults.Orbifold
open scoped ContDiff

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

variable {M g : ℕ}

/-- Every permutation of `Fin M` has a system of representatives of its cycles. -/
theorem exists_cycle_bases (π : Equiv.Perm (Fin M)) :
    ∃ (n : ℕ) (f : Fin n → Fin M), ∀ x, ∃! c, π.SameCycle (f c) x := by
  classical
  let e := Fintype.equivFin (Quotient (Equiv.Perm.SameCycle.setoid π))
  refine ⟨_, fun c => (e.symm c).out, fun x => ⟨e ⟦x⟧, ?_, fun c hc => ?_⟩⟩
  · simp only [Equiv.symm_apply_apply]
    exact @Quotient.exact _ (Equiv.Perm.SameCycle.setoid π) _ _ (Quotient.out_eq _)
  · rw [← Quotient.sound (s := Equiv.Perm.SameCycle.setoid π) hc, Quotient.out_eq,
      Equiv.apply_symm_apply]

/-- A point that moves about the axis with nonzero angular speed has velocity off the vertical. -/
theorem deriv_sweep_horizontal {p : ℝ → ℝ × ℝ} (hp : ContDiff ℝ ∞ p) (hpos : ∀ θ, 0 < (p θ).1)
    {Θ : ℝ → ℝ} (hΘ : ContDiff ℝ ∞ Θ) {t : ℝ} (hΘt : deriv Θ t ≠ 0) :
    ¬((deriv (fun s => (cyl (p (Θ s)) (Θ s) : EuclideanSpace ℝ (Fin 3))) t) 0 = 0 ∧
      (deriv (fun s => (cyl (p (Θ s)) (Θ s) : EuclideanSpace ℝ (Fin 3))) t) 1 = 0) := by
  rintro ⟨h0, h1⟩
  have hd := (((contDiff_cyl (hp.comp hΘ) hΘ).differentiable (by simp)) t).hasDerivAt
  have hcoord : ∀ i : Fin 3, HasDerivAt
      (fun s => (cyl (p (Θ s)) (Θ s) : EuclideanSpace ℝ (Fin 3)) i)
      ((deriv (fun s => (cyl (p (Θ s)) (Θ s) : EuclideanSpace ℝ (Fin 3))) t) i) t := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hd
  have e0 := hcoord 0
  have e1 := hcoord 1
  simp only [cyl_apply_zero, h0] at e0
  simp only [cyl_apply_one, h1] at e1
  have hr : HasDerivAt (fun s => (p (Θ s)).1) (deriv (fun s => (p (Θ s)).1) t) t :=
    (((hp.comp hΘ).fst.differentiable (by simp)) t).hasDerivAt
  have hΘd := ((hΘ.differentiable (by simp)) t).hasDerivAt
  have c0 := e0.unique (hr.mul ((Real.hasDerivAt_cos _).comp t hΘd))
  have c1 := e1.unique (hr.mul ((Real.hasDerivAt_sin _).comp t hΘd))
  have hz : (p (Θ t)).1 * deriv Θ t = 0 := by
    linear_combination Real.sin (Θ t) * c0 - Real.cos (Θ t) * c1 -
      (p (Θ t)).1 * deriv Θ t * (Real.sin_sq_add_cos_sq (Θ t))
  rcases mul_eq_zero.1 hz with h | h
  · exact (hpos (Θ t)).ne' h
  · exact hΘt h

/-- **Translating the radii at all times.** -/
theorem exists_shift_outwards :
    ∃ (H : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (d : ℝ → ℝ → ℝ),
      IsAmbientIsotopyRel ∅ H ∧ (∀ u, ContDiff ℝ ∞ (d u)) ∧ (∀ u x, 0 < x → 0 < d u x) ∧
      (∀ u, StrictMono (d u)) ∧ (∀ u p θ, 0 < p.1 → H u (cyl p θ) = cyl (d u p.1, p.2) θ) ∧
      (∀ u x, 1 / 4 ≤ x → d u x = x + Real.smoothTransition u) := by
  let τ : ℝ → ℝ := Real.smoothTransition
  let d : ℝ → ℝ → ℝ := fun u x => x + τ u * step (1 / 8) (1 / 4) x
  have hds : ContDiff ℝ ∞ fun q : ℝ × ℝ => d q.1 q.2 :=
    contDiff_snd.add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      ((contDiff_step _ _).comp contDiff_snd))
  have hid : ∀ u, ∀ x ≤ 1 / 8, d u x = x := fun u x hx => by
    simp only [d, step_of_le (by norm_num : (1 / 8 : ℝ) < 1 / 4) hx, mul_zero, add_zero]
  have hdu : ∀ u, ContDiff ℝ ∞ (d u) := fun u =>
    contDiff_id.add (contDiff_const.mul (contDiff_step _ _))
  have hdd : ∀ u x, 0 < deriv (d u) x := fun u x => by
    have h1 : HasDerivAt (d u) (1 + τ u * deriv (step (1 / 8) (1 / 4)) x) x :=
      (hasDerivAt_id x).add
        ((((contDiff_step _ _).differentiable (by simp)) x).hasDerivAt.const_mul (τ u))
    rw [h1.deriv]
    have := mul_nonneg (Real.smoothTransition.nonneg u)
      ((monotone_step (α := 1 / 8) (β := 1 / 4) (by norm_num)).deriv_nonneg (x := x))
    linarith
  have hC : ∀ u x, |d u x - x| ≤ 1 := fun u x => by
    simp only [d, add_sub_cancel_left, abs_mul, abs_of_nonneg (step_nonneg _ _ x),
      abs_of_nonneg (Real.smoothTransition.nonneg u), τ]
    exact mul_le_one₀ (Real.smoothTransition.le_one u) (step_nonneg _ _ x) (step_le_one _ _ x)
  have hpos : ∀ u x, 0 < x → 0 < d u x := fun u x hx => by
    have := strictMono_of_deriv_pos (hdd u) hx
    rwa [hid u 0 (by norm_num)] at this
  refine ⟨fun u => radialFun (d u), d,
    ⟨contDiff_radialFun_family (by norm_num) hds hid, fun x => ?_, fun u =>
      ⟨?_, by simp, mapsTo_empty _ _, fun _ _ => notMem_empty _⟩⟩,
    hdu, hpos, fun u => strictMono_of_deriv_pos (hdd u), fun u p θ hp => radialFun_cyl (d u) hp θ,
    fun u x hx => by
      simp only [d, τ, step_of_ge (by norm_num : (1 / 8 : ℝ) < 1 / 4) hx, mul_one]⟩
  · ext i
    fin_cases i <;> simp [radialFun, radialFactor, d, τ]
  obtain ⟨G, hG, hGm, hGl, hGr⟩ := exists_smooth_inverse (hdu u) (hdd u) (hC u)
  have hGid : ∀ x ≤ 1 / 8, G x = x := fun x hx => by
    conv_lhs => rw [← hid u x hx]
    exact hGl x
  have hGs : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) => radialFun G q.2 :=
    contDiff_radialFun_family (h := fun _ => G) (c := 1 / 8) (by norm_num)
      (hG.comp contDiff_snd) fun _ => hGid
  exact ⟨radialFun G, hGs.comp (f := fun x => ((0 : ℝ), x)) (contDiff_const.prodMk contDiff_id),
    radialFun_leftInverse (hid u 0 (by norm_num)) (strictMono_of_deriv_pos (hdd u)) hGl,
    radialFun_leftInverse (hGid 0 (by norm_num)) hGm hGr⟩

/-- The box about the standing strands of radii within `[hi - g, hi]`. -/
def restBox (g : ℕ) (hi : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  (fun x : (ℝ × ℝ) × ℝ => cyl x.1 x.2) ''
    ((Icc (hi - g + 1 / 16) (hi - 1 / 16) ×ˢ Icc (-(1 / 4) : ℝ) (1 / 4)) ×ˢ
      Icc (-(5 * Real.pi / 16)) (5 * Real.pi / 16))

/-- The isotopy `ψ` fixes `K` at all times, at each time carries the strands of the first loop
onto those of some loop of configurations, and in the end onto those of the second one. -/
def IsBraidedMove (π : Equiv.Perm (Fin M)) (r z r' z' : Fin M → ℝ → ℝ)
    (K : Set (EuclideanSpace ℝ (Fin 3)))
    (ψ : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  IsAmbientIsotopyRel ∅ ψ ∧ (∀ u, EqOn (ψ u) id K) ∧
    (∀ k θ, ψ 1 (cyl (r k θ, z k θ) θ) = cyl (r' k θ, z' k θ) θ) ∧
    ∀ u, ∃ R Z, IsConfLoop π R Z ∧
      ∀ k θ, ψ u (cyl (r k θ, z k θ) θ) = cyl (R k θ, Z k θ) θ

/-- Braided moves are done one after the other. -/
theorem IsBraidedMove.trans {π : Equiv.Perm (Fin M)} {r z r' z' r'' z'' : Fin M → ℝ → ℝ}
    {K : Set (EuclideanSpace ℝ (Fin 3))}
    {ψ₁ ψ₂ : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h₁ : IsBraidedMove π r z r' z' K ψ₁) (h₂ : IsBraidedMove π r' z' r'' z'' K ψ₂) :
    ∃ ψ, IsBraidedMove π r z r'' z'' K ψ := by
  obtain ⟨i₁, k₁, e₁, b₁⟩ := h₁
  obtain ⟨i₂, k₂, e₂, b₂⟩ := h₂
  let p : ℝ → ℝ := fun u => Real.smoothTransition (2 * u)
  let q : ℝ → ℝ := fun u => Real.smoothTransition (2 * u - 1)
  have hp : ContDiff ℝ ∞ p :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
  have hq : ContDiff ℝ ∞ q :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have p1 : p 1 = 1 := by simp [p, Real.smoothTransition.one_of_one_le]
  have q1 : q 1 = 1 := by norm_num [q, Real.smoothTransition.one]
  refine ⟨fun u x => ψ₂ (q u) (ψ₁ (p u) x), ⟨⟨?_, fun x => ?_, fun u => ?_⟩, fun u x hx => ?_,
    fun k θ => ?_, fun u => ?_⟩⟩
  · exact i₂.1.comp ((hq.comp contDiff_fst).prodMk
      (i₁.1.comp ((hp.comp contDiff_fst).prodMk contDiff_snd)))
  · simp [p, q, i₁.2.1, i₂.2.1, Real.smoothTransition.zero_of_nonpos]
  · obtain ⟨⟨J₁, hJ₁, l₁, r₁⟩, -⟩ := i₁.2.2 (p u)
    obtain ⟨⟨J₂, hJ₂, l₂, r₂⟩, -⟩ := i₂.2.2 (q u)
    refine ⟨⟨J₁ ∘ J₂, hJ₁.comp hJ₂, fun x => ?_, fun x => ?_⟩, by simp, mapsTo_empty _ _,
      fun _ _ => notMem_empty _⟩
    · simp only [comp_apply]
      rw [l₂, l₁]
    · simp only [comp_apply]
      rw [r₁, r₂]
  · simp only [k₁ _ hx, id_eq, k₂ _ hx]
  · simp only [p1, q1, e₁, e₂]
  · rcases le_total (1 : ℝ) (2 * u) with h | h
    · obtain ⟨R, Z, hc, he⟩ := b₂ (q u)
      refine ⟨R, Z, hc, fun k θ => ?_⟩
      simp only [show p u = 1 from Real.smoothTransition.one_of_one_le h, e₁, he]
    · obtain ⟨R, Z, hc, he⟩ := b₁ (p u)
      refine ⟨R, Z, hc, fun k θ => ?_⟩
      simp only [show q u = 0 from Real.smoothTransition.zero_of_nonpos (by linarith), he,
        i₂.2.1]

/-- **A family with standing strands.**  Its strands are followed by an isotopy that fixes the
box about the standing ones. -/
theorem exists_braidedMove_standing {π : Equiv.Perm (Fin M)} {R Z : ℝ → Fin M → ℝ → ℝ}
    (hR : ∀ a, ContDiff ℝ ∞ fun p : ℝ × ℝ => R p.1 a p.2)
    (hZ : ∀ a, ContDiff ℝ ∞ fun p : ℝ × ℝ => Z p.1 a p.2)
    (hc : ∀ u ∈ Icc (0 : ℝ) 1, IsConfLoop π (R u) (Z u)) {hi : ℝ} (hlo : 0 ≤ hi - g)
    {σ : Fin g → Fin M}
    (hs : ∀ u ∈ Icc (0 : ℝ) 1, IsStanding hi σ (3 * Real.pi / 8) (R u) (Z u)) :
    ∃ ψ, IsBraidedMove π (R 0) (Z 0) (R 1) (Z 1) (restBox g hi) ψ := by
  have hpi := Real.pi_pos
  obtain ⟨n, f, hf⟩ := exists_cycle_bases π
  let τ : ℝ → ℝ := Real.smoothTransition
  have hτ : ∀ u, τ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  let P : ℝ → Fin M → ℝ → EuclideanSpace ℝ (Fin 3) := fun u k θ =>
    cyl (R (τ u) k θ, Z (τ u) k θ) θ
  let q : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun c u t =>
    P u (f c) (minimalPeriod π (f c) * t)
  have hPρ : ∀ u k θ, P u k (θ + 2 * Real.pi) = P u (π k) θ := fun u k θ => by
    simp only [P]
    rw [(hc _ (hτ u)).shift_r, (hc _ (hτ u)).shift_z]
    simpa using cyl_add_int_mul_two_pi (R (τ u) (π k) θ, Z (τ u) (π k) θ) θ 1
  have hinj : ∀ u k l θ θ', P u k θ = P u l θ' →
      ∃ j : ℤ, θ = θ' + j * (2 * Real.pi) ∧ (π ^ j) k = l := fun u k l θ θ' e => by
    have hu := hc _ (hτ u)
    obtain ⟨e₁, j, hj⟩ := cyl_eq_cyl
      (p := (R (τ u) k θ, Z (τ u) k θ)) (p' := (R (τ u) l θ', Z (τ u) l θ'))
      (hu.pos k θ) (hu.pos l θ') e
    have hθ : θ = θ' + j * (2 * Real.pi) := by linarith
    simp only [Prod.mk.injEq] at e₁
    rw [hθ, hu.shift_r_int, hu.shift_z_int] at e₁
    exact ⟨j, hθ, hu.inj θ' _ _ e₁.1 e₁.2⟩
  have hq : ∀ c, ContDiff ℝ ∞ fun x : ℝ × ℝ => q c x.1 x.2 := fun c => by
    have hh : ContDiff ℝ ∞ fun x : ℝ × ℝ => (τ x.1, (minimalPeriod π (f c) : ℝ) * x.2) :=
      (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk (contDiff_const.mul contDiff_snd)
    exact contDiff_cyl (((hR _).comp hh).prodMk ((hZ _).comp hh))
      (contDiff_const.mul contDiff_snd)
  -- an open set about the box in which the strands stand
  set U := {x : EuclideanSpace ℝ (Fin 3) | (hi - g) ^ 2 < x 0 ^ 2 + x 1 ^ 2 ∧
    x 0 ^ 2 + x 1 ^ 2 < hi ^ 2 ∧ |x 2| < 1 / 2 ∧
    Real.cos (3 * Real.pi / 8) * √(x 0 ^ 2 + x 1 ^ 2) < x 0} with hU
  have hUo : IsOpen U := by
    simp only [hU, ofPred_and]
    refine (isOpen_lt (by fun_prop) (by fun_prop)).inter ((isOpen_lt (by fun_prop)
      (by fun_prop)).inter ((isOpen_lt (by fun_prop) (by fun_prop)).inter ?_))
    exact isOpen_lt (by fun_prop) (by fun_prop)
  have hUmem : ∀ (p : ℝ × ℝ) (θ : ℝ), 0 < p.1 → (cyl p θ ∈ U ↔
      (hi - g) ^ 2 < p.1 ^ 2 ∧ p.1 ^ 2 < hi ^ 2 ∧ |p.2| < 1 / 2 ∧
        Real.cos (3 * Real.pi / 8) < Real.cos θ) := fun p θ hp => by
    simp only [hU, mem_ofPred_eq, cyl_sq_add_sq, Real.sqrt_sq hp.le, cyl_apply_two]
    rw [cyl_apply_zero, mul_comm (Real.cos (3 * Real.pi / 8)), mul_lt_mul_iff_right₀ hp]
  have hKU : restBox g hi ⊆ U := by
    rintro _ ⟨⟨p, θ⟩, ⟨⟨hp1, hp2⟩, hθ⟩, rfl⟩
    have hp0 : 0 < p.1 := by linarith [hp1.1]
    refine (hUmem p θ hp0).2 ⟨by nlinarith [hp1.1], by nlinarith [hp1.2],
      (abs_le.2 hp2).trans_lt (by norm_num), ?_⟩
    rw [← Real.cos_abs θ]
    have : |θ| ≤ 5 * Real.pi / 16 := abs_le.2 hθ
    exact Real.strictAntiOn_cos ⟨abs_nonneg θ, by linarith⟩ ⟨by linarith, by linarith⟩
      (by linarith)
  have hK : IsClosed (restBox g hi) :=
    (((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).image
      (contDiff_cyl contDiff_fst contDiff_snd).continuous).isClosed
  obtain ⟨ψ, σ', hψ, hψK, -, hσ0, hσ1, hψq⟩ := exists_following_of_closedFamily hK hUo hKU
    (g := q) hq (fun c u => periodic_sweptCurve π (P u) (hPρ u) (f c))
    (fun u i j s t e => sweptCurve_eq_imp π (P u) (hinj u) hf e)
    (fun c u t => deriv_cyl_ne_zero (P := fun θ => (R (τ u) (f c) θ, Z (τ u) (f c) θ))
      (((hc _ (hτ u)).contDiff_r _).prodMk ((hc _ (hτ u)).contDiff_z _))
      (fun θ => (hc _ (hτ u)).pos _ θ) (Nat.cast_pos.2 (minimalPeriod_pos π (f c))) t)
    (fun c u t hmem s => by
      set θ := (minimalPeriod π (f c) : ℝ) * t
      obtain ⟨h1, h2, h3, h4⟩ := (hUmem _ θ ((hc _ (hτ u)).pos _ _)).1
        (show P u (f c) θ ∈ U from hmem)
      obtain ⟨k, hk⟩ := exists_turn_of_cos_lt (by linarith) (by linarith) h4
      have key : ∀ v, R (τ v) (f c) θ = R (τ v) ((π ^ k) (f c)) (θ - k * (2 * Real.pi)) ∧
          Z (τ v) (f c) θ = Z (τ v) ((π ^ k) (f c)) (θ - k * (2 * Real.pi)) := fun v => by
        rw [← (hc _ (hτ v)).shift_r_int, ← (hc _ (hτ v)).shift_z_int, sub_add_cancel]
        exact ⟨rfl, rfl⟩
      have hmem' : (R (τ u) ((π ^ k) (f c)) (θ - k * (2 * Real.pi)),
          Z (τ u) ((π ^ k) (f c)) (θ - k * (2 * Real.pi))) ∈
          Icc (hi - (g : ℝ)) hi ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2) := by
        simp only [(key u).1, (key u).2] at h1 h2 h3
        have hpos := (hc _ (hτ u)).pos ((π ^ k) (f c)) (θ - k * (2 * Real.pi))
        exact ⟨⟨(lt_of_pow_lt_pow_left₀ 2 hpos.le h1).le,
          (lt_of_pow_lt_pow_left₀ 2 (hlo.trans (by linarith [Nat.cast_nonneg (α := ℝ) g]))
            h2).le⟩, (abs_lt.1 h3).1.le, (abs_lt.1 h3).2.le⟩
      obtain ⟨j, hj⟩ : (π ^ k) (f c) ∈ range σ := by
        by_contra hn
        exact (hs _ (hτ u) _ hk.le).2 _ hn hmem'
      simp only [q, P]
      rw [(key s).1, (key s).2, (key u).1, (key u).2, ← hj,
        ((hs _ (hτ u) _ hk.le).1 j).1, ((hs _ (hτ u) _ hk.le).1 j).2,
        ((hs _ (hτ s) _ hk.le).1 j).1, ((hs _ (hτ s) _ hk.le).1 j).2])
  -- every strand lies on one of the curves
  have hev : ∀ u k θ, ψ u (cyl (R 0 k θ, Z 0 k θ) θ) =
      cyl (R (τ (σ' u)) k θ, Z (τ (σ' u)) k θ) θ := fun u k θ => by
    obtain ⟨c, ⟨j, hj⟩, -⟩ := hf k
    have hp : (minimalPeriod π (f c) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (minimalPeriod_pos π (f c)).ne'
    have key : ∀ v, q c v ((θ + j * (2 * Real.pi)) / minimalPeriod π (f c)) =
        cyl (R (τ v) k θ, Z (τ v) k θ) θ := fun v => by
      simp only [q, P, mul_div_cancel₀ _ hp]
      rw [(hc _ (hτ v)).shift_r_int, (hc _ (hτ v)).shift_z_int, hj,
        cyl_add_int_mul_two_pi]
    have h := hψq u c ((θ + j * (2 * Real.pi)) / minimalPeriod π (f c))
    rw [key, key] at h
    simpa [τ] using h
  exact ⟨ψ, hψ, hψK, fun k θ => by rw [hev, hσ1]; simp [τ],
    fun u => ⟨_, _, hc _ (hτ (σ' u)), hev u⟩⟩

/-- **The braided move of a homotopy** out of the rectangle with holes. -/
theorem exists_braidedMove_of_restHomotopic {π : Equiv.Perm (Fin M)}
    {r z r' z' : Fin M → ℝ → ℝ} {hi : ℝ} (hlo : 0 ≤ hi - g) {σ : Fin g → Fin M}
    (hh : RestHomotopic (holedPage g hi) π r z r' z') (hr : IsStanding hi σ (Real.pi / 2) r z)
    (hr' : IsStanding hi σ (Real.pi / 2) r' z') :
    ∃ ψ, IsBraidedMove π r z r' z' (restBox g hi) ψ := by
  have hpi := Real.pi_pos
  obtain ⟨Φ, hΦ, hΦp, hΦ0⟩ := exists_collapse
  obtain ⟨R, Z, hR, hZ, hS, e0, e1⟩ := exists_pinned hlo hh
    (fun θ hθ => hr θ (hθ.trans (by positivity))) (fun θ hθ => hr' θ (hθ.trans (by positivity)))
    hΦ hΦp hΦ0
  -- the change of the angles
  have hmid : ∀ {x y : Fin M → ℝ → ℝ}, IsConfLoop π x y → IsStanding hi σ (Real.pi / 2) x y →
      ∀ {φ φ' : ℝ → ℝ}, ContDiff ℝ ∞ φ → ContDiff ℝ ∞ φ' →
      (∀ θ, φ (θ + 2 * Real.pi) = φ θ + 2 * Real.pi) →
      (∀ θ, φ' (θ + 2 * Real.pi) = φ' θ + 2 * Real.pi) →
      (∀ θ, |θ| ≤ 3 * Real.pi / 8 → |φ θ| ≤ Real.pi / 2 ∧ |φ' θ| ≤ Real.pi / 2) →
      ∃ ψ, IsBraidedMove π (fun a θ => x a (φ θ)) (fun a θ => y a (φ θ))
        (fun a θ => x a (φ' θ)) (fun a θ => y a (φ' θ)) (restBox g hi) ψ := by
    intro x y hc hst φ φ' hφ hφ' hp hp' hb
    have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => (1 - p.1) * φ p.2 + p.1 * φ' p.2 :=
      ((contDiff_const.sub contDiff_fst).mul (hφ.comp contDiff_snd)).add
        (contDiff_fst.mul (hφ'.comp contDiff_snd))
    obtain ⟨ψ, hψ⟩ := exists_braidedMove_standing
      (R := fun u a θ => x a ((1 - u) * φ θ + u * φ' θ))
      (Z := fun u a θ => y a ((1 - u) * φ θ + u * φ' θ))
      (fun a => (hc.contDiff_r a).comp hs) (fun a => (hc.contDiff_z a).comp hs)
      (fun u _ => hc.comp_reparam ((contDiff_const.mul hφ).add (contDiff_const.mul hφ'))
        fun θ => by rw [hp, hp']; ring)
      hlo (σ := σ) (fun u hu θ hθ => hst _ (by
        obtain ⟨h1, h2⟩ := hb θ hθ
        rw [abs_le] at h1 h2 ⊢
        constructor <;> nlinarith [hu.1, hu.2]))
    exact ⟨ψ, by simpa using hψ⟩
  have hbd : ∀ θ, |θ| ≤ 3 * Real.pi / 8 → |id θ| ≤ Real.pi / 2 ∧ |Φ θ| ≤ Real.pi / 2 :=
    fun θ hθ => by
      refine ⟨hθ.trans (by linarith), ?_⟩
      rw [hΦ0 0 θ (by rw [Int.cast_zero, zero_mul, sub_zero]; linarith), Int.cast_zero,
        zero_mul, abs_zero]
      positivity
  obtain ⟨ψa, ha⟩ := hmid hh.symm.right.1 hr contDiff_id hΦ (fun _ => rfl) hΦp hbd
  obtain ⟨ψb, hb⟩ := exists_braidedMove_standing hR hZ (fun u hu => (hS u hu).1) hlo
    (σ := σ) (fun u hu => (hS u hu).2)
  obtain ⟨ψc, hc⟩ := hmid hh.right.1 hr' hΦ contDiff_id hΦp (fun _ => rfl)
    fun θ hθ => (hbd θ hθ).symm
  rw [show R 0 = fun a θ => r a (Φ θ) from funext fun a => funext fun θ => (e0 a θ).1,
    show Z 0 = fun a θ => z a (Φ θ) from funext fun a => funext fun θ => (e0 a θ).2,
    show R 1 = fun a θ => r' a (Φ θ) from funext fun a => funext fun θ => (e1 a θ).1,
    show Z 1 = fun a θ => z' a (Φ θ) from funext fun a => funext fun θ => (e1 a θ).2] at hb
  simp only [id_eq] at ha hc
  obtain ⟨ψab, hab⟩ := ha.trans hb
  exact hab.trans hc

end FieldTheoryResults.SurgeryHQFT

end
