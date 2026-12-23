/-
A kink is pulled out of an arc next to the axis with all heights along the strands kept.
-/
import Canon.Lemmas.FurtherProofs.SurgeryHQFT.Proofs.Kink.Standing

/-!
# Pulling a kink

Segments between the points of an arc next to the axis and the same points turned about the axis
make a family of curves in which every point keeps its height.  An isotopy of space follows it and
fixes everything farther from the axis.

## Main results

* `FieldTheoryResults.SurgeryHQFT.exists_pull`: the isotopy.
-/

open Set Function
open Braid Braid.ClosedBraid IsotopyExtension
open scoped ContDiff

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

variable {n : ℕ}

/-- **Pulling a kink.**  The strands keep their heights at all times and are at rest where they
are farther than `1/2` from the axis; in the end their angles are changed by `Ψ`. -/
theorem exists_pull {π : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ} (hc : IsConfLoop π r z)
    (k : Fin n) {ε : ℝ} {Ψ : Fin n → ℝ → ℝ} (hΨs : ∀ i, ContDiff ℝ ∞ (Ψ i))
    (hΨp : ∀ i θ, Ψ i (θ + 2 * Real.pi) =
      Ψ (π i) θ + 2 * Real.pi * (1 + if i = k then 1 else 0))
    (hint : ∀ i θ, 1 / 2 < r i θ → ∃ m : ℤ, Ψ i θ = θ + m * (2 * Real.pi))
    (hwin : ∀ i θ, r i θ ≤ 1 / 2 → ∃ m : ℤ, (π ^ m) i = k ∧
      θ - m * (2 * Real.pi) ∈ Icc (14 / 5 : ℝ) (16 / 5))
    (hder : ∀ θ ∈ Icc (14 / 5 : ℝ) (16 / 5), 0 < ε * deriv (z k) θ) :
    ∃ C : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      IsAmbientIsotopyRel ∅ C ∧ (∀ u, EqOn (C u) id {x | (5 / 4) ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2}) ∧
      (∀ i θ, C 1 (cyl (r i θ, z i θ) θ) = cyl (r i θ, z i θ) (Ψ i θ)) ∧
      (∀ u i θ, C u (cyl (r i θ, z i θ) θ) 2 = z i θ) ∧
      (∀ u i θ, 1 / 2 < r i θ → C u (cyl (r i θ, z i θ) θ) = cyl (r i θ, z i θ) θ) ∧
      ∀ i θ, r i θ ≤ 1 / 2 → 0 < ε * deriv (z i) θ := by
  classical
  have hderiv : ∀ i θ, r i θ ≤ 1 / 2 → 0 < ε * deriv (z i) θ := fun i θ h => by
    obtain ⟨m, hm, hθ⟩ := hwin i θ h
    have e : z i = fun x => z k (x - m * (2 * Real.pi)) := funext fun x => by
      conv_rhs => rw [← hm, ← hc.shift_z_int, sub_add_cancel]
    rw [e, deriv_comp_sub_const (f := z k)]
    exact hder _ hθ
  obtain ⟨m, f, hf⟩ := exists_cycle_bases π
  let τ : ℝ → ℝ := Real.smoothTransition
  have hτ : ∀ u, τ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  let p : Fin n → ℝ → ℝ × ℝ := fun i θ => (r i θ, z i θ)
  let P : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 3) := fun u i θ =>
    (1 - τ u) • cyl (p i θ) θ + τ u • cyl (p i θ) (Ψ i θ)
  let q : Fin m → ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun c u t =>
    P u (f c) (minimalPeriod π (f c) * t)
  have hp : ∀ i, ContDiff ℝ ∞ (p i) := fun i => (hc.contDiff_r i).prodMk (hc.contDiff_z i)
  have hPρ : ∀ u i θ, P u i (θ + 2 * Real.pi) = P u (π i) θ := fun u i θ => by
    have e : p i (θ + 2 * Real.pi) = p (π i) θ := Prod.ext (hc.shift_r i θ) (hc.shift_z i θ)
    simp only [P, e, hΨp]
    rw [show θ + 2 * Real.pi = θ + ((1 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      cyl_add_int_mul_two_pi,
      show Ψ (π i) θ + 2 * Real.pi * (1 + if i = k then (1 : ℝ) else 0) =
        Ψ (π i) θ + ((if i = k then 2 else 1 : ℤ) : ℝ) * (2 * Real.pi) by
          split_ifs <;> push_cast <;> ring,
      cyl_add_int_mul_two_pi]
  have hP2 : ∀ u i θ, P u i θ 2 = z i θ := fun u i θ => by
    simp only [P, p, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cyl_apply_two]
    ring
  have hPsq : ∀ u i θ, P u i θ 0 ^ 2 + P u i θ 1 ^ 2 ≤ r i θ ^ 2 := fun u i θ =>
    (convex_solidCylinder (r i θ) (cyl_sq_add_sq (p i θ) θ).le (cyl_sq_add_sq (p i θ) _).le
      (sub_nonneg.2 (hτ u).2) (hτ u).1 (sub_add_cancel 1 _) : _)
  have hPout : ∀ u i θ, 1 / 2 < r i θ → P u i θ = cyl (p i θ) θ := fun u i θ h => by
    obtain ⟨j, hj⟩ := hint i θ h
    simp only [P, hj, cyl_add_int_mul_two_pi, ← add_smul, sub_add_cancel, one_smul]
  have hfar : ∀ u i θ, 1 / 4 < P u i θ 0 ^ 2 + P u i θ 1 ^ 2 → 1 / 2 < r i θ := fun u i θ h => by
    by_contra hn
    nlinarith [hPsq u i θ, hc.pos i θ]
  have hinj : ∀ u i l θ θ', P u i θ = P u l θ' →
      ∃ j : ℤ, θ = θ' + j * (2 * Real.pi) ∧ (π ^ j) i = l := fun u i l θ θ' e => by
    have ez : z i θ = z l θ' := by rw [← hP2 u, e, hP2]
    have hkey : ∀ {i l θ θ'}, 1 / 2 < r i θ → P u i θ = P u l θ' → 1 / 2 < r l θ' :=
      fun {i l θ θ'} h e => hfar u l θ' (by
        rw [← e, hPout u i θ h, cyl_sq_add_sq]
        nlinarith [sq_nonneg (r i θ - 1 / 2)])
    rcases lt_or_ge (1 / 2) (r i θ) with h | h
    · have h' := hkey h e
      rw [hPout u i θ h, hPout u l θ' h'] at e
      obtain ⟨e₁, j, hj⟩ := cyl_eq_cyl (p := p i θ) (p' := p l θ') (hc.pos i θ) (hc.pos l θ') e
      have hθ : θ = θ' + j * (2 * Real.pi) := by linarith
      simp only [p, Prod.mk.injEq] at e₁
      rw [hθ, hc.shift_r_int, hc.shift_z_int] at e₁
      exact ⟨j, hθ, hc.inj θ' _ _ e₁.1 e₁.2⟩
    · have h' : r l θ' ≤ 1 / 2 := not_lt.1 fun h' => absurd (hkey h' e.symm) h.not_gt
      obtain ⟨a, ha, hθ⟩ := hwin i θ h
      obtain ⟨a', ha', hθ'⟩ := hwin l θ' h'
      have hmono : StrictMonoOn (fun x => ε * z k x) (Icc (14 / 5 : ℝ) (16 / 5)) :=
        strictMonoOn_of_deriv_pos (convex_Icc _ _)
          ((contDiff_const.mul (hc.contDiff_z k)).continuous.continuousOn) fun x hx => by
            rw [deriv_const_mul_field]
            exact hder x (interior_subset hx)
      have hz : ∀ {i θ} (a : ℤ), (π ^ a) i = k → z k (θ - a * (2 * Real.pi)) = z i θ :=
        fun {i θ} a ha => by rw [← ha, ← hc.shift_z_int, sub_add_cancel]
      have h0 : θ - a * (2 * Real.pi) = θ' - a' * (2 * Real.pi) :=
        hmono.injOn hθ hθ' (by simp only [hz a ha, hz a' ha', ez])
      refine ⟨a - a', by push_cast; linarith, ?_⟩
      rw [sub_eq_neg_add, zpow_add, Equiv.Perm.mul_apply, ha, zpow_neg,
        Equiv.Perm.inv_eq_iff_eq]
      exact ha'.symm
  have hq : ∀ c, ContDiff ℝ ∞ fun x : ℝ × ℝ => q c x.1 x.2 := fun c => by
    have hθ : ContDiff ℝ ∞ fun x : ℝ × ℝ => (minimalPeriod π (f c) : ℝ) * x.2 :=
      contDiff_const.mul contDiff_snd
    have hu : ContDiff ℝ ∞ fun x : ℝ × ℝ => τ x.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    exact ((contDiff_const.sub hu).smul (contDiff_cyl ((hp _).comp hθ) hθ)).add
      (hu.smul (contDiff_cyl ((hp _).comp hθ) ((hΨs _).comp hθ)))
  have hder' : ∀ c u t, deriv (q c u) t ≠ 0 := fun c u t => by
    set d := (minimalPeriod π (f c) : ℝ)
    have hd : 0 < d := Nat.cast_pos.2 (minimalPeriod_pos π (f c))
    rcases lt_or_ge (1 / 2) (r (f c) (d * t)) with h | h
    · have hev : q c u =ᶠ[nhds t] fun s => cyl (p (f c) (d * s)) (d * s) := by
        filter_upwards [(isOpen_lt continuous_const ((hc.contDiff_r (f c)).continuous.comp
          (continuous_const.mul continuous_id))).mem_nhds h] with s hs
        exact hPout u (f c) _ hs
      rw [hev.deriv_eq]
      exact deriv_cyl_ne_zero (hp (f c)) (fun θ => hc.pos _ θ) hd t
    · intro h0
      have hd' : HasDerivAt (fun s => q c u s 2) (deriv (q c u) t 2) t :=
        (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
          |>.comp_hasDerivAt t ((((hq c).comp (f := fun s => (u, s))
            (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) t).hasDerivAt
      have hd'' : HasDerivAt (fun s => q c u s 2) (deriv (z (f c)) (d * t) * (d * 1)) t := by
        rw [show (fun s => q c u s 2) = fun s => z (f c) (d * s) from funext fun s => hP2 u _ _]
        exact (((hc.contDiff_z _).differentiable (by simp)) _).hasDerivAt.comp t
          ((hasDerivAt_id t).const_mul d)
      have e := hd'.unique hd''
      rw [h0, PiLp.zero_apply, mul_one] at e
      have hz0 := (mul_eq_zero.1 e.symm).resolve_right hd.ne'
      have := hderiv (f c) (d * t) h
      rw [hz0, mul_zero] at this
      exact lt_irrefl 0 this
  set U := {x : EuclideanSpace ℝ (Fin 3) | 1 < x 0 ^ 2 + x 1 ^ 2}
  set K := {x : EuclideanSpace ℝ (Fin 3) | (5 / 4) ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2}
  obtain ⟨C, σ, hC, hCK, -, hσ0, hσ1, hCq⟩ := exists_following_of_closedFamily
    (K := K) (U := U) (isClosed_le continuous_const (by fun_prop))
    (isOpen_lt continuous_const (by fun_prop))
    (fun x hx => by simp only [K, U, mem_ofPred_eq] at hx ⊢; linarith) hq
    (fun c u => periodic_sweptCurve π (P u) (hPρ u) (f c))
    (fun u i j s t e => sweptCurve_eq_imp π (P u) (hinj u) hf e) hder'
    fun c u t (hmem : (1 : ℝ) < _) s => by
      have h : 1 / 2 < r (f c) (minimalPeriod π (f c) * t) :=
        hfar u _ _ (lt_trans (by norm_num) hmem)
      simp only [q, hPout _ _ _ h]
  -- every strand lies on one of the curves
  have hev : ∀ u i θ, C u (cyl (p i θ) θ) = P (σ u) i θ := fun u i θ => by
    obtain ⟨c, ⟨j, hj⟩, -⟩ := hf i
    have hd : (minimalPeriod π (f c) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (minimalPeriod_pos π (f c)).ne'
    have key : ∀ v, q c v ((θ + j * (2 * Real.pi)) / minimalPeriod π (f c)) = P v i θ :=
      fun v => by
        have hshift : ∀ (j : ℕ) i θ, P v i (θ + j * (2 * Real.pi)) = P v ((π ^ j) i) θ :=
          fun j i θ => swept_add_nat_mul_two_pi π (P v) (hPρ v) j i θ
        simp only [q, mul_div_cancel₀ _ hd]
        obtain ⟨a, rfl | rfl⟩ := Int.eq_nat_or_neg j
        · rw [zpow_natCast] at hj
          push_cast
          rw [hshift, hj]
        · rw [zpow_neg, zpow_natCast, Equiv.Perm.inv_eq_iff_eq] at hj
          conv_rhs => rw [show θ = θ + ((-(a : ℤ) : ℤ) : ℝ) * (2 * Real.pi) +
            (a : ℝ) * (2 * Real.pi) by push_cast; ring, hshift, ← hj]
    have h := hCq u c ((θ + j * (2 * Real.pi)) / minimalPeriod π (f c))
    rw [key, key] at h
    have e0 : P 0 i θ = cyl (p i θ) θ := by simp [P, τ, Real.smoothTransition.zero]
    rwa [e0] at h
  refine ⟨C, hC, hCK, fun i θ => ?_, fun u i θ => ?_, fun u i θ h => ?_, hderiv⟩
  · exact (hev 1 i θ).trans (by simp [P, p, τ, hσ1, Real.smoothTransition.one])
  · exact (congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) (hev u i θ)).trans (hP2 _ i θ)
  · exact (hev u i θ).trans (hPout _ i θ h)

end FieldTheoryResults.SurgeryHQFT

end
