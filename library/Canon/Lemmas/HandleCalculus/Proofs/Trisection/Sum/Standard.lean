/-
The models as cap domains.
-/
import Canon.Lemmas.HandleCalculus.Model.Rounded
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Sum.Glue
import Canon.Lemmas.Manifold3.SmoothHandlebodyModel
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Manifold3.SmoothHandlebody
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Standard sums

Rounded hollow balls whose holes are all near the north pole are cap domains.  The sum of those
with `k` and `k₀` holes is the one with the holes of the first and the conjugate holes of the
second.  So the models of the pieces and of the faces of trisections are standard cap domains and
their sums are the models of the added parameters.

## Main definitions

* `HandleCalculus.IsStandardCap e P R`: `P` is diffeomorphic to the symmetric cap domain `R`, and
  its connected frontier has half charts everywhere.

## Main results

* `HandleCalculus.exists_capSum_model`: the models of the pieces.
* `HandleCalculus.exists_capSum_smoothHandlebody`: the models of the faces.
-/

open Set Function Filter Metric Manifold Module
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace HandleCalculus

/-- Four-dimensional Euclidean space. -/
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- Three-dimensional Euclidean space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

section Generic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {e : E}

/-- A regular sublevel has half charts at the points of its level. -/
theorem exists_halfChart_of_regular (he : ‖e‖ = 1) {h : E → ℝ} (hh : ContDiff ℝ ∞ h) {x : E}
    (hx : h x = 0) (hd : fderiv ℝ h x ≠ 0) :
    ∃ a, IsHalfChart (innerSL ℝ e) {z | h z ≤ 0} a ∧ a 0 = x := by
  set u := (InnerProductSpace.toDual ℝ E).symm (-fderiv ℝ h x) with hu
  have hu' : ∀ v, ⟪u, v⟫ = -fderiv ℝ h x v := fun v => by
    rw [hu, InnerProductSpace.toDual_symm_apply]
    rfl
  have hu0 : u ≠ 0 := fun h0 => hd (ContinuousLinearMap.ext fun v => by
    have := hu' v
    rw [h0, inner_zero_left] at this
    simp only [zero_apply]
    linarith)
  have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu0
  set ρ : E ≃ₗᵢ[ℝ] E := (ℝ ∙ (‖u‖⁻¹ • u - e))ᗮ.reflection
  have hρ : ρ (‖u‖⁻¹ • u) = e :=
    Submodule.reflection_sub (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn, he])
  set A : E →L[ℝ] E := ‖u‖ • (ρ.toContinuousLinearEquiv : E →L[ℝ] E)
  have hA : ∀ v, ⟪e, A v⟫ = -fderiv ℝ h x v := fun v => by
    show ⟪e, ‖u‖ • ρ v⟫ = _
    rw [← hρ, inner_smul_right, LinearIsometryEquiv.inner_map_map, real_inner_smul_left, hu',
      ← mul_assoc, mul_inv_cancel₀ hn, one_mul]
  have hAb : Bijective A :=
    (MulAction.bijective₀ hn : Bijective fun v : E => ‖u‖ • v).comp ρ.bijective
  set F : E → E := fun z => A (z - x) + (-h z - ⟪e, A (z - x)⟫) • e
  have hFe : ∀ z, ⟪e, F z⟫ = -h z := fun z => by
    simp [F, inner_add_right, inner_smul_right, he]
  have hAd : ContDiff ℝ ∞ fun z => A (z - x) := A.contDiff.comp (contDiff_id.sub contDiff_const)
  have hF : ContDiff ℝ ∞ F :=
    hAd.add (((hh.neg).sub (contDiff_const.inner ℝ hAd)).smul contDiff_const)
  have hF0 : F x = 0 := by simp [F, hx]
  have hFd : HasFDerivAt F A x := by
    have h1 : HasFDerivAt (fun z => A (z - x)) A x := by
      simpa [Function.comp_def] using A.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x)
    have h2 := (innerSL ℝ e).hasFDerivAt.comp x h1
    have h3 := h1.add ((((hh.differentiable (by simp) x).hasFDerivAt.neg).sub h2).smul_const e)
    refine h3.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [hA v]
  obtain ⟨Φ, hΦx, hΦe⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (I := 𝓘(ℝ, E))
    (J := 𝓘(ℝ, E)) (n := ∞) (f := F) (x := x) (by simp) BoundarylessManifold.isInteriorPoint
    (Eventually.of_forall hF.contMDiff) (by rw [mfderiv_eq_fderiv, hFd.fderiv]; exact hAb)
  have h0 : (0 : E) ∈ Φ.target := by
    rw [← hF0, hΦe hΦx]
    exact Φ.map_source hΦx
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 Φ.open_target 0 h0
  have hin : ∀ z, softShrink r z ∈ Φ.target := fun z =>
    hball (mem_ball_zero_iff.2 (norm_softShrink_lt hr z))
  have hback : ∀ z, F (Φ.symm (softShrink r z)) = softShrink r z := fun z =>
    (hΦe (Φ.toPartialEquiv.map_target (hin z))).trans (Φ.right_inv (hin z))
  refine ⟨fun z => Φ.symm (softShrink r z), ⟨?_, fun z z' hz => softShrink_injective hr ?_,
    fun z => ?_, fun z => ?_⟩, ?_⟩
  · exact contMDiff_iff_contDiff.1 fun z => (Φ.contMDiffOn_invFun.contMDiffAt
      (Φ.open_target.mem_nhds (hin z))).comp z (contDiff_softShrink r).contMDiff.contMDiffAt
  · rw [← hback z, ← hback z']
    exact congrArg F hz
  · have hl : IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞
        (fun z => Φ.symm (softShrink r z)) z :=
      IsLocalDiffeomorphAt.comp 𝓘(ℝ, E) E (isLocalDiffeomorph_softShrink hr z)
        ⟨Φ.symm, hin z, fun _ _ => rfl⟩
    rw [← mfderiv_eq_fderiv]
    exact (hl.mfderivToContinuousLinearEquiv (by simp)).bijective
  · show h (Φ.symm (softShrink r z)) ≤ 0 ↔ 0 ≤ ⟪e, z⟫
    rw [← neg_nonneg, ← hFe, hback, softShrink, inner_smul_right,
      mul_nonneg_iff_of_pos_left (softFactor_pos hr z)]
  · simp only [softShrink, smul_zero]
    rw [← hF0, hΦe hΦx]
    exact Φ.left_inv hΦx

/-- A reflection in a hyperplane reverses orientation. -/
theorem det_equatorReflection_neg (he : ‖e‖ = 1) :
    LinearMap.det ((equatorReflection e).toLinearEquiv : E →ₗ[ℝ] E) < 0 := by
  have hne : e ≠ 0 := fun h => by simp [h] at he
  have h2 := Submodule.det_reflection (𝕜 := ℝ) (ℝ ∙ e)ᗮ
  rw [Submodule.orthogonal_orthogonal, finrank_span_singleton hne, pow_one] at h2
  exact h2.trans_lt (by norm_num)

/-- A domain diffeomorphic to a symmetric cap domain, with connected frontier and half charts
at the frontier. -/
structure IsStandardCap (e : E) (P R : Set E) : Prop where
  /-- The cap domain. -/
  isCapDomain : IsCapDomain e R
  /-- It is closed. -/
  isClosed : IsClosed R
  /-- It has a reversing symmetry fixing the axis. -/
  exists_symmetry : ∃ ρ : E ≃ₗᵢ[ℝ] E, (∀ y, ρ y ∈ R ↔ y ∈ R) ∧
    LinearMap.det (ρ.toLinearEquiv : E →ₗ[ℝ] E) < 0
  /-- It is a copy of the domain. -/
  exists_diffeomorph : ∃ Ψ : E ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E, Ψ '' P = R
  /-- The domain has half charts at the frontier. -/
  exists_chart : ∀ x ∈ frontier P, ∃ b, IsHalfChart (innerSL ℝ e) P b ∧ b 0 = x
  /-- The frontier is connected. -/
  isPreconnected : IsPreconnected (frontier P)

/-- A half chart of a standard cap becomes the cap. -/
theorem IsStandardCap.exists_capped {P R : Set E} (h : IsStandardCap e P R) (he : ‖e‖ = 1)
    {a : E → E} (ha : IsHalfChart (innerSL ℝ e) P a) :
    ∃ G : E ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E, G '' P = R ∧
      ∀ x, -(1 / 4) ≤ ⟪e, x⟫ → ‖x‖ ≤ 2 → G (a x) = cap e x := by
  obtain ⟨ρ, hρ, hρd⟩ := h.exists_symmetry
  obtain ⟨Ψ, hΨ⟩ := h.exists_diffeomorph
  exact HandleCalculus.exists_capped he h.isCapDomain h.exists_chart h.isPreconnected hρ hρd Ψ hΨ
    ha

end Generic

/-- The last axis of four-space. -/
private def axis₄ : E4 := EuclideanSpace.single 3 1

private theorem norm_axis₄ : ‖axis₄‖ = 1 := by simp [axis₄]

private theorem inner_axis₄ (y : E4) : ⟪axis₄, y⟫ = y 3 := by
  simp [axis₄, EuclideanSpace.inner_single_left]

private theorem reflect₄_apply (y : E4) :
    equatorReflection axis₄ y = !₂[y 0, y 1, y 2, -y 3] := by
  rw [equatorReflection_apply norm_axis₄, inner_axis₄]
  ext i
  fin_cases i <;> simp [axis₄]
  ring

private theorem norm_sq_eq (y : E4) :
    ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + ‖Kirby.secondCoord y‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, Complex.sq_norm, Complex.normSq_apply]
  simp [Kirby.secondCoord]
  ring

/-- The holes of the standard configurations. -/
private def centre (n : ℕ) (i : ℕ) : ℂ := ⟨((i : ℝ) + 1) / (100 * (n : ℝ)), 997 / 1000⟩

/-- The radius of the holes. -/
private def holeRadius (n : ℕ) : ℝ := 1 / (400 * (n : ℝ))

private theorem holeRadius_pos {n : ℕ} (hn : 0 < n) : 0 < holeRadius n := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  rw [holeRadius]
  positivity

private theorem holeRadius_le {n : ℕ} (hn : 0 < n) : holeRadius n ≤ 1 / 400 := by
  rw [holeRadius]
  exact one_div_le_one_div_of_le (by norm_num) (le_mul_of_one_le_right (by norm_num)
    (by exact_mod_cast hn))

private theorem norm_centre_add_lt {n i : ℕ} (hi : i < n) :
    ‖centre n i‖ + holeRadius n < 1 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le i).trans_lt hi
  have hin : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
  have hx : ((i : ℝ) + 1) / (100 * (n : ℝ)) ∈ Icc (0 : ℝ) (1 / 100) :=
    ⟨by positivity, by rw [div_le_iff₀ (by positivity)]; linarith⟩
  have hb : ‖centre n i‖ ≤ 9971 / 10000 := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), Complex.sq_norm, Complex.normSq_apply]
    simp only [centre]
    nlinarith [hx.1, hx.2]
  linarith [holeRadius_le ((Nat.zero_le i).trans_lt hi)]

private theorem two_holeRadius_lt {n i j : ℕ} (hn : 0 < n) (hij : i ≠ j) :
    2 * holeRadius n < ‖centre n i - centre n j‖ := by
  refine lt_of_lt_of_le ?_ (Complex.abs_re_le_norm _)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (1 : ℝ) ≤ |(i : ℝ) - j| := by
    rcases lt_or_gt_of_ne hij with h | h
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]
      linarith
  have e : (centre n i - centre n j).re = ((i : ℝ) - j) * (1 / (100 * (n : ℝ))) := by
    simp [centre]
    ring
  rw [e, abs_mul, abs_of_pos (show (0 : ℝ) < 1 / (100 * (n : ℝ)) by positivity)]
  calc 2 * holeRadius n < 1 * (1 / (100 * (n : ℝ))) := by
        rw [holeRadius]
        field_simp
        norm_num
    _ ≤ |(i : ℝ) - j| * (1 / (100 * (n : ℝ))) := mul_le_mul_of_nonneg_right h1 (by positivity)

/-- The conjugates of the holes are far from the holes. -/
private theorem two_holeRadius_lt_conj {n : ℕ} (hn : 0 < n) (i j : ℕ) :
    2 * holeRadius n < ‖centre n i - (starRingEnd ℂ) (centre n j)‖ := by
  refine lt_of_lt_of_le ?_ (Complex.abs_im_le_norm _)
  have := holeRadius_le hn
  simp [centre]
  norm_num
  linarith

/-- Below height `99 / 100` a point is outside the wide holes. -/
private theorem le_sub_holeRadius {n i : ℕ} (hn : 0 < n) {ℓ : ℝ} (hℓ : ℓ ≤ 1 / 100000) {w : ℂ}
    (hw : w.im ≤ 99 / 100) : ℓ ≤ ‖w - centre n i‖ ^ 2 - holeRadius n ^ 2 := by
  have h1 : (7 / 1000 : ℝ) ≤ ‖w - centre n i‖ := by
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    rw [abs_of_nonpos (by simp [centre]; linarith)]
    simp [centre]
    linarith
  have h2 := pow_le_pow_left₀ (by norm_num) h1 2
  have h3 := pow_le_pow_left₀ (holeRadius_pos hn).le (holeRadius_le hn) 2
  norm_num at h2 h3
  linarith

/-- A family of holes below which a rounded ball is the ball. -/
private def IsHighWidth {k : ℕ} (c : Fin k → ℂ) (ε ℓ : ℝ) : Prop :=
  Rounded.IsWidth c ε ℓ ∧ ∀ i (w : ℂ), w.im ≤ 99 / 100 → ℓ ≤ ‖w - c i‖ ^ 2 - ε ^ 2

private theorem isCapDomain_sublevel {k : ℕ} {c : Fin k → ℂ} {ε ℓ : ℝ}
    (hℓ : IsHighWidth c ε ℓ) : IsCapDomain axis₄ {p | Rounded.height c ε ℓ p ≤ 0} where
  subset p hp := by
    obtain ⟨h1, -, hθ, hle⟩ := Rounded.bounds hℓ.1 hp
    rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), norm_sq_eq]
    have hp' : p 0 ^ 2 + p 1 ^ 2 ≤ Rounded.profile c ε ℓ (Kirby.secondCoord p) :=
      sub_nonpos.1 hp
    have : Rounded.profile c ε ℓ (Kirby.secondCoord p) ≤ 1 - ‖Kirby.secondCoord p‖ ^ 2 :=
      mul_le_of_le_one_right (by nlinarith [norm_nonneg (Kirby.secondCoord p)]) hle
    linarith
  mem_iff p hp := by
    rw [inner_axis₄] at hp
    show Rounded.height c ε ℓ p ≤ 0 ↔ _
    rw [Rounded.height, Rounded.profile, Finset.prod_eq_one fun i _ =>
      Rounded.ramp_one hℓ.1.1 (hℓ.2 i _ hp), mul_one, ← sq_le_one_iff₀ (norm_nonneg p),
      norm_sq_eq]
    constructor <;> intro h <;> linarith

private theorem isClosed_sublevel {k : ℕ} (c : Fin k → ℂ) (ε ℓ : ℝ) :
    IsClosed {p | Rounded.height c ε ℓ p ≤ 0} :=
  isClosed_le (Rounded.contDiff_height c ε ℓ).continuous continuous_const

private theorem reflect₀_mem_iff {k : ℕ} {c : Fin k → ℂ} {ε ℓ : ℝ} (p : E4) :
    equatorReflection (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) p ∈
      {p | Rounded.height c ε ℓ p ≤ 0} ↔ p ∈ {p | Rounded.height c ε ℓ p ≤ 0} := by
  simp [equatorReflection_apply, EuclideanSpace.inner_single_left, Rounded.height,
    Kirby.secondCoord]
  ring_nf

private theorem isStandardCap_model {k : ℕ} {c : Fin k → ℂ} {ε ℓ : ℝ} (hε : 0 < ε)
    (hlt : ∀ i, ‖c i‖ + ε < 1) (hsep : ∀ i j, i ≠ j → 2 * ε < ‖c i - c j‖)
    (hℓ : IsHighWidth c ε ℓ) :
    IsStandardCap axis₄ (Trisection.model k) {p | Rounded.height c ε ℓ p ≤ 0} where
  isCapDomain := isCapDomain_sublevel hℓ
  isClosed := isClosed_sublevel c ε ℓ
  exists_symmetry := ⟨_, reflect₀_mem_iff, det_equatorReflection_neg (by simp)⟩
  exists_diffeomorph :=
    let ⟨Ψ, hΨ, _⟩ := Rounded.exists_diffeomorph hε (fun i j h => by_contra fun hne => by
      have := hsep i j hne
      rw [h, sub_self, norm_zero] at this
      linarith) hlt hsep hℓ.1
    ⟨Ψ, hΨ⟩
  exists_chart x hx := by
    rw [Model.frontier_model] at hx
    rw [Model.model_eq]
    exact exists_halfChart_of_regular norm_axis₄ (Model.contDiff_height k) hx
      (Model.fderiv_height_ne_zero hx)
  isPreconnected := (Model.isPathConnected_frontier k).isConnected.isPreconnected

/-- The holes of a sum. -/
private def sumCentres (k k₀ : ℕ) : Fin (k + k₀) → ℂ :=
  Fin.append (fun i => centre (k + k₀ + 1) i) fun i => (starRingEnd ℂ) (centre (k + k₀ + 1) i)

private theorem capSum_sublevel {k k₀ : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ' : ℓ ≤ 1 / 100000) :
    capSum axis₄
        {p | Rounded.height (fun i : Fin k => centre (k + k₀ + 1) i) (holeRadius (k + k₀ + 1))
          ℓ p ≤ 0}
        {p | Rounded.height (fun i : Fin k₀ => centre (k + k₀ + 1) i) (holeRadius (k + k₀ + 1))
          ℓ p ≤ 0} =
      {p | Rounded.height (sumCentres k k₀) (holeRadius (k + k₀ + 1)) ℓ p ≤ 0} := by
  set n := k + k₀ + 1
  have hn : 0 < n := Nat.succ_pos _
  have hup : ∀ p : E4, 0 ≤ p 3 → Rounded.height (sumCentres k k₀) (holeRadius n) ℓ p =
      Rounded.height (fun i : Fin k => centre n i) (holeRadius n) ℓ p := fun p hp => by
    rw [Rounded.height, Rounded.height, Rounded.profile, Rounded.profile, Fin.prod_univ_add]
    simp only [sumCentres, Fin.append_left, Fin.append_right]
    rw [Finset.prod_eq_one (f := fun i : Fin k₀ => Rounded.ramp ℓ _) fun i _ => ?_, mul_one]
    refine Rounded.ramp_one hℓ ?_
    rw [← Complex.norm_conj, map_sub, Complex.conj_conj]
    refine le_sub_holeRadius hn hℓ' ?_
    simp [Kirby.secondCoord]
    linarith
  have hdown : ∀ p : E4, p 3 ≤ 0 → Rounded.height (sumCentres k k₀) (holeRadius n) ℓ p =
      Rounded.height (fun i : Fin k₀ => centre n i) (holeRadius n) ℓ
        (equatorReflection axis₄ p) := fun p hp => by
    have hw : Kirby.secondCoord (equatorReflection axis₄ p) =
        (starRingEnd ℂ) (Kirby.secondCoord p) := by
      apply Complex.ext <;> simp [reflect₄_apply, Kirby.secondCoord]
    rw [Rounded.height, Rounded.height, Rounded.profile, Rounded.profile, Fin.prod_univ_add, hw]
    simp only [sumCentres, Fin.append_left, Fin.append_right, reflect₄_apply, Complex.norm_conj]
    rw [Finset.prod_eq_one (f := fun i : Fin k => Rounded.ramp ℓ _) fun i _ => ?_, one_mul]
    · have h : ∀ i : Fin k₀, ‖(starRingEnd ℂ) (Kirby.secondCoord p) - centre n i‖ =
          ‖Kirby.secondCoord p - (starRingEnd ℂ) (centre n i)‖ := fun i => by
        rw [← Complex.norm_conj, map_sub, Complex.conj_conj]
      simp [h, n]
    · exact Rounded.ramp_one hℓ (le_sub_holeRadius hn hℓ'
        (by simp [Kirby.secondCoord]; linarith))
  ext p
  simp only [capSum, mem_union, mem_ofPred_eq, inner_axis₄]
  rcases le_total 0 (p 3) with h | h
  · rw [hup p h]
    refine ⟨fun hp => hp.elim (fun hp => hp.1) fun hp => ?_, fun hp => Or.inl ⟨hp, h⟩⟩
    rw [← hup p h, hdown p hp.2]
    exact hp.1
  · rw [hdown p h]
    refine ⟨fun hp => hp.elim (fun hp => ?_) fun hp => hp.1, fun hp => Or.inr ⟨hp, h⟩⟩
    rw [← hdown p h, hup p hp.2]
    exact hp.1

/-- The common width of the standard configurations. -/
private theorem exists_width (k k₀ : ℕ) : ∃ ℓ, 0 < ℓ ∧ ℓ ≤ 1 / 100000 ∧
    (∀ i, ‖sumCentres k k₀ i‖ + holeRadius (k + k₀ + 1) < 1) ∧
    (∀ i j, i ≠ j → 2 * holeRadius (k + k₀ + 1) < ‖sumCentres k k₀ i - sumCentres k k₀ j‖) ∧
    Rounded.IsWidth (sumCentres k k₀) (holeRadius (k + k₀ + 1)) ℓ ∧
    IsHighWidth (fun i : Fin k => centre (k + k₀ + 1) i) (holeRadius (k + k₀ + 1)) ℓ ∧
    IsHighWidth (fun i : Fin k₀ => centre (k + k₀ + 1) i) (holeRadius (k + k₀ + 1)) ℓ := by
  set n := k + k₀ + 1
  have hn : 0 < n := Nat.succ_pos _
  have hlt : ∀ i, ‖sumCentres k k₀ i‖ + holeRadius n < 1 := fun i => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa [sumCentres] using norm_centre_add_lt (show (i : ℕ) < n by omega)
    · simpa [sumCentres] using norm_centre_add_lt (show (i : ℕ) < n by omega)
  have hsep : ∀ i j, i ≠ j →
      2 * holeRadius n < ‖sumCentres k k₀ i - sumCentres k k₀ j‖ := fun i j => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
      simp only [sumCentres, Fin.append_left, Fin.append_right] <;> intro hij
    · exact two_holeRadius_lt hn fun h => hij (by rw [Fin.ext h])
    · exact two_holeRadius_lt_conj hn i j
    · rw [norm_sub_rev]
      exact two_holeRadius_lt_conj hn j i
    · rw [← map_sub, Complex.norm_conj]
      exact two_holeRadius_lt hn fun h => hij (by rw [Fin.ext h])
  have hp := holeRadius_pos hn
  obtain ⟨ℓ, ⟨⟨hw, hw1⟩, hw2⟩, hsmall⟩ :=
    (((Rounded.eventually_isWidth hp hlt hsep).and
      (Rounded.eventually_isWidth (c := fun i : Fin k => centre n i) hp
        (fun i => norm_centre_add_lt (by omega))
        fun i j hij => two_holeRadius_lt hn fun h => hij (Fin.ext h))).and
      (Rounded.eventually_isWidth (c := fun i : Fin k₀ => centre n i) hp
        (fun i => norm_centre_add_lt (by omega))
        fun i j hij => two_holeRadius_lt hn fun h => hij (Fin.ext h))).and
      (Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 100000 by norm_num)) |>.exists
  exact ⟨ℓ, hsmall.1, hsmall.2, hlt, hsep, hw,
    ⟨hw1, fun i w hwi => le_sub_holeRadius hn hsmall.2 hwi⟩,
    ⟨hw2, fun i w hwi => le_sub_holeRadius hn hsmall.2 hwi⟩⟩

/-- **The models of the pieces** are standard caps, and a sum of two is the model of the sum of
the parameters. -/
theorem exists_capSum_model (k k₀ : ℕ) :
    ∃ R R₀ : Set E4, IsStandardCap (EuclideanSpace.single 3 1) (Trisection.model k) R ∧
      IsStandardCap (EuclideanSpace.single 3 1) (Trisection.model k₀) R₀ ∧
      ∃ Ψ : E4 ≃ₘ⟮𝓡 4, 𝓡 4⟯ E4, Ψ '' Trisection.model (k + k₀) =
        capSum (EuclideanSpace.single 3 1) R R₀ := by
  obtain ⟨ℓ, hℓ, hℓ', hlt, hsep, hw, hw1, hw2⟩ := exists_width k k₀
  have hn : 0 < k + k₀ + 1 := Nat.succ_pos _
  refine ⟨_, _, isStandardCap_model (holeRadius_pos hn)
      (fun i => norm_centre_add_lt (by omega))
      (fun i j hij => two_holeRadius_lt hn fun h => hij (Fin.ext h)) hw1,
    isStandardCap_model (holeRadius_pos hn) (fun i => norm_centre_add_lt (by omega))
      (fun i j hij => two_holeRadius_lt hn fun h => hij (Fin.ext h)) hw2, ?_⟩
  obtain ⟨Ψ, hΨ, -⟩ := Rounded.exists_diffeomorph (holeRadius_pos hn) (fun i j h =>
    by_contra fun hne => by
      have := hsep i j hne
      rw [h, sub_self, norm_zero] at this
      linarith [holeRadius_pos hn]) hlt hsep hw
  exact ⟨Ψ, hΨ.trans (capSum_sublevel hℓ hℓ').symm⟩

/-- The last axis of three-space. -/
private def axis₃ : E3 := EuclideanSpace.single 2 1

private theorem norm_axis₃ : ‖axis₃‖ = 1 := by simp [axis₃]

/-- The slice `p₁ = 0`. -/
private def sliceIn (y : E3) : E4 := !₂[y 0, 0, y 1, y 2]

/-- The slice `q₃ = 0`. -/
private def floorIn (y : E3) : E4 := !₂[y 0, y 1, y 2, 0]

private theorem norm_sliceIn (y : E3) : ‖sliceIn y‖ = ‖y‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_three]
  simp [sliceIn]

private theorem inner_sliceIn (y : E3) : ⟪axis₄, sliceIn y⟫ = ⟪axis₃, y⟫ := by
  simp [inner_axis₄, sliceIn, axis₃, EuclideanSpace.inner_single_left]

private theorem sliceIn_reflect (y : E3) :
    sliceIn (equatorReflection axis₃ y) = equatorReflection axis₄ (sliceIn y) := by
  rw [equatorReflection_apply norm_axis₃, reflect₄_apply]
  ext i
  fin_cases i <;> simp [sliceIn, axis₃, EuclideanSpace.inner_single_left]
  ring

private theorem contDiff_sliceIn : ContDiff ℝ ∞ sliceIn := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [sliceIn] <;> fun_prop

private theorem contDiff_floorIn : ContDiff ℝ ∞ floorIn := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [floorIn] <;> fun_prop

/-- A diffeomorphism carrying `q₃ = 0` to `p₁ = 0` restricts to the slices. -/
private theorem exists_slice_diffeomorph {Ψ : E4 ≃ₘ⟮𝓡 4, 𝓡 4⟯ E4}
    (hΨ : ∀ q, Ψ q 1 = 0 ↔ q 3 = 0) {R : Set E4} {k : ℕ} (hR : Ψ '' Trisection.model k = R) :
    ∃ Φ : E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3, Φ '' Manifold3.smoothHandlebody k = sliceIn ⁻¹' R := by
  set π : E4 → E3 := fun p => !₂[p 0, p 2, p 3] with hπ
  set π' : E4 → E3 := fun q => !₂[q 0, q 1, q 2] with hπ'
  have hsl : ∀ p : E4, p 1 = 0 → sliceIn (π p) = p := fun p hp => by
    ext i
    fin_cases i <;> simp [sliceIn, hπ, hp]
  have hfl : ∀ q : E4, q 3 = 0 → floorIn (π' q) = q := fun q hq => by
    ext i
    fin_cases i <;> simp [floorIn, hπ', hq]
  have hfl' : ∀ y, π' (floorIn y) = y := fun y => by
    ext i
    fin_cases i <;> simp [floorIn, hπ']
  have hsl' : ∀ y, π (sliceIn y) = y := fun y => by
    ext i
    fin_cases i <;> simp [sliceIn, hπ]
  have h1 : ∀ y, Ψ (floorIn y) 1 = 0 := fun y => (hΨ _).2 (by simp [floorIn])
  have h3 : ∀ y, Ψ.symm (sliceIn y) 3 = 0 := fun y =>
    (hΨ _).1 (by rw [Ψ.apply_symm_apply]; simp [sliceIn])
  have hπc : ContDiff ℝ ∞ π := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i <;> simp [hπ] <;> fun_prop
  have hπc' : ContDiff ℝ ∞ π' := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i <;> simp [hπ'] <;> fun_prop
  refine ⟨⟨⟨fun y => π (Ψ (floorIn y)), fun y => π' (Ψ.symm (sliceIn y)), fun y => ?_,
    fun y => ?_⟩, (hπc.comp (Ψ.contMDiff.contDiff.comp contDiff_floorIn)).contMDiff,
    (hπc'.comp (Ψ.symm.contMDiff.contDiff.comp contDiff_sliceIn)).contMDiff⟩, ?_⟩
  · show π' (Ψ.symm (sliceIn (π (Ψ (floorIn y))))) = y
    rw [hsl _ (h1 y), Ψ.symm_apply_apply, hfl']
  · show π (Ψ (floorIn (π' (Ψ.symm (sliceIn y))))) = y
    rw [hfl _ (h3 y), Ψ.apply_symm_apply, hsl']
  · have hfloor : ∀ y, y ∈ Manifold3.smoothHandlebody k ↔ floorIn y ∈ Trisection.model k :=
      fun y => by simp [Manifold3.smoothHandlebody, Trisection.model, floorIn]
    show (fun y => π (Ψ (floorIn y))) '' _ = _
    ext y
    rw [mem_preimage, ← hR]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨floorIn z, (hfloor z).1 hz, (hsl _ (h1 z)).symm⟩
    · rintro ⟨q, hq, hqy⟩
      have hq3 : q 3 = 0 := (hΨ q).1 (by rw [hqy]; simp [sliceIn])
      refine ⟨π' q, (hfloor _).2 (by rwa [hfl _ hq3]), ?_⟩
      show π (Ψ (floorIn (π' q))) = y
      rw [hfl _ hq3, hqy, hsl']

private theorem isStandardCap_smoothHandlebody {k : ℕ} {c : Fin k → ℂ} {ε ℓ : ℝ} (hε : 0 < ε)
    (hlt : ∀ i, ‖c i‖ + ε < 1) (hsep : ∀ i j, i ≠ j → 2 * ε < ‖c i - c j‖)
    (hℓ : IsHighWidth c ε ℓ) :
    IsStandardCap axis₃ (Manifold3.smoothHandlebody k)
      (sliceIn ⁻¹' {p | Rounded.height c ε ℓ p ≤ 0}) where
  isCapDomain := by
    have h := isCapDomain_sublevel hℓ
    refine ⟨fun y hy => ?_, fun y hy => ?_⟩
    · simpa [norm_sliceIn] using h.subset hy
    · rw [← inner_sliceIn] at hy
      rw [mem_preimage, h.mem_iff _ hy, norm_sliceIn]
  isClosed := (isClosed_sublevel c ε ℓ).preimage contDiff_sliceIn.continuous
  exists_symmetry := by
    refine ⟨equatorReflection (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)), fun y => ?_,
      det_equatorReflection_neg (by simp)⟩
    simp [equatorReflection_apply, EuclideanSpace.inner_single_left, Rounded.height, sliceIn,
      Kirby.secondCoord]
    ring_nf
  exists_diffeomorph := by
    obtain ⟨Ψ, hΨ, hΨ1⟩ := Rounded.exists_diffeomorph hε (fun i j h => by_contra fun hne => by
      have := hsep i j hne
      rw [h, sub_self, norm_zero] at this
      linarith) hlt hsep hℓ.1
    exact exists_slice_diffeomorph hΨ1 hΨ
  exists_chart x hx := by
    rw [Manifold3.frontier_smoothHandlebody] at hx
    have hd := Surface.StandardModel.fderiv_defect_ne_zero hx
    have hs : ContDiff ℝ ∞ (Surface.StandardModel.defect k) := by
      unfold Surface.StandardModel.defect Surface.StandardModel.profile
      fun_prop
    rw [Surface.StandardModel.carrier_eq_zeroSet] at hx
    have e : Manifold3.smoothHandlebody k = {q | Surface.StandardModel.defect k q ≤ 0} := by
      ext q
      show q 2 ^ 2 ≤ Surface.StandardModel.profile k (q 0) (q 1) ↔ _
      exact sub_nonpos.symm
    rw [e]
    exact exists_halfChart_of_regular norm_axis₃ hs hx hd
  isPreconnected := by
    rw [Manifold3.frontier_smoothHandlebody]
    exact (Surface.StandardModel.isPathConnected_carrier k).isConnected.isPreconnected

/-- **The models of the faces** are standard caps, and a sum of two is the model of the sum of
the genera. -/
theorem exists_capSum_smoothHandlebody (g g₀ : ℕ) :
    ∃ R R₀ : Set E3, IsStandardCap (EuclideanSpace.single 2 1) (Manifold3.smoothHandlebody g) R ∧
      IsStandardCap (EuclideanSpace.single 2 1) (Manifold3.smoothHandlebody g₀) R₀ ∧
      ∃ Ψ : E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3, Ψ '' Manifold3.smoothHandlebody (g + g₀) =
        capSum (EuclideanSpace.single 2 1) R R₀ := by
  obtain ⟨ℓ, hℓ, hℓ', hlt, hsep, hw, hw1, hw2⟩ := exists_width g g₀
  have hn : 0 < g + g₀ + 1 := Nat.succ_pos _
  refine ⟨_, _, isStandardCap_smoothHandlebody (holeRadius_pos hn)
      (fun i => norm_centre_add_lt (by omega))
      (fun i j hij => two_holeRadius_lt hn fun h => hij (Fin.ext h)) hw1,
    isStandardCap_smoothHandlebody (holeRadius_pos hn) (fun i => norm_centre_add_lt (by omega))
      (fun i j hij => two_holeRadius_lt hn fun h => hij (Fin.ext h)) hw2, ?_⟩
  obtain ⟨Ψ, hΨ, hΨ1⟩ := Rounded.exists_diffeomorph (holeRadius_pos hn) (fun i j h =>
    by_contra fun hne => by
      have := hsep i j hne
      rw [h, sub_self, norm_zero] at this
      linarith [holeRadius_pos hn]) hlt hsep hw
  obtain ⟨Φ, hΦ⟩ := exists_slice_diffeomorph hΨ1 hΨ
  refine ⟨Φ, hΦ.trans ?_⟩
  rw [← capSum_sublevel hℓ hℓ']
  show sliceIn ⁻¹' capSum axis₄ _ _ = capSum axis₃ _ _
  ext y
  simp only [capSum, mem_preimage, mem_union, mem_ofPred_eq, sliceIn_reflect, inner_sliceIn]

end HandleCalculus

end
