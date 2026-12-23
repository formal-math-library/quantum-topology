/-
The twist of a closure along the circles over a handle of the auxiliary surface.
-/
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Sides.Proofs.SeamContext
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Twists of a closure

Let a closure of `M` be glued by the identity on a handle `Q` of the auxiliary surface.  Then it
contains the product of `Q` with a circle, on which the angle of the closure turns once.  A map `b`
of the handle to the circle rotates the circle over `q` by `b q`.  This is a diffeomorphism of the
closure, which multiplies the angle by `b`.

## Main results

* `MonopoleKnot.Sides.IsSide.exists_twist`
-/

open Set Filter Function Topology
open scoped Manifold ContDiff Real ComplexConjugate
open Sutured (SuturedManifold)
open Complex (exp I)
open GaugeAnalysis.Closure

noncomputable section

namespace FurtherProofs.MonopoleKnot.Sides

open PropertyP

attribute [local instance] Sutured.boundaryCharts Sutured.isManifold_boundaryCharts

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {g : ℕ} {d : Discs g γ.numAnnuli} {K : BoundaryCollar M} {B : Bulk K γ d}
  {E : EndSurface γ 1 γ.rPlus d} {E' : EndSurface γ (-1) γ.rMinus d}
  {h : E.S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ E'.S} {Q C : Set (Surface.standard g)} {f f' : Surface.standard g → ℂ}

section Rotation

variable (S : Seam B E E' h) (hQ : ∀ q ∈ Q, h (E.kB q) = E'.kB q) (hb : Q ⊆ d.body)

include hQ hb in
/-- The angle over `Q`. -/
theorem turn_cap {q : Surface.standard g} (hq : q ∈ Q) {θ : ℝ} (hθ : θ ∈ Icc 0 π) :
    turn S (S.cap (q, θ)) = exp ((-2 * θ : ℝ) * I) := by
  have h1 : turn S (S.jS (0, E.kB q)) = 1 := (turn_eq_one_iff S).2 ⟨_, rfl⟩
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hθ with rfl | rfl | h2
  · rw [S.cap_zero, h1, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  · rw [S.cap_pi, ← hQ q hq, h.symm_apply_apply, h1, show ((-2 * π : ℝ) : ℂ) * I = -(2 * π * I) by
      push_cast; ring, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
  · rw [S.cap_of_mem h2, turn_jB S ⟨d.body_subset_punctured (hb hq), h2⟩]

include hQ hb in
/-- The angle tells the points over one point of the surface apart. -/
theorem cap_eq_of_turn_eq {q : Surface.standard g} (hq : q ∈ Q) {θ θ' : ℝ} (hθ : θ ∈ Icc 0 π)
    (hθ' : θ' ∈ Icc 0 π) (e : turn S (S.cap (q, θ)) = turn S (S.cap (q, θ'))) :
    S.cap (q, θ) = S.cap (q, θ') := by
  have h0 : ∀ {t : ℝ}, t ∈ Ioo 0 π → turn S (S.cap (q, t)) ≠ 1 := fun ht h1 => by
    obtain ⟨x, hx⟩ := (turn_eq_one_iff S).1 h1
    exact S.jS_zero_ne _ _ (hx.trans (S.cap_of_mem ht))
  rcases cap_cases S hQ hq hθ with h1 | h1 <;> rcases cap_cases S hQ hq hθ' with h2 | h2
  · exact h1.trans h2.symm
  · exact absurd (e.symm.trans ((turn_eq_one_iff S).2 ⟨_, h1.symm⟩)) (h0 h2)
  · exact absurd (e.trans ((turn_eq_one_iff S).2 ⟨_, h2.symm⟩)) (h0 h1)
  · rw [turn_cap S hQ hb hq hθ, turn_cap S hQ hb hq hθ'] at e
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 e
    have h3 : -2 * θ = -2 * θ' + n * (2 * π) := by simpa using congrArg Complex.im hn
    have h4 : n = 0 := by
      have h5 : |(n : ℝ)| < 1 := by
        rw [abs_lt]
        constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2, Real.pi_pos]
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast h5)
    rw [h4, Int.cast_zero, zero_mul, add_zero] at h3
    rw [show θ = θ' by linarith]

include hQ hb in
/-- The angle takes all values over a point of the surface. -/
theorem exists_turn_cap_eq {q : Surface.standard g} (hq : q ∈ Q) {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ θ ∈ Icc 0 π, turn S (S.cap (q, θ)) = z := by
  obtain ⟨k, -, hk⟩ := Seam.exists_int_sub_mem_Ico (-z.arg / 2)
  refine ⟨_, Ico_subset_Icc_self hk, ?_⟩
  rw [turn_cap S hQ hb hq (Ico_subset_Icc_self hk), show ((-2 * (-z.arg / 2 - k * π) : ℝ) : ℂ) * I =
    z.arg * I + k * (2 * π * I) by push_cast; ring, Complex.exp_add,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]
  simpa [hz] using Complex.norm_mul_exp_arg_mul_I z

/-- The map `Ψ` rotates the circle over the point `q` of `Q` by `f q`, and moves no other point. -/
structure IsRotation (Q : Set (Surface.standard g)) (f : Surface.standard g → ℂ) (Ψ : S.Y → S.Y) :
    Prop where
  exists_eq : ∀ q ∈ Q, ∀ θ ∈ Icc 0 π, ∃ θ' ∈ Icc 0 π, Ψ (S.cap (q, θ)) = S.cap (q, θ') ∧
    turn S (S.cap (q, θ')) = f q * turn S (S.cap (q, θ))
  eq_self : ∀ y ∉ S.cap '' (Q ×ˢ Icc 0 π), Ψ y = y

variable {S} {Ψ Ψ' : S.Y → S.Y}

include hQ hb in
/-- Opposite rotations are inverse to each other. -/
theorem IsRotation.leftInverse (H : IsRotation S Q f Ψ) (H' : IsRotation S Q f' Ψ')
    (hf : ∀ q, f' q * f q = 1) : LeftInverse Ψ' Ψ := fun y => by
  by_cases hy : y ∈ S.cap '' (Q ×ˢ Icc 0 π)
  · obtain ⟨⟨q, θ⟩, ⟨hq, hθ⟩, rfl⟩ := hy
    obtain ⟨θ', hθ', h1, h2⟩ := H.exists_eq q hq θ hθ
    obtain ⟨θ'', hθ'', h3, h4⟩ := H'.exists_eq q hq θ' hθ'
    rw [h1, h3]
    refine cap_eq_of_turn_eq S hQ hb hq hθ'' hθ ?_
    rw [h4, h2, ← mul_assoc, hf, one_mul]
  · rw [H.eq_self y hy, H'.eq_self y hy]

variable (hC : IsCompact C) (hCQ : C ⊆ Q) (hf : ∀ q ∉ C, f q = 1)

include hQ hb hf in
/-- A rotation moves only points over the part where it is not trivial. -/
theorem IsRotation.eq_self_of_notMem (H : IsRotation S Q f Ψ) {y : S.Y}
    (hy : y ∉ S.cap '' (C ×ˢ Icc 0 π)) : Ψ y = y := by
  by_cases h1 : y ∈ S.cap '' (Q ×ˢ Icc 0 π)
  · obtain ⟨⟨q, θ⟩, ⟨hq, hθ⟩, rfl⟩ := h1
    obtain ⟨θ', hθ', h2, h3⟩ := H.exists_eq q hq θ hθ
    rw [h2]
    refine cap_eq_of_turn_eq S hQ hb hq hθ' hθ ?_
    rw [h3, hf q fun h4 => hy ⟨_, ⟨h4, hθ⟩, rfl⟩, one_mul]
  · exact H.eq_self y h1

include hQ hb hC hCQ hf in
/-- The points that a rotation does not move have neighbourhoods of such points. -/
theorem IsRotation.eventually_eq_self (H : IsRotation S Q f Ψ) {y : S.Y}
    (hy : y ∉ S.cap '' (C ×ˢ Icc 0 π)) : ∀ᶠ z in 𝓝 y, Ψ z = z := by
  have h1 : IsClosed (S.cap '' (C ×ˢ Icc 0 π)) :=
    ((hC.prod isCompact_Icc).image_of_continuousOn (S.continuousOn_cap.mono
      (prod_mono_left fun q hq => d.body_subset_punctured (hb (hCQ hq))))).isClosed
  filter_upwards [h1.isOpen_compl.mem_nhds hy] with z hz
  exact H.eq_self_of_notMem hQ hb hf hz

include hQ hb hC hCQ hf in
/-- Rotations are smooth. -/
theorem IsRotation.contMDiff (H : IsRotation S Q f Ψ) (hQo : IsOpen Q)
    (hfs : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ f) (hn : ∀ q, ‖f q‖ = 1) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ Ψ := fun y => by
  by_cases hy : y ∈ S.cap '' (C ×ˢ Icc 0 π)
  · obtain ⟨⟨q, θ⟩, ⟨hq, hθ⟩, rfl⟩ := hy
    obtain ⟨θ', hθ', h1, h2⟩ := H.exists_eq q (hCQ hq) θ hθ
    obtain ⟨φ, τ, hφ, h3, h4⟩ := exists_chart S hQ hb hQo (hCQ hq) hθ
    obtain ⟨φ', τ', hφ', h5, h6⟩ := exists_chart S hQ hb hQo (hCQ hq) hθ'
    let u : Surface.standard g × ℝ → ℂ := fun w =>
      f w.1 * (exp ((-2 * w.2 : ℝ) * I) * exp ((2 * τ' : ℝ) * I))
    let G : Surface.standard g × ℝ → Surface.standard g × ℝ := fun w => (w.1, τ' - (u w).arg / 2)
    have hu1 : u (q, τ) = 1 := by
      have e1 := h4.self_of_nhds.2
      have e2 := h6.self_of_nhds.2
      rw [h3] at e1
      rw [h5, h2, e1] at e2
      simp only [u]
      rw [← mul_assoc, e2, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add,
        show -2 * τ' + 2 * τ' = 0 from add_eq_zero_iff_eq_neg.2 (neg_mul _ _), Complex.ofReal_zero,
            zero_mul, Complex.exp_zero]
    have hus : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞ u :=
      (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.comp ((hfs.comp contMDiff_fst).prodMk_space
        (((((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul
          contDiff_const).cexp.mul contDiff_const).contMDiff).comp contMDiff_snd))
    have hG : ContMDiffAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ G (q, τ) :=
      contMDiffAt_fst.prodMk (ContMDiffAt.comp (g := fun z : ℂ => τ' - z.arg / 2) (f := u) (q, τ)
        (contDiffAt_const.sub ((Manifold.contDiffAt_arg (by
          rw [hu1]; exact Complex.one_mem_slitPlane)).div_const 2)).contMDiffAt hus.contMDiffAt)
    have hG1 : G (q, τ) = (q, τ') := by simp [G, hu1]
    rw [← h3]
    refine hφ.contMDiffAt_comp_iff.1 ((hφ'.contMDiffAt.comp_of_eq hG hG1).congr_of_eventuallyEq ?_)
    filter_upwards [h4, hG.continuousAt.eventually (by rw [hG1]; exact h6)]
      with w ⟨⟨hw, t, ht, e1⟩, e2⟩ ⟨⟨_, t', ht', e3⟩, e4⟩
    obtain ⟨s, hs, e5, e6⟩ := H.exists_eq w.1 hw t ht
    rw [comp_apply, comp_apply, ← e1, e5, ← e3]
    refine cap_eq_of_turn_eq S hQ hb hw hs ht' ?_
    have e7 : exp ((u w).arg * I) = u w := by
      have e8 := Complex.norm_mul_exp_arg_mul_I (u w)
      have e9 : ‖u w‖ = 1 := by
        simp only [u, norm_mul, hn, Complex.norm_exp_ofReal_mul_I, mul_one]
      rwa [e9, Complex.ofReal_one, one_mul] at e8
    rw [e6, e1, e2, e3, e4, show ((-2 * (G w).2 : ℝ) : ℂ) * I = (-2 * τ' : ℝ) * I + (u w).arg * I by
      simp only [G]; push_cast; ring, Complex.exp_add, e7]
    have e8 : exp ((-2 * τ' : ℝ) * I) * exp ((2 * τ' : ℝ) * I) = 1 := by
      rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add,
        show -2 * τ' + 2 * τ' = 0 from add_eq_zero_iff_eq_neg.2 (neg_mul _ _), Complex.ofReal_zero,
            zero_mul, Complex.exp_zero]
    simp only [u]
    linear_combination (-f w.1 * exp ((-2 * w.2 : ℝ) * I)) * e8
  · exact contMDiffAt_id.congr_of_eventuallyEq (H.eventually_eq_self hQ hb hC hCQ hf hy)

include hQ hb in
/-- A map of `Q` to the circle is the speed of a rotation. -/
theorem exists_isRotation (S : Seam B E E' h) (hn : ∀ q, ‖f q‖ = 1) : ∃ Ψ, IsRotation S Q f Ψ := by
  have hex : ∀ y, ∃ y', (∀ q ∈ Q, ∀ θ ∈ Icc 0 π, S.cap (q, θ) = y → ∃ θ' ∈ Icc 0 π,
      y' = S.cap (q, θ') ∧ turn S (S.cap (q, θ')) = f q * turn S y) ∧
        (y ∉ S.cap '' (Q ×ˢ Icc 0 π) → y' = y) := fun y => by
    by_cases hy : y ∈ S.cap '' (Q ×ˢ Icc 0 π)
    · obtain ⟨⟨q, θ⟩, ⟨hq, hθ⟩, rfl⟩ := hy
      obtain ⟨θ', hθ', h1⟩ := exists_turn_cap_eq S hQ hb hq (z := f q * turn S (S.cap (q, θ))) (by
        rw [norm_mul, hn, norm_turn, one_mul])
      refine ⟨S.cap (q, θ'), fun q₁ hq₁ θ₁ hθ₁ e => ?_, fun h => absurd ⟨_, ⟨hq, hθ⟩, rfl⟩ h⟩
      obtain rfl := eq_of_cap_eq S hQ hb hq₁ hq hθ₁ hθ e
      exact ⟨θ', hθ', rfl, h1⟩
    · exact ⟨y, fun q hq θ hθ e => absurd ⟨_, ⟨hq, hθ⟩, e⟩ hy, fun _ => rfl⟩
  choose Ψ hΨ hΨ' using hex
  exact ⟨Ψ, fun q hq θ hθ => hΨ _ q hq θ hθ rfl, hΨ'⟩

end Rotation

section Twist

variable {S : Seam B E E' h} {k : S.Y → ℝ} {F : S.Y → ℂ} {δ : ℝ} {a b : Surface.standard g → ℂ}
  {c : ℝ → Surface.standard g}

/-- The points over `Q` are outside the side. -/
theorem IsSide.height_cap (H : IsSide S k F δ) (hQ : ∀ q ∈ Q, h (E.kB q) = E'.kB q)
    (hb : Q ⊆ d.body) {q : Surface.standard g} (hq : q ∈ Q) {θ : ℝ} (hθ : θ ∈ Icc 0 π) :
    k (S.cap (q, θ)) < 0 := by
  rcases cap_cases S hQ hq hθ with h1 | h1
  · exact h1 ▸ H.height_of_notMem _ fun ⟨m, _, e⟩ => S.jS_zero_ne _ _ e.symm
  · exact S.cap_of_mem h1 ▸ H.height_jB (hb hq) h1

/-- Outside the side the map and the angle lie in the same half of the circle. -/
theorem IsSide.mul_conj_mem_slitPlane (H : IsSide S k F δ) {y : S.Y} (hy : k y < 0) :
    F y * conj (turn S y) ∈ Complex.slitPlane := by
  obtain ⟨r, hr, h1, -⟩ := H.exists_rates y hy
  have hF := H.norm_eq_one y
  have hT := norm_turn S y
  rw [Complex.mem_slitPlane_iff]
  by_contra! h2
  have h3 : F y * conj (turn S y) = -1 :=
    (eq_neg_one_iff_im_eq_zero (by rw [norm_mul, Complex.norm_conj, hF, hT, one_mul])).2 ⟨h2.2,
      fun h3 => by rw [h3] at h2; norm_num at h2⟩
  have h4 : F y = -turn S y := by
    have h5 : turn S y * conj (turn S y) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hT]
      norm_num
    linear_combination turn S y * h3 - F y * h5
  have h5 : (turn S y).im = 0 := by
    rw [h4, Complex.neg_im] at h1
    nlinarith
  by_cases h6 : turn S y = 1
  · rw [(H.eq_one_iff y).2 h6, h6] at h4
    norm_num at h4
  · rw [(eq_neg_one_iff_im_eq_zero hT).2 ⟨h5, h6⟩, neg_neg, H.eq_one_iff] at h4
    exact h6 h4

/-- **The twist along the circles over a handle.**  It multiplies the map that turns outside the
side by the coordinate `b` of the handle, up to a map that is homotopic to a constant. -/
theorem IsSide.exists_twist (H : IsSide S k F δ) (hH : IsHandlePair Q a b c)
    (hQd : ∀ i w, d.disc i w ∉ Q) (hQ : ∀ q ∈ Q, h (E.kB q) = E'.kB q) :
    ∃ (Ψ : S.Y ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S.Y) (f : S.Y → ℝ), (∀ y, 0 ≤ k y → ∀ᶠ z in 𝓝 y, Ψ z = z) ∧
      (∀ y, spread S Q b (Ψ y) = spread S Q b y) ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧
        ∀ y, F (Ψ y) = F y * (spread S Q b y * exp (f y * I)) := by
  have hb : Q ⊆ d.body := fun q hq => d.mem_body.2 fun i u e => absurd (e ▸ hq) (hQd i u)
  obtain ⟨C, hCQ, hC, hC1⟩ := hH.exists_isCompact
  have hb1 : ∀ q ∉ C, b q = 1 := fun q hq => (hC1 q hq).2
  have hb2 : ∀ q ∉ C, conj (b q) = 1 := fun q hq => by rw [hb1 q hq, map_one]
  have hn : ∀ q, ‖conj (b q)‖ = 1 := fun q => by rw [Complex.norm_conj, hH.norm_right]
  have hm : ∀ q, b q * conj (b q) = 1 := fun q => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hH.norm_right]
    norm_num
  obtain ⟨Φ, hΦ⟩ := exists_isRotation hQ hb S hH.norm_right
  obtain ⟨Φ', hΦ'⟩ := exists_isRotation hQ hb S hn
  let Ψ : S.Y ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S.Y :=
    { toFun := Φ
      invFun := Φ'
      left_inv := hΦ.leftInverse hQ hb hΦ' fun q => (mul_comm _ _).trans (hm q)
      right_inv := hΦ'.leftInverse hQ hb hΦ hm
      contMDiff_toFun := hΦ.contMDiff hQ hb hC hCQ hb1 hH.isOpen hH.contMDiff_right hH.norm_right
      contMDiff_invFun := hΦ'.contMDiff hQ hb hC hCQ hb2 hH.isOpen
        (Complex.conjCLE.contDiff.contMDiff.comp hH.contMDiff_right) hn }
  let r : S.Y → ℝ := fun y => (F y * conj (turn S y)).arg
  have hr : ∀ y, k y < 0 → ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ r y := fun y hy =>
    (Manifold.contDiffAt_arg (H.mul_conj_mem_slitPlane hy)).contMDiffAt.comp y
      ((contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.contMDiffAt.comp y
        (H.contMDiff.contMDiffAt.prodMk_space (Complex.conjCLE.contDiff.contMDiff.contMDiffAt.comp y
          (contMDiffAt_turn S (H.mem_outer y hy)))))
  have hre : ∀ y, exp (r y * I) * turn S y = F y := fun y => by
    have h1 := Complex.norm_mul_exp_arg_mul_I (F y * conj (turn S y))
    rw [norm_mul, Complex.norm_conj, norm_turn, H.norm_eq_one, mul_one, Complex.ofReal_one,
      one_mul] at h1
    have h2 : turn S y * conj (turn S y) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_turn]
      norm_num
    simp only [r]
    rw [h1]
    linear_combination F y * h2
  refine ⟨Ψ, fun y => r (Φ y) - r y, fun y hy => ?_, fun y => ?_, fun y => ?_, fun y => ?_⟩
  · exact hΦ.eventually_eq_self hQ hb hC hCQ hb1 fun ⟨⟨q, θ⟩, ⟨hq, hθ⟩, e⟩ =>
      (e ▸ H.height_cap hQ hb (hCQ hq) hθ).not_ge hy
  · by_cases hy : y ∈ S.cap '' (Q ×ˢ Icc 0 π)
    · obtain ⟨⟨q, θ⟩, ⟨hq, hθ⟩, rfl⟩ := hy
      obtain ⟨θ', hθ', h1, -⟩ := hΦ.exists_eq q hq θ hθ
      change spread S Q b (Φ _) = _
      rw [h1, spread_cap S hQ hb hq hθ, spread_cap S hQ hb hq hθ']
    · exact congrArg (spread S Q b) (hΦ.eq_self y hy)
  · by_cases hy : y ∈ S.cap '' (C ×ˢ Icc 0 π)
    · obtain ⟨⟨q, θ⟩, ⟨hq, hθ⟩, rfl⟩ := hy
      obtain ⟨θ', hθ', h1, -⟩ := hΦ.exists_eq q (hCQ hq) θ hθ
      have h2 : k (Φ (S.cap (q, θ))) < 0 := by
        rw [h1]
        exact H.height_cap hQ hb (hCQ hq) hθ'
      exact ((hr _ h2).comp _ Ψ.contMDiff.contMDiffAt).sub (hr _ (H.height_cap hQ hb (hCQ hq) hθ))
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hΦ.eventually_eq_self hQ hb hC hCQ hb1 hy] with z hz
      rw [hz, sub_self]
  · by_cases hy : y ∈ S.cap '' (Q ×ˢ Icc 0 π)
    · obtain ⟨⟨q, θ⟩, ⟨hq, hθ⟩, rfl⟩ := hy
      obtain ⟨θ', hθ', h1, h2⟩ := hΦ.exists_eq q hq θ hθ
      change F (Φ _) = _ * (_ * exp ((r (Φ _) - r _ : ℝ) * I))
      rw [h1, ← hre, ← hre (S.cap (q, θ)), spread_cap S hQ hb hq hθ, h2, Complex.ofReal_sub,
        sub_mul, Complex.exp_sub]
      field_simp [Complex.exp_ne_zero]
    · change F (Φ y) = _ * (_ * exp ((r (Φ y) - r y : ℝ) * I))
      rw [hΦ.eq_self y hy, spread_of_notMem S hy, sub_self, Complex.ofReal_zero, zero_mul,
        Complex.exp_zero, mul_one, mul_one]

end Twist

end FurtherProofs.MonopoleKnot.Sides
