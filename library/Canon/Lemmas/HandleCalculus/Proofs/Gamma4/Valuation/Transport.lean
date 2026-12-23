/-
Values are carried along steady paths of balls.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.CutChange
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.Steady
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.Cuts.Right
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.Cuts.Star

/-!
# Transport of values

Along a steady path of balls a value is carried to a value with as many cuts: the top cut is
shrunk into the band where the ball is vertical, carried along by an isotopy which there moves
all heights alike, and the two sides follow.

## Main results

* `HandleCalculus.Gamma4.IsValueN.transport`: along a steady path.
* `HandleCalculus.Gamma4.IsGlue.transport`: glued values along moving cuts.
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4

open Canon.Alexander (cylinder cutBox)

variable {A : Finset ℝ} {B B₁ B₂ : Set (ℂ × ℝ)}

/-- The two balls of the sides of a cut are admissible along with the ball. -/
theorem Cut.Sides.isAdmissible {c : Cut} {κ : ℝ} {P Q : Set (ℂ × ℝ)}
    (h : c.Sides B B₁ B₂ κ P Q) (hc : c.IsAt A) (hs : IsStraight A B) (ha : IsAdmissible A B) :
    IsAdmissible A B₁ ∧ IsAdmissible A B₂ :=
  ⟨h.flip.divides.isAdmissible_right hc.flip hs ha, h.divides.isAdmissible_right hc hs ha⟩

/-- Transport holds for values with a given number of cuts. -/
def CanTransport (A : Finset ℝ) (n : ℕ) : Prop :=
  ∀ Φ : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), IsDiffeoPath Φ → IsSteady A Φ →
    IsValueN A n (Φ 0 '' unitBall) (Φ 0) → IsValueN A n (Φ 1 '' unitBall) (Φ 1)

/-- Glued values move along with a moving cut. -/
theorem glue_of_moving {n₁ n₂ : ℕ} (ih₁ : CanTransport A n₁) (ih₂ : CanTransport A n₂)
    {φ φ₁ φ₂ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} {c : Cut} (hv₁ : IsValueN A n₁ B₁ φ₁)
    (hv₂ : IsValueN A n₂ B₂ φ₂) (hg : IsGlue c B B₁ B₂ φ₁ φ₂ φ)
    {K : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} (hK : IsDiffeoPath K) (hK0 : ∀ p, K 0 p = p)
    (hst : IsSteady A fun t => φ.trans (K t)) {d : ℝ → Cut} (hd : ∀ t, (d t).IsAt A) {s₀ : ℝ}
    (hs₀ : 0 < s₀) (hs : ∀ t, s₀ ≤ |(d t).scale|) {κ : ℝ} (hκ : 0 < κ)
    (hcore : ∀ t, ∀ p ∈ Cut.core κ, K t (c.map p) = (d t).map p) {P Q : ℝ → Set (ℂ × ℝ)}
    (hsides : ∀ t ∈ Icc (0 : ℝ) 1,
      (d t).Sides (K t '' B) (K t '' B₁) (K t '' B₂) κ (P t) (Q t)) :
    IsValueN A n₁ (K 1 '' B₁) (φ₁.trans (K 1)) ∧ IsValueN A n₂ (K 1 '' B₂) (φ₂.trans (K 1)) ∧
      IsGlue (d 1) (K 1 '' B) (K 1 '' B₁) (K 1 '' B₂) (φ₁.trans (K 1)) (φ₂.trans (K 1))
        (φ.trans (K 1)) := by
  have himg : ∀ t, φ.trans (K t) '' unitBall = K t '' B := fun t => by rw [image_trans, hg.1]
  obtain ⟨hadm, w, hw, hwB⟩ := hst
  simp only [himg] at hadm hwB
  have key : ∀ {B' : Set (ℂ × ℝ)} {ψ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} {n : ℕ}, CanTransport A n →
      IsValueN A n B' ψ → (∀ t ∈ Icc (0 : ℝ) 1, IsAdmissible A (K t '' B')) →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ a ∈ A, ∀ (x : ℂ) (z : ℝ), |z - a| ≤ min w (s₀ / 2) →
        ((x, z) ∈ frontier (K t '' B') ↔ (x, a) ∈ frontier (K t '' B'))) →
      IsValueN A n (K 1 '' B') (ψ.trans (K 1)) := by
    intro B' ψ n ih hv ha hw'
    have e : ∀ t, ψ.trans (K t) '' unitBall = K t '' B' := fun t => by
      rw [image_trans, hv.image_eq]
    have h0 : MarkingEquiv ψ (ψ.trans (K 0)) := .of_eqOn fun p _ => (hK0 _).symm
    have := ih (fun t => ψ.trans (K t)) (hK.const_trans ψ)
      ⟨fun t ht => by rw [e]; exact ha t ht, min w (s₀ / 2), lt_min hw (by linarith),
        fun t ht => by rw [e]; exact hw' t ht⟩
      (by rw [e, show K 0 '' B' = B' by rw [funext hK0, image_id']]; exact hv.congr h0)
    rwa [e] at this
  have hmin : ∀ t (z a : ℝ), |z - a| ≤ min w (s₀ / 2) →
      |z - a| ≤ min w (|(d t).scale| / 2) := fun t z a hz =>
    hz.trans (min_le_min le_rfl (by linarith [hs t]))
  have hadm' : ∀ t ∈ Icc (0 : ℝ) 1, IsAdmissible A (K t '' B₁) ∧ IsAdmissible A (K t '' B₂) :=
    fun t ht => (hsides t ht).isAdmissible (hd t) ⟨w, hw, hwB t ht⟩ (hadm t ht)
  refine ⟨key ih₁ hv₁ (fun t ht => (hadm' t ht).1) fun t ht a ha x z hz => ?_,
    key ih₂ hv₂ (fun t ht => (hadm' t ht).2) fun t ht a ha x z hz => ?_,
    hg.map (K 1) hκ (hcore 1)⟩
  · refine (hsides t ht).flip.straight_width (hd t).flip (hwB t ht) ha ?_
    simpa [Cut.flip] using hmin t z a hz
  · exact (hsides t ht).straight_width (hd t) (hwB t ht) ha (hmin t z a hz)

/-- **Transport of values** along steady paths. -/
theorem IsValueN.transport {n : ℕ} {Φ : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} (hΦ : IsDiffeoPath Φ)
    (hst : IsSteady A Φ) (h : IsValueN A n (Φ 0 '' unitBall) (Φ 0)) :
    IsValueN A n (Φ 1 '' unitBall) (Φ 1) := by
  induction n using Nat.strong_induction_on generalizing Φ with
  | _ n ih =>
  obtain ⟨E, hE, hE0, hEB, δ, hδ, hEband⟩ := exists_steady_isotopy hΦ hst
  set B₀ := Φ 0 '' unitBall with hB₀
  have hfr : ∀ t ∈ Icc (0 : ℝ) 1, frontier (Φ t '' unitBall) = E t '' frontier B₀ := fun t ht => by
    rw [← hEB t ht]
    exact ((E t).toHomeomorph.image_frontier B₀).symm
  rcases h.cases_glue with ⟨rfl, hs, hdisj⟩ | ⟨c, B₁, B₂, φ₁, φ₂, n₁, n₂, hc, hd, h₁, h₂, hn, hg⟩
  · -- no circles: every ball of the path is star-like
    have hdisjt : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a ∈ A,
        Disjoint (frontier (Φ t '' unitBall)) (Prod.snd ⁻¹' {a}) := by
      intro t ht a ha
      rw [hfr t ht]
      refine disjoint_left.2 ?_
      rintro _ ⟨y, hy, rfl⟩ hya
      have hya' : (E t y).2 = a := hya
      have e := (hEband a ha t (E t y).1 a (by simp [hδ.le])).2
      rw [show ((E t y).1, a) = E t y from Prod.ext rfl hya'.symm, (E t).symm_apply_apply] at e
      exact disjoint_left.1 (hdisj a ha) hy (by rw [e]; rfl)
    refine .star ?_ (hdisjt 1 ⟨zero_le_one, le_rfl⟩)
    exact hs.transport hΦ (fun t ht => isStar_of_disjoint_levels (isBall_image (Φ t))
      (hst.1 t ht) (hdisjt t ht)) (.refl _)
  subst hn
  obtain ⟨κ, P, Q, hsd⟩ := hd.exists_sides
  have hs0 : 0 < |c.scale| := abs_pos.2 c.scale_ne_zero
  -- the cut is shrunk into the band
  set l := min 1 (δ / (5 * |c.scale|))
  have hl : 0 < l := lt_min one_pos (div_pos hδ (by positivity))
  obtain ⟨K, σ, hσ, κ', hK, hK0, hKB, hσl, hσ1, hκ', hKc, hKs⟩ :=
    hsd.exists_shrink_path hl (min_le_left _ _)
  have hst0 : IsSteady A fun t => (Φ 0).trans (K t) := by
    obtain ⟨hadm, w, hw, hwB⟩ := hst
    refine ⟨fun t _ => ?_, w, hw, fun t _ => ?_⟩ <;> rw [image_trans, hKB]
    exacts [hadm 0 ⟨le_rfl, zero_le_one⟩, hwB 0 ⟨le_rfl, zero_le_one⟩]
  obtain ⟨h₁', h₂', hg'⟩ := glue_of_moving
    (fun Ψ h1 h2 h3 => ih n₁ (by omega) h1 h2 h3) (fun Ψ h1 h2 h3 => ih n₂ (by omega) h1 h2 h3)
    h₁ h₂ hg hK hK0 hst0 (d := fun t => c.shrink (hσ t))
    (fun t => hc.shrink (hσ t) (hσl t).2) (s₀ := l * |c.scale|) (by positivity) (fun t => by
      show _ ≤ |σ t * c.scale|
      rw [abs_mul, abs_of_pos (hσ t)]
      exact mul_le_mul_of_nonneg_right (hσl t).1 hs0.le) hκ' hKc (fun t _ => by
      rw [hKB t]; exact hKs t)
  rw [hKB 1] at hg'
  set c₁ := c.shrink (hσ 1) with hc₁
  have hsd₁ := hKs 1
  have hsmall : 5 * |c₁.scale| ≤ δ := by
    show 5 * |σ 1 * c.scale| ≤ δ
    rw [hσ1, abs_mul, abs_of_pos hl]
    calc 5 * (l * |c.scale|) ≤ 5 * (δ / (5 * |c.scale|) * |c.scale|) := by
          gcongr; exact min_le_right _ _
      _ = δ := by field_simp
  -- the sections of the isotopy at the level of the cut
  set a := c.height
  have ha : a ∈ A := hc.1
  have hband : ∀ t (x : ℂ) z, |z - a| ≤ δ → E t (x, z) = ((E t (x, a)).1, z) :=
    fun t x z hz => (hEband a ha t x z hz).1
  have hbandi : ∀ t (x : ℂ) z, |z - a| ≤ δ → (E t).symm (x, z) = (((E t).symm (x, a)).1, z) :=
    fun t x z hz => (hEband a ha t x z hz).2
  let q : ℝ → ℂ ≃ₘ[ℝ] ℂ := fun t =>
    { toFun := fun x => (E t (x, a)).1
      invFun := fun x => ((E t).symm (x, a)).1
      left_inv := fun x => by
        have e := hband t x a (by simp [hδ.le])
        show ((E t).symm ((E t (x, a)).1, a)).1 = x
        rw [← e, (E t).symm_apply_apply]
      right_inv := fun x => by
        have e := hbandi t x a (by simp [hδ.le])
        show (E t (((E t).symm (x, a)).1, a)).1 = x
        rw [← e, (E t).apply_symm_apply]
      contMDiff_toFun := (contDiff_fst.comp ((E t).contDiff.comp
        (contDiff_id.prodMk contDiff_const))).contMDiff
      contMDiff_invFun := (contDiff_fst.comp ((E t).symm.contDiff.comp
        (contDiff_id.prodMk contDiff_const))).contMDiff }
  have hEpos : ∀ t, IsPositive (E t) := fun t => IsPositive.of_path hE (s := 0) (by
    rw [show E 0 = Diffeomorph.refl 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) ∞ from Diffeomorph.ext hE0]
    exact .refl) t
  have hqpos : ∀ t x, 0 < LinearMap.det ((fderiv ℝ (q t) x : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) := by
    intro t x
    refine det_slice_pos (hEpos t) ((q t).contDiff.differentiable (by simp)) (a := a) ?_
    filter_upwards [(Continuous.continuousAt (by fun_prop :
      Continuous fun p : ℂ × ℝ => |p.2 - a|)).eventually_lt continuousAt_const
        (show |(x, a).2 - a| < δ by simpa using hδ)] with p hp
    exact hband t p.1 p.2 hp.le
  let d : ℝ → Cut := fun t =>
    { chart := c₁.chart.trans (q t)
      height := a
      scale := c₁.scale
      scale_ne_zero := c₁.scale_ne_zero
      positive := fun x => by
        rw [Diffeomorph.coe_trans, fderiv_comp x ((q t).contDiff.differentiable (by simp) _)
          (c₁.chart.contDiff.differentiable (by simp) _), ContinuousLinearMap.toLinearMap_comp,
          LinearMap.det_comp, mul_assoc]
        exact mul_pos (hqpos t _) (c₁.positive x) }
  have hinband : ∀ p : ℂ × ℝ, p.2 ∈ Icc (-5) 5 → |(c₁.map p).2 - a| ≤ δ := fun p hp => by
    show |a + c₁.scale * p.2 - a| ≤ δ
    rw [add_sub_cancel_left, abs_mul]
    exact (mul_le_mul_of_nonneg_left (abs_le.2 hp) (abs_nonneg _)).trans (by linarith [hsmall])
  have hEmap : ∀ t, ∀ p : ℂ × ℝ, p.2 ∈ Icc (-5) 5 → E t (c₁.map p) = (d t).map p :=
    fun t p hp => hband t (c₁.chart p.1) _ (hinband p hp)
  have hEcore : ∀ t, ∀ p ∈ Cut.core κ', E t (c₁.map p) = (d t).map p := fun t p hp =>
    hEmap t p ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
  have hEsides : ∀ t ∈ Icc (0 : ℝ) 1, (d t).Sides (E t '' B₀) (E t '' (K 1 '' B₁))
      (E t '' (K 1 '' B₂)) κ' (E t '' (K 1 '' P)) (E t '' (K 1 '' Q)) := fun t _ => by
    refine hsd₁.map (E t) hκ' (hEcore t) ?_
    have e : ∀ S : Set (ℂ × ℝ), S ⊆ cutBox κ' → (d t).map '' S = E t '' (c₁.map '' S) :=
      fun S hS => by
        rw [image_image]
        exact image_congr fun p hp => (hEmap t p (hS hp).2).symm
    show frontier (E t '' B₀) ∩ (d t).map '' cutBox κ' = (d t).map '' cylinder (Icc (-5) 5)
    rw [e _ Subset.rfl, e _ (cylinder_subset_cutBox hκ'.le Subset.rfl),
      show frontier (E t '' B₀) = E t '' frontier B₀ from
        ((E t).toHomeomorph.image_frontier B₀).symm, ← image_inter (EquivLike.injective (E t))]
    exact congrArg _ hsd₁.frontier_inter_box
  have hstE : IsSteady A fun t => ((Φ 0).trans (K 1)).trans (E t) := by
    obtain ⟨hadm, w, hw, hwB⟩ := hst
    refine ⟨fun t ht => ?_, w, hw, fun t ht => ?_⟩ <;> rw [image_trans, image_trans, hKB, hEB t ht]
    exacts [hadm t ht, hwB t ht]
  obtain ⟨h₁'', h₂'', hg''⟩ := glue_of_moving
    (fun Ψ h1 h2 h3 => ih n₁ (by omega) h1 h2 h3) (fun Ψ h1 h2 h3 => ih n₂ (by omega) h1 h2 h3)
    h₁' h₂' hg' hE hE0 hstE (d := d) (fun t => ⟨ha, (hc.shrink (hσ 1) (hσl 1).2).2⟩)
    (s₀ := |c₁.scale|) (abs_pos.2 c₁.scale_ne_zero) (fun t => le_rfl) hκ' hEcore hEsides
  rw [hEB 1 ⟨zero_le_one, le_rfl⟩] at hg''
  have hfin : IsValueN A (n₁ + n₂ + 1) (Φ 1 '' unitBall) (((Φ 0).trans (K 1)).trans (E 1)) := by
    refine hg''.isValueN (c := d 1) ⟨ha, (hc.shrink (hσ 1) (hσl 1).2).2⟩ ?_ h₁'' h₂''
    have := (hEsides 1 ⟨zero_le_one, le_rfl⟩).divides
    rwa [hEB 1 ⟨zero_le_one, le_rfl⟩] at this
  refine hfin.congr ?_
  refine markingEquiv_of_paths ((hE.const_trans _)) hΦ (fun t ht => ?_) ?_
  · rw [image_trans, image_trans, hKB, hEB t ht]
  · refine MarkingEquiv.trans (.of_eqOn fun p _ => hE0 _) (MarkingEquiv.symm ?_)
    have hp : MarkingEquiv ((Φ 0).trans (K 0)) ((Φ 0).trans (K 1)) :=
      .of_path (hK.const_trans (Φ 0)) fun t _ => by
        rw [image_trans, image_trans, ← hB₀, hKB, hKB]
    exact (MarkingEquiv.of_eqOn fun p _ => (hK0 _).symm).trans hp

end HandleCalculus.Gamma4

end
