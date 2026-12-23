/-
The complexity of a map made constant on a side.
-/
import Canon.Bridge.Proofs.Manifold.EulerCharacteristic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Sides.Proofs.SwapConnected
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Sides.Proofs.SwapMap

/-!
# The complexity of a map made constant on a side

The fibre over `1` of a map that was made constant on a side consists of the level `-1` of the old
map away from the side and of a graph over a part of the edge.  So the Euler characteristics of the
two add up to that of the fibre.

## Main results

* `MonopoleKnot.Sides.IsSwapBand.complexity_eq`
-/

open Set Topology
open scoped Manifold ContDiff Real
open Canon Canon.Sutured

noncomputable section

namespace FurtherProofs.MonopoleKnot.Sides

open PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {h X κ : N → ℝ} {E : N → ℂ} {ρ : ℝ → ℝ} {δ η M : ℝ} {Φ : ℝ → N → N}
  {V : (x : N) → TangentSpace (𝓡 3) x}

/-- On the circle only `1` is real and positive. -/
private theorem eq_one_iff {z : ℂ} (hz : ‖z‖ = 1) : z = 1 ↔ 0 < z.re ∧ z.im = 0 := by
  refine ⟨fun h => by simp [h], fun ⟨h0, h1⟩ => Complex.ext ?_ h1⟩
  have h2 : z.re * z.re + z.im * z.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz, one_pow]
  rw [Complex.one_re]
  nlinarith

namespace IsSwapBand

/-- The level `-1` of the map crosses the levels of the height in the band. -/
private theorem exists_rates (B : IsSwapBand h X E ρ δ η M Φ V) {x : N} (hx : |h x| ≤ δ)
    (hE : E x = -1) (a b : ℝ) : ∃ v : EuclideanSpace ℝ (Fin 3),
      rateAlong (fun _ => v) h x = a ∧ turnRate (fun _ => v) E x = b := by
  obtain ⟨v, hv, hv'⟩ := B.exists_turn x hx
  let w : EuclideanSpace ℝ (Fin 3) := V x
  let r := (b - turnRate (fun _ => a • w) E x) / turnRate (fun _ => v) E x
  refine ⟨a • w + r • v, ?_, ?_⟩
  · refine (rateAlong_add_smul_right (fun _ => a • w) (fun _ => v) (fun _ => r) h x).trans ?_
    rw [hv', hE, Complex.neg_im, Complex.one_im, neg_zero, mul_zero, add_zero]
    refine (map_smul (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x) a (V x)).trans ?_
    rw [B.speed x hx]
    exact mul_one a
  · refine (turnRate_add_smul (fun _ => a • w) (fun _ => v) (fun _ => r) E x).trans ?_
    rw [div_mul_cancel₀ _ hv.ne', add_sub_cancel]

/-- Away from the side the new map turns like the old one. -/
private theorem turnRate_swapped (B : IsSwapBand h X E ρ δ η M Φ V) (H : TurnsOutside h E)
    (hκ : ∀ x, |h x| ≤ δ → (∀ᶠ y in 𝓝 x, κ y = 1) ∨ ∀ᶠ y in 𝓝 x, κ y = -1) {x : N}
    (hx : h x ≤ -δ) (v : EuclideanSpace ℝ (Fin 3)) :
    turnRate (fun _ => v) (swapped h X E ρ κ) x = turnRate (fun _ => v) E x := by
  have hh := H.isCompactSide.contMDiff
  obtain ⟨s, -, hs⟩ := B.exists_eventually_eq hh.continuous hκ (x := x) (by linarith [B.pos])
  have hρ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => ρ (h x) := B.contDiff.contMDiff.comp hh
  have hX : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => π * s - X x :=
    contMDiff_const.sub B.contMDiff_angle
  have hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => ρ (h x) * (π * s - X x) := hρ.mul hX
  have h1 : deriv ρ (h x) = 0 := IsLocalMin.deriv_eq_zero (.of_forall fun s => by
    rw [B.eq_zero _ hx]
    exact (B.mem_Icc s).1)
  rw [turnRate_congr hs, turnRate_mul (H.contMDiff.neg.mdifferentiableAt (by simp))
    ((IsCircleMap.exp hg).contMDiff.mdifferentiableAt (by simp)) (by rw [norm_neg, H.norm_eq_one])
    (Complex.norm_exp_ofReal_mul_I _), turnRate_neg, turnRate_exp (hg.mdifferentiableAt (by simp)),
    rateAlong_mul _ (hρ.mdifferentiableAt (by simp)) (hX.mdifferentiableAt (by simp)),
    rateAlong_real_comp _ (B.contDiff.differentiable (by simp) _) (hh.mdifferentiableAt (by simp)),
    h1, B.eq_zero _ hx]
  ring

/-- **The complexity of the new map.** -/
theorem complexity_eq [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]
    (B : IsSwapBand h X E ρ δ η M Φ V) (H : TurnsOutside h E) (hN : IsOrientableManifold 3 N)
    (hκ : ∀ x, |h x| ≤ δ → (∀ᶠ y in 𝓝 x, κ y = 1) ∨ ∀ᶠ y in 𝓝 x, κ y = -1) :
    complexity (swapped h X E ρ κ) =
      -AlgebraicTopology.eulerCharacteristic {x | h x ≤ -δ ∧ E x = -1} -
        AlgebraicTopology.eulerCharacteristic {x | h x = 0 ∧ κ x * X x ≤ 0} := by
  have hh := H.isCompactSide.contMDiff
  obtain ⟨θ, hθ, L, hθκ⟩ := B.exists_signedAngle H hκ
  obtain ⟨e, -⟩ := B.exists_homeomorph_edge H hκ
  have hlow := fun x hx => B.swapped_eq_one_iff_of_le (κ := κ) (x := x) hx
  have hturn := fun x hx => B.turnRate_swapped H hκ (x := x) hx
  obtain ⟨hF, -⟩ := B.isCircleMap H hκ
  generalize swapped h X E ρ κ = F at *
  let k : N → ℝ := fun x => -δ - h x
  have hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k := contMDiff_const.sub hh
  have him : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => (F x).im :=
    Complex.imCLM.contDiff.contMDiff.comp hF.contMDiff
  have hd : ∀ {f : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → ∀ x,
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x := fun hf x => hf.mdifferentiableAt (by simp)
  have hO : IsOpen {x | 0 < (F x).re} :=
    isOpen_lt continuous_const (Complex.continuous_re.comp hF.contMDiff.continuous)
  have hrate : ∀ x, h x ≤ -δ → E x = -1 → ∀ v : EuclideanSpace ℝ (Fin 3),
      rateAlong (fun _ => v) (fun y => (F y).im) x = turnRate (fun _ => v) E x :=
    fun x hx hE v => by
      rw [← hturn x hx v, turnRate, (hlow x hx).2 hE]
      simp
  have hcross : ∀ x, h x = -δ → E x = -1 → ∀ a b : ℝ, ∃ v : EuclideanSpace ℝ (Fin 3),
      rateAlong (fun _ => v) k x = a ∧ rateAlong (fun _ => v) (fun y => (F y).im) x = b :=
    fun x hx hE a b => by
      obtain ⟨v, hv, hv'⟩ := B.exists_rates (by rw [hx, abs_neg, abs_of_pos B.pos]) hE (-a) b
      refine ⟨v, ?_, (hrate x hx.le hE v).trans hv'⟩
      rw [rateAlong_real_comp (f := fun t => -δ - t) _ (by fun_prop) (hd hh x), hv]
      simp
  have hside : Chartwise.IsCompactSide k := by
    refine ⟨hk, fun x hx h0 => ?_, (isClosed_le continuous_const hk.continuous).isCompact⟩
    have h1 : rateAlong (fun _ => V x) h x = 1 :=
      B.speed x (by rw [← sub_eq_zero.1 hx, abs_neg, abs_of_pos B.pos])
    have h2 := rateAlong_real_comp (f := fun t => -δ - t) (fun _ => V x) (by fun_prop) (hd hh x)
    rw [h1, show rateAlong (fun _ => V x) (fun y => -δ - h y) x = 0 from
      DFunLike.congr_fun h0 (V x)] at h2
    simp at h2
  obtain ⟨-, a, ha, -⟩ := exists_hasEulerChar_levelPart hN hside him hO
    (L := {x | h x ≤ -δ ∧ E x = -1})
    (ext fun x => ⟨fun hx => have h1 := (eq_one_iff (hF.norm_eq_one x)).1 ((hlow x hx.1).2 hx.2)
      ⟨h1.1, sub_nonneg.2 hx.1, h1.2⟩, fun hx => have h1 := sub_nonneg.1 hx.2.1
      ⟨h1, (hlow x h1).1 ((eq_one_iff (hF.norm_eq_one x)).2 ⟨hx.1, hx.2.2⟩)⟩⟩)
    ((isClosed_le hh.continuous continuous_const).inter
      (isClosed_eq H.contMDiff.continuous continuous_const)).isCompact
    (fun x hx h0 => by
      obtain ⟨v, hv, -⟩ := H.exists_turn x (by linarith [hx.1, B.pos])
      rw [← hrate x hx.1 hx.2, rateAlong, h0] at hv
      exact hv.false)
    (fun x hx h0 => (surjective_mfderiv_pair_iff (hd him x) (hd hk x)).2 fun s t =>
      (hcross x (by linarith) hx.2 t s).imp fun _ => And.symm)
  obtain ⟨b, -, hb, -⟩ := exists_hasEulerChar_edgeSplit hN H.isCompactSide hθ fun x hx h0 =>
    L.transverse x (by simp [hx, B.pos.le]) (by simp [h0, B.gap_pos.le])
  have hb₁ : HasEulerChar {x | h x = 0 ∧ κ x * X x ≤ 0} b :=
    hb.of_homeomorph (Homeomorph.setCongr (ext fun x => and_congr_right fun hx => by
      rw [mem_ofPred_eq, (hθκ x (by simp [show h x = 0 from hx, B.pos.le])).self_of_nhds]))
  have hsplit : IsLevelSplit {x | F x = 1} {x | -δ ≤ h x ∧ F x = 1} {x | h x ≤ -δ ∧ E x = -1}
      {x | 0 < (F x).re} (fun x => (F x).im) k := {
    isOpen := hO
    contMDiff_fst := him
    contMDiff_snd := hk
    isCompact := (isClosed_eq hF.contMDiff.continuous continuous_const).isCompact
    isClosed_left := (isClosed_le continuous_const hh.continuous).inter
      (isClosed_eq hF.contMDiff.continuous continuous_const)
    isClosed_right := (isClosed_le hh.continuous continuous_const).inter
      (isClosed_eq H.contMDiff.continuous continuous_const)
    union_eq := ext fun x => ⟨fun hx => hx.elim And.right fun h1 => (hlow x h1.1).2 h1.2,
      fun hx => (le_total (-δ) (h x)).imp (fun h1 => ⟨h1, hx⟩) fun h1 => ⟨h1, (hlow x h1).1 hx⟩⟩
    inter_subset := fun x hx => by simp [hx.1.2]
    mem_iff := fun x hx => (eq_one_iff (hF.norm_eq_one x)).trans (and_iff_right hx)
    left_iff := fun x _ hx => (and_iff_left hx).trans sub_nonpos.symm
    right_iff := fun x _ hx => ⟨fun h1 => sub_nonneg.2 h1.1,
      fun h1 => ⟨sub_nonneg.1 h1, (hlow x (sub_nonneg.1 h1)).1 hx⟩⟩
    transverse := fun x hx => (surjective_mfderiv_pair_iff (hd hk x) (hd him x)).2
      (hcross x (le_antisymm hx.2.1 hx.1.1) hx.2.2) }
  simp only [complexity, AlgebraicTopology.eulerCharacteristic_eq_other]
  rw [(hsplit.hasEulerChar (hb₁.of_homeomorph e.symm) ha).eulerCharacteristic_eq,
    ha.eulerCharacteristic_eq, hb₁.eulerCharacteristic_eq]
  ring

end IsSwapBand

end FurtherProofs.MonopoleKnot.Sides
