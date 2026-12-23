/-
Profiles with straight ends, continued by strands at both ends.
-/
import Canon.Lemmas.FurtherNotions.Models.Shapes.CurveFamilies
import Canon.Models.StatementNotions.Shapes.Constructor
import Canon.Models.StatementNotions.Shapes.Stack

/-!
# Stretched profiles

A profile whose curves are straight near both spheres may be moved inwards or scaled, with its ends
continued by constant strands: a diffeomorphism of the radius stretches it.

## Main results

* `Lasagna.Shape.map_radial_strands`: constant strands keep constant.
* `Lasagna.Shape.IsProfile.exists_continued`: the profile continued at both ends.
-/

open scoped Manifold ContDiff Topology
open Metric Set

noncomputable section

namespace Lasagna.Shape

variable {m : ℕ} {k l : (Fin m → ℕ) × (Fin m → ℕ)}

/-- The differential of a change of the radius. -/
theorem fderiv_radial {g : ℝ → ℝ} (hg : Differentiable ℝ g) (p v : ℝ × ℂ) :
    fderiv ℝ (fun p : ℝ × ℂ => (g p.1, p.2)) p v = (deriv g p.1 * v.1, v.2) := by
  have h1 : HasFDerivAt (fun p : ℝ × ℂ => g p.1)
      (deriv g p.1 • ContinuousLinearMap.fst ℝ ℝ ℂ) p :=
    (hg p.1).hasDerivAt.comp_hasFDerivAt p hasFDerivAt_fst
  rw [(h1.prodMk hasFDerivAt_snd).fderiv]
  rfl

/-- **Constant strands stay constant** under a change of the radius. -/
theorem map_radial_strands {g : ℝ → ℝ} (hg : Differentiable ℝ g) (hg' : ∀ ρ, 0 < deriv g ρ)
    (J : Set ℝ) : map (fun _ p => (g p.1, p.2)) (strands k (constPath k) J) =
      strands k (constPath k) (g '' J) := by
  ext q
  rw [mem_strands_const]
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨a, ρ, hρ, s, hs, rfl⟩ := (mem_strands_const k).1 hq
    refine ⟨a, g ρ, mem_image_of_mem g hρ, deriv g ρ * s, mul_pos (hg' ρ) hs, ?_⟩
    dsimp only
    rw [fderiv_radial hg]
    simp [mul_assoc]
  · rintro ⟨a, _, ⟨ρ, hρ, rfl⟩, s, hs, rfl⟩
    refine ⟨_, (mem_strands_const k).2 ⟨a, ρ, hρ, s / deriv g ρ, div_pos hs (hg' ρ), rfl⟩, ?_⟩
    have := (hg' ρ).ne'
    dsimp only
    rw [fderiv_radial hg]
    simp only [Prod.smul_mk, smul_eq_mul, mul_one, smul_zero, Prod.mk.injEq, true_and, and_true]
    field_simp

/-- A change of the radius which stretches the ends and scales in between. -/
theorem exists_radial {a b c r : ℝ} (ha : 1 / 2 < a) (hab : a ≤ b) (hb : b < 1) (hc : 0 < c)
    (hrc : r ≤ c / 2) (hc1 : c ≤ 1) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ ρ, 0 < deriv g ρ) ∧ g (1 / 2) = r ∧ g 1 = 1 ∧
      ∀ ρ, a ≤ ρ → ρ ≤ b → g ρ = c * ρ ∧ deriv g ρ = c := by
  have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hs0 : ∀ x ≤ 0, deriv Real.smoothTransition x = 0 := fun x hx =>
    IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun y => by
      rw [Real.smoothTransition.zero_of_nonpos hx]
      exact Real.smoothTransition.nonneg y)
  have ha' : 0 < a - 1 / 2 := sub_pos.2 ha
  have hb' : 0 < 1 - b := sub_pos.2 hb
  let g : ℝ → ℝ := fun ρ => c * ρ - (c / 2 - r) * Real.smoothTransition ((a - ρ) / (a - 1 / 2)) +
    (1 - c) * Real.smoothTransition ((ρ - b) / (1 - b))
  have hd : ∀ ρ, HasDerivAt g (c + (c / 2 - r) / (a - 1 / 2) *
      deriv Real.smoothTransition ((a - ρ) / (a - 1 / 2)) +
        (1 - c) / (1 - b) * deriv Real.smoothTransition ((ρ - b) / (1 - b))) ρ := fun ρ => by
    have h1 := (hs.differentiable (by simp) ((a - ρ) / (a - 1 / 2))).hasDerivAt.comp ρ
      (((hasDerivAt_id ρ).const_sub a).div_const (a - 1 / 2))
    have h2 := (hs.differentiable (by simp) ((ρ - b) / (1 - b))).hasDerivAt.comp ρ
      (((hasDerivAt_id ρ).sub_const b).div_const (1 - b))
    refine ((((hasDerivAt_id ρ).const_mul c).sub (h1.const_mul (c / 2 - r))).add
      (h2.const_mul (1 - c))).congr_deriv ?_
    ring
  have hn : ∀ x, 0 ≤ deriv Real.smoothTransition x := fun x =>
    Real.smoothTransition.monotone.deriv_nonneg
  refine ⟨g, ?_, fun ρ => ?_, ?_, ?_, fun ρ h1 h2 => ⟨?_, ?_⟩⟩
  · exact ((contDiff_const.mul contDiff_id).sub (contDiff_const.mul
      (hs.comp ((contDiff_const.sub contDiff_id).div_const _)))).add (contDiff_const.mul
      (hs.comp ((contDiff_id.sub contDiff_const).div_const _)))
  · rw [(hd ρ).deriv]
    have h1 := mul_nonneg (div_nonneg (sub_nonneg.2 hrc) ha'.le) (hn ((a - ρ) / (a - 1 / 2)))
    have h2 := mul_nonneg (div_nonneg (sub_nonneg.2 hc1) hb'.le) (hn ((ρ - b) / (1 - b)))
    linarith
  · simp only [g]
    rw [div_self ha'.ne', Real.smoothTransition.one, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hb'.le)]
    ring
  · simp only [g]
    rw [div_self hb'.ne', Real.smoothTransition.one, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) ha'.le)]
    ring
  · simp only [g]
    rw [Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hb'.le), Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) ha'.le)]
    ring
  · rw [(hd ρ).deriv, hs0 _ (div_nonpos_of_nonpos_of_nonneg (by linarith) hb'.le),
      hs0 _ (div_nonpos_of_nonpos_of_nonneg (by linarith) ha'.le)]
    ring

/-- **A profile with straight ends continued** at both ends by constant strands, and scaled. -/
theorem IsProfile.exists_continued {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {κ : Type} [Fintype κ] {comp : κ → Fin m} {curve : κ → ℝ → ℝ × ℂ}
    (h : IsProfile (1 / 2) k l comp curve) {M : Shape m} {a b : ℝ} (ha : 1 / 2 < a) (hab : a ≤ b)
    (hb : b < 1) (hM : ∀ q ∈ M, q.2.1.1 ∈ Icc a b)
    (hS : ofCurves comp curve = strands k (constPath k) (Icc (1 / 2) a) ∪
      (M ∪ strands l (constPath l) (Icc b 1)))
    {c r : ℝ} (hr : 0 < r) (hrc : r ≤ c / 2) (hc1 : c ≤ 1) (T : Knot.Tube L) :
    ∃ E : Diagram (fun _ : Unit => cable T k) (cable T l),
      (∀ q, (E.ball ()).toFun q = r • q) ∧ E.surface.HasShape T
        (strands l (constPath l) (Icc c 1) ∪ (scale c (ofCurves comp curve) ∪
          strands k (constPath k) (Icc r (c / 2)))) := by
  have hc : 0 < c := by linarith
  obtain ⟨g, hg, hg', hgr, hg1, hgc⟩ := exists_radial (r := r) ha hab hb hc hrc hc1
  have hgd : Differentiable ℝ g := hg.differentiable (by simp)
  have hmono : StrictMono g := strictMono_of_deriv_pos hg'
  have hcd : ∀ α, Differentiable ℝ (curve α) := fun α => (h.contDiff α).differentiable (by simp)
  have hsm : ∀ α, ContDiff ℝ ∞ fun u => (g (curve α u).1, (curve α u).2) := fun α =>
    (hg.comp (h.contDiff α).fst).prodMk (h.contDiff α).snd
  have hd : ∀ α u, deriv (fun u => (g (curve α u).1, (curve α u).2)) u =
      (deriv g (curve α u).1 * (deriv (curve α) u).1, (deriv (curve α) u).2) := fun α u => by
    have h1 := (hcd α u).hasDerivAt
    exact (((hgd _).hasDerivAt.comp u h1.fst).prodMk h1.snd).deriv
  have hp : IsProfile r k l comp fun α u => (g (curve α u).1, (curve α u).2) := by
    refine ⟨hsm, fun α u hu => ?_, fun α u hu => ?_, fun α u hu h0 => ?_,
      fun α β u hu v hv hc he => ?_, fun α u hu => ?_, fun a => ?_, fun a => ?_⟩
    · obtain ⟨h1, h2⟩ := h.mem_Icc α u hu
      exact ⟨hgr ▸ hmono.monotone h1, hg1 ▸ hmono.monotone h2⟩
    · obtain ⟨h1, h2⟩ := h.mem_Ioo α u hu
      exact ⟨hgr ▸ hmono h1, hg1 ▸ hmono h2⟩
    · rw [hd] at h0 ⊢
      exact h.re_ne_zero α u hu ((mul_eq_zero.1 h0).resolve_left (hg' _).ne')
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 he
      exact h.injective α β u hu v hv hc (Prod.ext (hmono.injective h1) h2)
    · rw [hd]
      have hpos : ∀ s t x : ℝ, 0 < s * x → 0 < t → 0 < s * (t * x) := fun s t x h1 h2 => by
        rw [mul_left_comm]
        exact mul_pos h2 h1
      refine (h.exists_strand α u hu).imp ?_ ?_ <;> rintro ⟨a, h1, h2, h3⟩ <;>
        refine ⟨a, h1, ?_, hpos _ _ _ h3 (hg' _)⟩
      · rw [h2, hgr]
      · rw [h2, hg1]
    · obtain ⟨α, u, hu, h1, h2⟩ := h.exists_inner a
      exact ⟨α, u, hu, h1, by rw [h2, hgr]⟩
    · obtain ⟨α, u, hu, h1, h2⟩ := h.exists_outer a
      exact ⟨α, u, hu, h1, by rw [h2, hg1]⟩
  obtain ⟨E, hE, hE'⟩ := hp.exists_diagram T ⟨hr, by linarith⟩
  refine ⟨E, hE, ?_⟩
  convert hE' using 1
  have himg : ∀ x y, x ≤ y → g '' Icc x y = Icc (g x) (g y) := fun x y hxy =>
    hgd.continuous.continuousOn.image_Icc_of_monotoneOn hxy (hmono.monotone.monotoneOn _)
  have hMg : map (fun _ p => (g p.1, p.2)) M = scale c M := image_congr fun q hq => by
    obtain ⟨h1, h2⟩ := hgc _ (hM q hq).1 (hM q hq).2
    dsimp only
    rw [fderiv_radial hgd, h1, h2]
  have hu : ∀ S S' : Shape m, map (fun _ p => (g p.1, p.2)) (S ∪ S') =
      map (fun _ p => (g p.1, p.2)) S ∪ map (fun _ p => (g p.1, p.2)) S' := fun _ _ =>
    image_union _ _ _
  rw [← map_ofCurves (Φ := fun _ p => (g p.1, p.2))
    (fun _ => (hgd.comp differentiable_fst).prodMk differentiable_snd) hcd
    (fun α => (hsm α).differentiable (by simp)) (fun _ _ _ => rfl), hS, hu, hu,
    map_radial_strands hgd hg', map_radial_strands hgd hg', hMg, himg _ _ ha.le, himg _ _ hb.le,
    hgr, hg1, (hgc a le_rfl hab).1, (hgc b hab le_rfl).1, scale_union, scale_union,
    scale_strands_const k hc, scale_strands_const l hc,
    ← strands_Icc_union k (w := constPath k) hrc (show c / 2 ≤ c * a by nlinarith),
    ← strands_Icc_union l (w := constPath l) (show c * b ≤ c by nlinarith) hc1, mul_one,
    mul_one_div]
  ac_rfl

end Lasagna.Shape

end
