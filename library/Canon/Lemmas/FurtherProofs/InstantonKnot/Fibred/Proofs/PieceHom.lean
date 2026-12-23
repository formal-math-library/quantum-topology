/-
Homomorphisms from the fundamental group of the piece of the torus.
-/
import Canon.Lemmas.FundamentalGroup.CocycleHom
import Canon.Lemmas.FundamentalGroup.CutCocycle
import Canon.Lemmas.FundamentalGroup.HoledTorus
import Canon.Lemmas.FurtherProofs.InstantonKnot.Fibred.Proofs.ShellPoint

/-!
# The longitude of the piece of the torus is a commutator

The piece of the three-torus is a circle times a punctured torus, so for any two elements of a group
there is a homomorphism to the group with their commutator as value on the boundary of the punctured
torus.

## Main results

* `FurtherProofs.InstantonKnot.exists_hom_piece`
-/

open Set Topology Real unitInterval GaugeAnalysis.KnotClosure
open scoped Manifold ContDiff
open Path.Homotopic.Quotient renaming mk → qmk

noncomputable section

namespace FurtherProofs.InstantonKnot

attribute [local instance] finrank_real_complex_fact'

/-- **A homomorphism with a given commutator.** -/
theorem exists_hom_piece {H : Type*} [Group H] (a b : H) (w : Circle) (r : Ioo (1 : ℝ) 2) :
    ∃ ρ : FundamentalGroup piece (ShellPoint.inPiece (Circle.exp (-(π / 4)), w, r)) →* H,
      (∀ l : Path (ShellPoint.inPiece (Circle.exp (-(π / 4)), w, r))
          (ShellPoint.inPiece (Circle.exp (-(π / 4)), w, r)),
        (∀ t : I, l t = ShellPoint.inPiece (Circle.exp (-(π / 4) + 2 * π * t), w, r)) →
          ρ (FundamentalGroup.fromPath (qmk l)) = a * b * a⁻¹ * b⁻¹) ∧
      ∀ l : Path (ShellPoint.inPiece (Circle.exp (-(π / 4)), w, r))
          (ShellPoint.inPiece (Circle.exp (-(π / 4)), w, r)),
        (∀ t : I, ∃ w', l t = ShellPoint.inPiece (Circle.exp (-(π / 4)), w', r)) →
          ρ (FundamentalGroup.fromPath (qmk l)) = 1 := by
  have hc : ∀ k, Continuous fun y : piece => torusCoord k y.1 := fun k =>
    (contMDiff_torusCoord k).continuous.comp continuous_subtype_val
  have hπ : Circle.exp π ≠ 1 := fun h => by
    have h1 := congrArg (fun z : Circle => (z : ℂ).re) h
    norm_num [Circle.coe_exp] at h1
  set D : Set piece := {y | torusCoord 2 y.1 = 1} with hD
  set N : Set piece := {y | torusCoord 1 y.1 ≠ 1 ∧ torusCoord 2 y.1 ≠ Circle.exp π} with hN
  set m : piece → ℝ := fun y => 1 / 2 + Complex.arg (-(torusCoord 1 y.1 : ℂ)) / (2 * π) with hm
  obtain ⟨Φ, hΦ, hΦD, hΦN⟩ := VanKampen.exists_isCocycleOn_cut (D := D) (N := N)
    (isClosed_singleton.preimage (hc 2))
    ((isOpen_ne_fun (hc 1) continuous_const).inter (isOpen_ne_fun (hc 2) continuous_const))
    (fun y hy => ⟨fun h => y.2 ⟨(torusCoord 0 y.1, 0), ⟨trivial, by simp [core, squareLevel]⟩, by
      conv_rhs => rw [← torusPoint_torusCoord y.1, h, show torusCoord 2 y.1 = 1 from hy]
      simp [squareInTorus]⟩, fun h => hπ (h.symm.trans hy)⟩) (W := fun y => torusCoord 1 y.1)
    (hc 1).continuousOn (s := fun y => Complex.arg (torusCoord 2 y.1)) (m := m)
    (fun y hy => ((Complex.continuousAt_arg (Complex.mem_slitPlane_iff_arg.2
      ⟨fun h => hy.2 (by rw [← h, Circle.exp_arg]), Circle.coe_ne_zero _⟩)).comp
        (f := fun y : piece => (torusCoord 2 y.1 : ℂ))
        (continuous_subtype_val.comp (hc 2)).continuousAt).continuousWithinAt)
    (fun y _ => Circle.arg_eq_zero)
    (fun y hy => (continuousAt_const.add (((Complex.continuousAt_arg
      (Circle.neg_mem_slitPlane hy.1.1)).comp (f := fun y : piece => -(torusCoord 1 y.1 : ℂ))
        (continuous_subtype_val.comp (hc 1)).neg.continuousAt).div_const _)).continuousWithinAt)
    (fun y _ => by
      conv_lhs => rw [← Circle.straighten_one (torusCoord 1 y.1)]
      rw [Circle.straighten, hm]
      congr 1
      field_simp) a⁻¹ b
  -- the curve around the square
  let e : C(ℝ, piece) := ⟨fun t => ShellPoint.inPiece (Circle.exp t, w, r),
    ShellPoint.continuous_inPiece.comp (by fun_prop)⟩
  set U : ℝ → ℝ := fun t => (ShellPoint.square (Circle.exp t, w, r)).re
  set V : ℝ → ℝ := fun t => (ShellPoint.square (Circle.exp t, w, r)).im
  have hU1 : ∀ t, U t ∈ Ioo (-1 : ℝ) 1 := fun t =>
    abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 (ShellPoint.square_mem (Circle.exp t, w, r)).1)
  have hV1 : ∀ t, V t ∈ Ioo (-1 : ℝ) 1 := fun t =>
    abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 (ShellPoint.square_mem (Circle.exp t, w, r)).2.1)
  have hR : ∀ t, ∃ R : ℝ, 0 < R ∧ U t = R * Real.cos t ∧ V t = R * Real.sin t := fun t =>
    ⟨_, squareRadius_pos (inv_sq_mem r.2.1.le).1, (re_squarePoint _ _).trans (by
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]), (im_squarePoint _ _).trans (by
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im])⟩
  have hUc : Continuous U := Complex.continuous_re.comp (ShellPoint.continuous_square.comp
    (f := fun t : ℝ => ((Circle.exp t, w, r) : ShellPoint)) (by fun_prop))
  have h1 : ∀ t, torusCoord 1 (e t).1 = Circle.exp (π / 2 * U t) := fun t => torusCoord_one _ _ _
  have h2 : ∀ t, torusCoord 2 (e t).1 = Circle.exp (π * V t) := fun t => torusCoord_two _ _ _
  have hs : ∀ t, Complex.arg (torusCoord 2 (e t).1) = π * V t := fun t => by
    rw [h2, Circle.arg_exp] <;> nlinarith [pi_pos, (hV1 t).1, (hV1 t).2]
  have hs' : ∀ t, 0 < Complex.arg (torusCoord 2 (e t).1) ↔ 0 < Real.sin t := fun t => by
    obtain ⟨R, hR0, -, hV⟩ := hR t
    rw [hs, mul_pos_iff_of_pos_left pi_pos, hV, mul_pos_iff_of_pos_left hR0]
  have hmD : ∀ t, Real.sin t ≠ 0 → e t ∉ D := fun t ht h => by
    obtain ⟨R, hR0, -, hV⟩ := hR t
    have h3 := (hs t).symm.trans (Circle.arg_eq_zero.2 h)
    rw [hV] at h3
    exact mul_ne_zero pi_ne_zero (mul_ne_zero hR0.ne' ht) h3
  have hmN : ∀ t, Real.cos t ≠ 0 → e t ∈ N := fun t ht => by
    obtain ⟨R, hR0, hU, -⟩ := hR t
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h3 := Circle.arg_eq_zero.2 h
      rw [h1, Circle.arg_exp (by nlinarith [pi_pos, (hU1 t).1]) (by nlinarith [pi_pos, (hU1 t).2]),
        hU] at h3
      exact mul_ne_zero (by positivity) (mul_ne_zero hR0.ne' ht) h3
    · have h3 := hs t
      rw [h, Circle.arg_exp (by linarith [pi_pos]) le_rfl] at h3
      nlinarith [pi_pos, (hV1 t).2]
  have hm' : ∀ t, Real.cos t ≠ 0 → m (e t) = U t / 4 + if 0 < Real.cos t then 0 else 1 :=
    fun t ht => by
      obtain ⟨R, hR0, hU, -⟩ := hR t
      have hneg : ∀ x : ℝ, -(Circle.exp x : ℂ) = (Circle.exp (x + π) : ℂ) := fun x => by
        rw [Circle.exp_add, Circle.coe_mul, Circle.coe_exp π, Complex.exp_pi_mul_I, mul_neg_one]
      have hper : Circle.exp (π / 2 * U t + π) = Circle.exp (π / 2 * U t - π) :=
        Circle.exp_eq_exp.2 ⟨1, by push_cast; ring⟩
      simp only [hm, h1, hneg]
      split_ifs with h
      · have h3 : 0 < U t := hU ▸ mul_pos hR0 h
        rw [hper, Circle.arg_exp (by nlinarith [pi_pos]) (by nlinarith [pi_pos, (hU1 t).2])]
        field_simp
        ring
      · have h3 : U t < 0 := hU ▸ mul_neg_of_pos_of_neg hR0 (lt_of_le_of_ne (not_lt.1 h) ht)
        rw [Circle.arg_exp (by nlinarith [pi_pos, (hU1 t).1]) (by nlinarith [pi_pos])]
        field_simp
        ring
  -- the values on its quarters
  have hseg : ∀ {c d : ℝ} (_ : c ≤ d) (t : I), Path.segment c d t ∈ Icc c d := fun {c d} h t => by
    rw [Path.segment_apply, AffineMap.lineMap_apply_ring']
    exact ⟨by nlinarith [t.2.1], by nlinarith [t.2.2]⟩
  have hN' : ∀ {c d : ℝ}, c ≤ d → (∀ x ∈ Icc c d, Real.cos x ≠ 0) →
      Φ _ _ ((Path.segment c d).map e.continuous) =
        (if 0 < Real.sin c then b else 1)⁻¹ * if 0 < Real.sin d then b else 1 :=
    fun {c d} h hx => by
      rw [hΦN _ fun t => hmN _ (hx _ (hseg h t))]
      simp only [hs']
  have hD' : ∀ {c d : ℝ}, c ≤ d → (∀ x ∈ Icc c d, Real.sin x ≠ 0) → Real.cos c ≠ 0 →
      Real.cos d ≠ 0 → Φ _ _ ((Path.segment c d).map e.continuous) =
        a⁻¹ ^ ((if 0 < Real.cos c then 0 else 1) - if 0 < Real.cos d then 0 else 1 : ℤ) :=
    fun {c d} h hx hc hd => hΦD _ (fun t => U (Path.segment c d t) / 4) _
      (fun t => hmD _ (hx _ (hseg h t))) (by fun_prop)
      (fun t => (h1 _).trans (congrArg _ (by ring))) (hmN c hc) (hmN d hd) (by
        rw [hm' c hc, hm' d hd, Path.source, Path.target]
        push_cast
        ring)
  have q0 : ∀ {c d : ℝ}, c = -(π / 4) → d = π / 4 →
      Φ _ _ ((Path.segment c d).map e.continuous) = b := by
    rintro _ _ rfl rfl
    rw [hN' (by linarith [pi_pos]) fun x hx => (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [pi_pos, hx.1], by linarith [pi_pos, hx.2]⟩).ne', if_neg (not_lt.2 ?_),
      if_pos ?_, inv_one, one_mul]
    · exact Real.sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) (by linarith [pi_pos])
    · exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [pi_pos]) (by linarith [pi_pos])).le
  have q1 : ∀ {c d : ℝ}, c = π / 4 → d = 3 * π / 4 →
      Φ _ _ ((Path.segment c d).map e.continuous) = a := by
    rintro _ _ rfl rfl
    have h3 : 0 < Real.cos (π / 4) := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
    have h4 : Real.cos (3 * π / 4) < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt
      (by linarith [pi_pos]) (by linarith [pi_pos])
    rw [hD' (by linarith [pi_pos]) (fun x hx => (Real.sin_pos_of_pos_of_lt_pi
      (by linarith [pi_pos, hx.1]) (by linarith [pi_pos, hx.2])).ne') h3.ne' h4.ne, if_pos h3,
      if_neg h4.not_gt]
    simp
  have q2 : ∀ {c d : ℝ}, c = 3 * π / 4 → d = 5 * π / 4 →
      Φ _ _ ((Path.segment c d).map e.continuous) = b⁻¹ := by
    rintro _ _ rfl rfl
    rw [hN' (by linarith [pi_pos]) fun x hx => (Real.cos_neg_of_pi_div_two_lt_of_lt
      (by linarith [pi_pos, hx.1]) (by linarith [pi_pos, hx.2])).ne, if_pos ?_,
      if_neg (not_lt.2 ?_), mul_one]
    · rw [← Real.sin_sub_two_pi]
      exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [pi_pos]) (by linarith [pi_pos])).le
    · exact Real.sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) (by linarith [pi_pos])
  have q3 : ∀ {c d : ℝ}, c = 5 * π / 4 → d = 7 * π / 4 →
      Φ _ _ ((Path.segment c d).map e.continuous) = a⁻¹ := by
    rintro _ _ rfl rfl
    have h3 : Real.cos (5 * π / 4) < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt
      (by linarith [pi_pos]) (by linarith [pi_pos])
    have h4 : 0 < Real.cos (7 * π / 4) := by
      rw [← Real.cos_sub_two_pi]
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
    rw [hD' (by linarith [pi_pos]) (fun x hx => ?_) h3.ne h4.ne', if_neg h3.not_gt, if_pos h4]
    · simp
    · rw [← Real.sin_sub_two_pi]
      exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [pi_pos, hx.2])
        (by linarith [pi_pos, hx.1])).ne
  obtain ⟨ρ, hρ⟩ := VanKampen.exists_monoidHom_of_mul Φ
    (fun p q => hΦ.1 p q (fun _ => mem_univ _) fun _ => mem_univ _)
    (fun p q h => hΦ.2 p q (fun _ => mem_univ _) (fun _ => mem_univ _)
      (Path.Homotopic.of_forall_eq
        (p' := p.map (continuous_id.subtype_mk fun x => mem_univ x))
        (q' := q.map (continuous_id.subtype_mk fun x => mem_univ x)) (fun t => rfl) (fun t => rfl)
        (h.map ⟨_, continuous_id.subtype_mk fun x => mem_univ x⟩)))
    (ShellPoint.inPiece (Circle.exp (-(π / 4)), w, r))
  refine ⟨ρ, fun l hl => ?_, fun l hl => ?_⟩
  · have h := hΦ.prod_segments e (fun i => -(π / 4) + i * (π / 2)) 4
    rw [show List.range 4 = [0, 1, 2, 3] from rfl] at h
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h
    rw [q0 (by push_cast; ring) (by push_cast; ring), q1 (by push_cast; ring) (by push_cast; ring),
      q2 (by push_cast; ring) (by push_cast; ring),
      q3 (by push_cast; ring) (by push_cast; ring)] at h
    rw [hρ, VanKampen.congr_of_forall_eq Φ l _ fun t => ?_, ← h]
    · group
    · rw [hl, Path.map_coe, Function.comp_apply, Path.segment_apply, AffineMap.lineMap_apply_ring']
      show _ = ShellPoint.inPiece (Circle.exp _, w, r)
      congr 3
      push_cast
      ring
  · rw [hρ, hΦN l fun t => ?_, inv_mul_cancel, inv_one]
    obtain ⟨w', h⟩ := hl t
    have h3 := hmN (-(π / 4)) (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [pi_pos], by linarith [pi_pos]⟩).ne'
    have h4 : ∀ w', torusCoord 1 (ShellPoint.inPiece (Circle.exp (-(π / 4)), w', r)).1 =
        torusCoord 1 (e (-(π / 4))).1 := fun w' => (torusCoord_one _ _ _).trans (h1 _).symm
    have h5 : ∀ w', torusCoord 2 (ShellPoint.inPiece (Circle.exp (-(π / 4)), w', r)).1 =
        torusCoord 2 (e (-(π / 4))).1 := fun w' => (torusCoord_two _ _ _).trans (h2 _).symm
    rw [h]
    exact ⟨(h4 w').symm ▸ h3.1, (h5 w').symm ▸ h3.2⟩

end FurtherProofs.InstantonKnot

end
