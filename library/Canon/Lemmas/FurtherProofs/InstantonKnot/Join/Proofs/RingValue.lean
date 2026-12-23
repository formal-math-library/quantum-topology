/-
The value of the ring in a join.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.BentLine
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.SliceSign
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.OrientedCylinder
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Flip
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.Ring
import Canon.Lemmas.FurtherProofs.InstantonKnot.Laws

/-!
# The value of the ring

In the join of a cylinder the part about the slits is the product of a surface and a ring.  It is a
cylinder over the product of the surface and the circle, but both of its ends lead to the rest of
the join.  One of them is seen from the other side by reflecting the circle.  So its values are
those of a pairing of linear forms.

## Main result

* `FurtherProofs.InstantonKnot.Join.IsCylinderJoin.exists_value_ring`: the values.
-/

open scoped Manifold ContDiff
open Set Manifold Function Module Real InstantonFloer.Admissible
open Manifold3 (IsMappingTorusMap)
open FurtherProofs.PropertyP (IsCircleMap)

noncomputable section

namespace FurtherProofs.InstantonKnot

open Join

section Polar

variable {S K Z : Type} [TopologicalSpace S] [TopologicalSpace K] [TopologicalSpace Z]
  {r : OpenPartialHomeomorph (S × ℂ) Z} {e : K ≃ₜ S × Circle}

/-- Polar coordinates. -/
private theorem norm_exp_mul (x : ℝ) (z : Circle) : ‖((exp x : ℝ) * z : ℂ)‖ = exp x := by
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, norm_of_nonneg (exp_pos _).le]

/-- The ring in polar coordinates. -/
private theorem image_ring {c : ℝ × K → Z}
    (hc : ∀ q, c q = r ((e q.2).1, (exp (2 * π * q.1) : ℝ) * (e q.2).2)) :
    c '' (Ioo (-2) 2 ×ˢ univ) = r '' {p | exp (-(4 * π)) < ‖p.2‖ ∧ ‖p.2‖ < exp (4 * π)} := by
  ext z
  constructor
  · rintro ⟨⟨s, y⟩, ⟨⟨h1, h2⟩, -⟩, rfl⟩
    refine ⟨_, ?_, (hc (s, y)).symm⟩
    rw [mem_ofPred_eq, norm_exp_mul, exp_lt_exp, exp_lt_exp]
    constructor <;> nlinarith [pi_pos]
  · rintro ⟨⟨s, w⟩, ⟨h1, h2⟩, rfl⟩
    have h3 : 0 < ‖w‖ := (exp_pos _).trans h1
    have h4 := (lt_log_iff_exp_lt h3).2 h1
    have h5 := (log_lt_iff_lt_exp h3).2 h2
    refine ⟨(log ‖w‖ / (2 * π), e.symm (s, direction w)), ⟨⟨?_, ?_⟩, trivial⟩, ?_⟩
    · rw [lt_div_iff₀ two_pi_pos]
      linarith
    · rw [div_lt_iff₀ two_pi_pos]
      linarith
    · rw [hc, e.apply_symm_apply, mul_div_cancel₀ _ two_pi_pos.ne', exp_log h3, norm_mul_direction]

end Polar

section Ring

variable {S Y Y' Z : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]
  [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
  [TopologicalSpace Z] [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) Z]
  [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Z]
  {oS : Manifold.Orientation (𝓡 2) S} {o : Manifold.Orientation (𝓡 3) Y}
  {o' : Manifold.Orientation (𝓡 3) Y'} {oZ : Manifold.Orientation (𝓘(ℝ, ℝ).prod (𝓡 3)) Z}
  {u : (S ⊕ S) × ℝ → Y} {v : (S ⊕ S) × ℝ → Y'} {Ψ : Y ≃ Y'}
  {i : OpenPartialHomeomorph (ℝ × Y) Z} {r : OpenPartialHomeomorph (S × ℂ) Z} {t : Z → ℝ}
  {K : FloerSlice} {q : S × ℝ → K.Space} {e : K.Space ≃ₜ S × Circle}

omit [IsManifold (𝓡 2) ∞ S] in
/-- The ends of the ring in polar coordinates. -/
private theorem end_ring (h : IsCylinderJoin o oZ u i r t) {c : ℝ × K.Space → Z}
    (hc : ∀ q, c q = r ((e q.2).1, (exp (2 * π * q.1) : ℝ) * (e q.2).2)) {f : K.Space → K.Space}
    (hf : ∀ y, e (f y) = ((e y).1, -(e y).2⁻¹)) {s : ℝ} (hs : 1 < s) (y : K.Space) (b : Bool) :
    i (collarTube u (copy b (e y).1, fold ((exp (2 * π * (2 - (1 + s)⁻¹)) : ℝ) * (e y).2))) =
      bif b then c (2 - (1 + s)⁻¹, y) else c ((1 + s)⁻¹ - 2, f y) := by
  set w : ℂ := (exp (2 * π * (2 - (1 + s)⁻¹)) : ℝ) * (e y).2 with hw
  have h1 : (1 + s)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have h2 : 1 < ‖w‖ := by
    rw [norm_exp_mul]
    exact one_lt_exp_iff.2 (by nlinarith [pi_pos])
  cases b
  · have h3 : w ≠ 0 := norm_pos_iff.1 (one_pos.trans h2)
    have h4 : -w⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero h3)
    have h5 : (exp (2 * π * ((1 + s)⁻¹ - 2)) : ℝ) * ((-(e y).2⁻¹ : Circle) : ℂ) = -w⁻¹ := by
      rw [hw, mul_inv, Circle.coe_neg, Circle.coe_inv, mul_neg, ← Complex.ofReal_inv, ← exp_neg]
      congr 4
      ring
    rw [cond_false, hc, hf, h5, h.apply_eq_inr _ _ h4 (by
      rw [norm_neg, norm_inv]
      exact inv_lt_one_of_one_lt₀ h2), (fold_eq_fold_iff h4 h3).2 (.inr rfl)]
    rfl
  · rw [cond_true, hc]
    exact (h.apply_eq_inl _ _ h2).symm

/-- The ring in a join is a bent cylinder. -/
private theorem exists_value_ring_eq (F : Values) (hΨ : IsCrossing oS o o' u v Ψ)
    (h : IsCylinderJoin o oZ u i r t)
    (hq : IsMappingTorusMap oS (Diffeomorph.refl (𝓡 2) S ∞) K.marked.orientation q)
    (he : ∀ s x, e (q (s, x)) = (s, Circle.exp (-(2 * π * x))))
    {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) Z 4} (hT : T.IsOriented oZ)
    {P : Z → Matrix (Fin 2) (Fin 2) ℂ} {p : S → Matrix (Fin 2) (Fin 2) ℂ}
    (hK : K.bundle.IsOfLine fun y => p (e y).1)
    (hP : ∀ s w, exp (-(4 * π)) < ‖w‖ → ‖w‖ < exp (4 * π) → P (r (s, w)) = p s)
    {X : Bordism noSlice fun _ : Bool => K} {a R}
    (hX : X.IsLined T P (r '' {p | exp (-(4 * π)) < ‖p.2‖ ∧ ‖p.2‖ < exp (4 * π)})
      (fun k => k.elim) (fun b p => i (collarTube u (copy b (e p.2).1,
        fold ((exp (2 * π * (2 - (1 + p.1)⁻¹)) : ℝ) * (e p.2).2)))) a R) :
    ∃ (g : SliceIso K K) (hg : g.HasSign false) (σ : (Bool → ZMod 2) → ℂ),
      (∀ s x, g.map (q (s, x)) = q (s, 1 / 2 - x)) ∧ (∀ d, σ d ≠ 0) ∧
        ∀ ξ d, FloerSlice.HasDualDegree ξ d →
          F.value X (fun k => k.elim) ξ = σ d * F.copairing g hg (ξ true) (ξ false) := by
  obtain ⟨f, hf, hfq, hfe⟩ := exists_flip hq he
  obtain ⟨c, hcs, hc, hc', hco, hcr⟩ := h.exists_ring hΨ hq he
  have hcT : K.lineFrame.IsPositive T c := by
    have h1 := K.isPositive_lineFrame.symm.trans
      (K.isOriented.cylinder.isPositive hT hc hc' fun x _ => hco x)
    simpa using h1
  have hPc (s : ℝ) (hs : s ∈ Ioo (-2) 2) (y : K.Space) : P (c (s, y)) = p (e y).1 := by
    rw [hcr]
    refine hP _ _ ?_ ?_ <;> rw [norm_exp_mul, exp_lt_exp] <;> nlinarith [hs.1, hs.2, pi_pos]
  have hpf (y : K.Space) : p (e y).1 = p (e (f y)).1 := by rw [hfe]
  have hg := (SliceIso.ofLine f hK hK hpf).hasSign_false hf
  obtain ⟨b, V, hY⟩ := exists_isLined_coevaluation hK hK hpf hg hcs hcT hPc
  rw [image_ring hcr] at hY
  obtain ⟨σ, hσ⟩ := F.exists_value_eq_copairing hg
    (m := fun b p => bif b then c (2 - (1 + p.1)⁻¹, p.2) else c ((1 + p.1)⁻¹ - 2, f p.2)) hY
    (hX.congr_outgoing fun b p hp => (end_ring h hcr hfe hp p.2 b).symm)
  exact ⟨_, hg, σ, hfq, hσ⟩

/-- **The value of the ring** in a join is a pairing which is not degenerate. -/
theorem Join.IsCylinderJoin.exists_value_ring (F : Values) (B : OperatorLaws)
    (hΨ : IsCrossing oS o o' u v Ψ) (h : IsCylinderJoin o oZ u i r t)
    (hq : IsMappingTorusMap oS (Diffeomorph.refl (𝓡 2) S ∞) K.marked.orientation q)
    (he : ∀ s x, e (q (s, x)) = (s, Circle.exp (-(2 * π * x))))
    {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) Z 4} (hT : T.IsOriented oZ)
    {P : Z → Matrix (Fin 2) (Fin 2) ℂ} {p : S → Matrix (Fin 2) (Fin 2) ℂ}
    (hK : K.bundle.IsOfLine fun y => p (e y).1)
    (hP : ∀ s w, exp (-(4 * π)) < ‖w‖ → ‖w‖ < exp (4 * π) → P (r (s, w)) = p s)
    {X : Bordism noSlice fun _ : Bool => K} {a R}
    (hX : X.IsLined T P (r '' {p | exp (-(4 * π)) < ‖p.2‖ ∧ ‖p.2‖ < exp (4 * π)})
      (fun k => k.elim) (fun b p => i (collarTube u (copy b (e p.2).1,
        fold ((exp (2 * π * (2 - (1 + p.1)⁻¹)) : ℝ) * (e p.2).2)))) a R) :
    ∃ (σ : (Bool → ZMod 2) → ℂ) (C : Dual ℂ K.homology →ₗ[ℂ] Dual ℂ K.homology →ₗ[ℂ] ℂ),
      (∀ d, σ d ≠ 0) ∧ C.Nondegenerate ∧
      (∀ {θ : K.Space → ℂ}, IsCircleMap θ →
        (∀ s x, θ (q (s, x)) = Complex.exp (2 * π * x * .I)) → ∀ ξ η,
          C (ξ ∘ₗ K.orientation.muOfMap θ) η = C ξ (η ∘ₗ K.orientation.muOfMap θ)) ∧
      (∀ ξ η, C (ξ ∘ₗ K.orientation.muPoint) η = C ξ (η ∘ₗ K.orientation.muPoint)) ∧
      ∀ ξ d, FloerSlice.HasDualDegree ξ d →
        F.value X (fun k => k.elim) ξ = σ d * C (ξ true) (ξ false) := by
  obtain ⟨g, hg, σ, hgq, hσ, hσ'⟩ := exists_value_ring_eq F hΨ h hq he hT hK hP hX
  refine ⟨σ, F.copairing g hg, hσ, F.nondegenerate_copairing g hg, fun {θ} hθ hθq ξ η => ?_,
    F.copairing_muPoint g hg, hσ'⟩
  have h1 := B.isAdditive_mu K.orientation
  have h2 : IsCircleMap (θ ∘ g.map) :=
    ⟨hθ.contMDiff.comp g.map.contMDiff, fun y => hθ.norm_eq_one _⟩
  have h3 : K.orientation.muOfMap (θ ∘ g.map) = -K.orientation.muOfMap θ := by
    refine eq_neg_of_add_eq_zero_left ((h1.mul h2 hθ).symm.trans ?_)
    refine (congrArg K.orientation.muOfMap (funext fun y => ?_)).trans
      (h1.exp (f := fun _ => π) contMDiff_const)
    obtain ⟨⟨s, x⟩, rfl⟩ := hq.surjective y
    rw [comp_apply, hgq, hθq, hθq, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [F.copairing_mu g hg hθ ξ η, h3, LinearMap.comp_neg, map_neg, neg_neg]

end Ring

end FurtherProofs.InstantonKnot
