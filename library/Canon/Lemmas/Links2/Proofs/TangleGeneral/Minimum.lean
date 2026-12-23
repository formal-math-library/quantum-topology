import Canon.Lemmas.Manifold.Morse
import Canon.Published2.Morse.Minimum
import Canon.TangleGeneral.Generation.Proofs.Classes.Jets

/-!
# Minima of the height on members of families of curves

In the proofs on the general tangle hypothesis a point of a family of curves is a minimum,
`TangleGeneral.Generation.IsMinimum`, when the member through it has a horizontal tangent there and
the second derivative of the height is positive along the member.  These are the nondegenerate
minima of the height on the member, `Published2.Morse.IsNondegenerateMinimum`.

## Main results

* `Published2.Links.HeightMinimum.isNondegenerateMinimum_iff`: nondegenerate minima on the line.
* `Published2.Links.HeightMinimum.isMinimum_iff`: the minima of the proofs are the official ones, in
  every parameter of the member.
-/

open TangleGeneral.Generation HigherBord
open scoped Manifold

namespace Published2.Links.HeightMinimum

/-- On the line the index of a function is zero exactly when its second derivative is not
negative. -/
theorem morseIndexB_eq_zero_iff (f : ℝ → ℝ) (t : ℝ) :
    _root_.Manifold.morseIndexB 𝓘(ℝ, ℝ) f t = 0 ↔ 0 ≤ deriv (deriv f) t := by
  rw [_root_.Manifold.morseIndex_eq_sSup_of_isInteriorPoint f BoundarylessManifold.isInteriorPoint,
    _root_.Manifold.chartHessian_eq_fderiv_fderiv]
  simp only [SecondDerivative.fderiv_fderiv_real]
  constructor
  · intro h
    by_contra! hf
    refine one_ne_zero (Nat.le_zero.1 (h ▸ le_csSup ⟨1, fun n hn => ?_⟩ ⟨?_, ⊤, ?_, ?_⟩))
    · exact hn.1.trans_eq (Module.finrank_self ℝ)
    · exact (Module.finrank_self ℝ).ge
    · exact (finrank_top ℝ ℝ).trans (Module.finrank_self ℝ)
    · exact fun v _ hv => mul_neg_of_pos_of_neg (mul_self_pos.2 hv) hf
  · intro hf
    refine Nat.le_zero.1 (csSup_le' ?_)
    rintro n ⟨-, V, rfl, hV⟩
    have : V = ⊥ := (Submodule.eq_bot_iff V).2 fun v hv => by_contra fun hv0 =>
      absurd (hV v hv hv0) (not_lt.2 (mul_nonneg (mul_self_nonneg v) hf))
    rw [this, finrank_bot]

/-- On the line the nondegenerate minima of a function are the points where it is differentiable,
its derivative vanishes and the second derivative is positive. -/
theorem isNondegenerateMinimum_iff (f : ℝ → ℝ) (t : ℝ) :
    Morse.IsNondegenerateMinimum 𝓘(ℝ, ℝ) f t ↔
      (DifferentiableAt ℝ f t ∧ deriv f t = 0) ∧ 0 < deriv (deriv f) t := by
  have hd : fderiv ℝ f t = 0 ↔ deriv f t = 0 :=
    ⟨fun h => by rw [← fderiv_apply_one_eq_deriv, h]; rfl, fun h =>
      ContinuousLinearMap.ext_ring (by rw [fderiv_apply_one_eq_deriv, h]; rfl)⟩
  rw [Morse.IsNondegenerateMinimum, _root_.Manifold.isNondegenerateCriticalPoint_iff_fderiv,
    morseIndexB_eq_zero_iff, hd, and_assoc]
  simp only [SecondDerivative.fderiv_fderiv_real]
  refine and_congr_right fun _ => ⟨fun h => h.2.lt_of_ne' ?_, fun h => ⟨fun u hu => ?_, h.le⟩⟩
  · obtain ⟨v, hv⟩ := h.1 1 one_ne_zero
    exact right_ne_zero_of_mul hv
  · exact ⟨1, mul_ne_zero (mul_ne_zero hu one_ne_zero) h.ne'⟩

variable {k l : ℕ} {kk : Fin (k + 1) → ℕ} (σ : PBordSimplex 0 1 (k + 1) kk l)
  {x : Total 0 (k + 1) l} {c : ℝ → Fin (k + 1) → ℝ}

/-- **Minima of the height.**  A point of a family of curves is a minimum in the proofs exactly when
the height, in any regular smooth parameter of the member through the point, has a nondegenerate
minimum there. -/
theorem isMinimum_iff (hx : x ∈ σ.M) (hc : IsCurveAt σ.M x c) :
    IsMinimum σ.M x ↔
      Morse.IsNondegenerateMinimum 𝓘(ℝ, ℝ) (fun t => c t (Fin.last k)) 0 := by
  have hd := hasDerivAt_pi.1 (hc.contDiffAt.differentiableAt (by simp)).hasDerivAt (Fin.last k)
  have h2 : heightDeriv c 2 = deriv (deriv fun t => c t (Fin.last k)) 0 := by
    rw [heightDeriv, iteratedDeriv_succ, iteratedDeriv_one]
  rw [isNondegenerateMinimum_iff, and_iff_right hd.differentiableAt, ← h2]
  refine ⟨fun h => ⟨h.1.deriv_height hc, h.pos σ hx hc⟩, fun h => ⟨fun u hu => ?_, c, hc, h.2⟩⟩
  have hv : (⟨_, hc.mem_verticalSpace⟩ : verticalSpace σ.M x) ≠ 0 := fun h0 =>
    hc.deriv_ne_zero (congrArg Prod.snd (congrArg Subtype.val h0))
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' _ hv).1 (σ.finrank_verticalSpace hx) ⟨u, hu⟩
  obtain rfl := congrArg Subtype.val ha
  exact mul_eq_zero_of_right a (hd.deriv.symm.trans h.1)

end Published2.Links.HeightMinimum
