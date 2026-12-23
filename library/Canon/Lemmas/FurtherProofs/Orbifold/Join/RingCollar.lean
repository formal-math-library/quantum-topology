/-
Two collars in the product of a closed two-orbifold and the circle.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.TimeMap
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Join.ExistsRing

/-!
# Collars in products with the circle

The two halves of the circle give two collars of a closed two-orbifold `S` in the product of `S` and
the circle.

## Main result

* `FurtherProofs.Orbifold.Join.exists_ringPair`
-/

open scoped Manifold
open Set Real

noncomputable section

namespace FurtherProofs.Orbifold.Join

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type} [TopologicalSpace S]
  [Nonempty S] [OrbifoldSpace I S] {T : MetricFrame I S 2} {G : QuaternionBundle T}
  [OrbifoldSpace (𝓡 3) (S × Circle)] {T₀ : MetricFrame (𝓡 3) (S × Circle) 3}
  {F : QuaternionBundle T₀}

/-- **The upper and the lower half of the circle** give two collars of `S`, with the imaginary
points of the circle in the middles. -/
theorem exists_ringPair (hF : ∀ p, G.cylinder.AgreesAt F.toMetricBundle
      (fun p => (p.2, Circle.exp (-(2 * π * p.1)))) p) :
    ∃ w : Bool → OpenPartialHomeomorph (ℝ × S) (S × Circle), IsPair w ∧
      (∀ o, G.cylinder.AgreesAlong F.toMetricBundle (w o)) ∧
        (∀ o p, w o p = (p.2, Circle.exp ((bif o then π / 2 else -(π / 2)) - arctan p.1))) ∧
          ∀ p : S × Circle, (∀ o s, w o (0, s) ≠ p) ↔ (p.2 : ℂ).re ≠ 0 := by
  let θ (o : Bool) : ℝ := bif o then π / 2 else -(π / 2)
  have hθ (o : Bool) (x : ℝ) : Complex.arg (Circle.exp (θ o - arctan x)) = θ o - arctan x := by
    have h1 := arctan_lt_pi_div_two x
    have h2 := neg_pi_div_two_lt_arctan x
    cases o
    · exact Circle.arg_exp (by simp only [θ, cond_false]; linarith)
        (by simp only [θ, cond_false]; linarith [pi_pos])
    · exact Circle.arg_exp (by simp only [θ, cond_true]; linarith [pi_pos])
        (by simp only [θ, cond_true]; linarith)
  choose j hjs hj hjG using fun o => G.toMetricBundle.exists_agreesAlong_timeMap (h := fun _ => 0)
    (isSmoothFunction_const 0) (g := fun p => (arctan p.1 - θ o) / (2 * π)) isOpen_univ
    (((contDiff_arctan.comp contDiff_fst).sub contDiff_const).div_const (2 * π)).contDiffOn
    (fun p _ q _ h => Prod.ext (arctan_injective (sub_left_injective
      ((div_left_inj' two_pi_pos.ne').1 (Prod.ext_iff.1 h).1))) (Prod.ext_iff.1 h).2) fun p _ => by
        rw [(((hasDerivAt_arctan p.1).sub_const (θ o)).div_const (2 * π)).deriv]
        positivity
  let f (o : Bool) (p : ℝ × S) : S × Circle := (p.2, Circle.exp (θ o - arctan p.1))
  have hf (o : Bool) (p : ℝ × S) : ((j o p).2, Circle.exp (-(2 * π * (j o p).1))) = f o p := by
    rw [hj]
    refine Prod.ext rfl (congrArg Circle.exp ?_)
    show -(2 * π * ((arctan p.1 - θ o) / (2 * π))) = _
    rw [mul_div_cancel₀ _ two_pi_pos.ne', neg_sub]
  have hi {o : Bool} {p q : ℝ × S} (h : f o p = f o q) : p = q := by
    have h1 := congrArg (fun z : S × Circle => Complex.arg z.2) h
    simp only [f, hθ] at h1
    exact Prod.ext (arctan_injective (sub_right_injective h1)) (congrArg Prod.fst h)
  choose w hw hwf hwF using fun o => MetricBundle.exists_agreesAlong_of_agreesAt
    (f := f o) isOpen_univ (fun p _ q _ h => hi h) fun p _ => ((hF (j o p)).comp
      ((hjG o).agreesAt ((hjs o).ge trivial))).congr (.of_forall fun p => (hf o p).symm)
  refine ⟨w, ⟨hw, disjoint_left.2 fun z hz hz' => ?_⟩, hwF, hwf, fun p => ?_⟩
  · obtain ⟨p, -, rfl⟩ := (w false).image_source_eq_target.ge hz
    obtain ⟨q, -, h⟩ := (w true).image_source_eq_target.ge hz'
    rw [hwf, hwf] at h
    have h1 : π / 2 - arctan q.1 = -(π / 2) - arctan p.1 := (hθ true q.1).symm.trans
      ((congrArg (fun z : S × Circle => Complex.arg z.2) h).trans (hθ false p.1))
    linarith [arctan_lt_pi_div_two q.1, neg_pi_div_two_lt_arctan p.1]
  · have h1 (o : Bool) (s : S) : w o (0, s) = (s, Circle.exp (θ o)) := by
      rw [hwf]
      simp [f]
    have h2 (o : Bool) : (Circle.exp (θ o) : ℂ) = bif o then Complex.I else -Complex.I := by
      cases o
      · simp [θ]
      · simp [θ]
    refine ⟨fun h h0 => ?_, ?_⟩
    · have h3 := Circle.normSq_coe p.2
      rw [Complex.normSq_apply, h0, mul_zero, zero_add, mul_self_eq_one_iff] at h3
      obtain ⟨o, ho⟩ : ∃ o, (Circle.exp (θ o) : ℂ) = p.2 := by
        obtain h3 | h3 := h3
        · exact ⟨true, (h2 true).trans (Complex.ext h0.symm h3.symm)⟩
        · exact ⟨false, (h2 false).trans (Complex.ext (by simp [h0]) (by simp [h3]))⟩
      exact h o p.1 ((h1 o p.1).trans (Prod.ext rfl (Circle.coe_injective ho)))
    · rintro h o s rfl
      rw [h1, h2] at h
      cases o <;> simp at h

end FurtherProofs.Orbifold.Join
