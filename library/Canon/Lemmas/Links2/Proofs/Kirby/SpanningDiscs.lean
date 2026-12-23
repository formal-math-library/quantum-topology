/-
Spanning discs of the dotted components of a link.
-/
import Canon.Bridge.Proofs.Knot.Link
import Canon.Other.Proofs.Manifold.KirbyDiagram
import Canon.Published2.DottedLink.SpanningDiscs

/-!
# Two notions of spanning discs

The discs of `Canon.Link.IsSpanningDiscs` have the chosen components of a link of `ℝ³` as their
boundaries, but they need not run along them with the parameter of the link.  The discs of
`Published2.DottedLink.IsSpanningDiscs` do.  So the first are the spanning discs, in the official
sense, of a link with the same components that are run through in other ways.

## Main results

* `Published2.Links.DottedLink.isSpanningDiscs_iff`: the discs of the proofs are the official discs
  of a reparametrised link.
* `Published2.Links.DottedLink.isSpanningDiscs_ofPeriodOne_iff`: the official discs are the discs of
  the proofs that run along the components.
-/

open Metric Set Real
open scoped Manifold ContDiff

namespace Published2.Links.DottedLink

variable {L : Canon.Link} {S : Finset (Fin L.numComponents)}
  {Δ : Fin L.numComponents → ℂ → EuclideanSpace ℝ (Fin 3)}

/-- The unit circle is run through by the exponential. -/
private theorem range_exp : range (fun t : ℝ => Complex.exp (t * Complex.I)) = sphere 0 1 := by
  ext z
  rw [mem_sphere_zero_iff_norm]
  constructor
  · rintro ⟨t, rfl⟩
    exact Complex.norm_exp_ofReal_mul_I t
  · intro h
    exact ⟨Complex.arg z, by simpa [h] using Complex.norm_mul_exp_arg_mul_I z⟩

/-- The derivative of a map along the unit circle. -/
private theorem hasDerivAt_comp_exp {f : ℂ → EuclideanSpace ℝ (Fin 3)} (hf : ContDiff ℝ ∞ f)
    (t : ℝ) : HasDerivAt (fun t : ℝ => f (Complex.exp (t * Complex.I)))
      (fderiv ℝ f (Complex.exp (t * Complex.I)) (Complex.exp (t * Complex.I) * Complex.I)) t := by
  have h : HasDerivAt (fun t : ℝ => Complex.exp (t * Complex.I))
      (Complex.exp (t * Complex.I) * Complex.I) t := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I).cexp
  exact ((hf.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t h

/-- The official spanning discs of a link with the components of `L` are the spanning discs of the
proofs that run along the components with the parameter of this link. -/
private theorem isSpanningDiscs_iff_and
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) L.numComponents}
    (hK : ∀ i, range (K i) = range (L.curve i)) :
    Published2.DottedLink.IsSpanningDiscs K (S : Set (Fin L.numComponents)) Δ ↔
      L.IsSpanningDiscs S Δ ∧ ∀ i ∈ S, ∀ t : ℝ, Δ i (Complex.exp (t * Complex.I)) = K i t := by
  constructor
  · rintro ⟨h, hd⟩
    refine ⟨⟨fun i hi => (h i hi).1.contDiff, fun i hi z hz => ?_, fun i hi => ?_,
      fun i hi j hj z hz w hw e => ?_⟩, fun i hi => (h i hi).2.2.2⟩
    · rw [← mfderiv_eq_fderiv]
      exact (h i hi).2.2.1 z hz
    · rw [← range_exp, ← range_comp, ← hK]
      exact congrArg range (funext (h i hi).2.2.2)
    · by_cases hij : i = j
      · subst hij
        exact ⟨rfl, (h i hi).2.1 hz hw e⟩
      · exact absurd ⟨w, hw, e.symm⟩
          (disjoint_left.1 (hd hi hj hij) (mem_image_of_mem (Δ i) hz))
  · rintro ⟨h, hb⟩
    refine ⟨fun i hi => ⟨(h.smooth i hi).contMDiff, fun z hz w hw e => (h.eq_imp i hi i hi z hz w hw
      e).2, fun z hz => ?_, hb i hi⟩, fun i hi j hj hij => disjoint_left.2 ?_⟩
    · rw [mfderiv_eq_fderiv]
      exact h.immersive i hi z hz
    · rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, e⟩
      exact hij (h.eq_imp i hi j hj z hz w hw e.symm).1

/-- The change of parameter keeps the components. -/
private theorem range_ofPeriodOne (i : Fin L.numComponents) :
    range (Knot.Link.ofPeriodOne L (Equiv.refl _) i) = range (L.curve i) :=
  Function.Surjective.range_comp
    (fun t => ⟨2 * π * t, inv_mul_cancel_left₀ (by positivity) t⟩) (L.curve i)

/-- **The official spanning discs** of a link are the spanning discs of the proofs that run along
the components with the parameter of the link. -/
theorem isSpanningDiscs_ofPeriodOne_iff :
    Published2.DottedLink.IsSpanningDiscs (Knot.Link.ofPeriodOne L (Equiv.refl _))
        (S : Set (Fin L.numComponents)) Δ ↔
      L.IsSpanningDiscs S Δ ∧
        ∀ i ∈ S, ∀ t : ℝ, Δ i (Complex.exp (t * Complex.I)) = L.curve i ((2 * π)⁻¹ * t) :=
  isSpanningDiscs_iff_and range_ofPeriodOne

/-- **The spanning discs of the proofs** are the official spanning discs of a link with the same
components, each of which may be run through with another parameter. -/
theorem isSpanningDiscs_iff :
    L.IsSpanningDiscs S Δ ↔
      ∃ K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) L.numComponents,
        (∀ i, range (K i) = range (L.curve i)) ∧
          Published2.DottedLink.IsSpanningDiscs K (S : Set (Fin L.numComponents)) Δ := by
  classical
  refine ⟨fun h => ?_, fun ⟨K, hK, h⟩ => ((isSpanningDiscs_iff_and hK).1 h).1⟩
  let K₀ := Knot.Link.ofPeriodOne L (Equiv.refl _)
  let c : Fin L.numComponents → ℝ → EuclideanSpace ℝ (Fin 3) := fun i t =>
    if i ∈ S then Δ i (Complex.exp (t * Complex.I)) else K₀ i t
  have hc : ∀ {i}, i ∈ S → c i = fun t : ℝ => Δ i (Complex.exp (t * Complex.I)) := fun hi =>
    funext fun t => if_pos hi
  have hc' : ∀ {i}, i ∉ S → c i = K₀ i := fun hi => funext fun t => if_neg hi
  have hr : ∀ i, range (c i) = range (L.curve i) := fun i => by
    by_cases hi : i ∈ S
    · rw [hc hi, ← h.boundary i hi, ← range_exp, ← range_comp]
      rfl
    · rw [hc' hi]
      exact range_ofPeriodOne i
  refine ⟨.ofContDiff c (fun i => ?_) (fun i => ?_) (fun i t => ?_) fun i j s t e => ?_, hr,
    (isSpanningDiscs_iff_and hr).2 ⟨h, fun i hi t => (congrFun (hc hi) t).symm⟩⟩
  · by_cases hi : i ∈ S
    · rw [hc hi]
      exact (h.smooth i hi).comp (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
    · rw [hc' hi]
      exact (K₀.contMDiff i).contDiff
  · by_cases hi : i ∈ S
    · rw [hc hi]
      intro t
      simp only [Complex.ofReal_add, add_mul, Complex.exp_add]
      simp
    · rw [hc' hi]
      exact K₀.periodic i
  · by_cases hi : i ∈ S
    · rw [hc hi, (hasDerivAt_comp_exp (h.smooth i hi) t).deriv]
      refine fun h0 => ?_
      have := h.immersive i hi (Complex.exp (t * Complex.I))
        (mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I t).le) (h0.trans (map_zero _).symm)
      simp at this
    · rw [hc' hi]
      exact K₀.deriv_ne_zero i t
  · obtain ⟨u, hu⟩ := (hr i).le ⟨s, rfl⟩
    obtain ⟨v, hv⟩ := (hr j).le ⟨t, rfl⟩
    obtain rfl := (L.eq_imp i j u v (hu.trans (e.trans hv.symm))).1
    refine ⟨rfl, ?_⟩
    by_cases hi : i ∈ S
    · rw [hc hi] at e
      have he := (h.eq_imp i hi i hi _ (mem_closedBall_zero_iff.2
        (Complex.norm_exp_ofReal_mul_I s).le) _ (mem_closedBall_zero_iff.2
        (Complex.norm_exp_ofReal_mul_I t).le) e).2
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
      refine ⟨k, ?_⟩
      have := congrArg Complex.im hk
      simp at this
      linarith
    · rw [hc' hi] at e
      exact (K₀.injective e).2

end Published2.Links.DottedLink
