/-
Levels from a map of the twice punctured surface to the circle.
-/
import Canon.FloerAnalysis.HatComplex
import Canon.Lemmas.FloerAnalysis.CLS.BoundaryDegree
import Canon.Lemmas.FloerAnalysis.CLS.Domain
import Canon.Lemmas.FloerAnalysis.CLS.DomainJump
import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves
import Canon.Lemmas.FundamentalGroup.CircleDisplacement

/-!
# Levels from an angle

On a doubly pointed diagram let `u` be a map to the circle of the surface without the two
basepoints that turns once round the second, and let it have angles on the circles.  At a common
point the angles differ by whole turns, and minus the sum of these turns over the points of a
generator gives the levels of the second basepoint.

## Main results

* `FloerAnalysis.isPathInvariant_displacement`: displacements are an invariant of paths.
* `FloerAnalysis.PointedDiagram.isLevel_neg_sum_turns`: the levels.
* `FloerAnalysis.PointedDiagram.isLevel_neg_sum_half`: the count in a half of the circle, for a map
  that takes `-i` on no lower and `i` on no upper circle.
-/

open Set Filter Topology HeegaardFloer
open scoped Manifold Real

noncomputable section

namespace FloerAnalysis

/-- The turns along a map to the circle are an additive invariant of paths. -/
theorem isPathInvariant_displacement {X : Type*} [TopologicalSpace X] (u : C(X, Circle)) :
    IsPathInvariant fun _ _ γ => Circle.displacement u γ :=
  ⟨fun p q => Circle.displacement_trans u p q, fun h => Circle.displacement_homotopic u h⟩

/-- An angle along a closed curve computes the turns on its pieces. -/
theorem displacement_curvePath {X : Type*} [TopologicalSpace X] (u : C(X, Circle))
    {c : Circle → X} (hc : Continuous c) (A : C(Circle, ℝ))
    (hA : ∀ ζ, Circle.exp (A ζ) = u (c ζ)) (s t : ℝ) :
    Circle.displacement u (curvePath c hc s t) =
      (A (Circle.exp t) - A (Circle.exp s)) / (2 * π) := by
  rw [Circle.displacement_eq u (curvePath c hc s t)
    ⟨fun r => A (Circle.exp ((1 - (r : ℝ)) * s + r * t)), by fun_prop⟩ fun r => hA _]
  simp

namespace PointedDiagram

variable (D : PointedDiagram)

/-- **The levels of a turning map.** Minus the turns between the angles at the points of a
generator, summed, are the levels of a point round which the map turns once. -/
theorem isLevel_neg_sum_turns (m : Fin D.k) {z : D.Surface}
    (hz : z ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) (hwz : D.w m ≠ z)
    {T : TopologicalSpace.Opens D.Surface} (hT : (T : Set D.Surface) = {D.w m, z}ᶜ)
    (u : C(T, Circle))
    (hδ : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (h : ∀ ζ, coordCircle z ε ζ ∈ T)
      (hc : Continuous fun ζ => (⟨coordCircle z ε ζ, h ζ⟩ : T)),
      Circle.displacement u
        (curvePath (fun ζ => (⟨coordCircle z ε ζ, h ζ⟩ : T)) hc 0 (2 * π)) = 1)
    (A B : Fin D.d → C(Circle, ℝ))
    (hA : ∀ k ζ (h : D.lower k ζ ∈ T), Circle.exp (A k ζ) = u ⟨D.lower k ζ, h⟩)
    (hB : ∀ k ζ (h : D.upper k ζ ∈ T), Circle.exp (B k ζ) = u ⟨D.upper k ζ, h⟩)
    (W : D.Surface → ℤ)
    (hW : ∀ i ζ j η, D.lower i ζ = D.upper j η → A i ζ - B j η = 2 * π * W (D.upper j η))
    {τ : D.Generator → Fin D.d → Circle}
    (hτ : ∀ x, SymmetricProductSpace.mk (fun j => D.upper j (τ x j)) =
      (x : SymmetricProductSpace D.Surface D.d)) :
    D.IsLevel {z} fun x => -∑ j, W (D.upper j (τ x j)) := by
  have : Nonempty D.Surface := ⟨z⟩
  have hw : D.w m ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := D.w_notMem m
  have hmem : ∀ k, (∀ ζ, D.lower k ζ ∈ T) ∧ ∀ ζ, D.upper k ζ ∈ T := fun k => by
    obtain ⟨h1, h2⟩ := ne_of_mem_offCurves hw
    obtain ⟨h3, h4⟩ := ne_of_mem_offCurves hz
    simp only [← SetLike.mem_coe, hT, mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
    exact ⟨fun ζ => ⟨h1 k ζ, h3 k ζ⟩, fun ζ => ⟨h2 k ζ, h4 k ζ⟩⟩
  have hsum : ∀ (x : D.Generator) (p q : Fin D.d → Circle),
      SymmetricProductSpace.mk (fun k => D.lower k (p k)) =
        (x : SymmetricProductSpace D.Surface D.d) →
      SymmetricProductSpace.mk (fun k => D.upper k (q k)) =
        (x : SymmetricProductSpace D.Surface D.d) →
      ∑ k, A k (p k) - ∑ k, B k (q k) = 2 * π * ((∑ j, W (D.upper j (τ x j)) : ℤ) : ℝ) := by
    intro x p q hp hq
    obtain ⟨ρ, hρ⟩ := (mk_fibres _ _).1 (hp.trans hq.symm)
    obtain ⟨ρ', hρ'⟩ := (mk_fibres _ _).1 (hq.trans (hτ x).symm)
    have hWτ : ∑ j, W (D.upper j (τ x j)) = ∑ j, W (D.upper j (q j)) := by
      rw [← Equiv.sum_comp ρ' fun j => W (D.upper j (q j))]
      exact Finset.sum_congr rfl fun j _ => congrArg W (congrFun hρ' j)
    rw [hWτ, Int.cast_sum, Finset.mul_sum, ← Equiv.sum_comp ρ fun k => A k (p k),
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => hW _ _ _ _ (congrFun hρ j).symm
  intro x y φ c n hc hn
  obtain ⟨f, hf⟩ := exists_isDomain φ
  obtain ⟨s, t, s', t', hs, ht, hs', ht', hja, hjb⟩ :=
    exists_boundary_jumps D.isCurveFamily_lower D.isCurveFamily_upper hf
  have hcl := D.isClosed_circles
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  have hloc : ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), ∀ᶠ q in 𝓝 p, f q = f p :=
    fun p hp => by
    filter_upwards [((isOpen_offCurves (fun k => (hcl k).1)
      fun k => (hcl k).2).connectedComponentIn).mem_nhds (mem_connectedComponentIn hp)] with q hq
    exact hf.eq_of_mem_connectedComponentIn (fun k => (hcl k).1) (fun k => (hcl k).2) hp hq
  have hfc : f (D.w m) = c := ((hf _ hw c).1 (hc m)).symm
  have hfn : f z = n z := ((hf z hz (n z)).1 (hn z (Finset.mem_singleton_self z))).symm
  have h := sum_boundary_eq_zsmul D.isCurveFamily_lower D.isCurveFamily_upper D.crosses hw hz hwz
    hT hloc hja hjb (isPathInvariant_displacement u) hδ (fun k => (hmem k).1) fun k => (hmem k).2
  have hA' := fun k => displacement_curvePath u
    (c := fun ζ => (⟨D.lower k ζ, (hmem k).1 ζ⟩ : T))
    ((D.isCurveFamily_lower.continuous k).subtype_mk _) (A k) (fun ζ => hA k ζ _) (s k) (t k)
  have hB' := fun k => displacement_curvePath u
    (c := fun ζ => (⟨D.upper k ζ, (hmem k).2 ζ⟩ : T))
    ((D.isCurveFamily_upper.continuous k).subtype_mk _) (B k) (fun ζ => hB k ζ _) (s' k) (t' k)
  simp only [hA', hB', sub_div, Finset.sum_sub_distrib, ← Finset.sum_div, zsmul_eq_mul, mul_one,
    hfc, hfn] at h
  have hx := hsum x (fun k => Circle.exp (s k)) (fun k => Circle.exp (t' k)) hs ht'
  have hy := hsum y (fun k => Circle.exp (t k)) (fun k => Circle.exp (s' k)) ht hs'
  rw [Finset.sum_singleton, Int.cast_id]
  refine (Int.cast_inj (α := ℝ)).1 ?_
  field_simp at h
  push_cast at h hx hy ⊢
  have hπ : (2 * π : ℝ) ≠ 0 := by positivity
  refine mul_left_cancel₀ hπ ?_
  linear_combination h + hx - hy

/-- **Levels as counts of points.** When the map takes the value `-i` on no lower circle and `i`
on no upper circle, minus the number of the points of a generator whose values have negative real
part gives the levels. -/
theorem isLevel_neg_sum_half (m : Fin D.k) {z : D.Surface}
    (hz : z ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) (hwz : D.w m ≠ z)
    {T : TopologicalSpace.Opens D.Surface} (hT : (T : Set D.Surface) = {D.w m, z}ᶜ)
    (u : C(T, Circle))
    (hδ : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (h : ∀ ζ, coordCircle z ε ζ ∈ T)
      (hc : Continuous fun ζ => (⟨coordCircle z ε ζ, h ζ⟩ : T)),
      Circle.displacement u
        (curvePath (fun ζ => (⟨coordCircle z ε ζ, h ζ⟩ : T)) hc 0 (2 * π)) = 1)
    (hl : ∀ k ζ (h : D.lower k ζ ∈ T), (u ⟨D.lower k ζ, h⟩ : ℂ) ≠ -Complex.I)
    (hu : ∀ k ζ (h : D.upper k ζ ∈ T), (u ⟨D.upper k ζ, h⟩ : ℂ) ≠ Complex.I)
    (W : D.Surface → ℤ) (hW : ∀ q : T, W q = if (u q : ℂ).re < 0 then 1 else 0)
    {τ : D.Generator → Fin D.d → Circle}
    (hτ : ∀ x, SymmetricProductSpace.mk (fun j => D.upper j (τ x j)) =
      (x : SymmetricProductSpace D.Surface D.d)) :
    D.IsLevel {z} fun x => -∑ j, W (D.upper j (τ x j)) := by
  have hmem : ∀ k, (∀ ζ, D.lower k ζ ∈ T) ∧ ∀ ζ, D.upper k ζ ∈ T := fun k => by
    obtain ⟨h1, h2⟩ := ne_of_mem_offCurves
      (show D.w m ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) from D.w_notMem m)
    obtain ⟨h3, h4⟩ := ne_of_mem_offCurves hz
    simp only [← SetLike.mem_coe, hT, mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
    exact ⟨fun ζ => ⟨h1 k ζ, h3 k ζ⟩, fun ζ => ⟨h2 k ζ, h4 k ζ⟩⟩
  have hexp : ∀ (v : Circle) (c : ℂ) (θ : ℝ), ‖c‖ = 1 → Complex.exp (θ * Complex.I) * c = 1 →
      Circle.exp (Complex.arg (c * v) + θ) = v := fun v c θ h1 h2 => Subtype.ext (by
    have h := Complex.norm_mul_exp_arg_mul_I (c * (v : ℂ))
    rw [norm_mul, h1, Circle.norm_coe, one_mul, Complex.ofReal_one, one_mul] at h
    rw [Circle.coe_exp, Complex.ofReal_add, add_mul, Complex.exp_add, h]
    linear_combination (v : ℂ) * h2)
  have hslit : ∀ (v : Circle) (c : ℂ), ‖c‖ = 1 → c * v ≠ -1 → c * (v : ℂ) ∈ Complex.slitPlane :=
    fun v c h1 h2 => Complex.mem_slitPlane_iff_arg.2 ⟨fun h => h2 (by
      rw [← Complex.norm_mul_exp_arg_mul_I (c * (v : ℂ)), h, norm_mul, h1, Circle.norm_coe]
      simp [Complex.exp_pi_mul_I]), fun h => by
        simpa [h1, Circle.norm_coe] using congrArg norm h⟩
  have hneI : ∀ (v : Circle), (v : ℂ) ≠ Complex.I → Complex.I * (v : ℂ) ≠ -1 := fun v h e =>
    h (mul_left_cancel₀ Complex.I_ne_zero (e.trans Complex.I_mul_I.symm))
  have hneI' : ∀ (v : Circle), (v : ℂ) ≠ -Complex.I → -Complex.I * (v : ℂ) ≠ -1 := fun v h e =>
    h (mul_left_cancel₀ Complex.I_ne_zero (by linear_combination -e + Complex.I_mul_I))
  set A : Fin D.d → C(Circle, ℝ) := fun k =>
    ⟨fun ζ => Complex.arg (-Complex.I * (u ⟨D.lower k ζ, (hmem k).1 ζ⟩ : ℂ)) + π / 2,
      (continuous_iff_continuousAt.2 fun ζ => (Complex.continuousAt_arg
        (hslit _ _ (by simp) (hneI' _ (hl k ζ _)))).comp
          (f := fun ζ => -Complex.I * (u ⟨D.lower k ζ, (hmem k).1 ζ⟩ : ℂ))
          (continuous_const.mul (continuous_subtype_val.comp (u.continuous.comp
            ((D.isCurveFamily_lower.continuous k).subtype_mk _)))).continuousAt).add
        continuous_const⟩
  set B : Fin D.d → C(Circle, ℝ) := fun k =>
    ⟨fun ζ => Complex.arg (Complex.I * (u ⟨D.upper k ζ, (hmem k).2 ζ⟩ : ℂ)) + -(π / 2),
      (continuous_iff_continuousAt.2 fun ζ => (Complex.continuousAt_arg
        (hslit _ _ (by simp) (hneI _ (hu k ζ _)))).comp
          (f := fun ζ => Complex.I * (u ⟨D.upper k ζ, (hmem k).2 ζ⟩ : ℂ))
          (continuous_const.mul (continuous_subtype_val.comp (u.continuous.comp
            ((D.isCurveFamily_upper.continuous k).subtype_mk _)))).continuousAt).add
        continuous_const⟩
  have hh : Complex.exp ((π / 2 : ℝ) * Complex.I) = Complex.I := by
    push_cast; exact Complex.exp_pi_div_two_mul_I
  refine D.isLevel_neg_sum_turns m hz hwz hT u hδ A B
    (fun k ζ h => hexp _ _ _ (by simp) (by rw [hh]; simp))
    (fun k ζ h => hexp _ _ _ (by simp)
      (by rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg, hh]; simp))
    W (fun i ζ j η hp => ?_) hτ
  have hq : (⟨D.lower i ζ, (hmem i).1 ζ⟩ : T) = ⟨D.upper j η, (hmem j).2 η⟩ := Subtype.ext hp
  have h1 := hl i ζ ((hmem i).1 ζ)
  rw [hq] at h1
  have h2 := hu j η ((hmem j).2 η)
  simp only [A, B, ContinuousMap.coe_mk, hq, neg_mul, hW ⟨D.upper j η, (hmem j).2 η⟩]
  have hv := (u ⟨D.upper j η, (hmem j).2 η⟩).normSq_coe
  set v : ℂ := (u ⟨D.upper j η, (hmem j).2 η⟩ : ℂ)
  have him : (Complex.I * v).im = v.re := by simp
  rcases lt_trichotomy v.re 0 with h | h | h
  · rw [if_pos h, Complex.arg_neg_eq_arg_add_pi_of_im_neg (him.trans_lt h)]
    push_cast
    ring
  · exfalso
    rw [Complex.normSq_apply, h] at hv
    rcases mul_self_eq_one_iff.1 (show v.im * v.im = 1 by linarith) with h' | h'
    · exact h2 (Complex.ext (by simpa using h) (by simpa using h'))
    · exact h1 (Complex.ext (by simpa using h) (by simpa using h'))
  · rw [if_neg (not_lt.2 h.le),
      Complex.arg_neg_eq_arg_sub_pi_of_im_pos (h.trans_eq him.symm)]
    push_cast
    ring

end PointedDiagram

end FloerAnalysis

end
