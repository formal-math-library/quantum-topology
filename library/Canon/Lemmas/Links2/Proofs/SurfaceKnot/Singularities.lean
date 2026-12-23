import Canon.Lemmas.Links2.Proofs.SurfaceKnot.Rules
import Canon.Published2.SurfaceDiagram.Singularities

/-!
# Singularities of the projections of a family of surfaces

The proof of the invariance of the state sum has its own projection, multiple points and condition
of general position for the members of a family of surfaces. The projection and the multiple points
are the official ones. The proof's condition on branch points is weaker than the official one, which
asks for a Whitney umbrella: it leaves out the mixed second derivative. With this one condition
added, the proof's general position is the official one.

## Main results

* `Published2.Links.SurfaceKnot.projection_member`: the projections agree.
* `Published2.Links.SurfaceKnot.isMultiplePoint_iff`: the multiple points agree.
* `Published2.Links.SurfaceKnot.hasNondegenerateBranchPoints_iff`: what Whitney umbrellas ask for in
  addition to the proof's condition on branch points.
* `Published2.Links.SurfaceKnot.hasGenericProjection_iff`: the official general position is the
  proof's with Whitney umbrellas.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Published2.Links.SurfaceKnot

open _root_.SurfaceKnot (Atlas Family E2 E3 E4)
open Published2.SurfaceDiagram

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M] {A : Atlas M}
  (e : Family A) (t : ℝ)

/-- The projection of a member of a family is the official projection of this surface-knot. -/
theorem projection_member : projection (member e t) = e.shadow t := rfl

/-- The multiple points of a member of a family are those of the official projection. -/
theorem isMultiplePoint_iff {n : ℕ} (p : Fin n → M) :
    IsMultiplePoint (projection (member e t)) p ↔ e.IsMultiple t p :=
  ⟨fun h => ⟨h.injective, h.apply_eq⟩, fun h => ⟨h.1, h.2⟩⟩

/-- The differential of the projection is that of the official surface-knot. -/
theorem shadowDeriv_member (a : M) : (member e t).shadowDeriv a = e.shadowDeriv t a := rfl

/-- The second derivative along one vector is the official second differential. -/
theorem shadowHessian_member (a : M) (v : E2) :
    (member e t).shadowHessian a v v = e.shadowSecond t a v :=
  (e.shadowSecond_eq a v).symm

/-- The condition for an umbrella holds for all vectors in the kernel and outside of it if it does
so for one pair of vectors. -/
theorem linearIndependent_of_umbrella {L : E2 →L[ℝ] E3} {H : E2 →L[ℝ] E2 →L[ℝ] E3} {v w : E2}
    (hv : L v = 0) (hli : LinearIndependent ℝ ![L w, H v v, H v w]) {v' w' : E2} (hv0 : v' ≠ 0)
    (hv' : L v' = 0) (hw' : L w' ≠ 0) : LinearIndependent ℝ ![L w', H v' v', H v' w'] := by
  have hvw : LinearIndependent ℝ ![v, w] := by
    rw [LinearIndependent.pair_iff]
    intro p q hpq
    have h1 := congrArg L hpq
    simp only [map_add, map_smul, hv, smul_zero, zero_add, map_zero] at h1
    have hq : q = 0 := (smul_eq_zero.1 h1).resolve_right (hli.ne_zero 0)
    subst hq
    have hv0 : v ≠ 0 := fun h0 => hli.ne_zero 1 (by simp [h0])
    simp only [zero_smul, add_zero] at hpq
    exact ⟨(smul_eq_zero.1 hpq).resolve_right hv0, rfl⟩
  have hrep : ∀ x : E2, ∃ p q : ℝ, x = p • v + q • w := fun x => by
    set B := basisOfLinearIndependentOfCardEqFinrank hvw (by simp) with hB
    refine ⟨B.repr x 0, B.repr x 1, ?_⟩
    conv_lhs => rw [← B.sum_repr x]
    simp [hB, Fin.sum_univ_two]
  obtain ⟨p, q, rfl⟩ := hrep v'
  obtain ⟨r, s, rfl⟩ := hrep w'
  simp only [map_add, map_smul, hv, smul_zero, zero_add] at hv' hw'
  obtain rfl : q = 0 := (smul_eq_zero.1 hv').resolve_right (hli.ne_zero 0)
  have hp : p ≠ 0 := fun h0 => hv0 (by simp [h0])
  have hs : s ≠ 0 := fun h0 => hw' (by simp [h0])
  refine Fintype.linearIndependent_iff.2 fun g hg => ?_
  have h := Fintype.linearIndependent_iff.1 hli
    ![g 0 * s, g 1 * (p * p) + g 2 * (p * r), g 2 * (p * s)] (by
      rw [← hg, Fin.sum_univ_three, Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_add, map_smul, hv,
        zero_smul, add_zero, smul_zero, zero_add, smul_apply]
      module)
  have e0 := h 0; have e1 := h 1; have e2 := h 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_eq_zero, hs, hp,
    or_false, or_self] at e0 e1 e2
  rw [e2, zero_mul, add_zero, mul_eq_zero, mul_self_eq_zero] at e1
  exact Fin.forall_fin_succ.2 ⟨e0, Fin.forall_fin_two.2 ⟨e1.resolve_right hp, e2⟩⟩

variable {e t} in
/-- A Whitney umbrella is a nondegenerate branch point in the sense of the proof. -/
theorem of_isWhitneyUmbrella {a : M} (h : (member e t).IsWhitneyUmbrella a) :
    e.shadowDeriv t a ≠ 0 ∧ ∀ v, v ≠ 0 → e.shadowDeriv t a v = 0 →
      ∀ z, e.shadowDeriv t a z ≠ e.shadowSecond t a v := by
  obtain ⟨v, w, hv, hli⟩ := h
  refine ⟨fun h0 => hli.ne_zero 0 (by simp [shadowDeriv_member, h0]), fun u hu hDu z hz => ?_⟩
  rw [← shadowHessian_member] at hz
  rcases eq_or_ne (e.shadowDeriv t a z) 0 with h0 | h0
  · exact (linearIndependent_of_umbrella hv hli hu hDu (hli.ne_zero 0)).ne_zero 1 (hz.symm.trans h0)
  · exact (linearIndependent_of_umbrella hv hli hu hDu h0).injective.ne
      (show (0 : Fin 3) ≠ 1 by decide) hz

/-- **Whitney umbrellas.** The branch points of a member of a family are nondegenerate in the
official sense, that is Whitney umbrellas, exactly when they are so in the sense of the proof and,
for `v ≠ 0` in the kernel of the differential and `w` outside the kernel, the mixed second
derivative along `v` and `w` leaves the plane of the derivative along `w` and the second derivative
along `v`. -/
theorem hasNondegenerateBranchPoints_iff :
    HasNondegenerateBranchPoints (member e t) ↔ e.HasNondegenerateBranches t ∧
      ∀ a v w, v ≠ 0 → e.shadowDeriv t a v = 0 → e.shadowDeriv t a w ≠ 0 →
        (member e t).shadowHessian a v w ∉
          Submodule.span ℝ {e.shadowDeriv t a w, e.shadowSecond t a v} := by
  simp only [Submodule.mem_span_pair, not_exists, ← shadowHessian_member]
  constructor
  · refine fun h => ⟨fun a ha => of_isWhitneyUmbrella (h a ha), fun a v w hv0 hv hw p q hpq => ?_⟩
    obtain ⟨_, _, hv', hli⟩ := h a fun h => hv0 ((injective_iff_map_eq_zero _).1 h _ hv)
    have := Fintype.linearIndependent_iff.1 (linearIndependent_of_umbrella hv' hli hv0 hv hw)
      ![p, q, -1] (by simp [Fin.sum_univ_three, hpq, shadowDeriv_member]) 2
    simp at this
  · rintro ⟨h, h'⟩ (a : M) ha
    obtain ⟨h0, h1⟩ := h a ha
    obtain ⟨v, hv, hv0⟩ : ∃ v, e.shadowDeriv t a v = 0 ∧ v ≠ 0 := by
      by_contra! hne
      exact ha ((injective_iff_map_eq_zero _).2 hne)
    obtain ⟨w, hw⟩ : ∃ w, e.shadowDeriv t a w ≠ 0 := by
      by_contra! hne
      exact h0 (ContinuousLinearMap.ext hne)
    refine ⟨v, w, hv, Fintype.linearIndependent_iff.2 fun g hg => ?_⟩
    rw [Fin.sum_univ_three] at hg
    change g 0 • e.shadowDeriv t a w + g 1 • (member e t).shadowHessian a v v +
      g 2 • (member e t).shadowHessian a v w = 0 at hg
    have g2 : g 2 = 0 := by
      by_contra hg2
      refine h' a v w hv0 hv hw (-(g 2)⁻¹ * g 0) (-(g 2)⁻¹ * g 1) ?_
      refine Eq.trans ?_ (inv_smul_smul₀ hg2 ((member e t).shadowHessian a v w))
      rw [eq_neg_of_add_eq_zero_right hg]
      module
    have g1 : g 1 = 0 := by
      by_contra hg1
      refine h1 v hv0 hv ((-(g 1)⁻¹ * g 0) • w) ?_
      rw [g2, zero_smul, add_zero] at hg
      rw [← shadowHessian_member, map_smul]
      refine Eq.trans ?_ (inv_smul_smul₀ hg1 ((member e t).shadowHessian a v v))
      rw [eq_neg_of_add_eq_zero_right hg]
      module
    have g0 : g 0 = 0 := by
      rw [g1, g2, zero_smul, zero_smul, add_zero, add_zero] at hg
      exact (smul_eq_zero.1 hg).resolve_right hw
    exact Fin.forall_fin_succ.2 ⟨g0, Fin.forall_fin_two.2 ⟨g1, g2⟩⟩

/-- **General position.** The projection of a member of a family is generic in the official sense
exactly when it is so in the sense of the proof and its branch points are Whitney umbrellas. -/
theorem hasGenericProjection_iff :
    (member e t).HasGenericProjection ↔
      e.IsRegularAt t ∧ HasNondegenerateBranchPoints (member e t) := by
  refine ⟨fun h => ⟨isRegularAt h, fun a ha => ((h _).immersed_or_umbrella a rfl).resolve_left ha⟩,
    fun ⟨h, hb⟩ x => ?_⟩
  have hn : ∀ {n : ℕ} (p : Fin n → M), Function.Injective p →
      (∀ i, (member e t).shadow (p i) = x) → e.IsMultiple t p :=
    fun p hp hx => ⟨hp, fun i j => (hx i).trans (hx j).symm⟩
  refine ⟨fun a _ => or_iff_not_imp_left.2 (hb a), fun a b ha hb' hna => ?_,
    fun (a b : M) (hab : a ≠ b) ha hb' => ?_,
    fun (a b c : M) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) ha hb' hc => ?_,
    fun p hp hx => h.no_quadruple p (hn p hp hx)⟩
  · exact h.branch_alone a b hna (hb'.trans ha.symm)
  · rw [normal_member e t a, normal_member e t b,
      ← _root_.SurfaceKnot.cross₃_ne_zero_iff_linearIndependent]
    refine h.double ![a, b] (hn _ ?_ ?_)
    · simp [← List.nodup_ofFn, hab]
    · simp [Fin.forall_fin_two, ha, hb']
  · rw [normal_member e t a, normal_member e t b, normal_member e t c,
      ← _root_.SurfaceKnot.det₃_ne_zero_iff_linearIndependent]
    refine h.triple ![a, b, c] (hn _ ?_ ?_)
    · simp [← List.nodup_ofFn, hab, hac, hbc]
    · simp [Fin.forall_fin_succ, ha, hb', hc]

end Published2.Links.SurfaceKnot
