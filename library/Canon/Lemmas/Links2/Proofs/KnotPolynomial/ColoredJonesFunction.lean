import Canon.Bridge.Proofs.KnotPolynomial.FramedLinkFunction
import Canon.Bridge.Proofs.Surgery.Blackboard
import Canon.Lemmas.Links2.Proofs.Diagram.OrientedCode
import Canon.Lemmas.Links2.Proofs.Knot.BlackboardFraming
import Canon.Other.Proofs.KnotPolynomial.ColoredJonesFunction
import Canon.Other.Proofs.Lemmas.Skein.Slide.ProjectionBridge

/-!
# The coloured Jones function of a framed link

The proofs compute the coloured Jones function of a framed link from a planar code of the link with
its blackboard framing: the variables are the colours of the components of the code, numbered by a
bijection, and the values lie in `ℤ[q^(±1/4)]`. Officially a function `J` of the colours, with
values in `ℤ[T, T⁻¹]`, is the coloured Jones function of a framed link if it is the quantum trace of
a braid that closes to the link (`ColoredJones.IsColoredJonesFunction`). With `T⁻¹` for `q^(1/4)`
the two are the same function.

## Main results

* `isColoredJonesFunction_iff`: let a code be the vertical projection of a link with the vertical
  framing, its components numbered like those of the link. A function is the official coloured Jones
  function of the framed link exactly when it is the function that the proofs read off the code.
* `exists_isBlackboard`: every planar code is such a projection.
-/

noncomputable section

open scoped Manifold
open LaurentPolynomial

namespace Published2.Links.KnotPolynomial

open Canon Canon.LinkDiagram Canon.Skein.SpaceBracket

variable {D : Canon.LinkDiagram}

/-- Let a code be the projection of a link `F` whose blackboard framing is isotopic to the framed
link `G`. A coloured bracket of the code is the bracket of `G` threaded with the Chebyshev
polynomials of the colours, for any matching of the components along the strands. -/
theorem coloredBracket_eq_threadValue {F : Canon.Link} {G : Canon.SpatialFramedLink}
    {strand : Fin D.numCrossings × Bool → Fin F.numComponents × ℝ}
    (h : D.IsProjectionVia F strand) (hF : F.IsGeneric)
    {u : Fin F.numComponents ≃ Fin G.numComponents}
    (hu : (F.blackboard hF.immersed).IsIsotopicVia G u) (e : D.Component ≃ Fin F.numComponents)
    (he : ∀ v, e (D.componentAt v) = (strand v).1) (c : Fin G.numComponents → ℤ) :
    D.coloredBracket (c ∘ e.trans u) = threadValue (isUnit_T (R := ℤ) 1).unit G.toFramedLink
      fun i => Polynomial.Chebyshev.S ℤ[T;T⁻¹] (c i) := by
  let W : D.Drawing F :=
    ⟨IsProjectionVia.visits hF h,
        ((Finite.equivFin _).trans (finCongr (IsProjectionVia.visits hF h).free.symm)).symm⟩
  have hD : D.RepresentsFramed G := ⟨F, ⟨hF, strand, h⟩, u, hu⟩
  have hπ : ∀ v, (e.trans W.componentEquiv.symm) (D.componentAt v) = D.componentAt v := fun v => by
    rw [Equiv.trans_apply, he, W.componentAt_eq]
    rfl
  have hce : c ∘ e.trans u = (c ∘ W.componentEquiv.trans u) ∘ e.trans W.componentEquiv.symm := by
    ext x
    simp
  have hlk : ∀ x y, D.doubledLinkingMatrix x y =
      2 * G.linkingMatrix (W.componentEquiv.trans u x) (W.componentEquiv.trans u y) := fun x y =>
    (W.toVisits.doubledLinkingMatrix_eq W.componentEquiv W.componentEquiv_componentAt x y).trans
      (congrArg (2 * ·) (hu.linkingMatrix_eq _ _).symm)
  rw [hce, coloredBracket_comp_eq _ hπ, ← evalAt_variable (D.coloredBracket _)]
  refine (evalAt_decoratedBracket_eq_threadValue _ (F := G) (W.componentEquiv.trans u)
    (fun j _ hP => hD.evalAt_cable_eq _ (W.componentEquiv.trans u) hlk
      (fun j => W.eventually_cable_represents hu j) j hP)
    fun i => Polynomial.Chebyshev.S ℤ (c i)).trans ?_
  simp [Polynomial.Chebyshev.map_S]

variable {p : ℕ} {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) p}

/-- A link with the vertical framing is isotopic to the same link with the horizontal normal field
of its immersed projection, both read in period one. -/
theorem isIsotopicVia_of_isBlackboard (hK : K.IsBlackboard)
    (h : ∀ i t, deriv (K.toLink.toPeriodOne.shadow i) t ≠ 0) :
    (K.toLink.toPeriodOne.blackboard h).IsIsotopicVia K.toPeriodOneFramed (Equiv.refl (Fin p)) :=
  Canon.SpatialFramedLink.isIsotopicVia_of_framingNumber_eq
    (F := K.toLink.toPeriodOne.blackboard h) (G := K.toPeriodOneFramed) (Equiv.refl (Fin p))
    Canon.AmbientIsotopy.refl (fun _ => .id) (fun _ _ => rfl) fun i => hK.framingNumber_eq i

/-- Let a code be the vertical projection of a link with the vertical framing, its components
numbered along the strands. The function that the proofs read off the code is the coloured Jones
function of the framed link, with `T⁻¹` for the fourth root of `q`. -/
theorem coloredJonesFunction_eq_linkFunction (hK : K.IsBlackboard)
    {strand : Fin D.numCrossings × Bool → Fin p × ℝ}
    (h : D.IsProjectionVia K.toLink.toPeriodOne strand) (hg : K.toLink.toPeriodOne.IsGeneric)
    (e : Fin p ≃ D.Component) (he : ∀ v, e (strand v).1 = D.componentAt v) (n : Fin p → ℕ) :
    D.coloredJonesFunction e n =
      Canon.RootLaurent.of 4 (invert (ColoredJones.linkFunction K n)) := by
  classical
  rw [coloredJonesFunction]
  congr 1
  by_cases h0 : ∃ i, n i = 0
  · obtain ⟨i, hi⟩ := h0
    have hl : ColoredJones.linkFunction K n = 0 := by
      obtain ⟨m, w, c, hc, hJ⟩ := K.exists_isLabelledClosure_linkFunction
      obtain ⟨k, hk⟩ := hc.surjective i
      rw [hJ, ColoredJones.quantumTraceB]
      have hst : ColoredJones.states (fun k => n (c k)) = ∅ := by
        rw [ColoredJones.states, Fintype.piFinset_eq_empty]
        exact ⟨k, by rw [hk, hi, Finset.range_zero]⟩
      rw [hst, Finset.sum_empty]
    have hr : (D.coloredBracket fun x => ((n (e.symm x) : ℕ) : ℤ) - 1) = 0 := by
      have hempty : Fintype.piFinset (fun x => (Polynomial.Chebyshev.S ℤ
          (((n (e.symm x) : ℕ) : ℤ) - 1)).support) = ∅ := by
        rw [Fintype.piFinset_eq_empty]
        exact ⟨e i, by simp [hi]⟩
      rw [coloredBracket, decoratedBracket, hempty, Finset.sum_empty]
    rw [hl, framedColoredJones, hr, mul_zero, map_zero]
  · obtain ⟨m, rfl⟩ : ∃ m : Fin p → ℕ, n = fun i => m i + 1 := ⟨fun i => n i - 1,
      funext fun i => (Nat.succ_pred_eq_of_ne_zero fun hi => h0 ⟨i, hi⟩).symm⟩
    have hu := isIsotopicVia_of_isBlackboard hK hg.immersed
    have he' : ∀ v, e.symm (D.componentAt v) = (strand v).1 := fun v => by
      rw [← he, Equiv.symm_apply_apply]
    have hw : ∀ x, D.selfWrithe x = K.toPeriodOneFramed.framingNumber (e.symm x) := fun x => by
      refine mul_left_cancel₀ (two_ne_zero (α := ℤ)) ?_
      rw [← doubledLinkingMatrix_self, h.doubledLinkingMatrix_eq hg e.symm he']
      exact congrArg _ ((dif_pos rfl).trans (hK.framingNumber_eq _).symm)
    rw [K.invert_linkFunction_eq_threadValue, framedColoredJones]
    refine congrArg₂ (fun a b => C a * b) (Fintype.prod_equiv e.symm _ _ fun x => ?_)
      (Eq.trans (congrArg _ (funext fun x => ?_))
        (coloredBracket_eq_threadValue h hg hu e.symm he' fun i => (m i : ℤ)))
    · rw [hw]
      push_cast
      ring_nf
    · push_cast
      exact add_sub_cancel_right _ _

/-- **Coloured Jones functions agree.** Let the code `D` be the vertical projection of a link with
the vertical framing, its components numbered along the strands. A function `J` is the official
coloured Jones function of the framed link exactly when, with `T⁻¹` for the fourth root of `q`, it
is the function that the proofs read off `D`. -/
theorem isColoredJonesFunction_iff (hK : K.IsBlackboard)
    {strand : Fin D.numCrossings × Bool → Fin p × ℝ}
    (h : D.IsProjectionVia K.toLink.toPeriodOne strand) (hg : K.toLink.toPeriodOne.IsGeneric)
    (e : Fin p ≃ D.Component) (he : ∀ v, e (strand v).1 = D.componentAt v)
    {J : (Fin p → ℕ) → ℤ[T;T⁻¹]} :
    ColoredJones.IsColoredJonesFunction K J ↔
      ∀ n, D.coloredJonesFunction e n = Canon.RootLaurent.of 4 (invert (J n)) := by
  have hl : ColoredJones.IsColoredJonesFunction K (ColoredJones.linkFunction K) :=
    (ColoredJones.IsColoredJonesFunction.existsUnique K).choose_spec.1
  refine ⟨fun hJ n => ?_, fun hJ => ?_⟩
  · rw [(ColoredJones.IsColoredJonesFunction.existsUnique K).unique hJ hl]
    exact coloredJonesFunction_eq_linkFunction hK h hg e he n
  · convert hl using 1
    refine funext fun n => invert.injective ((Canon.RootLaurent.of 4).injective ?_)
    rw [← hJ, coloredJonesFunction_eq_linkFunction hK h hg e he]

/-- Every planar code is the vertical projection of a link with the vertical framing, its components
numbered along the strands. -/
theorem exists_isBlackboard (h : D.IsPlanar) :
    ∃ (p : ℕ) (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) p)
      (strand : Fin D.numCrossings × Bool → Fin p × ℝ) (e : Fin p ≃ D.Component),
      K.IsBlackboard ∧ K.toLink.toPeriodOne.IsGeneric ∧
        D.IsProjectionVia K.toLink.toPeriodOne strand ∧
          ∀ v, e (strand v).1 = D.componentAt v := by
  obtain ⟨p, E, hE⟩ := Diagram.exists_planeDiagram h
  obtain ⟨L, hL⟩ := E.exists_isProjectionOf
  obtain ⟨hg, strand, hs⟩ := (Diagram.isCodeOf_iff hL).1 hE
  obtain ⟨K, hK, hb⟩ := (BlackboardFraming.exists_isBlackboard_iff
    (M := L.toPeriodOne) (Equiv.refl (Fin p))).2 hg.immersed
  obtain rfl : K.toLink = L := hK.trans (Knot.Link.ofPeriodOne_toPeriodOne L)
  obtain ⟨κ, hκ⟩ := (IsProjectionVia.visits hg hs).exists_componentEquiv
  exact ⟨p, K, strand, κ.symm, hb, hg, hs, fun v => κ.symm_apply_eq.2 (hκ v).symm⟩

end Published2.Links.KnotPolynomial
