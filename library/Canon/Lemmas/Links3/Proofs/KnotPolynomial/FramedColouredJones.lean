import Canon.Bridge.Proofs.KnotPolynomial.FramedLinkFunction
import Canon.ColoredJones.LinkFunction

/-!
# The coloured Jones function of a framed link from a diagram

`Canon.LinkDiagram.framedColoredJones` computes a function of the colours of the components from
the coloured brackets of an oriented code.  The coloured Jones function of a framed link,
`ColoredJones.IsColoredJonesFunction`, is the quantum trace of a braid that closes to the link.
If the code is a diagram of the framed link, the two functions agree when the components of the
code are matched with those of the link: the variable of the one is the inverse `A = T⁻¹` of the
variable of the other.

## Main results

* `Published3.Links.framedColoredJones_eq_invert`: the two functions agree.
-/

noncomputable section

open LaurentPolynomial

namespace Published3.Links

open Canon.Skein.SpaceBracket

/-- A component of colour zero makes the coloured Jones function of a diagram vanish. -/
theorem framedColoredJones_eq_zero (D : Canon.LinkDiagram) {n : D.Component → ℕ} {i : D.Component}
    (hi : n i = 0) : D.framedColoredJones n = 0 := by
  have he : (Fintype.piFinset fun i : D.Component =>
      (Polynomial.Chebyshev.S ℤ ((n i : ℤ) - 1)).support) = ∅ :=
    Finset.eq_empty_of_forall_notMem fun m hm => by
      have h := Fintype.mem_piFinset.1 hm i
      rw [hi] at h
      simp at h
  rw [Canon.LinkDiagram.framedColoredJones, Canon.LinkDiagram.coloredBracket,
    Canon.LinkDiagram.decoratedBracket, he, Finset.sum_empty, mul_zero]

/-- A component of colour zero makes the coloured Jones function of a framed link vanish. -/
theorem isColoredJonesFunction_eq_zero {p : ℕ} {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) p}
    {J : (Fin p → ℕ) → ℤ[T;T⁻¹]} (hJ : ColoredJones.IsColoredJonesFunction K J) {n : Fin p → ℕ}
    {i : Fin p} (hi : n i = 0) : J n = 0 := by
  obtain ⟨m, w, K₁, c, ⟨f, hf⟩, -, -, -, hc, hJ⟩ := hJ
  have hcf : c (f i) = i := by
    obtain ⟨t, ht⟩ := hc (f i)
    exact (K₁.toLink.injective
      (ht.trans (Braid.ClosedBraid.apply_zero_of_isClosedBraidFrom hf i).symm)).1
  have he : ColoredJones.states (fun k => n (c k)) = ∅ :=
    Finset.eq_empty_of_forall_notMem fun a ha => by
      have h := ColoredJones.mem_states_iff.1 ha (f i)
      rw [hcf, hi] at h
      exact absurd h (Nat.not_lt_zero _)
  rw [hJ, ColoredJones.quantumTraceB, he, Finset.sum_empty]

/-- **The coloured Jones function of a framed link from a diagram.**  Let the oriented code `D` be
drawn on the link `M` in `ℝ³`, and let an ambient isotopy carry `M` with its blackboard framing to
the framed link `K`, the component `i` of `M` to the component `e i` of `K`.  Let `J` be the
coloured Jones function of `K`.  Then for all colours `n` of the components of `K` the coloured
Jones function of `D`, with the colours of the components on which the components of `D` are drawn,
is `J n` with `T` replaced by `A⁻¹`. -/
theorem framedColoredJones_eq_invert {p : ℕ} {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) p}
    {J : (Fin p → ℕ) → ℤ[T;T⁻¹]} (hJ : ColoredJones.IsColoredJonesFunction K J)
    {D : Canon.LinkDiagram} {M : Canon.Link} (W : D.Drawing M) {e : Fin M.numComponents ≃ Fin p}
    (he : (M.blackboard W.generic.immersed).IsIsotopicVia K.toPeriodOneFramed e) (n : Fin p → ℕ) :
    D.framedColoredJones (fun x => n (e (W.componentEquiv x))) = invert (J n) := by
  classical
  obtain rfl : J = ColoredJones.linkFunction K :=
    ColoredJones.IsColoredJonesFunction.unique hJ
      (ColoredJones.IsColoredJonesFunction.existsUnique K).choose_spec.1
  set κ : D.Component ≃ Fin p := W.componentEquiv.trans e with hκ
  have hD : D.RepresentsFramed K.toPeriodOneFramed := ⟨M, W.toVisits.isProjectionOf, e, he⟩
  have hlk : ∀ x y, D.doubledLinkingMatrix x y =
      2 * K.toPeriodOneFramed.linkingMatrix (κ x) (κ y) := fun x y =>
    (W.toVisits.doubledLinkingMatrix_eq W.componentEquiv W.componentEquiv_componentAt x y).trans
      (congrArg (2 * ·) (he.linkingMatrix_eq _ _).symm)
  have hs : ∀ x, D.selfWrithe x = K.toPeriodOneFramed.framingNumber (κ x) := fun x => by
    refine mul_left_cancel₀ (two_ne_zero (α := ℤ)) ?_
    rw [← D.doubledLinkingMatrix_self, hlk]
    exact congrArg (2 * ·) (dif_pos rfl)
  have hc := fun j : Fin p → ℕ => W.eventually_cable_represents he j
  by_cases h0 : ∃ i, n i = 0
  · obtain ⟨i, hi⟩ := h0
    rw [framedColoredJones_eq_zero D (i := κ.symm i) (by
      show n (κ (κ.symm i)) = 0
      rwa [Equiv.apply_symm_apply]), isColoredJonesFunction_eq_zero hJ hi, map_zero]
  · obtain ⟨m, rfl⟩ : ∃ m : Fin p → ℕ, n = fun i => m i + 1 :=
      ⟨fun i => n i - 1, funext fun i =>
        (Nat.sub_add_cancel (Nat.pos_of_ne_zero (not_exists.1 h0 i))).symm⟩
    have h := Canon.LinkDiagram.evalAt_decoratedBracket_eq_threadValue (F := K.toPeriodOneFramed)
      (isUnit_T (R := ℤ) 1).unit κ
      (fun j _ hP => hD.evalAt_cable_eq (F := K.toPeriodOneFramed) _ κ hlk hc j hP)
      fun i => Polynomial.Chebyshev.S ℤ (m i : ℤ)
    simp only [Polynomial.Chebyshev.map_S] at h
    have h2 := (Canon.evalAt_variable _).symm.trans h
    rw [Canon.LinkDiagram.framedColoredJones, K.invert_linkFunction_eq_threadValue m]
    refine congrArg₂ (fun a b => C a * b) ?_ (Eq.trans ?_ h2)
    · refine Fintype.prod_equiv κ _ _ fun x => ?_
      rw [hs]
      simp [hκ]
    · rw [Canon.LinkDiagram.coloredBracket]
      refine congrArg _ (funext fun x => ?_)
      simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      rfl

/-- The components of a diagram of a framed link are matched with those of the link so that the
coloured Jones functions agree. -/
theorem exists_framedColoredJones_eq_invert {p : ℕ}
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) p} {J : (Fin p → ℕ) → ℤ[T;T⁻¹]}
    (hJ : ColoredJones.IsColoredJonesFunction K J) {D : Canon.LinkDiagram}
    (hD : D.RepresentsFramed K.toPeriodOneFramed) :
    ∃ κ : D.Component ≃ Fin p, ∀ n : Fin p → ℕ,
      D.framedColoredJones (fun x => n (κ x)) = invert (J n) := by
  obtain ⟨M, hM, e, he⟩ := hD
  obtain ⟨W⟩ := hM.nonempty_drawing
  exact ⟨W.componentEquiv.trans e, fun n => framedColoredJones_eq_invert hJ W he n⟩

end Published3.Links

end
