/-
The `n`-equivalence of knots in the proofs and officially.
-/
import Canon.Bridge.Proofs.Knot.VassilievOrder
import Canon.Lemmas.Vassiliev.NEquivalence

/-!
# The `n`-equivalence of knots

The types of knots in the proofs are the official knot types, and two knots are `n`-equivalent in
the sense of `Canon.IsNEquivalent` exactly if their types are officially `n`-equivalent.  The proofs
also allow negative `n`; then any two knots are `n`-equivalent.

## Main definitions and results

* `Published2.Links.NEquivalence.knotTypeEquiv`: the knot types agree.
* `Published2.Links.NEquivalence.isNEquivalent_iff`: the `n`-equivalences agree.
* `Published2.Links.NEquivalence.isNEquivalent_of_neg`: the case of a negative order.
-/

noncomputable section

open scoped Manifold

namespace Published2.Links.NEquivalence

/-- **Knot types agree**: the official knot types are the knot types of the proofs, oriented knots
in `ℝ³` up to ambient isotopy. -/
def knotTypeEquiv : KnotType ≃ Canon.KnotType :=
  Equiv.ofBijective
    (Function.surjInv Knot.Link.knotType_surjective · |>.toPeriodOneKnot.type)
    ⟨fun T T' h => (Function.surjInv_eq Knot.Link.knotType_surjective T).symm.trans
      ((Knot.Link.knotType_eq_iff.2 (Knot.Link.type_toPeriodOneKnot_eq_iff.1 h)).trans
        (Function.surjInv_eq Knot.Link.knotType_surjective T')), fun T => by
      obtain ⟨K, rfl⟩ := Quotient.exists_rep T
      obtain ⟨L, hL⟩ := Knot.Link.exists_toPeriodOneKnot_type_eq K
      exact ⟨L.knotType, (Knot.Link.type_toPeriodOneKnot_eq_iff.2 (Knot.Link.knotType_eq_iff.1
        (Function.surjInv_eq Knot.Link.knotType_surjective _))).trans hL⟩⟩

/-- The type of an official knot is the type of the knot run once in the time one. -/
theorem knotTypeEquiv_knotType (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    knotTypeEquiv L.knotType = L.toPeriodOneKnot.type :=
  Knot.Link.type_toPeriodOneKnot_eq_iff.2 (Knot.Link.knotType_eq_iff.1
    (Function.surjInv_eq Knot.Link.knotType_surjective _))

/-- **The `n`-equivalences agree**: for every `n ≥ 0` two knots are `n`-equivalent in the sense of
the proofs exactly if their knot types are officially `n`-equivalent. -/
theorem isNEquivalent_iff {n : ℕ} {K K' : Canon.Knot} :
    Canon.IsNEquivalent n K K' ↔
      Vassiliev.NEquivalent n (knotTypeEquiv.symm K.type) (knotTypeEquiv.symm K'.type) := by
  obtain ⟨L, hL⟩ := Knot.Link.exists_toPeriodOneKnot_type_eq K
  obtain ⟨L', hL'⟩ := Knot.Link.exists_toPeriodOneKnot_type_eq K'
  have h : Canon.IsNEquivalent n K K' ↔
      Canon.IsNEquivalent n L.toPeriodOneKnot L'.toPeriodOneKnot := by
    simp only [Canon.IsNEquivalent, hL, hL']
  rw [h, ← Knot.Link.forall_isVassilievOfOrderLE_eq_iff_isNEquivalent.{0},
    ← Vassiliev.nEquivalent_knotType_iff, ← hL, ← hL', ← knotTypeEquiv_knotType,
    ← knotTypeEquiv_knotType, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- A knot is a singular knot without double points. -/
def singularKnot (K : Canon.Knot) : Canon.SingularKnot where
  toFun := K.curve
  smooth := K.contDiff_curve
  periodic := K.periodic_curve
  deriv_ne_zero := K.deriv_curve_ne_zero
  eq_or_eq _ _ _ h _ := .inl (K.coe_eq_of_curve_eq h)
  transverse _ _ h hne := absurd (K.coe_eq_of_curve_eq h) hne
  finite_doublePoints := Set.finite_empty.subset fun _ ⟨_, _, hne, hs, ht⟩ =>
    hne (K.coe_eq_of_curve_eq (hs.trans ht.symm))

/-- A knot has no double points. -/
theorem doublePoints_singularKnot (K : Canon.Knot) : (singularKnot K).doublePoints = ∅ :=
  Finset.eq_empty_of_forall_notMem fun p hp => by
    obtain ⟨s, t, hne, hs, ht⟩ := Canon.SingularKnot.mem_doublePoints.1 hp
    exact hne (K.coe_eq_of_curve_eq (hs.trans ht.symm))

/-- An invariant of negative order is zero, so any two knots are `n`-equivalent for negative `n`. -/
theorem isNEquivalent_of_neg {n : ℤ} (hn : n < 0) (K K' : Canon.Knot) :
    Canon.IsNEquivalent n K K' := by
  intro A _ v hv
  have h : ∀ K : Canon.Knot, v K.type = 0 := fun K => by
    have : IsEmpty (singularKnot K).doublePoints := by
      rw [doublePoints_singularKnot]
      infer_instance
    have := hv (singularKnot K) (by rw [Canon.SingularKnot.numDoublePoints]; omega)
      (fun _ => K.type) fun ε => ⟨fun _ => K.curve,
        ⟨K.contDiff_curve.comp contDiff_snd, rfl, fun _ _ => ⟨K, rfl⟩, fun p => isEmptyElim p⟩,
        K, rfl, rfl⟩
    simpa [Canon.SingularKnot.resolutionSum] using this
  rw [h, h]

end Published2.Links.NEquivalence

end
