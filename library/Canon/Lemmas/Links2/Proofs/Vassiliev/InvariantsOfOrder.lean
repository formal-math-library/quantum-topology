import Canon.Bridge.Proofs.Knot.VassilievOrder
import Canon.Other.Proofs.FiniteType.Vassiliev
import Canon.Vassiliev.Symbol

/-!
# The module of Vassiliev invariants of bounded order in two versions

`Vassiliev.invariantsOfOrderLE R 1 d` is a module of functions on parametrized knots, and
`Canon.vassilievInvariants R n` is a module of functions on knot types, for an integer `n`. To
compose with the map that assigns to a knot its type is an isomorphism from the second onto the
first when `n = d` is a natural number. For negative `n` the second module is zero.

## Main results

* `Published2.Links.Vassiliev.mem_invariantsOfOrderLE_iff`: the functions in the first module are
  exactly those induced by a function in the second.
* `Published2.Links.Vassiliev.invariantsEquiv`: the two modules are isomorphic.
* `Published2.Links.Vassiliev.vassilievInvariants_eq_bot`: the second one for negative orders.
-/

noncomputable section

open scoped Manifold

namespace Published2.Links.Vassiliev

/-- The knot type of a parametrized knot of period `2π`. -/
def knotType (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) : Canon.KnotType :=
  K.toPeriodOneKnot.type

/-- Two parametrized knots have one type exactly when they are isotopic. -/
theorem knotType_eq_iff {K K' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} :
    knotType K = knotType K' ↔ K.IsotopicB K' :=
  Knot.Link.type_toPeriodOneKnot_eq_iff

/-- Every knot type is the type of a parametrized knot. -/
theorem knotType_surjective : Function.Surjective knotType := by
  intro κ
  obtain ⟨K, rfl⟩ := Quotient.exists_rep κ
  exact Knot.Link.exists_toPeriodOneKnot_type_eq K

variable (R : Type*) [CommRing R]

/-- **Vassiliev invariants of order at most `d` agree.** A function of parametrized knots is in
`Vassiliev.invariantsOfOrderLE R 1 d` exactly when it is the composite of the knot type with a
function in `Canon.vassilievInvariants R d`. -/
theorem mem_invariantsOfOrderLE_iff (d : ℕ)
    (w : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 → R) :
    w ∈ _root_.Vassiliev.invariantsOfOrderLE R 1 d ↔
      ∃ v ∈ Canon.vassilievInvariants R d, v ∘ knotType = w := by
  constructor
  · intro hw
    have hfac : (w ∘ Function.surjInv knotType_surjective) ∘ knotType = w := funext fun K =>
      hw.1 _ _ (knotType_eq_iff.1 (Function.surjInv_eq knotType_surjective (knotType K)))
    refine ⟨_, (Knot.Link.isVassilievOfOrderLE_iff_isVassiliev d _).1 ?_, hfac⟩
    exact (congrArg (Knot.Link.IsVassilievOfOrderLE d) hfac).mpr hw
  · rintro ⟨v, hv, rfl⟩
    exact (Knot.Link.isVassilievOfOrderLE_iff_isVassiliev d v).2 hv

/-- **The modules of Vassiliev invariants of order at most `d` are isomorphic**, by composition
with the knot type: `Canon.vassilievInvariants R d`, whose elements are functions of knot types, and
`Vassiliev.invariantsOfOrderLE R 1 d`, whose elements are functions of parametrized knots. -/
def invariantsEquiv (d : ℕ) :
    Canon.vassilievInvariants R d ≃ₗ[R] _root_.Vassiliev.invariantsOfOrderLE R 1 d :=
  LinearEquiv.ofBijective
    ((LinearMap.funLeft R R knotType).restrict fun v hv =>
      (mem_invariantsOfOrderLE_iff R d _).2 ⟨v, hv, rfl⟩)
    ⟨fun _ _ h => Subtype.ext (knotType_surjective.injective_comp_right (congrArg Subtype.val h)),
      fun w => by
        obtain ⟨v, hv, h⟩ := (mem_invariantsOfOrderLE_iff R d w.1).1 w.2
        exact ⟨⟨v, hv⟩, Subtype.ext h⟩⟩

/-- The isomorphism is the composition with the knot type. -/
@[simp] theorem invariantsEquiv_apply (d : ℕ) (v : Canon.vassilievInvariants R d)
    (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    (invariantsEquiv R d v).1 K = v.1 (knotType K) :=
  rfl

/-- A knot as a singular knot without double points. -/
private def toSingularKnot (K : Canon.Knot) : Canon.SingularKnot where
  toFun := K.curve
  smooth := K.contDiff_curve
  periodic := K.periodic_curve
  deriv_ne_zero := K.deriv_curve_ne_zero
  eq_or_eq _ _ _ h _ := Or.inl (K.coe_eq_of_curve_eq h)
  transverse _ _ h h' := absurd (K.coe_eq_of_curve_eq h) h'
  finite_doublePoints := by
    convert Set.finite_empty
    refine Set.eq_empty_iff_forall_notMem.2 ?_
    rintro p ⟨s, t, hne, hs, ht⟩
    exact hne (K.coe_eq_of_curve_eq (hs.trans ht.symm))

/-- A knot has no double points. -/
private theorem isEmpty_doublePoints (K : Canon.Knot) :
    IsEmpty (toSingularKnot K).doublePoints := by
  refine ⟨fun p => ?_⟩
  obtain ⟨s, t, hne, hs, ht⟩ := (Set.Finite.mem_toFinset _).1 p.2
  exact hne (K.coe_eq_of_curve_eq (hs.trans ht.symm))

/-- For a negative integer `n` the module `Canon.vassilievInvariants R n` is zero: knots are
singular knots with no double points, so an invariant in it vanishes on all of them. -/
theorem vassilievInvariants_eq_bot {n : ℤ} (hn : n < 0) : Canon.vassilievInvariants R n = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun v hv => funext fun κ => ?_
  obtain ⟨K, rfl⟩ := Quotient.exists_rep κ
  have := isEmpty_doublePoints K
  have h := hv (toSingularKnot K) (hn.trans_le (Int.natCast_nonneg _)) (fun _ => K.type) fun ε =>
    ⟨fun _ => K.curve, ⟨K.contDiff_curve.comp contDiff_snd, rfl, fun _ _ => ⟨K, rfl⟩,
      fun p => isEmptyElim p⟩, K, rfl, rfl⟩
  have h0 : v K.type = 0 := by simpa [Canon.SingularKnot.resolutionSum] using h
  exact h0

end Published2.Links.Vassiliev
