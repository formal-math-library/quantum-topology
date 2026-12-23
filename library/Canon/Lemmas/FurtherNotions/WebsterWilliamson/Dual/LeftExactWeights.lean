import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.MixedSheaves

/-!
# The weights after a left exact functor

A left exact functor takes mixed Weil sheaves to mixed ones, if it takes pure sheaves to pure ones.

## Main results

* `WebsterWilliamson.HasPointwiseWeights.map_of_leftExact`
-/

open CategoryTheory Limits StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

open QuotientStack

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {O : Type} [CommRing O] [IsDomain O] [CharZero O] {V : WeilSystem S F O}
  {U : Set ℤ}

/-- The weights after a left exact functor that takes pure sheaves to pure sheaves. It is enough to
know this for the sheaves with a property `Z`, if the given sheaf has it, and if it passes to
subobjects and quotients. -/
theorem HasPointwiseWeights.map_of_leftExact (h : HasPointwiseWeights V U)
    (G : WeilSystem S F O ⥤ WeilSystem T F O) [G.Additive] [PreservesFiniteLimits G]
    (Z : ObjectProperty (WeilSystem S F O)) [Z.IsClosedUnderSubobjects] [Z.IsClosedUnderQuotients]
    (hV : Z V) (hG : ∀ {V u}, Z V → HasStalkWeights V {u} → HasStalkWeights (G.obj V) {u}) :
    HasPointwiseWeights (G.obj V) U := by
  let R : ObjectProperty (WeilSystem S F O) := fun V ↦ Z V → HasPointwiseWeights (G.obj V) U
  have : R.IsClosedUnderIsomorphisms :=
    ⟨fun e h hZ ↦ (h (Z.prop_of_iso e.symm hZ)).of_iso (G.mapIso e.symm)⟩
  refine HasFiniteFiltration.induction (R := R) (Q := hasPureWeight S F O U)
    (fun V hV _ ↦ hasPointwiseWeights_of_isZero (G.map_isZero hV) U) ?_ h hV
  rintro T hT h₁ ⟨u, hu, h₃⟩ hZ
  have := hT.mono_f
  have := hT.epi_g
  have : Mono (cokernel.desc (T.map G).f (T.map G).g (T.map G).zero) :=
    (hT.exact.map_of_mono_of_preservesKernel G inferInstance inferInstance).mono_cokernelDesc
  have : Mono (T.map G).f := inferInstanceAs (Mono (G.map T.f))
  have h₄ : HasPointwiseWeights (T.map G).X₃ U :=
    (hG (Z.prop_of_epi T.g hZ) (isPointwisePure_iff.1 h₃)).hasPointwiseWeights hu
  have h₅ : HasPointwiseWeights (cokernel (T.map G).f) U :=
    h₄.of_mono (cokernel.desc (T.map G).f (T.map G).g (T.map G).zero)
  exact hasPointwiseWeights_of_shortExact (T := .mk (T.map G).f _ (cokernel.condition _))
    { exact := ShortComplex.exact_cokernel _ } (h₁ (Z.prop_of_mono T.f hZ)) h₅

end WebsterWilliamson
