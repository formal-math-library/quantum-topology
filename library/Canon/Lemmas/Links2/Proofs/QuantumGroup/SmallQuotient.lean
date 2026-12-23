/-
The small quantum group of `sl₂` as the quotient of `U_q(sl₂)` by a two-sided ideal.
-/
import Canon.Lemmas.Links2.Proofs.QuantumGroup.SlTwoHopf
import Canon.QuantumGroup.SmallSlTwo.Witnesses.Bridge
import Mathlib.RingTheory.Congruence.Hom
import Mathlib.RingTheory.TwoSidedIdeal.Operations

/-!
# The quotient maps from `U_q(sl₂)` to its finite versions

The small quantum group `UqSl2.SmallU q ℓ` and the truncated one `UqSl2.TruncU q ℓ` are given by
relations on `UqSl2.U q`.  They are the quotients by the two-sided ideals, in the sense of Mathlib,
that `E^ℓ`, `F^ℓ` and `K^ℓ - 1`, respectively `E^ℓ` and `F^ℓ`, span.

## Main statements

* `ringConGen_smallRel`, `smallIdeal_eq_span`: the relations and the ideal.
* `exists_algEquiv_toSmall`, `exists_algEquiv_toTruncBialgHom`: the quotient maps.
* `exists_bialgHom_toSmall`: the quotient map of the official Hopf algebras.
-/

noncomputable section

universe u

namespace Published2.Links.SlTwoHopf

open QuantumGroup
open UqSl2 (gen toSmall SmallU TruncU)

variable {k : Type u} [Field k]

/-- Relations generate the congruence modulo the two-sided ideal that the differences of their two
sides span. -/
private theorem ringConGen_eq_span {A : Type u} [Ring A] {r : A → A → Prop} {s : Set A}
    (hs : ∀ z ∈ s, ∃ x y, r x y ∧ x - y = z) (hr : ∀ x y, r x y → x - y ∈ s) :
    ringConGen r = (TwoSidedIdeal.span s).ringCon := by
  refine le_antisymm (RingCon.ringConGen_le.2 fun x y h => (TwoSidedIdeal.rel_iff _ _ _).2
    (TwoSidedIdeal.subset_span (hr x y h))) ?_
  have h : TwoSidedIdeal.span s ≤ .ofRingCon (ringConGen r) := by
    refine TwoSidedIdeal.span_le.2 fun z hz => ?_
    obtain ⟨x, y, h, rfl⟩ := hs z hz
    exact (TwoSidedIdeal.rel_iff _ _ _).1 (RingConGen.Rel.of _ _ h)
  exact TwoSidedIdeal.ringCon_le_iff.1 h

/-- The quotient of an algebra by relations is the quotient by the congruence they generate. -/
private theorem exists_algEquiv_mkAlgHom {A : Type u} [Ring A] [Algebra k A] {r : A → A → Prop}
    {c : RingCon A} (hc : ringConGen r = c) :
    ∃ e : c.Quotient ≃ₐ[k] RingQuot r, ∀ x, e (c.mk' x) = RingQuot.mkAlgHom k r x := by
  subst hc
  exact ⟨AlgEquiv.ofAlgHom
    ((ringConGen r).liftₐ (RingQuot.mkAlgHom k r) (RingCon.ringConGen_le.2 fun x y h =>
      RingQuot.mkAlgHom_rel k h))
    (RingQuot.liftAlgHom k ⟨(ringConGen r).mkₐ k, fun x y h =>
      Quotient.sound (RingConGen.Rel.of _ _ h)⟩)
    (RingQuot.ringQuot_ext' _ _ _ (AlgHom.ext fun x =>
      congrArg _ (RingQuot.liftAlgHom_mkAlgHom_apply k _ _ x)))
    (RingCon.Quotient.hom_extₐ (AlgHom.ext fun x => RingQuot.liftAlgHom_mkAlgHom_apply k _ _ x)),
    fun x => rfl⟩

variable (q : kˣ) (ℓ : ℕ)

/-- The two-sided ideal of `U_q(sl₂)` that `E^ℓ`, `F^ℓ` and `K^ℓ - 1` span. -/
abbrev smallSpan : TwoSidedIdeal (UqSl2.U q) :=
  TwoSidedIdeal.span {gen .E ^ ℓ, gen .F ^ ℓ, gen .K ^ ℓ - 1}

/-- **The relations of the small quantum group** generate the congruence modulo the two-sided ideal
that `E^ℓ`, `F^ℓ` and `K^ℓ - 1` span, for all `q` and `ℓ`. -/
theorem ringConGen_smallRel : ringConGen (UqSl2.SmallRel q ℓ) = (smallSpan q ℓ).ringCon := by
  refine ringConGen_eq_span ?_ ?_
  · rintro z (rfl | rfl | rfl)
    exacts [⟨_, _, .E_pow, sub_zero _⟩, ⟨_, _, .F_pow, sub_zero _⟩, ⟨_, _, .K_pow, rfl⟩]
  · rintro _ _ ⟨⟩ <;> simp

/-- **The quotient map to the small quantum group** is the quotient map by the two-sided ideal that
`E^ℓ`, `F^ℓ` and `K^ℓ - 1` span, for all `q` and `ℓ`. -/
theorem exists_algEquiv_toSmall : ∃ e : (smallSpan q ℓ).ringCon.Quotient ≃ₐ[k] SmallU q ℓ,
    ∀ x, e ((smallSpan q ℓ).ringCon.mk' x) = toSmall q ℓ x :=
  exists_algEquiv_mkAlgHom (ringConGen_smallRel q ℓ)

/-- **The ideal of the small quantum group** is the two-sided ideal that `E^ℓ`, `F^ℓ` and `K^ℓ - 1`
span, for all `q` and `ℓ`. -/
theorem smallIdeal_eq_span : UqSl2.smallIdeal q ℓ = (smallSpan q ℓ).asIdeal := by
  obtain ⟨e, he⟩ := exists_algEquiv_toSmall q ℓ
  ext x
  rw [RingHom.mem_ker, ← he, map_eq_zero_iff e e.injective, ← map_zero (smallSpan q ℓ).ringCon.mk']
  exact RingCon.eq _

/-- **The quotient map to the truncated quantum group**, as a map of bialgebras, is the quotient map
by the two-sided ideal that `E^ℓ` and `F^ℓ` span. -/
theorem exists_algEquiv_toTruncBialgHom [UqSl2.IsSmallRoot q ℓ] :
    ∃ e : (TwoSidedIdeal.span {(gen .E : UqSl2.U q) ^ ℓ, gen .F ^ ℓ}).ringCon.Quotient ≃ₐ[k]
        TruncU q ℓ, ∀ x : UqSl2.U q, e (RingCon.mk' _ x) = UqSl2.toTruncBialgHom q ℓ x := by
  refine exists_algEquiv_mkAlgHom (ringConGen_eq_span ?_ ?_)
  · rintro z (rfl | rfl)
    exacts [⟨_, _, .E_pow, sub_zero _⟩, ⟨_, _, .F_pow, sub_zero _⟩]
  · rintro _ _ ⟨⟩ <;> simp

attribute [local instance] SmallSlTwo.isSmallRoot

/-- **The quotient map of Hopf algebras.**  For a primitive root of unity `q` of odd order `ℓ > 1`
the map `UqSl2.toSmallBialgHom` is the homomorphism of bialgebras from the official quantum group of
`sl₂` to the official small quantum group that sends `E`, `F` and `K` to the generators with the
same names. -/
theorem exists_bialgHom_toSmall [Fact (Odd ℓ)] [Fact (IsPrimitiveRoot (q : k) ℓ)]
    (hq : (q : k) ^ 2 ≠ 1) :
    ∃ f : QuantumSlTwo q →ₐc[k] SmallSlTwo q ℓ,
      (f (QuantumSlTwo.E q) = SmallSlTwo.E q ℓ ∧ f (QuantumSlTwo.F q) = SmallSlTwo.F q ℓ ∧
        f (QuantumSlTwo.K q) = SmallSlTwo.K q ℓ) ∧
      ∀ x : UqSl2.U q, SmallSlTwo.equivQuotient q ℓ (f (equivSlTwo hq x)) =
        UqSl2.toSmallBialgHom q ℓ x := by
  let e : UqSl2.U q ≃ₐc[k] QuantumSlTwo q := BialgEquiv.ofAlgEquiv (equivSlTwo hq)
    (AlgHom.ext fun x => counit_equivSlTwo hq x)
    (AlgHom.ext fun x => (comul_equivSlTwo hq x).symm)
  let f : QuantumSlTwo q →ₐc[k] SmallSlTwo q ℓ :=
    ((SmallSlTwo.equivQuotient q ℓ).symm : UqSl2.SmallU q ℓ →ₐc[k] SmallSlTwo q ℓ).comp
      ((UqSl2.toSmallBialgHom q ℓ).comp (e.symm : QuantumSlTwo q →ₐc[k] UqSl2.U q))
  have h (x : UqSl2.U q) : SmallSlTwo.equivQuotient q ℓ (f (equivSlTwo hq x)) =
      UqSl2.toSmallBialgHom q ℓ x :=
    ((SmallSlTwo.equivQuotient q ℓ).apply_symm_apply _).trans
      (congrArg (UqSl2.toSmallBialgHom q ℓ) ((equivSlTwo hq).symm_apply_apply x))
  have hg (g : UqSl2.Gen) : f (letter q g) = (SmallSlTwo.equivQuotient q ℓ).symm
      (toSmall q ℓ (gen g)) := by
    rw [← equivSlTwo_gen hq, ← UqSl2.Small.toSmallBialgHom_apply, ← h]
    exact ((SmallSlTwo.equivQuotient q ℓ).symm_apply_apply _).symm
  have hs {x : SmallSlTwo q ℓ} {y : SmallU q ℓ} (hx : SmallSlTwo.algEquivQuotient q ℓ x = y) :
      (SmallSlTwo.equivQuotient q ℓ).symm y = x :=
    hx ▸ (SmallSlTwo.equivQuotient q ℓ).symm_apply_apply x
  exact ⟨f, ⟨(hg .E).trans (hs (SmallSlTwo.algEquivQuotient_E q ℓ)),
    (hg .F).trans (hs (SmallSlTwo.algEquivQuotient_F q ℓ)),
    (hg .K).trans (hs (SmallSlTwo.algEquivQuotient_K q ℓ))⟩, h⟩

end Published2.Links.SlTwoHopf
