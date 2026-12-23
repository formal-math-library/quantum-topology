import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Assembly.RootPowers
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Components.RootPowers

/-!
# Finite cohomology for families of Cartan type

For a generating family of finite Cartan type the powers of the root vectors and the generators of
the kernel of a lattice cover form a regular family, and the modules of all characters of the
linked algebra over the lattice have finite `Ext`; so the Hopf algebra has finite cohomology.

## Main statements

* `GarsideBaxter.FiniteGeneration.Pointed.CartanTypeDatum.hasFiniteCohomology`.
-/

noncomputable section

universe u

namespace GarsideBaxter.FiniteGeneration.Pointed.CartanTypeDatum

variable {k H : Type u} [Field k] [CharZero k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
  {ι : Type} [DecidableEq ι] [Fintype ι] {Γ : Type*} [CommGroup Γ] [Fintype Γ]
  {F : SkewFamily k H Γ ι} (T : CartanTypeDatum F.braiding)

/-- **Finite cohomology for a generating family of finite Cartan type.** -/
theorem hasFiniteCohomology {lam : ι → ι → k} {hlam : ∀ a b, lam a b ≠ 0 → F.χ a * F.χ b = 1}
    (h : F.HasRootPowers (T.componentBases lam hlam) T.rootVec T.rootOrder)
    (hS : (T.linking lam hlam).IsRealisation (Nat.card ι) F.group F.x)
    (hgen : F.generatedSpan = ⊤)
    (hdim : Module.finrank k H = Fintype.card Γ * ∏ r, T.rootOrder r) :
    HasFiniteCohomology k H :=
  h.hasFiniteCohomology hS hgen hdim fun _ _ hl _ _ hc hl' =>
    T.regular_and_hasFiniteExt_cover lam hlam hc (QuotientGroup.mk'_surjective _)
      (fun i => component_lt T.C i) hl hl'

end GarsideBaxter.FiniteGeneration.Pointed.CartanTypeDatum

end
