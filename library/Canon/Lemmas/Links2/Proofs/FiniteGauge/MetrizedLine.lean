/-
The transgression line of a principal bundle in the proofs and the official metrized line of a
universal bundle.
-/
import Canon.Lemmas.Checks.FiniteGauge.UniversalLine
import Canon.Lemmas.FiniteGauge.BundleMap
import Canon.Lemmas.Links2.Proofs.FiniteGauge.Line
import Canon.Published2.FiniteGauge.LineMap

/-!
# The metrized line of a principal bundle

Officially the metrized line of a principal bundle over a closed oriented manifold belongs to a
singular cocycle `α` on the base of a universal bundle, and its elements are functions of a
classifying map and of a fundamental cycle.  In the proofs the transgression line belongs to a
cocycle `c` of the group, and its elements are functions of an equivariant labelling and of a
fundamental cycle.  Whenever `α` represents the class of `c`, the two lines are isomorphic, with
their inner products and with the maps that isomorphisms of bundles induce.  The cocycle `c` gives
a cocycle on the base of the universal bundle after the choice `T` of a point in every fibre, and
`β` is a cochain whose coboundary is the difference of the two cocycles.

## Main definitions

* `Published2.Links.FiniteGauge.metrizedLineEquiv`: the isomorphism of the lines.

## Main results

* `Published2.Links.FiniteGauge.metrizedLineEquiv_apply`: the values of the isomorphism.
* `Published2.Links.FiniteGauge.inner_metrizedLineEquiv`: the inner products of the lines.
* `Published2.Links.FiniteGauge.metrizedLineEquiv_lineMap`: the maps induced by isomorphisms of
  bundles.
-/

open AlgebraicTopology BordismB CategoryTheory groupCohomology
open FiniteGauge.PrincipalBundleB (ClassifyingMap)
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.FiniteGauge

open _root_.FiniteGauge _root_.Checks.GaugeTheory

variable {G : Type} [Group G] {B : Type} [TopologicalSpace B] {E : PrincipalBundleB G B}
  [ContractibleSpace E.TotalSpace] {d : ℕ} {Y : ClosedOrientedManifold d}
  {α : singularCochain B (Additive Circle) (d + 1)}
  (hα : singularCoboundary ℤ B (Additive Circle) (d + 1) α = 0)
  {c : (Fin (d + 1) → G) → Circle} (hc : IsMulCocycleOf (1 : G →* MulAut Circle) c)
  (T : ∀ b, E.proj ⁻¹' {b}) (β : singularCochain B (Additive Circle) d)
  (hβ : α = E.transportCochain T c + singularCoboundary ℤ B (Additive Circle) d β)
  {P Q : Canon.FiniteGauge.PrincipalBundle G Y.carrier}

/-- **The lines agree**: the transgression line of a bundle in the proofs, for a cocycle `c` of the
group, is isomorphic to the official metrized line of the bundle, for a cocycle `α` on the base of a
universal bundle. The cochain `β` is to be one whose coboundary is the difference of `α` and of the
cocycle that `c` gives on the base. -/
def metrizedLineEquiv (P : Canon.FiniteGauge.PrincipalBundle G Y.carrier) :
    (P.transgressionLine Y.orientation.toOther fun g => Additive.ofMul (c g)).1 ≃ₗ[ℂ]
      metrizedLine E α hα (official P) :=
  (FiniteGauge.lineEquiv hc P).trans (Checks.GaugeTheory.lineEquiv (official P) hα hc T β).symm

include hβ in
/-- The isomorphism of the lines reads a classifying map `f` as the choice `S` of a point in every
fibre that it induces, and multiplies the value by that of `f^*β` on the fundamental cycle. -/
theorem metrizedLineEquiv_apply
    (s : (P.transgressionLine Y.orientation.toOther fun g => Additive.ofMul (c g)).1)
    {f : ClassifyingMap E (official P)} {S : ∀ x, P.proj ⁻¹' {x}} (hS : IsInduced T f S)
    (y : FundamentalCycle Y) :
    metrizedLineEquiv hα hc T β P s f y =
      (chainPhase (singularCochainMap ℤ (Additive Circle) d f.base β) y.chain : ℂ) *
        s.1 (choiceEquiv P (S, y)) := by
  have h := Checks.GaugeTheory.lineEquiv_apply hc T β hβ (metrizedLineEquiv hα hc T β P s) hS y
  rw [metrizedLineEquiv, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    FiniteGauge.lineEquiv_apply] at h
  rw [h, mul_inv_cancel_left₀ (Circle.coe_ne_zero _)]
  rfl

include hβ in
/-- **The inner products agree**: the isomorphism of the lines is unitary. -/
theorem inner_metrizedLineEquiv
    (s s' : (P.transgressionLine Y.orientation.toOther fun g => Additive.ofMul (c g)).1) :
    inner ℂ (metrizedLineEquiv hα hc T β P s) (metrizedLineEquiv hα hc T β P s') =
      (P.transgressionLine Y.orientation.toOther fun g => Additive.ofMul (c g)).2 s.1 s'.1 := by
  have h := (⟨Checks.GaugeTheory.lineEquiv (official P) hα hc T β,
    norm_lineEquiv hc T β hβ⟩ : metrizedLine E α hα (official P) ≃ₗᵢ[ℂ]
      nerveBundleLine c hc (official P)).inner_map_map (metrizedLineEquiv hα hc T β P s)
      (metrizedLineEquiv hα hc T β P s')
  rw [← h, ← inner_lineEquiv hc]
  congr 1 <;> exact (LinearEquiv.apply_symm_apply _ _)

include hβ in
/-- **The maps of the lines agree**: the isomorphism of the lines carries the map that an
isomorphism of bundles induces in the proofs to the official isometry of the map of bundles over the
identity of the manifold. -/
theorem metrizedLineEquiv_lineMap (φ : P.Iso Q)
    (s : (P.transgressionLine Y.orientation.toOther fun g => Additive.ofMul (c g)).1) :
    metrizedLineEquiv hα hc T β Q
        (φ.lineMap Y.orientation.toOther (fun g => Additive.ofMul (c g)) s) =
      Published2.FiniteGauge.lineMap (Diffeomorph.refl (𝓡 d) Y.carrier ∞)
        (Manifold.Orientation.Preserves.id _) (isoHom φ).toContinuousBundleMap φ.proj_apply
        (metrizedLineEquiv hα hc T β P s) := by
  refine metrizedLine.ext fun f y => ?_
  obtain ⟨S, hS⟩ := exists_isInduced T f
  let f' : ClassifyingMap E (official P) := Published2.FiniteGauge.compClassifyingMap
    (Diffeomorph.refl (𝓡 d) Y.carrier ∞) (isoHom φ).toContinuousBundleMap φ.proj_apply f
  have hS' : IsInduced T f' ((inv (isoHom φ)).mapPoints S) := fun x =>
    (congrArg (fun k : official Q ⟶ official Q => f.toMap (k.toFun (S x)))
      (IsIso.inv_hom_id (isoHom φ))).trans (hS x)
  have hy : Published2.FiniteGauge.pullCycle (Diffeomorph.refl (𝓡 d) Y.carrier ∞)
      (Manifold.Orientation.Preserves.id _) y = y := by
    unfold Published2.FiniteGauge.pullCycle
    congr 1
    exact singularChainPush_id' d y.chain
  change _ = metrizedLineEquiv hα hc T β P s f' _
  rw [hy, metrizedLineEquiv_apply hα hc T β hβ _ hS, metrizedLineEquiv_apply hα hc T β hβ _ hS',
    ← lineEquiv_apply hc, lineEquiv_lineMap]
  rfl

end Published2.Links.FiniteGauge
