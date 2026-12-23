/-
The double bracket and the self-intersection map by their rules.
-/
import Canon.GoldmanTuraev.Expansion.BasedOperations
import Canon.Lemmas.FurtherTheory.GoldmanTuraev.BasedLoops.CrossingFormula
import Canon.Lemmas.FurtherTheory.GoldmanTuraev.BasedLoops.SelfCrossingFormula
import Canon.Lemmas.FurtherTheory.GoldmanTuraev.BasedLoops.SelfCrossingRepresentatives
import Canon.Lemmas.FurtherTheory.GoldmanTuraev.KappaIdentities

/-!
# The rules of the based operations

The double bracket of a planar surface is the only map with its two product rules and its values on
a standard system, and the self-intersection map is the only one with its product rule that
vanishes on a standard system.

## Main results

* `FurtherTheory.isDoubleBracket_iff`, `FurtherTheory.existsUnique_isDoubleBracket`
* `FurtherTheory.isSelfIntersectionMap_iff`, `FurtherTheory.existsUnique_isSelfIntersectionMap`
* `FurtherTheory.framedTuraevCobracket_eq_of_isSelfIntersectionMap`
-/

open GoldmanTuraev

noncomputable section

namespace FurtherTheory

variable {n : ℕ} {K : Type*} [Field K] [CharZero K] {P : PlanarSurface n} {γ : Fin n → P.Pi}
  (hγ : P.IsStandardSystem γ)

include hγ

/-- The double bracket is the map with the two product rules and the values of a standard
system. -/
theorem isDoubleBracket_iff {κ : P.Pi → P.Pi → (P.Pi × P.Pi →₀ K)} : IsDoubleBracket K κ ↔
    (∀ x y z, κ (x * y) z = Finsupp.mapDomain (fun q => (q.1 * y, q.2)) (κ x z) +
      Finsupp.mapDomain (fun q => (q.1, x * q.2)) (κ y z)) ∧
    (∀ x y z, κ x (y * z) = Finsupp.mapDomain (fun q => (q.1, q.2 * z)) (κ x y) +
      Finsupp.mapDomain (fun q => (y * q.1, q.2)) (κ x z)) ∧
    ∀ i j, κ (γ i) (γ j) =
      if i = j then Finsupp.single (1, γ i * γ i) 1 - Finsupp.single (γ i, γ i) 1
      else if j < i then Finsupp.single (1, γ i * γ j) 1 + Finsupp.single (γ j * γ i, 1) 1 -
        Finsupp.single (γ i, γ j) 1 - Finsupp.single (γ j, γ i) 1
      else 0 := by
  refine ⟨fun h => ?_,
    fun h => GoldmanTuraev.eventually_kappa_eq_neg_crossingSum K hγ h.1 h.2.1 h.2.2⟩
  obtain ⟨κ', h', -⟩ := existsUnique_kappa (K := K) hγ
  rwa [eq_of_forall_crossingSum h
    (GoldmanTuraev.eventually_kappa_eq_neg_crossingSum K hγ h'.1 h'.2.1 h'.2.2)]

/-- The self-intersection map is the map with the product rule that vanishes on a standard
system. -/
theorem isSelfIntersectionMap_iff {κ : P.Pi → P.Pi → (P.Pi × P.Pi →₀ K)}
    (hκ : IsDoubleBracket K κ) {μ : P.Pi → (Goldman.FreeLoopClass P.carrier × P.Pi →₀ K)} :
    IsSelfIntersectionMap K μ ↔
    (∀ x y, μ (x * y) = Finsupp.mapDomain (fun q => (q.1, q.2 * y)) (μ x) +
      Finsupp.mapDomain (fun q => (q.1, x * q.2)) (μ y) +
        Finsupp.mapDomain (fun q => (P.classOf q.1, q.2)) (κ x y)) ∧ ∀ i, μ (γ i) = 0 := by
  obtain ⟨h1, h2, h3⟩ := (isDoubleBracket_iff hγ).1 hκ
  refine ⟨fun h => ?_,
    fun h => GoldmanTuraev.eventually_mu_eq_neg_selfCrossingSum hγ h1 h2 h3 h.1 h.2⟩
  obtain ⟨κ', μ', h1', h2', h3', h4, h5, -⟩ := exists_selfIntersection_formula (K := K) hγ
  obtain rfl : κ = κ' := (existsUnique_kappa hγ).unique ⟨h1, h2, h3⟩ ⟨h1', h2', h3'⟩
  rw [eq_of_forall_selfCrossingSum h
    (GoldmanTuraev.eventually_mu_eq_neg_selfCrossingSum hγ h1 h2 h3 h4 h5)]
  exact ⟨h4, h5⟩

omit hγ

variable (K P)

/-- A planar surface has exactly one double bracket. -/
theorem existsUnique_isDoubleBracket :
    ∃! κ : P.Pi → P.Pi → (P.Pi × P.Pi →₀ K), IsDoubleBracket K κ := by
  obtain ⟨γ, hγ⟩ := P.exists_isStandardSystem
  simpa only [isDoubleBracket_iff hγ] using existsUnique_kappa (K := K) hγ

/-- A planar surface has exactly one self-intersection map. -/
theorem existsUnique_isSelfIntersectionMap :
    ∃! μ : P.Pi → (Goldman.FreeLoopClass P.carrier × P.Pi →₀ K), IsSelfIntersectionMap K μ := by
  obtain ⟨γ, hγ⟩ := P.exists_isStandardSystem
  obtain ⟨κ, μ, h1, h2, h3, h4, h5, h6, -⟩ := exists_selfIntersection_formula (K := K) hγ
  have hκ := (isDoubleBracket_iff hγ).2 ⟨h1, h2, h3⟩
  exact ⟨μ, (isSelfIntersectionMap_iff hγ hκ).2 ⟨h4, h5⟩, fun μ' hμ' =>
    have h := (isSelfIntersectionMap_iff hγ hκ).1 hμ'
    h6 μ' h.1 h.2⟩

variable {K P}

open scoped TensorProduct in
/-- **The framed cobracket by the self-intersection map**: `δ⁺|x|` is `|x| ∧ 1` minus the
alternating part of `μ(x)`, whose second factor is made a free loop. -/
theorem framedTuraevCobracket_eq_of_isSelfIntersectionMap
    {μ : P.Pi → (Goldman.FreeLoopClass P.carrier × P.Pi →₀ K)} (hμ : IsSelfIntersectionMap K μ)
    (x : P.Pi) : framedTuraevCobracket K P (loopGen K P (P.classOf x)) =
      -(classPairs K id (Finsupp.mapDomain (fun q => (q.1, P.classOf q.2)) (μ x)) -
        TensorProduct.comm K _ _
          (classPairs K id (Finsupp.mapDomain (fun q => (q.1, P.classOf q.2)) (μ x)))) +
        (loopGen K P (P.classOf x) ⊗ₜ[K] trivialLoop K P -
          trivialLoop K P ⊗ₜ[K] loopGen K P (P.classOf x)) := by
  obtain ⟨γ, hγ⟩ := P.exists_isStandardSystem
  obtain ⟨κ, μ', h1, h2, h3, h4, h5, -, h⟩ := exists_selfIntersection_formula (K := K) hγ
  obtain rfl := (existsUnique_isSelfIntersectionMap K P).unique hμ
    ((isSelfIntersectionMap_iff hγ ((isDoubleBracket_iff hγ).2 ⟨h1, h2, h3⟩)).2 ⟨h4, h5⟩)
  exact h x

end FurtherTheory

end
