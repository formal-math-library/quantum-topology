import Canon.Lemmas.LanglandsTheory.CartanPosition.Orbit
import Canon.Lemmas.LanglandsTheory.Grassmannian.OrbitPoints

/-!
# Closures of orbits follow the dominance order strictly

For a connected reductive group the rational points of the closure of the orbit of a dominant
cocharacter are those of the orbits below it, and these orbits have points.  So inclusion of
closures is the dominance order, and a closure is strictly larger than its orbit as soon as a
dominant cocharacter lies strictly below.

## Main results

* `LanglandsTheory.Grassmannian.orbitClosurePoints_sdiff_orbitPoints_nonempty`
* `LanglandsTheory.Grassmannian.orbitClosurePoints_subset_iff`
* `LanglandsTheory.Grassmannian.orbitPoints_subset_orbitClosurePoints_iff`
* `LanglandsTheory.Grassmannian.not_isSimpleOfWeightAt_of_dominanceLE`: no simple crystal has two
  comparable weights.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra LanglandsStatement
open scoped Simplicial

namespace LanglandsTheory.Grassmannian

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (P : HopfAlgebra.BorelTorus k H Λ) (x : testScheme (CommAlgCat.of k k) ⟶ X) {l m : Λ →+ ℤ}

/-- **The orbit of `m` lies in the closure of that of `l` exactly when `m` is below `l`.** -/
theorem orbitPoints_subset_orbitClosurePoints_iff (hH : IsReductive k H) (hl : P.IsDominant l)
    (hm : P.IsDominant m) :
    pointsOver x (orbitPoints P x m) ⊆ pointsOver x (orbitClosurePoints P x l) ↔
      P.DominanceLE m l := by
  obtain ⟨b, hb⟩ := exists_mem_orbitPoints hH P x hm
  exact ⟨fun h => (mem_orbitClosurePoints_iff P hH hl hb).1 (h hb),
    fun h c hc => (mem_orbitClosurePoints_iff P hH hl hc).2 h⟩

/-- **Inclusion of closures is the dominance order.** -/
theorem orbitClosurePoints_subset_iff (hH : IsReductive k H) (hl : P.IsDominant l)
    (hm : P.IsDominant m) :
    pointsOver x (orbitClosurePoints P x m) ⊆ pointsOver x (orbitClosurePoints P x l) ↔
      P.DominanceLE m l := by
  refine ⟨fun h => ?_, fun h c hc => ?_⟩
  · refine (orbitPoints_subset_orbitClosurePoints_iff P x hH hl hm).1 fun b hb => h ?_
    refine (mem_orbitClosurePoints_iff P hH hm hb).2 ?_
    change m - m ∈ AddSubmonoid.closure P.positiveCoroots
    rw [sub_self]
    exact zero_mem _
  · obtain ⟨-, μ, hμ, hcμ⟩ := mem_pointsOver_orbitClosurePoints.1 hc
    refine (mem_orbitClosurePoints_iff P hH hl hcμ).2 ?_
    change l - μ ∈ AddSubmonoid.closure P.positiveCoroots
    rw [← sub_add_sub_cancel l m μ]
    exact add_mem h hμ

/-- **A closure is larger than its orbit** when a dominant cocharacter lies strictly below. -/
theorem orbitClosurePoints_sdiff_orbitPoints_nonempty (hH : IsReductive k H)
    (hl : P.IsDominant l) (hm : P.IsDominant m) (hle : P.DominanceLE m l) (hne : m ≠ l) :
    (pointsOver x (orbitClosurePoints P x l \ orbitPoints P x l)).Nonempty := by
  obtain ⟨b, hb⟩ := exists_mem_orbitPoints hH P x hm
  rw [pointsOver_sdiff]
  exact ⟨b, (mem_orbitClosurePoints_iff P hH hl hb).2 hle,
    fun h => hne (eq_of_mem_orbitPoints P hH hb h)⟩

/-- **A crystal has no weight strictly below its weight.** -/
theorem not_isSimpleOfWeightAt_of_dominanceLE (hH : IsReductive k H)
    {M : (localHeckeSheaves k H X) _⦋0⦌}
    {hM : M.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0))}
    (h : IsSimpleOfWeightAt P M hM x l) (hle : P.DominanceLE m l) (hlt : ¬ P.DominanceLE l m) :
    ¬ IsSimpleOfWeightAt P M hM x m := by
  intro hm
  have hsub : pointsOver x (orbitClosurePoints P x m) ⊆
      pointsOver x (orbitClosurePoints P x l \ orbitPoints P x l) := by
    rw [pointsOver_sdiff]
    exact fun c hc => ⟨(orbitClosurePoints_subset_iff P x hH h.1 hm.1).2 hle hc,
      fun hcl => hlt ((mem_orbitClosurePoints_iff P hH hm.1 hcl).1 hc)⟩
  exact h.2.2.2.1 fun d y hy hd => hm.2.2.1 d y hy fun b hb hb' => hd b (hsub hb) hb'

end LanglandsTheory.Grassmannian

end
