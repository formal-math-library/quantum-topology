/-
The lasagna machine over a commutative ring: union (theories of links).
-/
import Canon.Lemmas.Lasagna.GlTwo.Split.Union
import Canon.Lemmas.KhovanovStudies.RingMachine.Theory.LevelFamily.Reparam
import Canon.Lemmas.KhovanovStudies.RingMachine.Theory.Natural.Image

/-!
# Over a commutative ring: union

The statements of
`Canon.Lemmas.Lasagna.GlTwo.Split.Union`
for theories with coefficients in a commutative ring.

Route: the proofs given there for a field, with signs written as `negOnePow` and the Künneth
maps asked to be injective, and bijective when one factor is flat.

## Main definitions and results

* `SpaceTheory.map_eq_of_isProductOver`: **A product has one map.**
* `SpaceTheory.map_isProductOver_self`: a product from a link to itself has the identity.
* `SpaceTheory.map_bijective_of_isProductOver`: the map of a product is an isomorphism.
* `SpaceTheory.map_comp_isProductOver`: **Products commute with two cobordisms of one surface and
  orientation.**
-/

open Set Filter
open scoped Manifold ContDiff

noncomputable section

open Lasagna Lasagna.GlTwo

namespace KhovanovStudies.RingMachine

variable {k : Type} [CommRing k] {L L' L'' K K' K'' U U' U'' V V' : SpaceLink}

namespace SpaceTheory

open Lasagna.GlTwo.SpaceTheory

variable (A : SpaceTheory k)

/-- **A product has one map.** -/
theorem map_eq_of_isProductOver {C C' : Knot.LinkCobordism L.2 L'.2} (h : IsProductOver C)
    (h' : IsProductOver C') : A.map C = A.map C' :=
  A.map_isotopic' C C' (h.isotopicB h')

/-- A product from a link to itself has the identity. -/
theorem map_isProductOver_self {C : Knot.LinkCobordism L.2 L.2} (h : IsProductOver C) (n : ℤ) :
    A.map (L := L) (M := L) C n = LinearMap.id := by
  rw [A.map_eq_of_isProductOver (L := L) (L' := L) h (isProductOver_cylinder L), A.map_cylinder']

/-- The map of a product is an isomorphism. -/
theorem map_bijective_of_isProductOver {C : Knot.LinkCobordism L.2 L'.2} (h : IsProductOver C)
    (n : ℤ) : Function.Bijective (A.map C n) := by
  refine Function.bijective_iff_has_inverse.2 ⟨A.map (L := L') (M := L) C.reverse n,
    fun x => ?_, fun x => ?_⟩
  · exact DFunLike.congr_fun ((A.map_stack' (L := L) (M := L') (N := L) C C.reverse n).symm.trans
      (A.map_isProductOver_self (h.stack h.reverse) n)) x
  · exact DFunLike.congr_fun ((A.map_stack' (L := L') (M := L) (N := L') C.reverse C n).symm.trans
      (A.map_isProductOver_self (h.reverse.stack h) n)) x

/-- **Products commute with two cobordisms of one surface and orientation.** -/
theorem map_comp_isProductOver {T : Knot.LinkCobordism U.2 U'.2}
    {T' : Knot.LinkCobordism V.2 V'.2} (hcar : T.carrier = T'.carrier)
    (hcov : ∀ p ∈ T.carrier, ∃ O ξ, Knot.IsPositiveChart T.carrier T.coframe O ξ ∧
      Knot.IsPositiveChart T'.carrier T'.coframe O ξ ∧ p ∈ ξ '' O)
    {C : Knot.LinkCobordism U.2 V.2} {D : Knot.LinkCobordism U'.2 V'.2} (hC : IsProductOver C)
    (hD : IsProductOver D) (n : ℤ) : A.map T' n ∘ₗ A.map C n = A.map D n ∘ₗ A.map T n := by
  obtain ⟨τ, -, -, -, -, -, -, -, hτ, hT⟩ := LevelFamily.exists_profile T
  have hcov' : ∀ p ∈ T.carrier, ∃ O ξ, Knot.IsPositiveChart T.carrier T'.coframe O ξ ∧
      Knot.IsPositiveChart T.carrier T.coframe O ξ ∧ p ∈ ξ '' O := fun p hp => by
    obtain ⟨O, ξ, h1, h2, h3⟩ := hcov p hp
    exact ⟨O, ξ, by rwa [← hcar] at h2, h1, h3⟩
  have hT' : (LevelFamily.ofCobordism T).IsPathCobordism τ T' :=
    ⟨hcar ▸ hT.1, fun O ξ hξ => hT.2 O ξ (isPositiveChart_of_cover hcov' (hcar ▸ hξ))⟩
  have hU := hT.isLevelLink_zero hτ
  have hU' := hT.isLevelLink_one hτ
  have hV := hT'.isLevelLink_zero hτ
  have hV' := hT'.isLevelLink_one hτ
  obtain ⟨ε, hε, hb, ht⟩ := hτ.2.1
  have hr0 : (LevelFamily.ofCobordism T).IsRegular (τ 0) := hτ.isRegular (by
    rw [Filter.EventuallyEq.deriv_eq (eventually_of_mem (Iio_mem_nhds hε) hb), deriv_const])
  have hr1 : (LevelFamily.ofCobordism T).IsRegular (τ 1) := hτ.isRegular (by
    rw [Filter.EventuallyEq.deriv_eq (eventually_of_mem
      (Ioi_mem_nhds (show 1 - ε < 1 by linarith)) ht), deriv_const])
  have hrel : ∀ {q : ℝ} (hq : (LevelFamily.ofCobordism T).IsRegular q) {M N : SpaceLink}
      (hM : (LevelFamily.ofCobordism T).IsLevelLink q M)
      (hN : (LevelFamily.ofCobordism T).IsLevelLink q N) {E : Knot.LinkCobordism M.2 N.2},
      IsProductOver E → A.map E n = A.relabel hq hM hN n := by
    intro q hq M N hM hN E hE
    obtain ⟨E₀, hE₀⟩ := LevelFamily.exists_pathCobordism hq.isTransversal_const hM hN
    rw [relabel, A.pathMap_eq _ _ _ hE₀,
      A.map_eq_of_isProductOver hE (C' := E₀) fun t x => by rw [hE₀.1, hM.1]; rfl]
  rw [hrel hr0 hU hV hC, hrel hr1 hU' hV' hD, ← A.pathMap_eq hτ hV hV' hT',
    ← A.pathMap_eq hτ hU hU' hT, A.pathMap_comp_relabel, A.relabel_comp_pathMap]

end SpaceTheory

end KhovanovStudies.RingMachine

end
