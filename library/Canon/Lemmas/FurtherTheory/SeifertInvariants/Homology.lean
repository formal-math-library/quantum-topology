/-
Seifert fibrations over the sphere: realisation and the order of the first homology.
-/
import Canon.Lemmas.Aarhus.SeifertHomology
import Canon.Lemmas.FurtherTheory.KeyChainInvariants
import Canon.Lemmas.FurtherTheory.SeifertInvariants.Sections
import Canon.Lemmas.Knot.KeyChainLinking
import Canon.Lemmas.Manifold3.KeyChainSurgery
import Canon.Lemmas.Manifold3.SeifertFibred.Classification
import Canon.Lemmas.FurtherProofs.SeifertSeparation.KeyLinking
import Canon.Lemmas.SingularHomology.HurewiczCovering

/-!
# Seifert fibrations over the sphere

Every tuple `(b; o, 0; (α₁, β₁), …, (α_r, β_r))` of coprime pairs with `α_i ≥ 2` is a Seifert
invariant of a closed oriented 3-manifold, a surgery on the key chain.  As fibrations with one tuple
are equivalent, the first homology of each of them has the order `|b + ∑ β_i / α_i| · ∏ α_i` found
for the surgery.

## Main results

* `Manifold3.SeifertFibration.exists_hasInvariants`: realisation.
* `Manifold3.SeifertFibration.HasInvariants.card_abelianization`: the first homology.
-/

open Set Metric
open scoped Manifold ContDiff

namespace Manifold3.SeifertFibration

/-- **Realisation over the sphere.** Coprime pairs `(α_i, β_i)` with `α_i ≥ 2` and any `b` are
Seifert invariants of a closed oriented 3-manifold with first homology of order
`|b + ∑ β_i / α_i| · ∏ α_i`, or infinite first homology if this number is zero. -/
theorem exists_hasInvariants {r : ℕ} (b : ℤ) {α : Fin r → ℕ} {β : Fin r → ℤ} (hα : ∀ i, 2 ≤ α i)
    (hβ : ∀ i, IsCoprime (α i : ℤ) (β i)) :
    ∃ (N : BordismB.ClosedOrientedManifold 3) (S : SeifertFibration N.carrier),
      PathConnectedSpace N.carrier ∧
      S.HasInvariants N.orientation ⟨b, true, 0, Finset.univ.val.map fun i => (α i, β i)⟩ ∧
      (firstHomologyOrder N.carrier : ℚ) = |b + ∑ i, (β i : ℚ) / α i| * ∏ i, (α i : ℚ) := by
  obtain ⟨T, M, hT, hM⟩ := Manifold3.KeyChainSurgery.exists_closed_surgery_keyChain r
    (P := Fin.cons (-b) fun i => (α i : ℤ)) (Q := Fin.cons 1 β)
    (Fin.cases (by simpa using isCoprime_one_right) fun i => by simpa using hβ i)
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨S, hS⟩ := FurtherTheory.KeyChainInvariants.exists_hasInvariants_keyChain hα hT hM
  refine ⟨M, S, hM.pathConnectedSpace, hS, ?_⟩
  have h := hM.firstHomologyOrder_of_star (Knot.linkingNumber_keyChain_zero_succ r)
    (fun i j => FurtherProofs.SeifertSeparation.linkingNumber_keyChain_succ_succ) hT
    (fun i => Int.natCast_ne_zero.2 (by have := hα i; omega))
  refine h.trans ?_
  rw [← abs_neg]
  push_cast
  simp only [Nat.abs_cast]
  congr 2
  ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {S : SeifertFibration M}

/-- **The first homology over the sphere.** With the invariants `(b; o, 0; (α_i, β_i))` the
abelianised fundamental group has `|b + ∑ β_i / α_i| · ∏ α_i` elements, and it is infinite if this
number is zero. -/
theorem HasInvariants.card_abelianization [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {b : ℤ} {m : Multiset (ℕ × ℤ)} (h : S.HasInvariants o ⟨b, true, 0, m⟩) (x : M) :
    (Nat.card (Abelianization (FundamentalGroup M x)) : ℚ) =
      |b + (m.map fun x => (x.2 / x.1 : ℚ)).sum| * (m.map fun x => (x.1 : ℚ)).prod := by
  obtain ⟨r, V, -, β, -, -, -, -, -, hm⟩ := id h.2
  have h2 := fun i : Fin r => h.two_le_and_isCoprime (x := ((V i.succ).α, β i.succ)) (by
    rw [hm]
    exact Multiset.mem_map.2 ⟨i, Finset.mem_univ_val i, rfl⟩)
  obtain ⟨N, S', hN, hS', hH⟩ := exists_hasInvariants b (fun i => (h2 i).1) fun i => (h2 i).2
  obtain ⟨k, -, -⟩ := h.exists_homeomorph (o' := N.orientation) (S' := S') (by
    rw [show m = _ from hm]; exact hS')
  rw [show m = _ from hm, Multiset.map_map, Multiset.map_map]
  refine Eq.trans (congrArg Nat.cast ?_) hH
  exact (Nat.card_congr (MulEquiv.ofBijective _
    (FundamentalGroup.map_homeomorph_bijective k x)).abelianizationCongr.toEquiv).trans
    ((Nat.card_congr Additive.ofMul).trans
      (Nat.card_congr (Hurewicz.hurewiczAddEquiv ULift.moduleEquiv (k x)).toEquiv))

end Manifold3.SeifertFibration
