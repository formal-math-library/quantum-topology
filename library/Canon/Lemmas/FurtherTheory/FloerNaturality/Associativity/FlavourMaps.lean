/-
Homotopies in every flavour from equations between coefficients.
-/
import Canon.Lemmas.FloerTheory.TriangleEdges.CornerCycle
import Canon.Lemmas.FloerAnalysis.Flavours.Equivalence

/-!
# Maps of one flavour

Coefficients give a map in a flavour with negative levels when finitely many multiplicities occur,
and in the other flavours without a condition.  An equation between their convolutions is then one
between the maps.  In particular a null homotopy of two coefficients with those of the
differentials is a chain homotopy that commutes with `U` (Ozsváth and Szabó, *Holomorphic disks and
topological invariants for closed three-manifolds*, Section 8).

## Main definitions

* `Associativity.HasFlavour f c`: the coefficients `c` give a map in the flavour `f`.

## Main results

* `Associativity.HasFlavour.levelMap_comp`: composites.
* `Associativity.HasFlavour.levelMap_homotopy`: homotopies.
-/

open HeegaardFloer FloerAnalysis FloerTheory.TriangleEdges
open FloerAnalysis.FlavourLevels

noncomputable section

namespace FurtherTheory.FloerNaturality.Associativity

variable {R : Type*} [CommRing R] {G G' G'' Q : Type*} {f : Flavour}

/-- The coefficients vanish for negative multiplicities and, if the flavour has negative levels,
for all but finitely many. -/
structure HasFlavour (f : Flavour) (c : G → G' → ℤ → R) : Prop where
  /-- No negative multiplicity occurs. -/
  neg : ∀ x y n, n < 0 → c x y n = 0
  /-- With negative levels finitely many multiplicities occur. -/
  finite : (-1 : ℤ) ∈ f.levels → ∀ x y, {n | c x y n ≠ 0}.Finite

namespace HasFlavour

variable {c c' h : G → G' → ℤ → R} {d : G' → G'' → ℤ → R} {a : G → G → ℤ → R} {b : G' → G' → ℤ → R}

/-- The sums over the levels are finite. -/
theorem isSummable (hc : HasFlavour f c) : IsSummable c f.levels := by
  by_cases hm : (-1 : ℤ) ∈ f.levels
  · exact isSummable_of_finite (hc.finite hm) _
  · refine isSummable_of_bddBelow hc.neg ?_
    rcases f.levels_eq with e | e | e | e <;> rw [e] at hm ⊢
    all_goals first
      | exact bddBelow_singleton
      | exact bddBelow_Ici
      | exact absurd (by simp) hm

/-- Convolutions give a map in the flavour. -/
protected theorem convolve [Finite G'] (hc : HasFlavour f c) (hd : HasFlavour f d) :
    HasFlavour f (convolve c d) where
  neg x z n hn := by simp [FlavourLevels.convolve, Finset.Icc_eq_empty (by omega : ¬(0 : ℤ) ≤ n)]
  finite hm := (HasFiniteSupport.convolve ⟨hc.neg, hc.finite hm⟩ ⟨hd.neg, hd.finite hm⟩).finite

/-- **The composite** has the convolution as coefficients. -/
theorem levelMap_comp [Finite G'] [Finite G''] (hc : HasFlavour f c) (hd : HasFlavour f d) :
    levelMap d f.levels ∘ₗ levelMap c f.levels =
      levelMap (FlavourLevels.convolve c d) f.levels := by
  have := ordConnected_levels f
  exact FlavourLevels.levelMap_comp hc.neg hd.neg hc.isSummable hd.isSummable
    (hc.convolve hd).isSummable

/-- The maps commute with `U`. -/
theorem levelMap_lowerLevel [Finite G'] (hc : HasFlavour f c) :
    levelMap c f.levels ∘ₗ lowerLevel R G f.levels =
      lowerLevel R G' f.levels ∘ₗ levelMap c f.levels :=
  LinearMap.ext fun v => (lowerLevel_levelMap f hc.isSummable hc.neg v).symm

/-- Sums give a map in the flavour. -/
protected theorem add (hc : HasFlavour f c) (hc' : HasFlavour f c') : HasFlavour f (c + c') where
  neg x y n hn := by simp [hc.neg x y n hn, hc'.neg x y n hn]
  finite hm x y := ((hc.finite hm x y).union (hc'.finite hm x y)).subset fun n hn => by
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hn (by simp [h.1, h.2])

/-- Sums of coefficients give the sum of the maps. -/
theorem levelMap_add [Finite G'] (hc : HasFlavour f c) (hc' : HasFlavour f c') :
    levelMap (c + c') f.levels = levelMap c f.levels + levelMap c' f.levels :=
  FlavourLevels.levelMap_add hc.isSummable hc'.isSummable

/-- A chain in the corner gives a map in the flavour. -/
protected theorem cornerSum {t : G → Q → G' → ℤ → R} (θ : Q × ↥(Set.Iic (0 : ℤ)) →₀ R)
    (ht : ∀ x q v n, n < 0 → t x q v n = 0)
    (hfin : (-1 : ℤ) ∈ f.levels → ∀ x v, ∀ q ∈ θ.support, {n | t x q.1 v n ≠ 0}.Finite) :
    HasFlavour f (cornerSum t θ) where
  neg x v _ hn := cornerSum_of_neg ht θ x v hn
  finite hm x v := by
    refine (θ.support.finite_toSet.biUnion fun q hq =>
      (hfin hm x v q hq).image fun k : ℤ => k - (q.2 : ℤ)).subset fun n hn => ?_
    obtain ⟨q, hq, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    exact Set.mem_biUnion hq ⟨n + (q.2 : ℤ), fun h0 => hne (mul_eq_zero_of_right _ h0), by simp⟩

/-- **A homotopy in the flavour.**  Coefficients that agree modulo two up to those of a homotopy
give chain homotopic maps. -/
theorem levelMap_homotopy [CharP R 2] [Finite G] [Finite G'] (hc' : HasFlavour f c')
    (hh : HasFlavour f h) (ha : HasFlavour f a) (hb : HasFlavour f b)
    (heq : ∀ x y n, c x y n + c' x y n + convolve a h x y n + convolve h b x y n = 0) :
    levelMap c f.levels - levelMap c' f.levels =
      levelDifferential b f.levels ∘ₗ levelMap h f.levels +
        levelMap h f.levels ∘ₗ levelDifferential a f.levels := by
  have hsum : c = c' + (FlavourLevels.convolve h b + FlavourLevels.convolve a h) := by
    funext x y n
    have h2 := heq x y n
    simp only [Pi.add_apply]
    linear_combination h2 - (c' x y n + FlavourLevels.convolve a h x y n +
      FlavourLevels.convolve h b x y n) * (CharTwo.two_eq_zero (R := R))
  rw [sub_eq_iff_eq_add' (a := levelMap c f.levels), hsum,
    hc'.levelMap_add ((hh.convolve hb).add (ha.convolve hh)),
    (hh.convolve hb).levelMap_add (ha.convolve hh), ← hh.levelMap_comp hb, ← ha.levelMap_comp hh]
  rfl

end HasFlavour

end FurtherTheory.FloerNaturality.Associativity
