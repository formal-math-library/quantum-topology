import Canon.Lemmas.Jacobi.Wheeling.FuseSumComm
import Canon.Lemmas.Jacobi.Wheeling.FuseJacobiFree

/-!
# The Jacobi identity for the sums of mergings

For three distinct plain colours `s`, `q`, `q'` write `Φ s q` for the sum of all mergings of the
legs of colour `q` into the legs of colour `s`. Then
`Φ s q ∘ (Φ s q' + Φ q q') = (Φ s q' + Φ q q') ∘ Φ s q`.

On a diagram both sides are sums over four legs. The terms in which two disjoint pairs of legs
are merged cancel, since the two mergings can be made in either order. The remaining terms merge
three legs `v`, `u`, `w` of the colours `s`, `q`, `q'` into `v`, and they cancel by the Jacobi
identity `[[v, u], w] - [[v, w], u] = [v, [u, w]]` for merged legs.
-/

noncomputable section

namespace Jacobi

namespace TangleDiagram

variable {S : Type} {k : Type*} [CommRing k] {κ : S → SiteKind}

/-- The Jacobi identity for three distinct legs merged into the first one. -/
theorem fuseTwo_sub (D : TangleDiagram S) {v u w : D.L} (hvu : v ≠ u) (hvw : v ≠ w)
    (huw : u ≠ w) :
    fuseTwo k κ D v u v w - fuseTwo k κ D v w v u = fuseTwo k κ D u w v u := by
  rw [fuseTwo_of_ne D hvu hvu huw.symm hvw, fuseTwo_of_ne D hvw hvw huw hvu,
    fuseTwo_of_ne D huw hvw huw hvu]
  exact TangleSpace.of_fuse_fuse_sub D hvu hvw huw

variable {s q q' : S}

/-- The Jacobi identity for the terms of two sums of mergings in which three legs `v`, `u`, `w`
of three distinct colours are merged into `v`. -/
theorem fuseTwoTerm_sub (hsq : s ≠ q) (hsq' : s ≠ q') (hqq' : q ≠ q') (D : TangleDiagram S)
    (v u w : D.L) :
    fuseTwoTerm k κ s q s q' D v u v w - fuseTwoTerm k κ s q' s q D v w v u
      = fuseTwoTerm k κ q q' s q D u w v u := by
  by_cases hm : v ∈ D.legs s ∧ u ∈ D.legs q ∧ w ∈ D.legs q'
  · rw [fuseTwoTerm_of_mem D hm.1 hm.2.1 hm.1 hm.2.2,
      fuseTwoTerm_of_mem D hm.1 hm.2.2 hm.1 hm.2.1,
      fuseTwoTerm_of_mem D hm.2.1 hm.2.2 hm.1 hm.2.1]
    exact fuseTwo_sub D (D.ne_of_mem_legs hsq hm.1 hm.2.1) (D.ne_of_mem_legs hsq' hm.1 hm.2.2)
      (D.ne_of_mem_legs hqq' hm.2.1 hm.2.2)
  · rw [fuseTwoTerm, fuseTwoTerm, fuseTwoTerm, if_neg fun h => hm ⟨h.1, h.2.1, h.2.2.2⟩,
      if_neg fun h => hm ⟨h.1, h.2.2.2, h.2.1⟩, if_neg fun h => hm ⟨h.2.2.1, h.1, h.2.1⟩,
      sub_zero]

/-- Merging the legs of `q'` into those of `s` after those of `q`, minus the same in the other
order: the terms with two disjoint pairs of legs cancel, and the Jacobi identity turns the
others into the terms in which a leg of `q'` is merged into a leg of `q` and this one into a leg
of `s`. -/
theorem fuseTwoSum_sub_fuseTwoSum_left (hsq : s ≠ q) (hsq' : s ≠ q') (hqq' : q ≠ q')
    (D : TangleDiagram S) :
    fuseTwoSum k κ s q s q' D - fuseTwoSum k κ s q' s q D
      = ∑ w : D.L, ∑ v : D.L, ∑ u : D.L, fuseTwoTerm k κ q q' s q D u w v u := by
  unfold fuseTwoSum
  rw [sum_comm_four fun a b c d => fuseTwoTerm k κ s q s q' D a b c d, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single v]
  · exact fuseTwoTerm_sub hsq hsq' hqq' D v u w
  · intro y _ hy
    rw [sub_eq_zero]
    exact fuseTwoTerm_comm D fun hy' hu hv hw =>
      ⟨hy, D.ne_of_mem_legs hsq' hy' hw, D.ne_of_mem_legs hsq.symm hu hv,
        D.ne_of_mem_legs hqq' hu hw⟩
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Merging the legs of `q` into those of `s` after those of `q'` into those of `q`, minus the
same in the other order: the terms with two disjoint pairs of legs cancel, and what remains are
the terms in which a leg of `q'` is merged into a leg of `q` and this one into a leg of `s`. -/
theorem fuseTwoSum_sub_fuseTwoSum_right (hsq : s ≠ q) (hsq' : s ≠ q') (hqq' : q ≠ q')
    (D : TangleDiagram S) :
    fuseTwoSum k κ q q' s q D - fuseTwoSum k κ s q q q' D
      = ∑ w : D.L, ∑ u : D.L, ∑ v : D.L, fuseTwoTerm k κ q q' s q D u w v u := by
  unfold fuseTwoSum
  rw [sum_comm_four fun a b c d => fuseTwoTerm k κ s q q q' D a b c d, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single u]
  · have hz : ∑ v : D.L, fuseTwoTerm k κ s q q q' D v u u w = 0 :=
      Finset.sum_eq_zero fun v _ =>
        fuseTwoTerm_eq_zero_of_fuseTwo D (dif_neg fun h => h.2.1 rfl)
    rw [hz, sub_zero]
  · intro u' _ hu'
    rw [sub_eq_zero]
    refine Finset.sum_congr rfl fun v _ => ?_
    exact fuseTwoTerm_comm D fun hu hw hv hu'' =>
      ⟨D.ne_of_mem_legs hsq.symm hu hv, hu'.symm, D.ne_of_mem_legs hsq'.symm hw hv,
        D.ne_of_mem_legs hqq'.symm hw hu''⟩
  · intro h
    exact absurd (Finset.mem_univ _) h

end TangleDiagram

namespace TangleSpace

open TangleDiagram

variable {k : Type*} [CommRing k] {S : Type} (κ : S → SiteKind)
  [hκ : Fact (∀ t, κ t = SiteKind.interval ∨ κ t = SiteKind.asterisk)]

/-- The Jacobi identity for the sums of mergings of three distinct plain colours, as an identity
of operators: merging `q` into `s` after `q'` into `s` and into `q` is merging `q'` into `s` and
into `q` after merging `q` into `s`. -/
theorem fuseSum_comp_add (s q q' : S) (hs : κ s = SiteKind.asterisk)
    (hq : κ q = SiteKind.asterisk) (hq' : κ q' = SiteKind.asterisk) (hsq : s ≠ q)
    (hsq' : s ≠ q') (hqq' : q ≠ q') :
    fuseSum κ s q hs hq ∘ₗ (fuseSum κ s q' hs hq' + fuseSum κ q q' hq hq')
      = (fuseSum κ s q' hs hq' + fuseSum κ q q' hq hq') ∘ₗ fuseSum (k := k) κ s q hs hq := by
  refine hom_ext fun D => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.add_apply,
    map_add, fuseSum_fuseSum_of, fuseSum_fuseSum_of, fuseSum_fuseSum_of, fuseSum_fuseSum_of]
  have e1 := fuseTwoSum_sub_fuseTwoSum_left (k := k) (κ := κ) hsq hsq' hqq' D
  have e2 := fuseTwoSum_sub_fuseTwoSum_right (k := k) (κ := κ) hsq hsq' hqq' D
  have e3 : fuseTwoSum k κ s q s q' D - fuseTwoSum k κ s q' s q D
      = fuseTwoSum k κ q q' s q D - fuseTwoSum k κ s q q q' D :=
    e1.trans ((Finset.sum_congr rfl fun w _ => Finset.sum_comm).trans e2.symm)
  exact (add_comm _ _).trans (sub_eq_sub_iff_add_eq_add.mp e3).symm

variable {κ}

/-- The Jacobi identity for the sums of mergings of three distinct plain colours `s`, `q`,
`q'`: with `Φ s q` the sum of all mergings of the legs of `q` into the legs of `s`,
`Φ s q (Φ s q' x + Φ q q' x) = Φ s q' (Φ s q x) + Φ q q' (Φ s q x)`. -/
theorem fuseSum_jacobi {s q q' : S} (hs : κ s = SiteKind.asterisk)
    (hq : κ q = SiteKind.asterisk) (hq' : κ q' = SiteKind.asterisk) (hsq : s ≠ q)
    (hsq' : s ≠ q') (hqq' : q ≠ q') (x : TangleSpace k κ) :
    fuseSum κ s q hs hq (fuseSum κ s q' hs hq' x + fuseSum κ q q' hq hq' x)
      = fuseSum κ s q' hs hq' (fuseSum κ s q hs hq x)
        + fuseSum κ q q' hq hq' (fuseSum κ s q hs hq x) :=
  LinearMap.congr_fun (fuseSum_comp_add κ s q q' hs hq hq' hsq hsq' hqq') x

end TangleSpace

end Jacobi

end
