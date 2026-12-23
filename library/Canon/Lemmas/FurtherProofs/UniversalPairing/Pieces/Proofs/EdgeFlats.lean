/-
The edges of a tree of tori: common elements of distant vertices, and flats.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.VertexFlats

/-!
# Edges of a tree of tori

The group of a three-manifold acts on the tree of a least family of tori.  Two vertices at a
distance of at least three have common elements in the class of one fibre only.  The group of an
edge is a flat: what commutes with it fixes a vertex, then the end that is near to this vertex, and
then the other end.

## Main results

* `UniversalPairing.IsTorusTree.forall_eq_one_or_exists_mk_eq`: the common elements.
* `UniversalPairing.IsTorusTree.isFlat`: the groups of the edges are flats.
-/

open SimpleGraph MulAction LowDimensionalTopology.Splitting Canon.TreeSplitting

namespace UniversalPairing

variable {X V : Type*} [Group X] [MulAction X V] {T : SimpleGraph V} {v w w' x y : V}

/-- The group of an edge has elements outside of any class. -/
theorem IsTorusTree.exists_mk_ne (hT : IsTorusTree X T) (hvw : T.Adj v w) (c : PowerClass X) :
    ∃ g : X, g ≠ 1 ∧ (g • v = v ∧ g • w = w) ∧ PowerClass.mk g ≠ c := by
  obtain ⟨ε⟩ := hT.edge hvw
  by_contra! h
  have key : ∀ p : ℤ × ℤ, p ≠ 0 → PowerClass.mk (ε.symm (.ofAdd p) : X) = c := fun p hp =>
    h _ (fun e => hp (by simpa using congrArg ε (Subtype.ext e : ε.symm (.ofAdd p) = 1)))
      (ε.symm (.ofAdd p)).2
  obtain ⟨i, j, hi, -, hij⟩ := PowerClass.mk_eq_mk.1
    ((key (1, 0) (by simp)).trans (key (0, 1) (by simp)).symm)
  have h1 : ε.symm (.ofAdd (1, 0)) ^ i = ε.symm (.ofAdd (0, 1)) ^ j := Subtype.ext hij
  rw [← map_zpow ε.symm, ← map_zpow ε.symm, ε.symm.injective.eq_iff, ← ofAdd_zsmul,
    ← ofAdd_zsmul] at h1
  exact hi (by simpa using congrArg (fun q => (Multiplicative.toAdd q).1) h1)

variable (hT : IsTorusTree X T)
  (hV : ∀ v, IsLatticeVertex X T v ∨ (∃ t : X, IsSeifertVertex T v t) ∨ IsKleinVertex X T v)
  (hKK : ∀ ⦃v w⦄, T.Adj v w → IsKleinVertex X T v → ¬ IsKleinVertex X T w)
include hT hV

/-- The group of an edge fixes one edge at a vertex that is not Klein. -/
theorem IsTorusTree.eq_of_forall_smul_eq {a b : V} (hab : T.Adj a b) (hv : ¬ IsKleinVertex X T v)
    (hw : T.Adj v w) (hw' : T.Adj v w')
    (h : ∀ g : X, g • a = a → g • b = b → g • v = v ∧ g • w = w ∧ g • w' = w') : w = w' := by
  by_contra hne
  rcases hV v with hv' | ⟨t, hv'⟩ | hv'
  · obtain ⟨g, hg, hg', -⟩ := hT.exists_mk_ne hab (.mk 1)
    obtain ⟨h1, h2, h3⟩ := h g hg'.1 hg'.2
    exact hne (hv'.eq_of_smul_eq hw hw' hg h1 h2 h3)
  · obtain ⟨g, hg, hg', hgt⟩ := hT.exists_mk_ne hab (.mk t)
    obtain ⟨h1, h2, h3⟩ := h g hg'.1 hg'.2
    exact hgt (hv'.mk_eq_mk hw hw' hne hg h1 h2 h3)
  · exact hv hv'

include hKK

/-- **The common elements of distant vertices** are in the class of one fibre. -/
theorem IsTorusTree.forall_eq_one_or_exists_mk_eq (hxy : 3 ≤ T.dist x y) :
    (∀ g : X, g • x = x → g • y = y → g = 1) ∨ ∃ v t, IsSeifertVertex T v t ∧
      ∀ g : X, g ≠ 1 → g • x = x → g • y = y → PowerClass.mk g = .mk t := by
  refine or_iff_not_imp_left.2 fun h => ?_
  push Not at h
  obtain ⟨g₀, hg₀x, hg₀y, hg₀⟩ := h
  have : Nonempty V := ⟨x⟩
  have hex : ∀ i : ℕ, i ≤ 3 → ∃ z, Between T x y z ∧ T.dist x z = i := fun i hi =>
    exists_between hT.isTree x y (by omega)
  choose! p hp hpd using hex
  have hfix : ∀ {g : X}, g • x = x → g • y = y → ∀ i ≤ 3, g • p i = p i := fun hx hy i hi =>
    smul_eq_of_between hT.isTree (fun g _ _ h => hT.smul_adj g h) hx hy (hp i hi)
  have hadj : ∀ i < 3, T.Adj (p i) (p (i + 1)) := fun i hi => by
    have h := (hp i hi.le).dist_eq hT.isTree (hp (i + 1) hi) (by
      rw [hpd i hi.le, hpd (i + 1) hi]; omega)
    rw [hpd i hi.le, hpd (i + 1) hi] at h
    exact dist_eq_one_iff_adj.1 (by omega)
  have hne : ∀ i < 2, p i ≠ p (i + 2) := fun i hi h => by
    have h' := congrArg (T.dist x) h
    rw [hpd i (by omega), hpd (i + 2) (by omega)] at h'
    omega
  -- an inner vertex that is not Klein
  obtain ⟨i, hi, hK⟩ : ∃ i < 2, ¬ IsKleinVertex X T (p (i + 1)) := by
    by_contra! h
    exact hKK (hadj 1 (by norm_num)) (h 0 two_pos) (h 1 one_lt_two)
  have h1 := (hadj i (by omega)).symm
  have h2 := hadj (i + 1) (by omega)
  rcases hV (p (i + 1)) with h | ⟨t, h⟩ | h
  · have h3 := hfix hg₀x hg₀y
    exact absurd (h.eq_of_smul_eq h1 h2 hg₀ (h3 _ (by omega)) (h3 _ (by omega)) (h3 _ (by omega)))
      (hne i hi)
  · refine ⟨_, t, h, fun g hg hx hy => ?_⟩
    have h3 := hfix hx hy
    exact h.mk_eq_mk h1 h2 (hne i hi) hg (h3 _ (by omega)) (h3 _ (by omega)) (h3 _ (by omega))
  · exact absurd h hK

/-- **The groups of the edges are flats.** -/
theorem IsTorusTree.isFlat (hvw : T.Adj v w) : IsFlat (stabilizer X v ⊓ stabilizer X w) where
  not_isCyclic := by
    rintro ⟨e, he⟩
    obtain ⟨g, hg, hg', hne⟩ := hT.exists_mk_ne hvw (.mk e)
    obtain ⟨k, hk⟩ := he ⟨g, hg'⟩
    obtain rfl : (e : X) ^ k = g := congrArg Subtype.val hk
    exact hne (PowerClass.mk_zpow _ fun hk => hg (by rw [hk, zpow_zero]))
  centralizer_eq := by
    have hadj : PreservesAdj X T := fun g _ _ h => hT.smul_adj g h
    refine le_antisymm (fun g hg => ?_) fun g hg k hk =>
      (hT.isCommutativeTree.commute hvw _ _ hg.1 hg.2 hk.1 hk.2).symm
    have hgE : ∀ {k : X}, k • v = v → k • w = w → Commute k g := fun h1 h2 => hg _ ⟨h1, h2⟩
    -- an element that commutes with the edge and fixes one end fixes the other
    have key : ∀ {a b : V}, T.Adj a b → (∀ {k : X}, k • a = a → k • b = b → Commute k g) →
        g • a = a → g • b = b := fun {a b} hab hgE hga => by
      by_contra hgb
      have hgb' := hadj g hab
      rw [hga] at hgb'
      by_cases ha : IsKleinVertex X T a
      · obtain ⟨-, k, h1, h2, h3⟩ := ha.exists_mul_ne hT hga hab hgb
        exact h3 (hgE h1 h2)
      · exact hgb (hT.eq_of_forall_smul_eq hV hab ha hgb' hab fun k h1 h2 =>
          ⟨h1, by rw [← mul_smul, (hgE h1 h2).eq, mul_smul, h2], h2⟩)
    suffices h : g • v = v ∨ g • w = w from h.elim (fun h => ⟨h, key hvw hgE h⟩) fun h =>
      ⟨key hvw.symm (fun h1 h2 => hgE h2 h1) h, h⟩
    -- the centraliser fixes a vertex
    obtain ⟨z, hz⟩ : ∃ z : V, ∀ k : Subgroup.centralizer
        ((stabilizer X v ⊓ stabilizer X w : Subgroup X) : Set X), k • z = z := by
      refine exists_fixed_of_bounded (B := 2) hT.isTree (fun g _ _ h => hT.smul_adj (g : X) h)
        (fun g _ _ h => hT.smul_ne (g : X) h)
        (S := {x | ∀ k : X, k • v = v → k • w = w → k • x = x}) ⟨v, fun k h _ => h⟩
        (fun x hx y hy => ?_) fun k x hx e h1 h2 => ?_
      · by_contra hlt
        rcases hT.forall_eq_one_or_exists_mk_eq hV hKK (not_le.1 hlt) with h3 | ⟨u, t, -, h3⟩
        · obtain ⟨k, hk, hk', -⟩ := hT.exists_mk_ne hvw (.mk 1)
          exact hk (h3 k (hx k hk'.1 hk'.2) (hy k hk'.1 hk'.2))
        · obtain ⟨k, hk, hk', hne⟩ := hT.exists_mk_ne hvw (.mk t)
          exact hne (h3 k hk (hx k hk'.1 hk'.2) (hy k hk'.1 hk'.2))
      · have h3 : Commute e (k : X) := k.2 e ⟨h1, h2⟩
        change e • (k : X) • x = (k : X) • x
        rw [← mul_smul, h3.eq, mul_smul, hx e h1 h2]
    have hgz : g • z = z := hz ⟨g, hg⟩
    have hEz : ∀ k : X, k • v = v → k • w = w → k • z = z := fun k h1 h2 =>
      hz ⟨k, fun e he => hT.isCommutativeTree.commute hvw _ _ he.1 he.2 h1 h2⟩
    -- the end near to it is fixed
    have near : ∀ {a b : V}, T.Adj a b → (∀ k : X, k • v = v → k • w = w → k • a = a ∧ k • b = b) →
        T.dist z b = T.dist z a + 1 → g • a = a := fun {a b} hab hE hd => by
      by_contra hga
      obtain ⟨y, hy, hyz⟩ := exists_adj_dist_add_one hT.isTree.connected
        (show a ≠ z from fun h => hga (by rw [h, hgz]))
      have hEy : ∀ k : X, k • v = v → k • w = w → k • y = y := fun k h1 h2 =>
        smul_eq_of_step hT.isTree hadj (hE k h1 h2).1 (hEz k h1 h2) hy hyz
      have ha : IsKleinVertex X T a := by
        by_contra ha
        obtain rfl := hT.eq_of_forall_smul_eq hV hvw ha hy hab fun k h1 h2 =>
          ⟨(hE k h1 h2).1, hEy k h1 h2, (hE k h1 h2).2⟩
        rw [dist_comm, dist_comm (u := z)] at hd
        omega
      have hy' := hKK hy ha
      rcases eq_or_ne y z with rfl | hyz'
      · have h1 := hadj g hy.symm
        rw [hgz] at h1
        refine hga (hT.eq_of_forall_smul_eq hV hvw hy' h1 hy.symm fun k h2 h3 =>
          ⟨hEz k h2 h3, ?_, (hE k h2 h3).1⟩)
        rw [← mul_smul, (hgE h2 h3).eq, mul_smul, (hE k h2 h3).1]
      · obtain ⟨x, hx, hxz⟩ := exists_adj_dist_add_one hT.isTree.connected hyz'
        obtain rfl := hT.eq_of_forall_smul_eq hV hvw hy' hx hy.symm fun k h2 h3 =>
          ⟨hEy k h2 h3, smul_eq_of_step hT.isTree hadj (hEy k h2 h3) (hEz k h2 h3) hx hxz,
            (hE k h2 h3).1⟩
        omega
    rcases hT.isTree.dist_eq_dist_add_one_of_adj z hvw with h | h
    · exact .inr (near hvw.symm (fun k h1 h2 => ⟨h2, h1⟩) h)
    · exact .inl (near hvw (fun k h1 h2 => ⟨h1, h2⟩) h)

end UniversalPairing
