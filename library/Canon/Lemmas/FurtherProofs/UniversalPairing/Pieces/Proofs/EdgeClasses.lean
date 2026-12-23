/-
The fibre classes at the edges of a tree of tori.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.FramedTree
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.SolidKinds

/-!
# Fibre classes at the edges of a tree of tori

A group acts on a tree of tori whose vertices are hyperbolic, Seifert or Klein, no two neighbours
Klein.  The fibres of adjacent Seifert vertices may have a common power.  Then finitely many classes
of fibres have members in the group of a given edge, and two different classes of fibres with
commuting members both have members in the group of one edge.  So a group has finitely many pairs of
such classes up to conjugation.

## Main results

* `UniversalPairing.finite_fibres_meets`: the classes at an edge.
* `UniversalPairing.exists_adj_meets_of_commute`: the edge of two classes.
-/

open Function SimpleGraph MulAction LowDimensionalTopology.SeifertBordered LowDimensionalTopology.Splitting
open Canon.TreeSplitting

namespace UniversalPairing

variable {X V : Type*} [Group X] [MulAction X V] {T : SimpleGraph V} {v w w' : V} {g t : X}

/-- The fibre of a Seifert vertex fixes the neighbours of the vertex. -/
theorem IsSeifertVertex.smul_eq_of_adj (hv : IsSeifertVertex T v t) (hw : T.Adj v w) :
    t • w = w := by
  obtain ⟨ε, γ, r, n, α, β, e, a, hL, -, rfl, -, hper, -, hall⟩ := hv
  obtain ⟨j, k, rfl⟩ := hall w hw
  have h : ((k⁻¹ * e.symm fibre * k : stabilizer X v) : X) • a j = a j := by
    refine (hper j _).2 ?_
    have h1 : e (k⁻¹ * e.symm fibre * k) = (e k)⁻¹ * fibre * (e k)⁻¹⁻¹ := by
      rw [map_mul, map_mul, map_inv, e.apply_symm_apply, inv_inv]
    rw [h1, conj_fibre_bordered]
    exact mem_peripheralSubgroup.2 ⟨0, _, by rw [zpow_zero, one_mul]⟩
  rw [Subgroup.coe_mul, Subgroup.coe_mul, mul_smul, mul_smul, Subgroup.coe_inv,
    inv_smul_eq_iff] at h
  exact h

/-- A class whose members have infinite order. -/
theorem IsTorusTree.mk_ne_mk_one (hT : IsTorusTree X T) (hg : g ≠ 1) :
    PowerClass.mk g ≠ .mk 1 := fun h => by
  obtain ⟨m, hm, h⟩ := PowerClass.mk_eq_mk_one.1 h
  exact hg (hT.torsionFree g (isOfFinOrder_iff_zpow_eq_one.2 ⟨m, hm, h⟩))

/-- The first edge on the way from one vertex to another one is fixed by all elements that fix both
vertices. -/
theorem IsTorusTree.exists_adj (hT : IsTorusTree X T) (hvw : v ≠ w) :
    ∃ a, T.Adj v a ∧ T.dist v w = T.dist a w + 1 ∧
      ∀ g : X, g • v = v → g • w = w → g • a = a := by
  obtain ⟨a, ha, h⟩ := exists_between hT.isTree v w (i := 1)
    (hT.isTree.connected.pos_dist_of_ne hvw)
  exact ⟨a, dist_eq_one_iff_adj.1 h, by rw [← ha, h, add_comm], fun g hv hw =>
    smul_eq_of_between hT.isTree (fun g _ _ h => hT.smul_adj g h) hv hw ha⟩

section Kinds

variable (hV : ∀ v, IsLatticeVertex X T v ∨ (∃ t : X, IsSeifertVertex T v t) ∨ IsKleinVertex X T v)
include hV

/-- The class of an element that fixes two neighbours of a vertex meets the groups of all edges at
the vertex. -/
theorem meets_of_smul_eq_of_ne (hg : g ≠ 1) (hgv : g • v = v) (hw : T.Adj v w) (hw' : T.Adj v w')
    (hne : w ≠ w') (hgw : g • w = w) (hgw' : g • w' = w') {x : V} (hx : T.Adj v x) :
    (PowerClass.mk g).Meets (stabilizer X v ⊓ stabilizer X x) := by
  rcases hV v with h | ⟨t, h⟩ | ⟨k, b, -, -, -, hall, -⟩
  · exact (hne (h.eq_of_smul_eq hw hw' hg hgv hgw hgw')).elim
  · exact ⟨t, ⟨h.smul_eq, h.smul_eq_of_adj hx⟩, (h.mk_eq_mk hw hw' hne hg hgv hgw hgw').symm⟩
  · refine ⟨g, ⟨hgv, ?_⟩, rfl⟩
    obtain rfl | rfl : x = w ∨ x = w' := by grind
    exacts [hgw, hgw']

/-- Commuting elements that fix one vertex and a neighbour each have their classes at one edge. -/
theorem exists_adj_meets_of_smul_eq (hT : IsTorusTree X T) {h : X} (hg : g ≠ 1)
    (hgh : Commute g h) (hgv : g • v = v) (hhv : h • v = v) (hw : T.Adj v w) (hw' : T.Adj v w')
    (hgw : g • w = w) (hhw' : h • w' = w') :
    ∃ x, T.Adj v x ∧ (PowerClass.mk g).Meets (stabilizer X v ⊓ stabilizer X x) ∧
      (PowerClass.mk h).Meets (stabilizer X v ⊓ stabilizer X x) := by
  by_cases hhw : h • w = w
  · exact ⟨w, hw, ⟨g, ⟨hgv, hgw⟩, rfl⟩, h, ⟨hhv, hhw⟩, rfl⟩
  · refine ⟨w', hw', meets_of_smul_eq_of_ne hV hg hgv hw ?_ (Ne.symm hhw) hgw ?_ hw', h,
      ⟨hhv, hhw'⟩, rfl⟩
    · have := hT.smul_adj h hw
      rwa [hhv] at this
    · rw [smul_smul, hgh.eq, mul_smul, hgw]

/-- **The edge of two classes of fibres** that are different and have commuting members. -/
theorem exists_adj_meets_of_commute (hT : IsTorusTree X T) {t t' h : X} (hv : IsSeifertVertex T v t)
    (hw : IsSeifertVertex T w t') (hne : PowerClass.mk t ≠ .mk t') (hg : PowerClass.mk g = .mk t)
    (hh : PowerClass.mk h = .mk t') (hgh : Commute g h) :
    ∃ a b, T.Adj a b ∧ (PowerClass.mk t).Meets (stabilizer X a ⊓ stabilizer X b) ∧
      (PowerClass.mk t').Meets (stabilizer X a ⊓ stabilizer X b) := by
  have hadj : PreservesAdj X T := fun g _ _ h => hT.smul_adj g h
  have hinv : NoInversion X T := fun g _ _ h => hT.smul_ne g h
  -- a common vertex of two members
  obtain ⟨m, hm, hgv⟩ := (PowerClass.meets_mk (K := stabilizer X v)).1 ⟨t, hv.smul_eq, hg.symm⟩
  obtain ⟨n, hn, hhw⟩ := (PowerClass.meets_mk (K := stabilizer X w)).1 ⟨t', hw.smul_eq, hh.symm⟩
  rw [← PowerClass.mk_zpow g hm] at hg
  rw [← PowerClass.mk_zpow h hn] at hh
  replace hgh := hgh.zpow_zpow m n
  generalize g ^ m = g at hg hgv hgh
  generalize h ^ n = h at hh hhw hgh
  obtain ⟨x, hgx, hhx⟩ := exists_smul_eq_of_commute hT.isTree hadj hinv hgh hgv hhw
  rw [← hg, ← hh] at hne ⊢
  rcases eq_or_ne x v with rfl | hxv
  · rcases eq_or_ne x w with rfl | hxw
    · exact (hne (hg.trans ((hv.mk_eq hw).trans hh.symm))).elim
    · obtain ⟨b, hb, -, hfix⟩ := hT.exists_adj hxw
      exact ⟨x, b, hb, ⟨t, ⟨hv.smul_eq, hv.smul_eq_of_adj hb⟩, hg.symm⟩, h,
        ⟨hhx, hfix h hhx hhw⟩, rfl⟩
  · obtain ⟨a, ha, -, hfix⟩ := hT.exists_adj hxv
    rcases eq_or_ne x w with rfl | hxw
    · exact ⟨x, a, ha, ⟨g, ⟨hgx, hfix g hgx hgv⟩, rfl⟩, t',
        ⟨hw.smul_eq, hw.smul_eq_of_adj ha⟩, hh.symm⟩
    · obtain ⟨b, hb, -, hfix'⟩ := hT.exists_adj hxw
      have hg1 : g ≠ 1 := by
        rintro rfl
        exact hT.mk_ne_mk_one hv.ne_one hg.symm
      obtain ⟨y, hy, h1, h2⟩ := exists_adj_meets_of_smul_eq hV hT hg1 hgh hgx hhx ha hb
        (hfix g hgx hgv) (hfix' h hhx hhw)
      exact ⟨x, y, hy, h1, h2⟩

/-- An element of a fibre that fixes an edge is in the class of the fibre of the next Seifert vertex
on the way to its own vertex. -/
theorem exists_isSeifertVertex_of_dist (hT : IsTorusTree X T)
    (hKK : ∀ ⦃v w⦄, T.Adj v w → IsKleinVertex X T v → ¬ IsKleinVertex X T w) {u : V}
    (hu : IsSeifertVertex T u t) (hvw : T.Adj v w) (hd : T.dist v u = T.dist w u + 1)
    (hg : PowerClass.mk g = .mk t) (hgv : g • v = v) (hgw : g • w = w) (hgu : g • u = u) :
    ∃ x s, IsSeifertVertex T x s ∧ PowerClass.mk t = .mk s ∧
      (x = w ∨ IsKleinVertex X T w ∧ T.Adj w x) := by
  have hg1 : g ≠ 1 := by
    rintro rfl
    exact hT.mk_ne_mk_one hu.ne_one hg.symm
  rcases eq_or_ne w u with rfl | hwu
  · exact ⟨w, t, hu, rfl, .inl rfl⟩
  obtain ⟨a, ha, hda, hfix⟩ := hT.exists_adj hwu
  have hav : v ≠ a := fun e => by
    rw [← e] at hda
    omega
  have hga := hfix g hgw hgu
  rcases hV w with h | ⟨s, h⟩ | h
  · exact (hav (h.eq_of_smul_eq hvw.symm ha hg1 hgw hgv hga)).elim
  · exact ⟨w, s, h, hg.symm.trans (h.mk_eq_mk hvw.symm ha hav hg1 hgw hgv hga), .inl rfl⟩
  rcases eq_or_ne a u with rfl | hau
  · exact ⟨a, t, hu, rfl, .inr ⟨h, ha⟩⟩
  obtain ⟨b, hb, hdb, hfix'⟩ := hT.exists_adj hau
  have hwb : w ≠ b := fun e => by
    rw [← e] at hdb
    omega
  have hgb := hfix' g hga hgu
  rcases hV a with h' | ⟨s, h'⟩ | h'
  · exact (hwb (h'.eq_of_smul_eq ha.symm hb hg1 hga hgw hgb)).elim
  · exact ⟨a, s, h', hg.symm.trans (h'.mk_eq_mk ha.symm hb hwb hg1 hga hgw hgb), .inr ⟨h, ha⟩⟩
  · exact (hKK ha h h').elim

/-- **Finitely many classes of fibres meet the group of an edge.** -/
theorem finite_fibres_meets (hT : IsTorusTree X T)
    (hKK : ∀ ⦃v w⦄, T.Adj v w → IsKleinVertex X T v → ¬ IsKleinVertex X T w) (hvw : T.Adj v w) :
    {c | (∃ u t, IsSeifertVertex T u t ∧ c = PowerClass.mk t) ∧
      c.Meets (stabilizer X v ⊓ stabilizer X w)}.Finite := by
  classical
  -- the fibre of a vertex
  let f : V → PowerClass X := fun x =>
    if h : ∃ t, IsSeifertVertex T x t then .mk h.choose else .mk 1
  have hf : ∀ {x s}, IsSeifertVertex T x s → f x = .mk s := fun {x s} h => by
    have h' : ∃ t, IsSeifertVertex T x t := ⟨s, h⟩
    exact (dif_pos h').trans (h'.choose_spec.mk_eq h)
  have hK : ∀ w, {x | IsKleinVertex X T w ∧ T.Adj w x}.Finite := fun w => by
    by_cases h : IsKleinVertex X T w
    · obtain ⟨k, b, -, -, -, hall, -⟩ := id h
      exact (Set.toFinite {b, k • b}).subset fun x hx => hall x hx.2
    · exact Set.finite_empty.subset fun x hx => h hx.1
  have hfin := fun w => (hK w).insert w
  refine ((hfin v).union (hfin w)).image f |>.subset ?_
  rintro _ ⟨⟨u, t, hu, rfl⟩, hm⟩
  obtain ⟨g, ⟨⟨hgv, hgw⟩, hgu⟩, hg⟩ := hm.exists_mem_inf (L := stabilizer X u) ⟨t, hu.smul_eq, rfl⟩
  have key : ∀ {v w}, T.Adj v w → g • v = v → g • w = w → T.dist v u = T.dist w u + 1 →
      ∃ x ∈ insert w {x | IsKleinVertex X T w ∧ T.Adj w x}, f x = .mk t := fun h h1 h2 hd => by
    obtain ⟨x, s, hs, e, hx⟩ := exists_isSeifertVertex_of_dist hV hT hKK hu h hd hg h1 h2 hgu
    exact ⟨x, hx, (hf hs).trans e.symm⟩
  have h1 := hT.isTree.dist_ne_of_adj u hvw
  have h2 := hvw.diff_dist_adj (u := u)
  rw [dist_comm (u := u) (v := v), dist_comm (u := u) (v := w)] at h1 h2
  rcases (by omega : T.dist v u = T.dist w u + 1 ∨ T.dist w u = T.dist v u + 1) with h | h
  · obtain ⟨x, hx, e⟩ := key hvw hgv hgw h
    exact ⟨x, .inr hx, e⟩
  · obtain ⟨x, hx, e⟩ := key hvw.symm hgw hgv h
    exact ⟨x, .inl hx, e⟩

end Kinds

end UniversalPairing
