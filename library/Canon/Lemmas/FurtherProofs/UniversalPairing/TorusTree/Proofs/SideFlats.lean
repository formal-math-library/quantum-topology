/-
The flats of the group of a three-manifold with a tree of tori and boundary.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.OuterSides
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.VertexFlats
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.VertexClasses

/-!
# Flats in a tree of tori with boundary

A group acts on a tree of tori whose vertices are Seifert or Klein, or have edges like cusps, such
as the hyperbolic pieces and the pieces at the boundary.  A flat that is free abelian of rank two
fixes a vertex.  It is the group of an edge, or it belongs to a torus inside of a Seifert piece that
is parallel to no boundary torus of the piece.  In the second case the flat contains the fibre, and
the other elements of the flat fix no other vertex.

## Main results

* `UniversalPairing.IsFlat.exists_adj_or`: the two cases.
-/

open Function MulAction LowDimensionalTopology.Splitting Canon.TreeSplitting

namespace UniversalPairing

variable {X V : Type*} [Group X] [MulAction X V] {T : SimpleGraph V} (hT : IsTorusTree X T)
  (hV : ∀ v, IsCuspVertex X T v ∨ (∃ t : X, IsSeifertVertex T v t) ∨ IsKleinVertex X T v)
  (hKK : ∀ ⦃v w⦄, T.Adj v w → IsKleinVertex X T v → ¬ IsKleinVertex X T w)
include hT hV hKK

/-- An element that fixes two vertices at a distance of at least three is in the class of a
fibre. -/
theorem IsTorusTree.exists_isSeifertVertex_of_dist {v w : V} {g : X} (hg : g ≠ 1) (hv : g • v = v)
    (hw : g • w = w) (hd : 2 < T.dist v w) :
    ∃ u t, IsSeifertVertex T u t ∧ PowerClass.mk g = .mk t := by
  obtain ⟨a, ha, hda, hga⟩ := hT.exists_adj (v := v) (w := w) fun e => by
    rw [e, SimpleGraph.dist_self] at hd
    omega
  obtain ⟨b, hb, hdb, hgb⟩ := hT.exists_adj (v := a) (w := w) fun e => by
    rw [e, SimpleGraph.dist_self] at hda
    omega
  obtain ⟨c, hc, hdc, hgc⟩ := hT.exists_adj (v := b) (w := w) fun e => by
    rw [e, SimpleGraph.dist_self] at hdb
    omega
  replace hga := hga g hv hw
  replace hgb := hgb g hga hw
  replace hgc := hgc g hgb hw
  have hvb : v ≠ b := fun e => by
    rw [← e] at hdb
    omega
  have hac : a ≠ c := fun e => by
    rw [← e] at hdc
    omega
  rcases hV a with h | ⟨t, h⟩ | h
  · exact (hvb (h.eq_of_smul_eq ha.symm hb hg hga hv hgb)).elim
  · exact ⟨a, t, h, h.mk_eq_mk ha.symm hb hvb hg hga hv hgb⟩
  rcases hV b with h' | ⟨t, h'⟩ | h'
  · exact (hac (h'.eq_of_smul_eq hb.symm hc hg hgb hga hgc)).elim
  · exact ⟨b, t, h', h'.mk_eq_mk hb.symm hc hac hg hgb hga hgc⟩
  · exact (hKK hb h h').elim

variable (hst : ∀ ⦃v⦄ ⦃t : X⦄, IsSeifertVertex T v t →
  stabilizer X (PowerClass.mk t) = stabilizer X v)
include hst

/-- A flat fixes a vertex. -/
theorem IsFlat.exists_le_stabilizer {F : Subgroup X} (hF : IsFlat F) :
    ∃ v : V, F ≤ stabilizer X v := by
  obtain ⟨x, hx⟩ := hF.exists_inf_stabilizer_ne_bot hT.isTree (fun g _ _ h => hT.smul_adj g h)
    hT.torsionFree
  obtain ⟨⟨l, hlF, hlx⟩, hl⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 hx
  replace hl : l ≠ 1 := fun e => hl (Subtype.ext e)
  have hFl : F ≤ stabilizer X (PowerClass.mk l) := fun x hx => by
    rw [mem_stabilizer_iff, PowerClass.smul_mk, (hF.commute hx hlF).eq, mul_inv_cancel_right]
  by_cases h : ∃ u t, IsSeifertVertex T u t ∧ PowerClass.mk l = .mk t
  · obtain ⟨u, t, hu, e⟩ := h
    exact ⟨u, hFl.trans (e ▸ (hst hu).le)⟩
  have hbdd : ∀ x : V, (PowerClass.mk l).Meets (stabilizer X x) →
      ∀ y, (PowerClass.mk l).Meets (stabilizer X y) → T.dist x y ≤ 2 := by
    intro x hx y hy
    by_contra hlt
    obtain ⟨k, ⟨h1, h2⟩, hk⟩ := PowerClass.Meets.exists_mem_inf hx hy
    obtain ⟨u, t, hu, e⟩ := hT.exists_isSeifertVertex_of_dist hV hKK
      (fun e => hT.mk_ne_mk_one hl (by rw [← hk, e])) h1 h2 (not_le.1 hlt)
    exact h ⟨u, t, hu, hk.symm.trans e⟩
  obtain ⟨v, hv⟩ := exists_fixed_of_bounded (G := stabilizer X (PowerClass.mk l))
    (S := {v | (PowerClass.mk l).Meets (stabilizer X v)}) hT.isTree
    (fun g _ _ h => hT.smul_adj (g : X) h) (fun g _ _ h => hT.smul_ne (g : X) h)
    ⟨x, l, hlx, rfl⟩ hbdd fun g x hx => by
      have := (PowerClass.meets_stabilizer_smul (c := .mk l) (v := x) (g : X)).2 hx
      rwa [mem_stabilizer_iff.1 g.2] at this
  exact ⟨v, fun g hg => hv ⟨g, hFl hg⟩⟩

/-- **The flats of rank two**: the groups of the edges, and the groups of tori that are inside of
Seifert pieces. -/
theorem IsFlat.exists_adj_or {F : Subgroup X} (hF : IsFlat F) (e : F ≃* Multiplicative (ℤ × ℤ))
    (hflat : ∀ ⦃v w⦄, T.Adj v w → IsFlat (stabilizer X (v, w))) :
    (∃ v w, T.Adj v w ∧ stabilizer X (v, w) = F) ∨ ∃ v t, IsSeifertVertex T v t ∧
      ¬ IsCuspVertex X T v ∧ F ≤ stabilizer X v ∧ t ∈ F ∧ ∀ x ∈ F, x ≠ 1 →
        PowerClass.mk x ≠ .mk t → ∀ u, (PowerClass.mk x).Meets (stabilizer X u) → u = v := by
  have key : ∀ {v w}, T.Adj v w → F ≤ stabilizer X v → (∀ x ∈ F, x • w = w) →
      ∃ v w, T.Adj v w ∧ stabilizer X (v, w) = F := fun {v w} hvw h1 h2 =>
    ⟨v, w, hvw, (hflat hvw).eq_of_commute hF fun p hp q hq => hT.isCommutativeTree.commute hvw _ _
      (congrArg Prod.fst hp) (congrArg Prod.snd hp) (h1 hq) (h2 q hq)⟩
  obtain ⟨v, hFv⟩ := hF.exists_le_stabilizer hT hV hKK hst
  by_cases hc : IsCuspVertex X T v
  · obtain ⟨a, ha, hFa⟩ := hc.exists_edge (F.subgroupOf (stabilizer X v))
      ⟨(Subgroup.subgroupOfEquivOfLe hFv).trans e⟩
    exact .inl (key ha hFv fun x hx => hFa ⟨x, hFv hx⟩ hx)
  rcases (hV v).resolve_left hc with ⟨t, h⟩ | h
  · by_cases H : ∀ x ∈ F, x ≠ 1 → PowerClass.mk x ≠ .mk t →
      ∀ u, (PowerClass.mk x).Meets (stabilizer X u) → u = v
    · refine .inr ⟨v, t, h, hc, hFv, ?_, H⟩
      obtain ⟨x, hx, hx1, hxt⟩ := (isTorusGroup_of_mulEquiv e).exists_mk_ne (.mk t)
      have hsq : PowerClass.mk (x * x) = .mk x := by
        rw [← zpow_two, PowerClass.mk_zpow _ two_ne_zero]
      have hxx : x * x ≠ 1 := fun e => hT.mk_ne_mk_one hx1 (by rw [← hsq, e])
      have hZ : Subgroup.centralizer {x * x} ≤ stabilizer X v := fun g hg => by
        refine H x hx hx1 hxt (g • v) ⟨x * x, ?_, hsq⟩
        rw [mem_stabilizer_iff, smul_smul, ← Subgroup.mem_centralizer_singleton_iff.1 hg, mul_smul,
          mul_smul, hFv hx, hFv hx]
      have hcomm : Commute (x * x) t := by
        rcases h.isFibreOf.2 x (hFv hx) with h1 | h1
        · have h2 : Commute x t := mul_inv_eq_iff_eq_mul.1 h1
          exact h2.mul_left h2
        · have h2 : x * t⁻¹ = t * x := mul_inv_eq_iff_eq_mul.1 (by rw [← conj_inv, h1, inv_inv])
          rw [commute_iff_eq, mul_assoc, mul_inv_eq_iff_eq_mul.1 h1, ← mul_assoc, h2, mul_assoc]
      obtain ⟨Q, hQ, hxQ⟩ := exists_isFlat (s := {x * x, t}) (by
        rintro a (rfl | rfl) b (rfl | rfl)
        exacts [.refl _, hcomm, hcomm.symm, .refl _]) fun z hz => by
          obtain ⟨i, hi⟩ := hz (.inl rfl)
          obtain ⟨j, hj⟩ := hz (.inr rfl)
          have h1 : ∀ {g : X} {i : ℤ}, g ≠ 1 → z ^ i = g → PowerClass.mk g = .mk z := by
            rintro _ i hg rfl
            exact PowerClass.mk_zpow z fun e => hg (by rw [e, zpow_zero])
          exact hxt (hsq.symm.trans ((h1 hxx hi).trans (h1 h.ne_one hj).symm))
      rw [h.eq_of_isFlat hT hxx (hsq ▸ hxt) hZ hF hQ (mul_mem hx hx) (hxQ (.inl rfl))]
      exact hxQ (.inr rfl)
    · push Not at H
      obtain ⟨x, hx, hx1, hxt, u, hu, huv⟩ := H
      obtain ⟨m, hm, hyu⟩ := PowerClass.meets_mk.1 hu
      rw [← PowerClass.mk_zpow x hm] at hxt
      have hy1 : x ^ m ≠ 1 := fun e =>
        hx1 (hT.torsionFree x (isOfFinOrder_iff_zpow_eq_one.2 ⟨m, hm, e⟩))
      replace hx := zpow_mem hx m
      generalize x ^ m = y at hxt hy1 hyu hx
      obtain ⟨a, ha, -, hya⟩ := hT.exists_adj huv.symm
      replace hya := hya y (hFv hx) hyu
      refine .inl (key ha hFv fun k hk => ?_)
      by_contra hne
      have hka := hT.smul_adj k ha
      rw [hFv hk] at hka
      refine hxt (h.mk_eq_mk hka ha hne hy1 (hFv hx) ?_ hya)
      rw [smul_smul, (hF.commute hx hk).eq, mul_smul, hya]
  · obtain ⟨-, b, -, hb, -⟩ := id h
    exact .inl (key hb hFv fun x hx => h.smul_eq_of_isFlat hT hF hFv hb hx)

end UniversalPairing
