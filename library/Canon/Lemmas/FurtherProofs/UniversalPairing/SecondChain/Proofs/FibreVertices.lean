/-
Trees whose edges have an end that is the vertex of a fibre class.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.EdgeClasses
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.FlatsMeet

/-!
# Vertices of fibre classes

The group of a closed three-manifold acts on the tree of some of its tori.  Let every torus be at a
Seifert piece all of whose tori belong to the family.  Then the groups of the tori are flats, and
the stabiliser of every fibre class fixes a vertex.

## Main definitions

* `UniversalPairing.IsFibreVertex`: the vertex of a fibre class.

## Main results

* `UniversalPairing.IsSeifertVertex.isFibreVertex`: Seifert vertices of the group of a part.
* `UniversalPairing.IsFibreVertex.isFlat`: the edges are flats.
* `UniversalPairing.IsTorusTree.exists_stabilizer_le_of_isFibreVertex`: the vertex that a fibre
  class fixes.
-/

open Function SimpleGraph MulAction Canon.TreeSplitting LowDimensionalTopology.Splitting

namespace UniversalPairing

variable {Γ V : Type} [Group Γ] [MulAction Γ V] {T : SimpleGraph V} {v w : V} {c : PowerClass Γ}

/-- **The vertex of a fibre class**: its group is that of the class, the class meets the groups of
all edges there, and it contains what fixes two edges. -/
structure IsFibreVertex (T : SimpleGraph V) (v : V) (c : PowerClass Γ) : Prop where
  isFibreClass : IsFibreClass c
  stabilizer_eq : stabilizer Γ c = stabilizer Γ v
  meets ⦃a : V⦄ : T.Adj v a → c.Meets (stabilizer Γ v ⊓ stabilizer Γ a)
  mk_eq ⦃a b : V⦄ : T.Adj v a → T.Adj v b → a ≠ b → ∀ ⦃g : Γ⦄, g ≠ 1 → g • v = v → g • a = a →
    g • b = b → PowerClass.mk g = c

/-- The group of a Seifert vertex keeps the class of the fibre. -/
theorem IsSeifertVertex.le_stabilizer {X V' : Type*} [Group X] [MulAction X V']
    {T' : SimpleGraph V'} {v' : V'} {t : X} (hv : IsSeifertVertex T' v' t) :
    stabilizer X v' ≤ stabilizer X (PowerClass.mk t) := fun k hk => by
  rcases hv.isFibreOf.2 k hk with h | h
  · exact congrArg PowerClass.mk h
  · exact (congrArg PowerClass.mk h).trans (by
      rw [← zpow_neg_one, PowerClass.mk_zpow t (by norm_num)])

/-- **Seifert vertices are vertices of fibre classes**, in a group to which the first group maps so
that the group of the vertex and its edges are kept. -/
theorem IsSeifertVertex.isFibreVertex {X V' : Type} [Group X] [MulAction X V'] {T' : SimpleGraph V'}
    {v' : V'} {t : X} (hv' : IsSeifertVertex T' v' t) {f : X →* Γ} (hf : Injective f)
    (hv : (stabilizer X v').map f = stabilizer Γ v)
    (ht : stabilizer Γ (PowerClass.mk (f t)) ≤ stabilizer Γ v) {δ : V → V'}
    (hδ : ∀ a, T.Adj v a → T'.Adj v' (δ a) ∧
      (stabilizer X v' ⊓ stabilizer X (δ a)).map f = stabilizer Γ v ⊓ stabilizer Γ a)
    (hδ' : Set.InjOn δ {a | T.Adj v a}) : IsFibreVertex T v (.mk (f t)) where
  isFibreClass := hv'.isFibreClass.map hf
  stabilizer_eq := by
    refine ht.antisymm (hv.ge.trans ?_)
    rintro _ ⟨k, hk, rfl⟩
    exact (PowerClass.map_smul f k (.mk t)).symm.trans
      (congrArg (PowerClass.map f) (hv'.le_stabilizer hk))
  meets a ha := ⟨f t, (hδ a ha).2.le ⟨t, ⟨hv'.smul_eq, hv'.smul_eq_of_adj (hδ a ha).1⟩, rfl⟩, rfl⟩
  mk_eq a b ha hb hab g hg hgv hga hgb := by
    obtain ⟨k, ⟨hkv, hka⟩, rfl⟩ := (hδ a ha).2.ge ⟨hgv, hga⟩
    obtain ⟨k', ⟨-, hkb⟩, h⟩ := (hδ b hb).2.ge ⟨hgv, hgb⟩
    obtain rfl := hf h
    exact congrArg (PowerClass.map f) (hv'.mk_eq_mk (hδ a ha).1 (hδ b hb).1 (hδ'.ne ha hb hab)
      (fun e => hg (by rw [e, map_one])) hkv hka hkb)

variable (hT : IsTorusTree Γ T)
include hT

/-- **The edges at the vertex of a fibre class are flats.** -/
theorem IsFibreVertex.isFlat (hv : IsFibreVertex T v c) (hvw : T.Adj v w) :
    IsFlat (stabilizer Γ v ⊓ stabilizer Γ w) where
  not_isCyclic := by
    rintro ⟨e, he⟩
    obtain ⟨g, hg, hg', hne⟩ := hT.exists_mk_ne hvw (.mk e)
    obtain ⟨k, hk⟩ := he ⟨g, hg'⟩
    obtain rfl : (e : Γ) ^ k = g := congrArg Subtype.val hk
    exact hne (PowerClass.mk_zpow _ fun hk => hg (by rw [hk, zpow_zero]))
  centralizer_eq := by
    refine le_antisymm (fun g hg => ?_) fun g hg k hk =>
      (hT.isCommutativeTree.commute hvw _ _ hg.1 hg.2 hk.1 hk.2).symm
    have hgv : g • v = v := by
      obtain ⟨t, ht, rfl⟩ := hv.meets hvw
      have h : g ∈ stabilizer Γ (PowerClass.mk t) := PowerClass.mem_stabilizer_mk.2
        ⟨1, 1, one_ne_zero, one_ne_zero, by rw [zpow_one, ← hg t ht, mul_inv_cancel_right]⟩
      rwa [hv.stabilizer_eq] at h
    refine ⟨hgv, ?_⟩
    by_contra hgw
    obtain ⟨k, hk, ⟨hkv, hkw⟩, hne⟩ := hT.exists_mk_ne hvw c
    have hgw' := hT.smul_adj g hvw
    rw [hgv] at hgw'
    refine hne (hv.mk_eq hgw' hvw hgw hk hkv ?_ hkw)
    rw [← mul_smul, hg k ⟨hkv, hkw⟩, mul_smul, hkw]

variable (hW : ∀ ⦃v w⦄, T.Adj v w → (∃ c, IsFibreVertex (Γ := Γ) T v c) ∨
  ∃ c, IsFibreVertex (Γ := Γ) T w c)
include hW

/-- **The vertex that a fibre class fixes**, if every edge has an end that is the vertex of a fibre
class. -/
theorem IsTorusTree.exists_stabilizer_le_of_isFibreVertex (hc : IsFibreClass c) :
    ∃ v : V, stabilizer Γ c ≤ stabilizer Γ v := by
  by_contra! h
  have hbdd : ∀ x ∈ {v | c.Meets (stabilizer Γ v)}, ∀ y ∈ {v | c.Meets (stabilizer Γ v)},
      T.dist x y ≤ 2 := fun x hx y hy => by
    by_contra! hlt
    obtain ⟨g, ⟨hgx, hgy⟩, rfl⟩ := PowerClass.Meets.exists_mem_inf hx hy
    have hg : g ≠ 1 := fun e => hc.ne_one (by rw [e])
    have hfix : ∀ {p q}, g • p = p → Between T p y q → g • q = q := fun hp hq =>
      smul_eq_of_between hT.isTree (fun g _ _ h => hT.smul_adj g h) hp hgy hq
    have key : ∀ {p a b}, (∃ c, IsFibreVertex (Γ := Γ) T p c) → T.Adj p a → T.Adj p b → a ≠ b →
        g • p = p → g • a = a → g • b = b → False := fun ⟨_, hc⟩ ha hb hab h1 h2 h3 =>
      h _ (by rw [hc.mk_eq ha hb hab hg h1 h2 h3, hc.stabilizer_eq])
    obtain ⟨p, hp, hxp⟩ := exists_between hT.isTree x y (i := 1) (by omega)
    have hp' : T.dist x p + T.dist p y = T.dist x y := hp
    obtain ⟨q, hq, hpq⟩ := exists_between hT.isTree p y (i := 1) (by omega)
    have hq' : T.dist p q + T.dist q y = T.dist p y := hq
    obtain ⟨r, hr, hqr⟩ := exists_between hT.isTree q y (i := 1) (by omega)
    have hr' : T.dist q r + T.dist r y = T.dist q y := hr
    have hgp := hfix hgx hp
    have hgq := hfix hgp hq
    have h1 := dist_eq_one_iff_adj.1 hpq
    rcases hW h1 with hw | hw
    · refine key hw (dist_eq_one_iff_adj.1 hxp).symm h1 ?_ hgp hgx hgq
      rintro rfl
      omega
    · refine key hw h1.symm (dist_eq_one_iff_adj.1 hqr) ?_ hgq hgp (hfix hgq hr)
      rintro rfl
      omega
  obtain ⟨v, hv⟩ := exists_fixed_of_bounded (G := stabilizer Γ c) hT.isTree
    (fun g _ _ h => hT.smul_adj (g : Γ) h) (fun g _ _ h => hT.smul_ne (g : Γ) h)
    (hc.exists_meets hT.isCommutativeTree) hbdd fun g x hx => by
      have := (PowerClass.meets_stabilizer_smul (c := c) (v := x) (g : Γ)).2 hx
      rwa [mem_stabilizer_iff.1 g.2] at this
  exact h v fun g hg => hv ⟨g, hg⟩

end UniversalPairing
