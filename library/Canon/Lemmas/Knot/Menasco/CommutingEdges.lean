/-
Two edges of a tree with commuting stabilisers.
-/
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient

/-!
# Commuting edge stabilisers in a tree

Let a group act on a tree so that all edge stabilisers are free abelian of rank two and so that two
edges at a vertex with commensurable stabilisers are the only edges there.  Let the edges be of two
kinds, each edge of the second kind having an end at which it is alone, as in the tree of a torus
of a link exterior together with the boundary tori.  If the stabiliser of an edge of the first kind
commutes with that of one of the second kind, then the free end of an edge of the second kind is a
vertex of valence two whose other edge is of the first kind.

## Main results

* `Subgroup.relIndex_ne_zero_of_mulEquiv_prod_int`: a free abelian group of rank two in another
  has finite index;
* `SimpleGraph.IsTree.exists_valence_two`.
-/

open MulAction

/-- A free abelian subgroup of rank two of a free abelian group of rank two has finite index. -/
theorem Subgroup.relIndex_ne_zero_of_mulEquiv_prod_int {G : Type*} [Group G] {K J : Subgroup G}
    (hKJ : K ≤ J) (k : K ≃* Multiplicative (ℤ × ℤ)) (j : J ≃* Multiplicative (ℤ × ℤ)) :
    K.relIndex J ≠ 0 := by
  let f : Multiplicative (ℤ × ℤ) →* Multiplicative (ℤ × ℤ) :=
    (j.toMonoidHom.comp (Subgroup.inclusion hKJ)).comp k.symm.toMonoidHom
  have hf : Function.Injective f :=
    (j.injective.comp (Subgroup.inclusion_injective hKJ)).comp k.symm.injective
  let F : (ℤ × ℤ) →ₗ[ℤ] ℤ × ℤ := (MonoidHom.toAdditive f : ℤ × ℤ →+ ℤ × ℤ).toIntLinearMap
  have hF : Function.Injective F := fun a b h => hf h
  have hfin : Finite ((ℤ × ℤ) ⧸ LinearMap.range F) :=
    Submodule.finiteQuotientOfFreeOfRankEq _ (LinearMap.finrank_range_of_inj hF)
  have hidx : f.range.index ≠ 0 := by
    have h1 : f.range.toAddSubgroup = (LinearMap.range F).toAddSubgroup := by
      ext z
      exact Iff.rfl
    rw [← Subgroup.index_toAddSubgroup, h1]
    exact @AddSubgroup.index_ne_zero_of_finite _ _ _ hfin
  have hrange : (K.subgroupOf J).map j.toMonoidHom = f.range := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨k ⟨x, hx⟩, ?_⟩
      simp only [f, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
      rfl
    · rintro ⟨a, rfl⟩
      exact ⟨Subgroup.inclusion hKJ (k.symm a), (k.symm a).2, rfl⟩
  rw [← hrange, Subgroup.index_map_of_bijective (f := j.toMonoidHom) j.bijective] at hidx
  exact hidx

namespace SimpleGraph.IsTree

variable {V E G : Type*} [Group G] [MulAction G V] [MulAction G E] {T : SimpleGraph V}

/-- **Commuting edge stabilisers give a vertex of valence two.** -/
theorem exists_valence_two (hT : T.IsTree) (mi pl : E → V)
    (hmi : ∀ (g : G) c, mi (g • c) = g • mi c) (hpl : ∀ (g : G) c, pl (g • c) = g • pl c)
    (hadj : ∀ u v, T.Adj u v ↔ ∃ c, (mi c = u ∧ pl c = v) ∨ (mi c = v ∧ pl c = u))
    (hends : ∀ c c', mi c = mi c' → pl c = pl c' → c = c')
    (hstab : ∀ c : E, Nonempty (stabilizer G c ≃* Multiplicative (ℤ × ℤ)))
    (hval : ∀ (u : V) (a b : E), (mi a = u ∨ pl a = u) → (mi b = u ∨ pl b = u) → a ≠ b →
      (stabilizer G a ⊓ stabilizer G b).relIndex (stabilizer G b) ≠ 0 →
      ∀ c, (mi c = u ∨ pl c = u) → c = a ∨ c = b)
    (kind : E → Prop) (leaf : E → V)
    (hleaf : ∀ c, ¬ kind c →
      (mi c = leaf c ∨ pl c = leaf c) ∧ ∀ c', (mi c' = leaf c ∨ pl c' = leaf c) → c' = c)
    {e b : E} (he : kind e) (hb : ¬ kind b)
    (hcomm : ∀ x ∈ stabilizer G e, ∀ y ∈ stabilizer G b, Commute x y) :
    ∃ (f : E) (w : V), kind f ∧ w ≠ leaf b ∧ (mi b = w ∨ pl b = w) ∧ (mi f = w ∨ pl f = w) ∧
      ∀ c, (mi c = w ∨ pl c = w) → c = b ∨ c = f := by
  have hne : ∀ c, mi c ≠ pl c := fun c h =>
    ((hadj _ _).2 ⟨c, .inl ⟨rfl, rfl⟩⟩).ne h
  -- a subgroup of rank two that fixes two edges, one of them the edge of the second kind
  obtain ⟨H, q, hH, hHb, hHq, hqb⟩ : ∃ (H : Subgroup G) (q : E),
      Nonempty (H ≃* Multiplicative (ℤ × ℤ)) ∧ H ≤ stabilizer G b ∧ H ≤ stabilizer G q ∧
        q ≠ b := by
    by_cases h : stabilizer G e ≤ stabilizer G b
    · exact ⟨_, e, hstab e, h, le_rfl, fun h' => hb (h' ▸ he)⟩
    · obtain ⟨x, hx, hxb⟩ := SetLike.not_le_iff_exists.1 h
      refine ⟨_, x • b, hstab b, le_rfl, fun y hy => ?_, hxb⟩
      show y • x • b = x • b
      rw [← mul_smul, ← (hcomm x hx y hy).eq, mul_smul, show y • b = b from hy]
  obtain ⟨hbl, hbonly⟩ := hleaf b hb
  obtain ⟨w, hwb, hwl⟩ : ∃ w, (mi b = w ∨ pl b = w) ∧ w ≠ leaf b := by
    rcases hbl with h | h
    · exact ⟨pl b, .inr rfl, fun h' => hne b (h.trans h'.symm)⟩
    · exact ⟨mi b, .inl rfl, fun h' => hne b (h'.trans h.symm)⟩
  have hfixEnd : ∀ {c : E} {u : V}, (mi c = u ∨ pl c = u) → H ≤ stabilizer G c →
      ∀ g ∈ H, g • u = u := by
    rintro c _ (rfl | rfl) hc g hg <;> [rw [← hmi, show g • c = c from hc hg];
      rw [← hpl, show g • c = c from hc hg]]
  -- another edge at the free end fixed by the subgroup
  obtain ⟨f, hwf, hHf, hfb⟩ : ∃ f, (mi f = w ∨ pl f = w) ∧ H ≤ stabilizer G f ∧ f ≠ b := by
    by_cases hwq : mi q = w ∨ pl q = w
    · exact ⟨q, hwq, hHq, hqb⟩
    obtain ⟨u, hqu, hul⟩ : ∃ u, (mi q = u ∨ pl q = u) ∧ u ≠ leaf b := by
      by_cases h : mi q = leaf b
      · exact absurd (hbonly q (.inl h)) hqb
      · exact ⟨mi q, .inl rfl, h⟩
    have huw : u ≠ w := fun h => hwq (h ▸ hqu)
    obtain ⟨p, hp⟩ := (hT.1.preconnected w u).exists_isPath
    have hpfix : ∀ g ∈ H, ∀ z ∈ p.support, g • z = z := fun g hg z hz => by
      let φ : T →g T := ⟨(g • ·), fun {u v} h => by
        obtain ⟨c, hc⟩ := (hadj u v).1 h
        exact (hadj _ _).2 ⟨g • c, by simpa [hmi, hpl] using hc⟩⟩
      have h0 : φ w = w := hfixEnd hwb hHb g hg
      have h1 : φ u = u := hfixEnd hqu hHq g hg
      have hq : ((p.map φ).copy h0 h1).IsPath := (SimpleGraph.Walk.isPath_copy _ _ _).2
        (hp.map (MulAction.injective g))
      have heq : (p.map φ).copy h0 h1 = p :=
        congrArg Subtype.val ((hT.isAcyclic.subsingleton_path _ _).elim ⟨_, hq⟩ ⟨p, hp⟩)
      obtain ⟨n, rfl, hn⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.1 hz
      conv_rhs => rw [← heq, SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.getVert_map]
      rfl
    cases p with
    | nil => exact absurd rfl huw
    | @cons _ s _ hws p' =>
      obtain ⟨f, hf⟩ := (hadj w s).1 hws
      refine ⟨f, hf.imp And.left And.right, fun g hg => ?_, ?_⟩
      · have hw' := hpfix g hg w (by simp)
        have hs' := hpfix g hg s (by simp)
        rcases hf with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hends _ _ (by rw [hmi, h1, hw']) (by rw [hpl, h2, hs'])
        · exact hends _ _ (by rw [hmi, h1, hs']) (by rw [hpl, h2, hw'])
      · rintro rfl
        have hs : s = leaf f := by
          rcases hf with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact h2.symm.trans (hbl.resolve_left fun h => hwl (h1.symm.trans h))
          · exact h1.symm.trans (hbl.resolve_right fun h => hwl (h2.symm.trans h))
        subst hs
        cases p' with
        | nil => exact hul rfl
        | @cons _ t _ hlt p'' =>
          obtain ⟨c, hc⟩ := (hadj _ _).1 hlt
          obtain rfl := hbonly c (hc.imp And.left And.right)
          have htw : t = w := by
            rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hwb with h | h
            · exact absurd (h.symm.trans h1) hwl
            · exact h2.symm.trans h
            · exact h1.symm.trans h
            · exact absurd (h.symm.trans h2) hwl
          subst htw
          simp [SimpleGraph.Walk.cons_isPath_iff] at hp
  -- so these are all the edges there
  have hrel : (stabilizer G b ⊓ stabilizer G f).relIndex (stabilizer G f) ≠ 0 := fun h =>
    Subgroup.relIndex_ne_zero_of_mulEquiv_prod_int hHf hH.some (hstab f).some
      (Subgroup.relIndex_eq_zero_of_le_left (le_inf hHb hHf) h)
  have honly := hval w b f hwb hwf hfb.symm hrel
  refine ⟨f, w, ?_, hwl, hwb, hwf, honly⟩
  by_contra hf
  obtain ⟨hfl, hfonly⟩ := hleaf f hf
  have hfw : leaf f ≠ w := fun h => hfb (hfonly b (by rw [h]; exact hwb)).symm
  -- the tree has three vertices only
  have hclosed : ∀ {u v}, T.Adj u v → (u = leaf b ∨ u = w ∨ u = leaf f) →
      (v = leaf b ∨ v = w ∨ v = leaf f) := fun {u v} huv hu => by
    obtain ⟨c, hc⟩ := (hadj u v).1 huv
    have hv : mi c = v ∨ pl c = v := hc.symm.imp And.left And.right
    have hc' : c = b ∨ c = f := by
      rcases hu with rfl | rfl | rfl
      · exact .inl (hbonly c (hc.imp And.left And.right))
      · exact honly c (hc.imp And.left And.right)
      · exact .inr (hfonly c (hc.imp And.left And.right))
    rcases hc' with rfl | rfl
    · rcases hwb with h | h <;> rcases hbl with h' | h' <;> rcases hv with h'' | h''
      all_goals first
        | exact absurd (h.symm.trans h') hwl
        | exact .inr (.inl (h''.symm.trans h))
        | exact .inl (h''.symm.trans h')
    · rcases hwf with h | h <;> rcases hfl with h' | h' <;> rcases hv with h'' | h''
      all_goals first
        | exact absurd (h'.symm.trans h) hfw
        | exact .inr (.inl (h''.symm.trans h))
        | exact .inr (.inr (h''.symm.trans h'))
  have hall : mi e = leaf b ∨ mi e = w ∨ mi e = leaf f := by
    obtain ⟨p⟩ := hT.1.preconnected w (mi e)
    have : ∀ {u v} (p : T.Walk u v), (u = leaf b ∨ u = w ∨ u = leaf f) →
        (v = leaf b ∨ v = w ∨ v = leaf f) := by
      intro u v p
      induction p with
      | nil => exact id
      | cons h _ ih => exact fun hu => ih (hclosed h hu)
    exact this p (.inr (.inl rfl))
  have : e = b ∨ e = f := by
    rcases hall with h | h | h
    · exact .inl (hbonly e (.inl h))
    · exact honly e (.inl h)
    · exact .inr (hfonly e (.inl h))
  rcases this with rfl | rfl
  · exact hb he
  · exact hf he

end SimpleGraph.IsTree
