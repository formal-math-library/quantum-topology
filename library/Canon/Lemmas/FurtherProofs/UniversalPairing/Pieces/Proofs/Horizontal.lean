/-
Fibre classes whose members fix no vertex of a tree.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.ClassTree
import Mathlib.GroupTheory.GroupAction.FixingSubgroup

/-!
# Horizontal fibre classes

Let a closed three-manifold be the union of two parts along a surface, and let its fundamental group
act on the tree of the surface.  The fibres of a Seifert piece which cross the surface fix no
vertex.  Their class lives on a line, and the elements that fix the line are the intersection of the
stabilisers of any two consecutive edges.  Conversely, when the stabilisers of two edges at a vertex
have a large intersection, a path through the part at the vertex can be closed by its mirror image
in the other part.  So the horizontal fibre classes at a vertex correspond to the large
intersections of the stabilisers of two edges, which are known from the part alone.

## Main definitions

* `UniversalPairing.PowerClass.IsHorizontal`: classes whose members fix no vertex.
* `UniversalPairing.PowerClass.axisFixer`: what fixes all the vertices at which a class lives.
* `UniversalPairing.largeOverlaps`: the large intersections of the stabilisers of two edges.
* `UniversalPairing.IsTiedTree`: the actions with mirror images.

## Main results

* `UniversalPairing.IsTiedTree.bijOn_axisFixer`: the horizontal fibre classes at a vertex.
* `UniversalPairing.IsTiedTree.livesAt_iff`: those that live at a neighbour, too.
-/

open SimpleGraph MulAction Function Canon.TreeSplitting LowDimensionalTopology.Splitting
open scoped commutatorElement

namespace UniversalPairing

variable {G V : Type*} [Group G] [MulAction G V] {T : SimpleGraph V}

namespace PowerClass

variable {c : PowerClass G} {v w x : V}

/-- **A class is horizontal** when no member fixes a vertex. -/
def IsHorizontal (V : Type*) [MulAction G V] (c : PowerClass G) : Prop :=
  ∀ v : V, ¬ c.Meets (stabilizer G v)

section Tree

variable (hT : T.IsTree) (hadj : PreservesAdj G T) (hc : c.IsHorizontal V)
include hT hadj hc

/-- The stabiliser of a horizontal class acts on its line by motions. -/
theorem IsHorizontal.exists_motion : ∃ γ, IsLine T γ ∧ (∀ v, c.LivesAt T v ↔ v ∈ Set.range γ) ∧
    ∀ g ∈ stabilizer G c, ∃ ε s : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ i, g • γ i = γ (ε * i + s) := by
  obtain ⟨γ, hγ, h, -⟩ := exists_isLine hT hadj hc
  refine ⟨γ, hγ, h, fun g hg => hγ.exists_smul_eq hT hadj fun i => (h _).1 ?_⟩
  have := ((h (γ i)).2 ⟨i, rfl⟩).smul hT hadj g
  rwa [mem_stabilizer_iff.1 hg] at this

/-- What keeps a horizontal class and fixes two vertices of its line fixes the line. -/
theorem IsHorizontal.smul_eq {g : G} (hg : g ∈ stabilizer G c) (hvw : v ≠ w)
    (hv : c.LivesAt T v) (hw : c.LivesAt T w) (hgv : g • v = v) (hgw : g • w = w)
    (hx : c.LivesAt T x) : g • x = x := by
  obtain ⟨γ, hγ, h, hm⟩ := hc.exists_motion hT hadj
  obtain ⟨ε, s, hε, hs⟩ := hm g hg
  obtain ⟨i, rfl⟩ := (h v).1 hv
  obtain ⟨j, rfl⟩ := (h w).1 hw
  obtain ⟨k, rfl⟩ := (h x).1 hx
  rw [hs] at hgv hgw ⊢
  have h1 := hγ.injective hgv
  have h2 := hγ.injective hgw
  have h3 : i ≠ j := fun e => hvw (e ▸ rfl)
  rcases hε with rfl | rfl
  · congr 1
    omega
  · omega

/-- Commutators of squares that keep a horizontal class fix its line. -/
theorem IsHorizontal.commutator_smul_eq {a b : G} (ha : a ∈ stabilizer G c)
    (hb : b ∈ stabilizer G c) (hx : c.LivesAt T x) : ⁅a ^ 2, b ^ 2⁆ • x = x := by
  obtain ⟨γ, hγ, h, hm⟩ := hc.exists_motion hT hadj
  have key : ∀ g ∈ stabilizer G c, ∃ s : ℤ, ∀ i, g ^ 2 • γ i = γ (i + s) := fun g hg => by
    obtain ⟨ε, s, hε, hs⟩ := hm g hg
    refine ⟨ε * s + s, fun i => ?_⟩
    rw [pow_two, mul_smul, hs, hs]
    congr 1
    rcases hε with rfl | rfl <;> ring
  obtain ⟨s, hs⟩ := key a ha
  obtain ⟨t, ht⟩ := key b hb
  obtain ⟨k, rfl⟩ := (h x).1 hx
  have e : b ^ 2 • a ^ 2 • γ (k - s - t) = γ k := by
    rw [hs, ht]
    congr 1
    ring
  have e' : a ^ 2 • b ^ 2 • γ (k - s - t) = γ k := by
    rw [ht, hs]
    congr 1
    ring
  rw [commutatorElement_def, ← e, mul_smul, mul_smul, mul_smul, inv_smul_smul, inv_smul_smul, e', e]

/-- A horizontal class lives at exactly two neighbours of a vertex of its line. -/
theorem IsHorizontal.exists_adj (hv : c.LivesAt T v) : ∃ a b, T.Adj v a ∧ T.Adj v b ∧ a ≠ b ∧
    c.LivesAt T a ∧ c.LivesAt T b ∧ ∀ x, T.Adj v x → c.LivesAt T x → x = a ∨ x = b := by
  obtain ⟨γ, hγ, h, -⟩ := hc.exists_motion hT hadj
  obtain ⟨i, rfl⟩ := (h v).1 hv
  refine ⟨γ (i + 1), γ (i - 1), ?_, ?_, fun e => ?_, (h _).2 ⟨_, rfl⟩, (h _).2 ⟨_, rfl⟩,
    fun x hx hx' => ?_⟩
  · rw [← dist_eq_one_iff_adj, hγ]
    omega
  · rw [← dist_eq_one_iff_adj, hγ]
    omega
  · have := hγ.injective e
    omega
  · obtain ⟨j, rfl⟩ := (h x).1 hx'
    rw [← dist_eq_one_iff_adj, hγ] at hx
    rcases (by omega : j = i + 1 ∨ j = i - 1) with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl

end Tree

/-- An element that carries a neighbour of a vertex to another one, and moves the vertex, has a
horizontal class, which lives at these three vertices. -/
theorem isHorizontal_mk (hT : T.IsTree) (hadj : PreservesAdj G T) {h : G} {a b : V}
    (ha : T.Adj v a) (hb : T.Adj v b) (hab : a ≠ b) (hha : h • a = b) (hv : h • v ≠ v) :
    (mk h).IsHorizontal V ∧ (mk h).LivesAt T v ∧ (mk h).LivesAt T a ∧ (mk h).LivesAt T b := by
  have hb' : h⁻¹ • b = a := inv_smul_eq_iff.2 hha.symm
  have hau : T.Adj a (h⁻¹ • v) := hb' ▸ (hadj h⁻¹ hb).symm
  have hbw : T.Adj b (h • v) := hha ▸ (hadj h ha).symm
  have huv : h⁻¹ • v ≠ v := fun e => hv (inv_smul_eq_iff.1 e).symm
  have e1 := dist_eq_add_of_adj hT hau ha.symm huv
  have e2 := dist_eq_add_of_adj hT ha hb hab
  have e3 := dist_eq_add_of_adj hT hb.symm hbw hv.symm
  have e4 := dist_eq_add_of_overlap hT ha.ne' e1 e2
  have e5 := dist_eq_add_of_overlap hT hb.ne (by rw [e4, e1, e2, add_assoc]) e3
  have hlive : (mk h).LivesAt T v := ⟨h, rfl, e5.symm⟩
  have hh : h ∈ stabilizer G (mk h) := mem_stabilizer_self h
  refine ⟨fun w hw => ?_, hlive, ?_, ?_⟩
  · obtain ⟨m, hm, e⟩ := meets_mk.1 hw
    exact hv (smul_eq_of_zpow_smul_eq hT hadj e5.symm hm e)
  · have := hlive.smul hT hadj h⁻¹
    rw [mem_stabilizer_iff.1 (inv_mem hh)] at this
    exact this.of_between hT hadj hlive e1.symm
  · have := hlive.smul hT hadj h
    rw [mem_stabilizer_iff.1 hh] at this
    exact hlive.of_between hT hadj this e3.symm

/-- The elements that fix all the vertices at which a class lives. -/
def axisFixer (T : SimpleGraph V) (c : PowerClass G) : Subgroup G :=
  fixingSubgroup G {x | c.LivesAt T x}

theorem mem_axisFixer {g : G} : g ∈ c.axisFixer T ↔ ∀ x, c.LivesAt T x → g • x = x :=
  mem_fixingSubgroup_iff G

/-- The fixer of the image of a class. -/
theorem axisFixer_smul (hT : T.IsTree) (hadj : PreservesAdj G T) (g : G) (c : PowerClass G) :
    (g • c).axisFixer T = (c.axisFixer T).map (MulAut.conj g).toMonoidHom := by
  have key : ∀ (g : G) (c : PowerClass G),
      (c.axisFixer T).map (MulAut.conj g).toMonoidHom ≤ (g • c).axisFixer T := by
    rintro g c _ ⟨k, hk, rfl⟩
    refine mem_axisFixer.2 fun x hx => ?_
    have h := hx.smul hT hadj g⁻¹
    rw [inv_smul_smul] at h
    show (g * k * g⁻¹) • x = x
    rw [mul_smul, mul_smul, mem_axisFixer.1 hk _ h, smul_inv_smul]
  refine le_antisymm (fun k hk => ?_) (key g c)
  have h := key g⁻¹ (g • c) ⟨k, hk, rfl⟩
  rw [inv_smul_smul] at h
  exact ⟨_, h, by simp [mul_assoc]⟩

end PowerClass

variable (G T) in
/-- **The large overlaps at a vertex**: the intersections of the stabilisers of two edges that are
large. -/
def largeOverlaps (v : V) : Set (Subgroup G) :=
  {K | IsLarge K ∧ ∃ a b, T.Adj v a ∧ T.Adj v b ∧ a ≠ b ∧
    stabilizer G v ⊓ stabilizer G a ⊓ stabilizer G b = K}

variable (G T) in
/-- **A tied tree**: an action on a tree such that fibre classes are known by a large subgroup of
their stabiliser, subgroups of the stabilisers of the edges are commutative or large, and for two
edges at a vertex whose stabilisers have a large intersection there is an element which commutes
with the intersection and carries the end of one edge to that of the other, but moves the
vertex. -/
structure IsTiedTree : Prop where
  /-- The graph is a tree. -/
  isTree : T.IsTree
  /-- The group acts on it. -/
  adj_smul : PreservesAdj G T
  /-- Fibre classes are known by a large subgroup of their stabiliser. -/
  eq_of_isLarge ⦃c d : PowerClass G⦄ : IsFibreClass c → IsFibreClass d →
    IsLarge (stabilizer G c ⊓ stabilizer G d) → c = d
  /-- What fixes an edge has only commutative and large subgroups. -/
  isLarge ⦃a b : V⦄ : T.Adj a b → ∀ ⦃K : Subgroup G⦄, K ≤ stabilizer G a → K ≤ stabilizer G b →
    ∀ x ∈ K, ∀ y ∈ K, ¬ Commute x y → IsLarge K
  /-- A path through the part at a vertex closes up with its mirror image. -/
  exists_tie ⦃v a b : V⦄ : T.Adj v a → T.Adj v b → a ≠ b →
    IsLarge (stabilizer G v ⊓ stabilizer G a ⊓ stabilizer G b) →
      ∃ h : G, h • a = b ∧ h • v ≠ v ∧
        ∀ k ∈ stabilizer G v ⊓ stabilizer G a ⊓ stabilizer G b, Commute k h

namespace IsTiedTree

variable (hT : IsTiedTree G T) {v a b : V}
include hT

/-- Two edges at a vertex whose stabilisers have a large intersection are on the line of a
horizontal fibre class, which is kept by the intersection. -/
theorem exists_isFibreClass (ha : T.Adj v a) (hb : T.Adj v b) (hab : a ≠ b)
    (hK : IsLarge (stabilizer G v ⊓ stabilizer G a ⊓ stabilizer G b)) :
    ∃ c : PowerClass G, IsFibreClass c ∧ c.IsHorizontal V ∧ c.LivesAt T v ∧ c.LivesAt T a ∧
      c.LivesAt T b ∧ stabilizer G v ⊓ stabilizer G a ⊓ stabilizer G b ≤ stabilizer G c := by
  obtain ⟨h, hha, hhv, hh⟩ := hT.exists_tie ha hb hab hK
  obtain ⟨h1, h2, h3, h4⟩ :=
    PowerClass.isHorizontal_mk hT.isTree hT.adj_smul ha hb hab hha hhv
  have hle : stabilizer G v ⊓ stabilizer G a ⊓ stabilizer G b ≤ stabilizer G (PowerClass.mk h) :=
    fun k hk => PowerClass.mem_stabilizer_mk.2
      ⟨1, 1, one_ne_zero, one_ne_zero, by rw [zpow_one, (hh k hk).eq, mul_inv_cancel_right]⟩
  refine ⟨.mk h, ⟨fun e => h1 v ?_, hK.mono hle⟩, h1, h2, h3, h4, hle⟩
  rw [e]
  exact ⟨1, one_mem _, rfl⟩

/-- **The fixer of the line of a horizontal fibre class** is the intersection of the stabilisers of
two edges of the line at a vertex; it is large, and it keeps the class. -/
theorem axisFixer_eq {c : PowerClass G} (hc : IsFibreClass c) (hh : c.IsHorizontal V)
    (ha : T.Adj v a) (hb : T.Adj v b) (hab : a ≠ b) (hcv : c.LivesAt T v) (hca : c.LivesAt T a)
    (hcb : c.LivesAt T b) : stabilizer G v ⊓ stabilizer G a ⊓ stabilizer G b = c.axisFixer T ∧
      IsLarge (c.axisFixer T) ∧ c.axisFixer T ≤ stabilizer G c := by
  set K := stabilizer G v ⊓ stabilizer G a ⊓ stabilizer G b
  have hL : IsLarge (K ⊓ stabilizer G c) := by
    obtain ⟨x, hx, y, hy, z, hz, t, ht, hne⟩ := hc.isLarge
    have key : ∀ {x y : G}, x ∈ stabilizer G c → y ∈ stabilizer G c →
        ⁅x ^ 2, y ^ 2⁆ ∈ K ⊓ stabilizer G c := fun {x y} hx hy => by
      have h := fun v hv => hh.commutator_smul_eq hT.isTree hT.adj_smul hx hy (x := v) hv
      have hx := pow_mem hx 2
      have hy := pow_mem hy 2
      have h' : ⁅x ^ 2, y ^ 2⁆ ∈ stabilizer G c :=
        mul_mem (mul_mem (mul_mem hx hy) (inv_mem hx)) (inv_mem hy)
      exact ⟨⟨⟨h v hcv, h a hca⟩, h b hcb⟩, h'⟩
    exact hT.isLarge ha (inf_le_left.trans (inf_le_left.trans inf_le_left))
      (inf_le_left.trans (inf_le_left.trans inf_le_right)) _ (key hx hy) _ (key hz ht) hne
  have hK := hL.mono inf_le_left
  obtain ⟨d, hd, -, -, -, -, hKd⟩ := hT.exists_isFibreClass ha hb hab hK
  obtain rfl : c = d := hT.eq_of_isLarge hc hd
    (hL.mono (le_inf inf_le_right (inf_le_left.trans hKd)))
  have e : K = c.axisFixer T := le_antisymm (fun g hg => PowerClass.mem_axisFixer.2 fun x hx =>
      hh.smul_eq hT.isTree hT.adj_smul (hKd hg) ha.ne hcv hca hg.1.1 hg.1.2 hx) fun g hg =>
    ⟨⟨PowerClass.mem_axisFixer.1 hg v hcv, PowerClass.mem_axisFixer.1 hg a hca⟩,
      PowerClass.mem_axisFixer.1 hg b hcb⟩
  exact ⟨e, e ▸ hK, e ▸ hKd⟩

/-- The fixer of the line of a horizontal fibre class is large, and it keeps the class. -/
theorem isLarge_axisFixer {c : PowerClass G} (hc : IsFibreClass c) (hh : c.IsHorizontal V) :
    IsLarge (c.axisFixer T) ∧ c.axisFixer T ≤ stabilizer G c := by
  obtain ⟨v, hv⟩ := c.exists_livesAt hT.isTree hT.adj_smul
  obtain ⟨a, b, ha, hb, hab, hca, hcb, -⟩ := hh.exists_adj hT.isTree hT.adj_smul hv
  exact (hT.axisFixer_eq hc hh ha hb hab hv hca hcb).2

/-- **A horizontal fibre class is known by the fixer of its line.** -/
theorem eq_of_axisFixer_le {c d : PowerClass G} (hc : IsFibreClass c) (hh : c.IsHorizontal V)
    (hd : IsFibreClass d) (hd' : c.axisFixer T ≤ stabilizer G d) : c = d := by
  obtain ⟨h1, h2⟩ := hT.isLarge_axisFixer hc hh
  exact hT.eq_of_isLarge hc hd (h1.mono (le_inf h2 hd'))

/-- **A horizontal fibre class that lives at a vertex lives at those neighbours that are fixed by
the fixer of its line.** -/
theorem livesAt_iff {c : PowerClass G} (hc : IsFibreClass c) (hh : c.IsHorizontal V)
    (hv : c.LivesAt T v) (ha : T.Adj v a) : c.LivesAt T a ↔ c.axisFixer T ≤ stabilizer G a := by
  refine ⟨fun h g hg => PowerClass.mem_axisFixer.1 hg a h, fun h => ?_⟩
  obtain ⟨b, -, hb, -, -, hcb, -, -⟩ := hh.exists_adj hT.isTree hT.adj_smul hv
  rcases eq_or_ne a b with rfl | hab
  · exact hcb
  have hle : c.axisFixer T ≤ stabilizer G v ⊓ stabilizer G a ⊓ stabilizer G b := fun g hg =>
    ⟨⟨PowerClass.mem_axisFixer.1 hg v hv, h hg⟩, PowerClass.mem_axisFixer.1 hg b hcb⟩
  obtain ⟨d, hd, -, -, hda, -, hd'⟩ := hT.exists_isFibreClass ha hb hab
    ((hT.isLarge_axisFixer hc hh).1.mono hle)
  rwa [hT.eq_of_axisFixer_le hc hh hd (hle.trans hd')]

/-- **The horizontal fibre classes at a vertex** correspond to the large intersections of the
stabilisers of two edges at the vertex. -/
theorem bijOn_axisFixer (v : V) : Set.BijOn (PowerClass.axisFixer T)
    {c | IsFibreClass c ∧ c.IsHorizontal V ∧ c.LivesAt T v} (largeOverlaps G T v) := by
  refine ⟨fun c ⟨hc, hh, hv⟩ => ?_, fun c ⟨hc, hh, hv⟩ d ⟨hd, hd', _⟩ e => ?_, ?_⟩
  · obtain ⟨a, b, ha, hb, hab, hca, hcb, -⟩ := hh.exists_adj hT.isTree hT.adj_smul hv
    have h := hT.axisFixer_eq hc hh ha hb hab hv hca hcb
    exact ⟨h.2.1, a, b, ha, hb, hab, h.1⟩
  · exact hT.eq_of_axisFixer_le hc hh hd (e.trans_le (hT.isLarge_axisFixer hd hd').2)
  · rintro _ ⟨hK, a, b, ha, hb, hab, rfl⟩
    obtain ⟨c, hc, hh, hv, hca, hcb, -⟩ := hT.exists_isFibreClass ha hb hab hK
    exact ⟨c, ⟨hc, hh, hv⟩, (hT.axisFixer_eq hc hh ha hb hab hv hca hcb).1.symm⟩

end IsTiedTree

end UniversalPairing
