/-
Isomorphisms of the groups of parts of two trees.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Assembly
import Mathlib.Algebra.Pointwise.Stabilizer
import Mathlib.GroupTheory.GroupAction.SubMulAction.OfStabilizer

/-!
# Isomorphisms of the groups of parts of two trees

Two groups act on trees whose edges are matched.  An invariant subgraph of the first tree and the
matched subgraph of the second one divide the trees into parts.  If the groups of the vertices in
one part are isomorphic to those of vertices of the second tree, so that the matching is respected,
then the group of the part is isomorphic to that of a part of the second tree.

In the application the trees belong to two manifolds with the same boundary surface, and some
vertices `v k` and `v' k` to its components.  The elements that carry `v k` to the part of `v l` are
the classes of paths between two components, through a part of the manifold that is larger than the
pieces at the boundary.

## Main definitions

* `UniversalPairing.IsVertexIso`: isomorphisms of vertex groups that respect the matching and the
  groups of the components of the surface.
* `UniversalPairing.IsPartEquiv`: the correspondence of the path classes.
* `UniversalPairing.IsFrontierGroup`: the groups of the edges that lead out of a part.

## Main results

* `UniversalPairing.IsDartMatching.exists_component_mulEquiv`: the groups of two parts.
* `UniversalPairing.IsDartMatching.exists_isPartEquiv`: the path classes in two parts.
* `UniversalPairing.IsPartEquiv.isFrontierGroup_iff`: the frontiers of two parts.
* `UniversalPairing.IsPartEquiv.smul_eq_iff`: the path classes in smaller parts.
-/

open Function MulAction Set
open scoped Pointwise

namespace UniversalPairing

universe u

section Component

variable {G V : Type*} [Group G] [MulAction G V] {F : SimpleGraph V}
  (hF : ∀ (g : G) {a b : V}, F.Adj a b → F.Adj (g • a) (g • b))
include hF

/-- The action keeps the components of an invariant graph. -/
theorem reachable_smul_iff (g : G) {a b : V} :
    F.Reachable (g • a) (g • b) ↔ F.Reachable a b := by
  have key (g : G) {a b : V} (h : F.Reachable a b) : F.Reachable (g • a) (g • b) :=
    h.map ⟨(g • ·), fun h => hF g h⟩
  refine ⟨fun h => ?_, key g⟩
  have := key g⁻¹ h
  rwa [inv_smul_smul, inv_smul_smul] at this

/-- An element that fixes a vertex of a component keeps the component. -/
theorem reachable_smul_of_smul_eq {a b : V} (hab : F.Reachable a b) {g : G} (hg : g • b = b) :
    F.Reachable (g • a) a := by
  have h := (reachable_smul_iff hF g).2 hab
  rw [hg] at h
  exact h.trans hab.symm

/-- An element that carries one vertex of a component to another one keeps the component. -/
theorem mem_stabilizer_supp {C : F.ConnectedComponent} {g : G} {a : V} (ha : a ∈ C.supp)
    (hga : g • a ∈ C.supp) : g ∈ stabilizer G C.supp := by
  refine mem_stabilizer_set.2 fun b => ?_
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at *
  subst ha
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq,
    SimpleGraph.ConnectedComponent.eq] at *
  rw [← reachable_smul_iff hF g (a := b)]
  exact ⟨fun h => h.trans hga.symm, fun h => h.trans hga⟩

/-- The stabiliser of a vertex, in the group that keeps its component. -/
def componentStabilizerEquiv {C : F.ConnectedComponent} (a : C.supp) :
    stabilizer (stabilizer G C.supp) a ≃* stabilizer G (a : V) where
  toFun g := ⟨g.1.1, congrArg Subtype.val g.2⟩
  invFun g := ⟨⟨g, mem_stabilizer_supp hF a.2 (g.2.symm ▸ a.2)⟩, Subtype.ext g.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

end Component

variable {X Y : Type u} {P V V' : Type*} [Group X] [Group Y] [Group P] [MulAction X V]
  [MulAction Y V'] {i : X →* P} {j : Y →* P} {T F : SimpleGraph V} {T' F' : SimpleGraph V'}
  {r : V × V → V' × V' → P → Prop}

/-- An isomorphism of two vertex groups, between equivalent vertices. -/
def smulIso (x : X) (y : Y) {a : V} {a' : V'} (φ : stabilizer X a ≃* stabilizer Y a') :
    stabilizer X (x • a) ≃* stabilizer Y (y • a') :=
  (stabilizerEquivStabilizer rfl).symm.trans (φ.trans (stabilizerEquivStabilizer rfl))

/-- The values of this isomorphism. -/
theorem exists_smulIso_eq (x : X) (y : Y) {a : V} {a' : V'} (φ : stabilizer X a ≃* stabilizer Y a')
    (g : stabilizer X (x • a)) : ∃ k : stabilizer X a, (g : X) = x * k * x⁻¹ ∧
      (smulIso x y φ g : Y) = y * φ k * y⁻¹ := by
  refine ⟨(stabilizerEquivStabilizer rfl).symm g, ?_, ?_⟩
  · rw [stabilizerEquivStabilizer_symm_apply, MulAut.conj_apply]
    group
  · exact stabilizerEquivStabilizer_apply rfl _

/-- An isomorphism of equivalent vertices respects the matching, too. -/
theorem RespectsMatching.smulIso (h : IsDartMatching i j T T' r)
    (hadj : ∀ (g : X) {a b : V}, T.Adj a b → T.Adj (g • a) (g • b)) {a : V} {a' : V'}
    {φ : stabilizer X a ≃* stabilizer Y a'} (hφ : RespectsMatching i j T r φ) (x : X) (y : Y) :
    RespectsMatching i j T r (smulIso x y φ) := fun b hb => by
  have hb' := hadj x⁻¹ hb
  rw [inv_smul_smul] at hb'
  obtain ⟨b', p, hp, key⟩ := hφ _ hb'
  have hp' := h.smul x y hp
  rw [Prod.smul_mk, Prod.smul_mk, smul_inv_smul] at hp'
  refine ⟨y • b', _, hp', fun g => ?_⟩
  obtain ⟨g', hg, hg'⟩ := exists_smulIso_eq x y φ g
  obtain ⟨h1, h2⟩ := key g'
  have e : (g : X) • b = b ↔ (g' : X) • x⁻¹ • b = x⁻¹ • b := by
    rw [hg, mul_smul, mul_smul, smul_eq_iff_eq_inv_smul]
  refine ⟨?_, fun hb => ?_⟩
  · rw [e, h1, hg', mul_smul, inv_smul_smul, mul_smul, smul_left_cancel_iff]
  · rw [hg', hg, map_mul, map_mul, map_inv, h2 (e.1 hb)]
    simp only [map_mul, map_inv]
    group

/-- In a matched pair of vertices every edge at the second one is matched with an edge at the
first one. -/
theorem IsDartMatching.exists_adj_left (h : IsDartMatching i j T T' r) (hT : T.Connected)
    (hadj : ∀ (g : X) {a b : V}, T.Adj a b → T.Adj (g • a) (g • b)) {a : V} {a' c' : V'}
    {φ : stabilizer X a ≃* stabilizer Y a'} (hφ : RespectsMatching i j T r φ)
    (hc' : T'.Adj a' c') : ∃ c p, T.Adj a c ∧ r (a, c) (a', c') p := by
  obtain ⟨⟨d, e⟩, p, hd, hp⟩ := h.exists_left (d' := (a', c')) hc'
  obtain ⟨b, hb⟩ := exists_adj_of_connected hT hd a
  obtain ⟨b', q, hq, -⟩ := hφ b hb
  obtain ⟨x, rfl⟩ : ∃ x : X, x • d = a := h.vertex_left hp hq rfl
  have hp' := h.smul x 1 hp
  rw [one_smul] at hp'
  exact ⟨x • e, _, hadj x hd, hp'⟩

variable {ι : Type*} {L : ι → Type*} [∀ k, Group (L k)]

/-- **Isomorphisms of vertex groups** that respect a matching of the edges, and also homomorphisms
to the groups of some vertices up to conjugation. -/
structure IsVertexIso (i : X →* P) (j : Y →* P) (T : SimpleGraph V)
    (r : V × V → V' × V' → P → Prop) (α : ∀ k, L k →* X) (β : ∀ k, L k →* Y) (v : ι → V)
    (v' : ι → V') {w : V} {w' : V'} (φ : stabilizer X w ≃* stabilizer Y w') : Prop where
  respectsMatching : RespectsMatching i j T r φ
  exists_conj {k : ι} {x : X} : x • v k = w → ∃ y : Y, y • v' k = w' ∧
    ∀ c (g : stabilizer X w), (g : X) = x * α k c * x⁻¹ → (φ g : Y) = y * β k c * y⁻¹

variable {α : ∀ k, L k →* X} {β : ∀ k, L k →* Y} {v : ι → V} {v' : ι → V'} {a : V} {a' : V'}
  {φ : stabilizer X a ≃* stabilizer Y a'}

/-- Isomorphisms of vertex groups pass to equivalent vertices. -/
theorem IsVertexIso.smulIso (h : IsDartMatching i j T T' r)
    (hadj : ∀ (g : X) {a b : V}, T.Adj a b → T.Adj (g • a) (g • b))
    (hφ : IsVertexIso i j T r α β v v' φ) (x : X) (y : Y) :
    IsVertexIso i j T r α β v v' (smulIso x y φ) where
  respectsMatching := hφ.respectsMatching.smulIso h hadj x y
  exists_conj {k z} hz := by
    obtain ⟨y', hy', key⟩ := hφ.exists_conj (k := k) (x := x⁻¹ * z)
      (by rw [mul_smul, hz, inv_smul_smul])
    refine ⟨y * y', by rw [mul_smul, hy'], fun c g hg => ?_⟩
    obtain ⟨g', hg', e⟩ := exists_smulIso_eq x y φ g
    have h1 : (g' : X) = x⁻¹ * g * x := by
      rw [hg']
      group
    rw [e, key c g' (by rw [h1, hg]; group)]
    group

/-- The isomorphism of the groups of equivalent vertices. -/
theorem IsVertexIso.exists_smul (h : IsDartMatching i j T T' r)
    (hadj : ∀ (g : X) {a b : V}, T.Adj a b → T.Adj (g • a) (g • b))
    (hφ : IsVertexIso i j T r α β v v' φ) {x : X} {y : Y} {b : V} {b' : V'} (hb : x • a = b)
    (hb' : y • a' = b') : ∃ ψ : stabilizer X b ≃* stabilizer Y b',
      IsVertexIso i j T r α β v v' ψ ∧ ∀ (g : stabilizer X a) (g' : stabilizer X b),
        (g' : X) = x * g * x⁻¹ → (ψ g' : Y) = y * φ g * y⁻¹ := by
  subst hb hb'
  refine ⟨_, hφ.smulIso h hadj x y, fun g g' hg => ?_⟩
  obtain ⟨k, hk, e⟩ := exists_smulIso_eq x y φ g'
  obtain rfl : g = k := Subtype.ext (mul_left_cancel (mul_right_cancel (hg.symm.trans hk)))
  exact e

/-- Vertices of the first tree with isomorphisms to one vertex group are equivalent. -/
theorem IsVertexIso.exists_smul_eq (h : IsDartMatching i j T T' r) (hT : T.Connected)
    (hφ : IsVertexIso i j T r α β v v' φ) {b : V} {ψ : stabilizer X b ≃* stabilizer Y a'}
    (hψ : IsVertexIso i j T r α β v v' ψ) : ∃ x : X, x • a = b := by
  by_cases hne : ∃ c d, T.Adj c d
  · obtain ⟨c, d, hcd⟩ := hne
    obtain ⟨a₁, ha⟩ := exists_adj_of_connected hT hcd a
    obtain ⟨b₁, hb⟩ := exists_adj_of_connected hT hcd b
    obtain ⟨a₁', p, hp, -⟩ := hφ.respectsMatching a₁ ha
    obtain ⟨b₁', q, hq, -⟩ := hψ.respectsMatching b₁ hb
    exact h.vertex_left hp hq rfl
  · have := subsingleton_of_connected hT hne
    exact ⟨1, Subsingleton.elim _ _⟩

section Sub

variable (h : IsDartMatching i j T T' r)
  (hadj : ∀ (g : X) {a b : V}, T.Adj a b → T.Adj (g • a) (g • b))
  (hFr : ∀ {d d' p}, r d d' p → (F.Adj d.1 d.2 ↔ F'.Adj d'.1 d'.2))
include h hadj

/-- If an edge is matched, an isomorphism at its second end can be chosen to go to the end of the
other edge. -/
theorem IsVertexIso.exists_of_rel {c : V} {c' c'' : V'} {p : P} (hac : T.Adj a c)
    (hp : r (a, c) (a', c') p) {ψ : stabilizer X c ≃* stabilizer Y c''}
    (hψ : IsVertexIso i j T r α β v v' ψ) :
    ∃ ψ' : stabilizer X c ≃* stabilizer Y c', IsVertexIso i j T r α β v v' ψ' := by
  obtain ⟨b'', q, hq, -⟩ := hψ.respectsMatching a hac.symm
  obtain ⟨y, hy⟩ := h.orbit_right hq (h.swap hp)
  exact (hψ.exists_smul h hadj (one_smul X c) (congrArg Prod.fst hy)).imp fun _ h => h.1

include hFr

/-- The isomorphisms of vertex groups along a path in the first part. -/
theorem IsVertexIso.exists_right (hFT : F ≤ T) (hφ : IsVertexIso i j T r α β v v' φ)
    (hex : ∀ b, F.Reachable a b → ∃ (b' : V') (ψ : stabilizer X b ≃* stabilizer Y b'),
      IsVertexIso i j T r α β v v' ψ) {b : V} (hab : F.Reachable a b) :
    ∃ (b' : V') (ψ : stabilizer X b ≃* stabilizer Y b'), F'.Reachable a' b' ∧
      IsVertexIso i j T r α β v v' ψ := by
  obtain ⟨W⟩ := hab
  induction W generalizing a' with
  | nil => exact ⟨a', φ, .refl a', hφ⟩
  | @cons a c b hac W ih =>
    obtain ⟨c', p, hp, -⟩ := hφ.respectsMatching c (hFT hac)
    obtain ⟨c'', ψ, hψ⟩ := hex c hac.reachable
    obtain ⟨ψ', hψ'⟩ := hψ.exists_of_rel h hadj (hFT hac) hp
    obtain ⟨b', χ, hb', hχ⟩ := ih hψ' fun b hb => hex b (hac.reachable.trans hb)
    exact ⟨b', χ, ((hFr hp).1 hac).reachable.trans hb', hχ⟩

/-- The isomorphisms of vertex groups along a path in the second part. -/
theorem IsVertexIso.exists_left (hT : T.Connected) (hFT' : F' ≤ T')
    (hφ : IsVertexIso i j T r α β v v' φ)
    (hex : ∀ b, F.Reachable a b → ∃ (b' : V') (ψ : stabilizer X b ≃* stabilizer Y b'),
      IsVertexIso i j T r α β v v' ψ) {b' : V'} (hab : F'.Reachable a' b') :
    ∃ (b : V) (ψ : stabilizer X b ≃* stabilizer Y b'), F.Reachable a b ∧
      IsVertexIso i j T r α β v v' ψ := by
  obtain ⟨W⟩ := hab
  induction W generalizing a with
  | nil => exact ⟨a, φ, .refl a, hφ⟩
  | @cons a' c' b' hac W ih =>
    obtain ⟨c, p, hac', hp⟩ := h.exists_adj_left hT hadj hφ.respectsMatching (hFT' hac)
    have hc := ((hFr hp).2 hac).reachable
    obtain ⟨c'', ψ, hψ⟩ := hex c hc
    obtain ⟨ψ', hψ'⟩ := hψ.exists_of_rel h hadj hac' hp
    obtain ⟨b, χ, hb, hχ⟩ := ih hψ' fun b hb => hex b (hc.trans hb)
    exact ⟨b, χ, hc.trans hb, hχ⟩

/-- **The groups of two parts.** Isomorphisms of the vertex groups in one component of an invariant
graph make an isomorphism of the group of this component with that of the component that it is
matched with. -/
theorem IsDartMatching.exists_component_mulEquiv (hj : Injective j) (hT : T.IsTree)
    (hinv : ∀ (g : X) ⦃a b : V⦄, T.Adj a b → g • a = b → g • b ≠ a)
    (hfin : ∃ s : Finset (V × V), ∀ a b, T.Adj a b → ∃ g : X, (g • a, g • b) ∈ s)
    (hT' : T'.IsTree) (hFT : F ≤ T) (hFT' : F' ≤ T')
    (hF : ∀ (g : X) {a b : V}, F.Adj a b → F.Adj (g • a) (g • b))
    (hF' : ∀ (g : Y) {a b : V'}, F'.Adj a b → F'.Adj (g • a) (g • b))
    (hφ : IsVertexIso i j T r α β v v' φ)
    (hex : ∀ b, F.Reachable a b → ∃ (b' : V') (ψ : stabilizer X b ≃* stabilizer Y b'),
      IsVertexIso i j T r α β v v' ψ) :
    ∃ Φ : stabilizer X (F.connectedComponentMk a).supp ≃*
        stabilizer Y (F'.connectedComponentMk a').supp,
      ∀ b, F.Reachable a b → ∃ (b' : V') (ψ : stabilizer X b ≃* stabilizer Y b'),
        F'.Reachable a' b' ∧ IsVertexIso i j T r α β v v' ψ ∧
          ∀ g : stabilizer X (F.connectedComponentMk a).supp, ∀ hg : (g : X) ∈ stabilizer X b,
            (Φ g : Y) = ψ ⟨g, hg⟩ := by
  classical
  let C := F.connectedComponentMk a
  let C' := F'.connectedComponentMk a'
  have hC {b : V} : b ∈ C.supp ↔ F.Reachable a b :=
    SimpleGraph.ConnectedComponent.eq.trans ⟨.symm, .symm⟩
  have hC' {b : V'} : b ∈ C'.supp ↔ F'.Reachable a' b :=
    SimpleGraph.ConnectedComponent.eq.trans ⟨.symm, .symm⟩
  let R (d : C.supp × C.supp) (d' : C'.supp × C'.supp) (p : P) : Prop :=
    F.Adj d.1 d.2 ∧ r (d.1, d.2) (d'.1, d'.2) p
  have hR : IsDartMatching (i.comp (stabilizer X C.supp).subtype)
      (j.comp (stabilizer Y C'.supp).subtype) (F.induce C.supp) (F'.induce C'.supp) R :=
    { adj := fun hd => (hFr hd.2).1 hd.1
      smul := fun x y hd => ⟨hF _ hd.1, h.smul x y hd.2⟩
      swap := fun hd => ⟨hd.1.symm, h.swap hd.2⟩
      exists_left := fun {d'} hd' => by
        obtain ⟨b, ψ, hb, hψ⟩ := hφ.exists_left h hadj hFr hT.connected hFT' hex (hC'.1 d'.1.2)
        obtain ⟨c, p, -, hp⟩ := h.exists_adj_left hT.connected hadj hψ.respectsMatching (hFT' hd')
        have hbc : F.Adj b c := (hFr hp).2 hd'
        exact ⟨(⟨b, hC.2 hb⟩, ⟨c, hC.2 (hb.trans hbc.reachable)⟩), p, hbc, hbc, hp⟩
      orbit_left := fun {d e d' p q} hd he => by
        obtain ⟨x, hx⟩ := h.orbit_left hd.2 he.2
        have h1 : x • (d.1 : V) = e.1 := congrArg Prod.fst hx
        exact ⟨⟨x, mem_stabilizer_supp hF d.1.2 (h1 ▸ e.1.2)⟩,
          Prod.ext (Subtype.ext h1) (Subtype.ext (congrArg Prod.snd hx))⟩
      orbit_right := fun {d d' e' p q} hd he => by
        obtain ⟨y, hy⟩ := h.orbit_right hd.2 he.2
        have h1 : y • (d'.1 : V') = e'.1 := congrArg Prod.fst hy
        exact ⟨⟨y, mem_stabilizer_supp hF' d'.1.2 (h1 ▸ e'.1.2)⟩,
          Prod.ext (Subtype.ext h1) (Subtype.ext (congrArg Prod.snd hy))⟩
      vertex_left := fun {d e d' e' p q} hd he hde => by
        obtain ⟨x, hx⟩ := h.vertex_left hd.2 he.2 (congrArg Subtype.val hde)
        exact ⟨⟨x, mem_stabilizer_supp hF d.1.2 (hx ▸ e.1.2)⟩, Subtype.ext hx⟩
      conj_eq := fun {d d' p q x} hd he hx => h.conj_eq (x := (x : X)) hd.2 he.2
        (Prod.ext (congrArg (fun d => (d.1 : V)) hx) (congrArg (fun d => (d.2 : V)) hx)) }
  have hfin' : ∃ s : Finset (C.supp × C.supp), ∀ b c, (F.induce C.supp).Adj b c →
      ∃ g : stabilizer X C.supp, (g • b, g • c) ∈ s := by
    obtain ⟨s, hs⟩ := hfin
    let t (e : V × V) : C.supp × C.supp :=
      if h : ∃ d : C.supp × C.supp, ∃ x : X, x • (d.1 : V) = e.1 ∧ x • (d.2 : V) = e.2 then h.choose
      else (⟨a, hC.2 (.refl a)⟩, ⟨a, hC.2 (.refl a)⟩)
    refine ⟨s.image t, fun b c hbc => ?_⟩
    obtain ⟨g, hg⟩ := hs b c (hFT hbc)
    have H : ∃ d : C.supp × C.supp, ∃ x : X, x • (d.1 : V) = g • (b : V) ∧
      x • (d.2 : V) = g • (c : V) := ⟨(b, c), g, rfl, rfl⟩
    obtain ⟨x, h1, h2⟩ := H.choose_spec
    have h3 : (x⁻¹ * g) • (b : V) = H.choose.1 :=
      (mul_smul _ _ _).trans (inv_smul_eq_iff.2 h1.symm)
    have h4 : (x⁻¹ * g) • (c : V) = H.choose.2 :=
      (mul_smul _ _ _).trans (inv_smul_eq_iff.2 h2.symm)
    refine ⟨⟨x⁻¹ * g, mem_stabilizer_supp hF b.2 (h3 ▸ H.choose.1.2)⟩,
      Finset.mem_image.2 ⟨_, hg, ?_⟩⟩
    exact (dif_pos H).trans (Prod.ext (Subtype.ext h3.symm) (Subtype.ext h4.symm))
  -- the isomorphisms of the vertex groups inside the parts
  let N (b : C.supp) (b' : C'.supp)
      (χ : stabilizer (stabilizer X C.supp) b ≃* stabilizer (stabilizer Y C'.supp) b') : Prop :=
    ∃ ψ : stabilizer X (b : V) ≃* stabilizer Y (b' : V'), IsVertexIso i j T r α β v v' ψ ∧
      ∀ g, ((χ g : stabilizer Y C'.supp) : Y) = ψ (componentStabilizerEquiv hF b g)
  obtain ⟨Φ, hΦ⟩ := hR.exists_mulEquiv (hj.comp Subtype.val_injective)
    ((hT.isAcyclic.anti hFT).isTree_connectedComponent C) (fun g _ _ => hF g)
    (fun g a b hab h1 h2 => hinv (g : X) (hFT hab) (congrArg Subtype.val h1)
      (congrArg Subtype.val h2)) hfin'
    ((hT'.isAcyclic.anti hFT').isTree_connectedComponent C') (fun g _ _ => hF' g) N
    (fun b => by
      obtain ⟨b', ψ, hb', hψ⟩ := hφ.exists_right h hadj hFr hFT hex (hC.1 b.2)
      exact ⟨⟨b', hC'.2 hb'⟩, (componentStabilizerEquiv hF b).trans
        (ψ.trans (componentStabilizerEquiv hF' ⟨b', hC'.2 hb'⟩).symm), ψ, hψ, fun g => rfl⟩)
    fun {b b' χ} ⟨ψ, hψ, hχ⟩ c hbc => by
      obtain ⟨c', p, hp, key⟩ := hψ.respectsMatching c (hFT hbc)
      have hc' : F'.Adj b' c' := (hFr hp).1 hbc
      refine ⟨⟨c', hC'.2 ((hC'.1 b'.2).trans hc'.reachable)⟩, p, ⟨hbc, hp⟩, fun g => ?_⟩
      obtain ⟨h1, h2⟩ := key (componentStabilizerEquiv hF b g)
      rw [← hχ] at h1 h2
      exact ⟨⟨fun h => Subtype.ext (h1.1 (congrArg Subtype.val h)),
        fun h => Subtype.ext (h1.2 (congrArg Subtype.val h))⟩, fun h => h2 (congrArg Subtype.val h)⟩
  refine ⟨Φ, fun b hb => ?_⟩
  obtain ⟨x, b', χ, y, ⟨ψ, hψ, hχ⟩, key⟩ := hΦ ⟨b, hC.2 hb⟩
  obtain ⟨ψ', hψ', h1⟩ := hψ.exists_smul h hadj (x := (x : X)⁻¹) (y := ((Φ x)⁻¹ * y : Y))
    (inv_smul_smul (x : X) b) rfl
  refine ⟨_, ψ', hC'.1 (((Φ x)⁻¹ * y) • b').2, hψ', fun g hg => ?_⟩
  have hg' : x * g * x⁻¹ ∈ stabilizer (stabilizer X C.supp) (x • (⟨b, hC.2 hb⟩ : C.supp)) :=
    Subtype.ext (by
      change ((x : X) * g * (x : X)⁻¹) • (x : X) • b = (x : X) • b
      rw [mul_smul, inv_smul_smul, mul_smul, hg])
  have h2 := congrArg Subtype.val (key ⟨_, hg'⟩)
  have h3 := h1 (componentStabilizerEquiv hF _ ⟨_, hg'⟩) ⟨g, hg⟩
    (show (g : X) = (x : X)⁻¹ * (x * g * (x : X)⁻¹) * (x : X)⁻¹⁻¹ by group)
  rw [h3, ← hχ]
  simp only [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv] at h2
  rw [mul_inv_rev, Subgroup.coe_inv, inv_inv, ← mul_assoc, mul_assoc _ (y : Y),
    mul_assoc _ _ (y : Y)⁻¹, ← h2]
  group

end Sub

/-- **The correspondence of the elements that carry one part to another.**  The vertices `v k` and
`v' k` belong to the homomorphisms `α k` and `β k`.  The elements that carry `v k` to the part of
`v l` correspond, products go to products, and on the groups of the vertices in these parts the
correspondence is an isomorphism that respects the matching. -/
structure IsPartEquiv (i : X →* P) (j : Y →* P) (T : SimpleGraph V)
    (r : V × V → V' × V' → P → Prop) (F : SimpleGraph V) (F' : SimpleGraph V') (α : ∀ k, L k →* X)
    (β : ∀ k, L k →* Y) (v : ι → V) (v' : ι → V') (ψ : ι → ι → X → Y) : Prop where
  bijOn k l : BijOn (ψ k l) {x | F.Reachable (x • v k) (v l)} {y | F'.Reachable (y • v' k) (v' l)}
  map_mul {k l m x y} : F.Reachable (x • v k) (v l) → F.Reachable (y • v l) (v m) →
    ψ k m (y * x) = ψ l m y * ψ k l x
  map_hom k c : ψ k k (α k c) = β k c
  exists_right {k b} : F.Reachable (v k) b → ∃ (b' : V') (χ : stabilizer X b ≃* stabilizer Y b'),
    F'.Reachable (v' k) b' ∧ IsVertexIso i j T r α β v v' χ ∧ ∀ g : stabilizer X b, ψ k k g = χ g

section Points

variable (h : IsDartMatching i j T T' r)
  (hadj : ∀ (g : X) {a b : V}, T.Adj a b → T.Adj (g • a) (g • b))
  (hFr : ∀ {d d' p}, r d d' p → (F.Adj d.1 d.2 ↔ F'.Adj d'.1 d'.2))
include h hadj hFr

/-- **The path classes in two parts.**  Isomorphisms of the groups of all vertices in the parts of
the `v k` give a correspondence of the elements that carry one part to another. -/
theorem IsDartMatching.exists_isPartEquiv (hj : Injective j) (hT : T.IsTree)
    (hinv : ∀ (g : X) ⦃a b : V⦄, T.Adj a b → g • a = b → g • b ≠ a)
    (hfin : ∃ s : Finset (V × V), ∀ a b, T.Adj a b → ∃ g : X, (g • a, g • b) ∈ s)
    (hT' : T'.IsTree) (hFT : F ≤ T) (hFT' : F' ≤ T')
    (hF : ∀ (g : X) {a b : V}, F.Adj a b → F.Adj (g • a) (g • b))
    (hF' : ∀ (g : Y) {a b : V'}, F'.Adj a b → F'.Adj (g • a) (g • b))
    (hα : ∀ k c, α k c • v k = v k)
    (hex : ∀ k b, F.Reachable (v k) b → ∃ (b' : V') (ψ : stabilizer X b ≃* stabilizer Y b'),
      IsVertexIso i j T r α β v v' ψ) : ∃ ψ, IsPartEquiv i j T r F F' α β v v' ψ := by
  classical
  -- the points in equivalent components
  let R : Setoid ι :=
    { r := fun k l => ∃ x : X, F.Reachable (x • v k) (v l)
      iseqv :=
        { refl := fun k => ⟨1, by rw [one_smul]⟩
          symm := fun {k l} ⟨x, hx⟩ => ⟨x⁻¹, by
            rw [← reachable_smul_iff hF x, smul_inv_smul]
            exact hx.symm⟩
          trans := fun {k l m} ⟨x, hx⟩ ⟨y, hy⟩ => ⟨y * x, by
            rw [mul_smul]
            exact ((reachable_smul_iff hF y).2 hx).trans hy⟩ } }
  let κ (k : ι) : ι := Quotient.out (Quotient.mk R k)
  have hκ k : ∃ x : X, F.Reachable (x • v k) (v (κ k)) := R.symm (Quotient.mk_out k)
  have hκ' {k l} {x : X} (hx : F.Reachable (x • v k) (v l)) : κ k = κ l :=
    congrArg Quotient.out (Quotient.sound (s := R) ⟨x, hx⟩)
  have hbase k : ∃ φ : stabilizer X (v k) ≃* stabilizer Y (v' k),
      IsVertexIso i j T r α β v v' φ := by
    obtain ⟨b', φ, hφ⟩ := hex k (v k) (.refl _)
    obtain ⟨y, hy, -⟩ := hφ.exists_conj (one_smul X (v k))
    exact (hφ.exists_smul h hadj (one_smul X _) (inv_smul_eq_iff.2 hy.symm)).imp fun _ h => h.1
  choose φ hφ using hbase
  choose Φ hΦ using fun k => h.exists_component_mulEquiv hadj hFr hj hT hinv hfin hT' hFT hFT' hF
    hF' (hφ k) (hex k)
  choose x hx using hκ
  choose b' ψ hb' hψ hψΦ using fun k => hΦ (κ k) (x k • v k) (hx k).symm
  choose y hy hyβ using fun k => (hψ k).exists_conj (k := k) rfl
  -- the elements between components, in the group of one component
  have hmem {k l} {z : X} (hz : F.Reachable (z • v k) (v l)) :
      x l * z * (x k)⁻¹ ∈ stabilizer X (F.connectedComponentMk (v (κ l))).supp := by
    have h1 := hx k
    rw [hκ' hz] at h1
    refine mem_stabilizer_supp hF (a := x k • v k) (SimpleGraph.ConnectedComponent.eq.2 h1) ?_
    rw [mul_smul, inv_smul_smul, mul_smul]
    exact SimpleGraph.ConnectedComponent.eq.2 (((reachable_smul_iff hF _).2 hz).trans (hx l))
  let E (k : ι) (z : X) : Y :=
    if hz : z ∈ stabilizer X (F.connectedComponentMk (v k)).supp then Φ k ⟨z, hz⟩ else 1
  have hE {k} {z : X} (hz : z ∈ stabilizer X (F.connectedComponentMk (v k)).supp) :
    E k z = Φ k ⟨z, hz⟩ := dif_pos hz
  refine ⟨fun k l z => (y l)⁻¹ * E (κ l) (x l * z * (x k)⁻¹) * y k, fun k l => ⟨?_, ?_, ?_⟩,
    fun {k l m z w} hz hw => ?_, fun k c => ?_, fun {k b} hb => ?_⟩
  · intro z hz
    have h1 : F'.Reachable (E (κ l) (x l * z * (x k)⁻¹) • b' k) (v' (κ l)) := by
      rw [hE (hmem hz)]
      refine SimpleGraph.ConnectedComponent.eq.1 ((mem_stabilizer_set.1 (Φ (κ l) _).2 _).2 ?_)
      exact SimpleGraph.ConnectedComponent.eq.2 (hκ' hz ▸ (hb' k).symm)
    change F'.Reachable _ _
    rw [← reachable_smul_iff hF' (y l), mul_smul, mul_smul, smul_inv_smul, hy, hy]
    exact h1.trans (hb' l)
  · intro z hz w hw hzw
    have h1 := mul_left_cancel (mul_right_cancel hzw)
    rw [hE (hmem hz), hE (hmem hw)] at h1
    have h2 := congrArg Subtype.val ((Φ (κ l)).injective (Subtype.ext h1))
    exact mul_left_cancel (mul_right_cancel h2)
  · intro u hu
    obtain ⟨b, χ, hb, hχ⟩ := (hφ l).exists_left h hadj hFr hT.connected hFT' (hex l)
      (b' := u • v' k) hu.symm
    obtain ⟨χ', hχ', -⟩ := (hφ k).exists_smul h hadj (one_smul X (v k)) (rfl : u • v' k = _)
    obtain ⟨z, hz⟩ := hχ'.exists_smul_eq h hT.connected hχ
    have hkl : κ k = κ l := hκ' (x := z) (hz ▸ hb.symm)
    have hw : y l * u * (y k)⁻¹ ∈ stabilizer Y (F'.connectedComponentMk (v' (κ l))).supp := by
      refine mem_stabilizer_supp hF' (a := b' k)
        (SimpleGraph.ConnectedComponent.eq.2 (hkl ▸ (hb' k).symm)) ?_
      rw [← hy, mul_smul, inv_smul_smul, mul_smul]
      exact SimpleGraph.ConnectedComponent.eq.2
        (((reachable_smul_iff hF' _).2 hu).trans (hy l ▸ (hb' l).symm))
    let w := (Φ (κ l)).symm ⟨_, hw⟩
    have hz' : x l * ((x l)⁻¹ * w * x k) * (x k)⁻¹ = w := by group
    refine ⟨(x l)⁻¹ * w * x k, ?_, ?_⟩
    · change F.Reachable _ _
      rw [← reachable_smul_iff hF (x l), mul_smul, mul_smul, smul_inv_smul]
      refine SimpleGraph.Reachable.trans ?_ (hx l).symm
      refine SimpleGraph.ConnectedComponent.eq.1 ((mem_stabilizer_set.1 w.2 _).2 ?_)
      exact SimpleGraph.ConnectedComponent.eq.2 (hkl ▸ hx k)
    · change (y l)⁻¹ * E (κ l) (x l * ((x l)⁻¹ * w * x k) * (x k)⁻¹) * y k = u
      rw [hz', hE w.2]
      change (y l)⁻¹ * (Φ (κ l) w : Y) * y k = u
      rw [(Φ (κ l)).apply_symm_apply]
      group
  · have h1 := hmem hz
    rw [hκ' hw] at h1
    rw [hκ' hw]
    have e : x m * (w * z) * (x k)⁻¹ = x m * w * (x l)⁻¹ * (x l * z * (x k)⁻¹) := by group
    rw [e, hE (hmem hw), hE h1, hE (mul_mem (hmem hw) h1)]
    have h2 := congrArg Subtype.val ((Φ (κ m)).map_mul ⟨_, hmem hw⟩ ⟨_, h1⟩)
    refine (congrArg (fun u => (y m)⁻¹ * u * y k) h2).trans ?_
    simp only [Subgroup.coe_mul]
    group
  · have h1 : x k * α k c * (x k)⁻¹ ∈ stabilizer X (x k • v k) := by
      rw [mem_stabilizer_iff, mul_smul, inv_smul_smul, mul_smul, hα]
    have h2 := hmem (k := k) (l := k) (z := α k c) (by rw [hα])
    rw [hE h2, hψΦ k ⟨_, h2⟩ h1, hyβ k c ⟨_, h1⟩ rfl]
    group
  · obtain ⟨b₁, χ₁, hb₁, hχ₁, key⟩ := hΦ (κ k) (x k • b)
      ((hx k).symm.trans ((reachable_smul_iff hF _).2 hb))
    obtain ⟨χ, hχ, h3⟩ := hχ₁.exists_smul h hadj (inv_smul_smul (x k) b) (rfl : (y k)⁻¹ • b₁ = _)
    refine ⟨_, χ, ?_, hχ, fun g => ?_⟩
    · rw [← reachable_smul_iff hF' (y k), smul_inv_smul, hy]
      exact (hb' k).symm.trans hb₁
    · have h1 : x k * g * (x k)⁻¹ ∈ stabilizer X (x k • b) := by
        rw [mem_stabilizer_iff, mul_smul, inv_smul_smul, mul_smul, g.2]
      have h2 := hmem (k := k) (l := k) (z := g) ?_
      · rw [hE h2, key ⟨_, h2⟩ h1, h3 ⟨_, h1⟩ g (by group), inv_inv]
      · have h4 := (reachable_smul_iff hF (g : X)).2 hb
        rw [g.2] at h4
        exact h4.trans hb.symm

end Points

/-- Vertices of the second tree with isomorphisms from one vertex group are equivalent. -/
theorem IsVertexIso.exists_smul_eq_right (h : IsDartMatching i j T T' r) (hT : T.Connected)
    (hT' : T'.Connected) (hφ : IsVertexIso i j T r α β v v' φ) {b' : V'}
    {ψ : stabilizer X a ≃* stabilizer Y b'} (hψ : IsVertexIso i j T r α β v v' ψ) :
    ∃ y : Y, y • a' = b' := by
  by_cases hne : ∃ c d, T.Adj c d
  · obtain ⟨c, d, hcd⟩ := hne
    obtain ⟨a₁, ha⟩ := exists_adj_of_connected hT hcd a
    obtain ⟨a₁', p, hp, -⟩ := hφ.respectsMatching a₁ ha
    obtain ⟨b₁', q, hq, -⟩ := hψ.respectsMatching a₁ ha
    exact (h.orbit_right hp hq).imp fun y hy => congrArg Prod.fst hy
  · have := subsingleton_of_connected hT' fun ⟨c, d, hcd⟩ => by
      obtain ⟨e, -, he, -⟩ := h.exists_left (d' := (c, d)) hcd
      exact hne ⟨_, _, he⟩
    exact ⟨1, Subsingleton.elim _ _⟩

/-- An isomorphism of vertex groups matches the groups of the edges. -/
theorem IsVertexIso.exists_edge_right (h : IsDartMatching i j T T' r)
    (hFr : ∀ {d d' p}, r d d' p → (F.Adj d.1 d.2 ↔ F'.Adj d'.1 d'.2))
    (hφ : IsVertexIso i j T r α β v v' φ) {c : V} (hc : T.Adj a c) : ∃ c', T'.Adj a' c' ∧
      (F.Adj a c ↔ F'.Adj a' c') ∧ ∀ g : stabilizer X a, (g : X) • c = c ↔ (φ g : Y) • c' = c' := by
  obtain ⟨c', p, hp, key⟩ := hφ.respectsMatching c hc
  exact ⟨c', h.adj hp, hFr hp, fun g => (key g).1⟩

/-- An isomorphism of vertex groups reaches the groups of all edges. -/
theorem IsVertexIso.exists_edge_left (h : IsDartMatching i j T T' r) (hT : T.Connected)
    (hadj : ∀ (g : X) {a b : V}, T.Adj a b → T.Adj (g • a) (g • b))
    (hFr : ∀ {d d' p}, r d d' p → (F.Adj d.1 d.2 ↔ F'.Adj d'.1 d'.2))
    (hφ : IsVertexIso i j T r α β v v' φ) {c' : V'} (hc' : T'.Adj a' c') : ∃ c, T.Adj a c ∧
      (F.Adj a c ↔ F'.Adj a' c') ∧ ∀ g : stabilizer X a, (g : X) • c = c ↔ (φ g : Y) • c' = c' := by
  obtain ⟨c, p, hc, hp⟩ := h.exists_adj_left hT hadj hφ.respectsMatching hc'
  obtain ⟨c'', q, hq, key⟩ := hφ.respectsMatching c hc
  obtain ⟨y, hy⟩ := h.orbit_right hp hq
  have hya : y • a' = a' := congrArg Prod.fst hy
  have hyc : y • c' = c'' := congrArg Prod.snd hy
  let x := φ.symm ⟨y, hya⟩
  have hx : (φ x : Y) = y := congrArg Subtype.val (φ.apply_symm_apply _)
  have hr := h.smul ((x : X)⁻¹) 1 hp
  have hxa : (x : X)⁻¹ • a = a := inv_smul_eq_iff.2 x.2.symm
  have hac := hadj (x : X)⁻¹ hc
  rw [Prod.smul_mk, hxa, one_smul] at hr
  rw [hxa] at hac
  refine ⟨(x : X)⁻¹ • c, hac, hFr hr, fun g => ?_⟩
  have h1 := (key (x * g * x⁻¹)).1
  simp only [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv, hx, ← hyc] at h1
  rw [mul_smul, mul_smul, ← eq_inv_smul_iff] at h1
  rw [h1, mul_smul, inv_smul_smul, mul_smul, smul_left_cancel_iff]

/-- **The frontier of a part**: the groups of the edges that lead out of it. -/
def IsFrontierGroup {G W : Type*} [Group G] [MulAction G W] (T F : SimpleGraph W) (v : W)
    (D : Subgroup G) : Prop :=
  ∃ b c, F.Reachable v b ∧ T.Adj b c ∧ ¬ F.Adj b c ∧ D = stabilizer G b ⊓ stabilizer G c

namespace IsPartEquiv

variable {ψ : ι → ι → X → Y} (hψ : IsPartEquiv i j T r F F' α β v v' ψ)
include hψ

/-- On the groups of all vertices in the parts of the second tree the correspondence is an
isomorphism that respects the matching. -/
theorem exists_left (h : IsDartMatching i j T T' r) (hT : T.Connected) (hT' : T'.Connected)
    (hadj : ∀ (g : X) {a b : V}, T.Adj a b → T.Adj (g • a) (g • b))
    (hFr : ∀ {d d' p}, r d d' p → (F.Adj d.1 d.2 ↔ F'.Adj d'.1 d'.2)) (hFT' : F' ≤ T')
    (hF : ∀ (g : X) {a b : V}, F.Adj a b → F.Adj (g • a) (g • b))
    (hF' : ∀ (g : Y) {a b : V'}, F'.Adj a b → F'.Adj (g • a) (g • b)) {k : ι} {b' : V'}
    (hb' : F'.Reachable (v' k) b') : ∃ (b : V) (χ : stabilizer X b ≃* stabilizer Y b'),
      F.Reachable (v k) b ∧ IsVertexIso i j T r α β v v' χ ∧
        ∀ g : stabilizer X b, ψ k k g = χ g := by
  obtain ⟨c', χ₀, hc', hχ₀, -⟩ := hψ.exists_right (SimpleGraph.Reachable.refl (v k))
  obtain ⟨b₁, χ₁, hb₁, hχ₁⟩ := hχ₀.exists_left h hadj hFr hT hFT'
    (fun b hb => by
      obtain ⟨b', χ, -, hχ, -⟩ := hψ.exists_right hb
      exact ⟨b', χ, hχ⟩) (hc'.symm.trans hb')
  obtain ⟨b₁', χ, hb₁', hχ, key⟩ := hψ.exists_right hb₁
  obtain ⟨y, hy⟩ := hχ.exists_smul_eq_right h hT hT' hχ₁
  have hyk : F'.Reachable (y • v' k) (v' k) :=
    ((reachable_smul_iff hF' y).2 hb₁').trans (hy ▸ hb'.symm)
  obtain ⟨x, hx, rfl⟩ := (hψ.bijOn k k).surjOn hyk
  obtain ⟨χ', hχ', key'⟩ := hχ.exists_smul h hadj (rfl : x • b₁ = _) hy
  have hmem {b} (hb : F.Reachable (v k) b) (g : stabilizer X b) :=
    reachable_smul_of_smul_eq hF hb g.2
  have hb := hx.symm.trans ((reachable_smul_iff hF x).2 hb₁)
  refine ⟨x • b₁, χ', hb, hχ', fun g => ?_⟩
  let g₁ : stabilizer X b₁ := ⟨x⁻¹ * g * x, by
    rw [mem_stabilizer_iff, mul_smul, mul_smul, g.2, inv_smul_smul]⟩
  have h1 : (g : X) * x = x * g₁ := by simp [g₁, mul_assoc]
  have h2 := congrArg (ψ k k) h1
  rw [hψ.map_mul hx (hmem hb g), hψ.map_mul (hmem hb₁ g₁) hx, key] at h2
  rw [key' g₁ g (eq_mul_inv_of_mul_eq h1)]
  exact eq_mul_inv_of_mul_eq h2

/-- **The frontiers correspond.** -/
theorem isFrontierGroup_iff (h : IsDartMatching i j T T' r) (hT : T.Connected) (hT' : T'.Connected)
    (hadj : ∀ (g : X) {a b : V}, T.Adj a b → T.Adj (g • a) (g • b))
    (hFr : ∀ {d d' p}, r d d' p → (F.Adj d.1 d.2 ↔ F'.Adj d'.1 d'.2)) (hFT' : F' ≤ T')
    (hF : ∀ (g : X) {a b : V}, F.Adj a b → F.Adj (g • a) (g • b))
    (hF' : ∀ (g : Y) {a b : V'}, F'.Adj a b → F'.Adj (g • a) (g • b)) {k : ι} {D : Subgroup X}
    {D' : Subgroup Y} (hD : ∀ x ∈ D, F.Reachable (x • v k) (v k))
    (hDD' : (D' : Set Y) = ψ k k '' D) :
    IsFrontierGroup T' F' (v' k) D' ↔ IsFrontierGroup T F (v k) D := by
  constructor
  · rintro ⟨b', c', hb', hbc', hn, rfl⟩
    obtain ⟨b, χ, hb, hχ, key⟩ := hψ.exists_left h hT hT' hadj hFr hFT' hF hF' hb'
    obtain ⟨c, hc, hFc, hcg⟩ := hχ.exists_edge_left h hT hadj hFr hbc'
    refine ⟨b, c, hb, hc, fun h => hn (hFc.1 h), Subgroup.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
    · have hy := hDD'.ge ⟨x, hx, rfl⟩
      obtain ⟨g, hg⟩ := χ.surjective ⟨ψ k k x, hy.1⟩
      replace hg : (χ g : Y) = ψ k k x := congrArg Subtype.val hg
      obtain rfl : (g : X) = x := (hψ.bijOn k k).injOn (reachable_smul_of_smul_eq hF hb g.2)
        (hD x hx) ((key g).trans hg)
      exact ⟨g.2, (hcg g).2 (hg ▸ hy.2)⟩
    · obtain ⟨y, hy, hyx⟩ := hDD'.le ⟨(χ ⟨x, hx.1⟩).2, (hcg ⟨x, hx.1⟩).1 hx.2⟩
      obtain rfl : y = x := (hψ.bijOn k k).injOn (hD y hy)
        (reachable_smul_of_smul_eq hF hb hx.1) (hyx.trans (key ⟨x, hx.1⟩).symm)
      exact hy
  · rintro ⟨b, c, hb, hbc, hn, rfl⟩
    obtain ⟨b', χ, hb', hχ, key⟩ := hψ.exists_right hb
    obtain ⟨c', hc', hFc, hcg⟩ := hχ.exists_edge_right h hFr hbc
    refine ⟨b', c', hb', hc', fun h => hn (hFc.2 h), SetLike.coe_injective (hDD'.trans ?_)⟩
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [show ψ k k x = χ ⟨x, hx.1⟩ from key ⟨x, hx.1⟩]
      exact ⟨(χ _).2, (hcg _).1 hx.2⟩
    · intro hy
      have hg : (χ (χ.symm ⟨y, hy.1⟩) : Y) = y := congrArg Subtype.val (χ.apply_symm_apply _)
      exact ⟨_, ⟨(χ.symm ⟨y, hy.1⟩).2, (hcg _).2 (hg.symm ▸ hy.2)⟩, (key _).trans hg⟩

/-- **Vertices that are determined by their groups.**  Elements that carry `v k` to `v l` correspond
to elements that carry `v' k` to `v' l`, if no other vertices are fixed by the groups that belong to
these vertices. -/
theorem smul_eq_iff (hF : ∀ (g : X) {a b : V}, F.Adj a b → F.Adj (g • a) (g • b))
    (hα : ∀ k c, α k c • v k = v k) {k l : ι}
    (hl : ∀ b, (∀ c, α l c • b = b) → b = v l) (hk' : ∀ b', (∀ c, β k c • b' = b') → b' = v' k)
    (hl' : ∀ b', (∀ c, β l c • b' = b') → b' = v' l) {x : X} (hx : F.Reachable (x • v k) (v l)) :
    ψ k l x • v' k = v' l ↔ x • v k = v l := by
  have key {m} (hm : ∀ b', (∀ c, β m c • b' = b') → b' = v' m) :
      ∃ χ : stabilizer X (v m) ≃* stabilizer Y (v' m), ∀ g : stabilizer X (v m), ψ m m g = χ g := by
    obtain ⟨b', χ, -, -, hχ⟩ := hψ.exists_right (SimpleGraph.Reachable.refl (v m))
    have h1 : b' = v' m := hm b' fun c => by
      rw [← hψ.map_hom, hχ ⟨α m c, hα m c⟩]
      exact (χ _).2
    subst h1
    exact ⟨χ, hχ⟩
  have hmul {m} (g : X) (hg : g • v m = v m) : F.Reachable (g • v m) (v m) := by rw [hg]
  obtain ⟨χ, hχ⟩ := key hk'
  constructor
  · intro h
    refine hl _ fun c => ?_
    obtain ⟨χ', hχ'⟩ := key hl'
    obtain ⟨g, hg⟩ := χ.surjective ⟨(ψ k l x)⁻¹ * β l c * ψ k l x, by
      rw [mem_stabilizer_iff, mul_smul, mul_smul, h, inv_smul_eq_iff, h, ← hψ.map_hom,
        hχ' ⟨α l c, hα l c⟩]
      exact (χ' _).2⟩
    have h1 : ψ k l (x * g) = ψ k l (α l c * x) := by
      rw [hψ.map_mul hx (hmul _ (hα l c)), hψ.map_mul (hmul _ g.2) hx, hψ.map_hom, hχ, hg]
      group
    have h2 : x * g = α l c * x := by
      refine (hψ.bijOn k l).injOn ?_ ?_ h1
      · change F.Reachable _ _
        rwa [mul_smul, g.2]
      · have h3 := (reachable_smul_iff hF (α l c)).2 hx
        rw [hα] at h3
        rwa [← mul_smul] at h3
    rw [← mul_smul, ← h2, mul_smul, g.2]
  · intro hx'
    refine hl' _ fun c => ?_
    let g : stabilizer X (v k) := ⟨x⁻¹ * α l c * x, by
      rw [mem_stabilizer_iff, mul_smul, mul_smul, hx', hα, inv_smul_eq_iff, hx']⟩
    have h1 : α l c * x = x * g := by simp [g, mul_assoc]
    have h2 := congrArg (ψ k l) h1
    rw [hψ.map_mul hx (hmul _ (hα l c)), hψ.map_mul (hmul _ g.2) hx, hψ.map_hom, hχ] at h2
    rw [← mul_smul, h2, mul_smul, (χ g).2]

end IsPartEquiv

end UniversalPairing
