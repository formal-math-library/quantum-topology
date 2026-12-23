/-
Groups that do not split over commutative groups, and maximal subgroups of this kind.
-/
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Order.Minimal

/-!
# Unsplit groups and the rigid pieces of a group

A group is unsplit when it fixes exactly one vertex in every action on a tree in which any two
elements that fix one edge commute.  The fundamental groups of hyperbolic three-manifolds of
finite volume are such.  The rigid pieces of a group are its maximal unsplit subgroups.  When the
group acts on a tree in which elements fixing one edge commute, each rigid piece lies in the
stabiliser of exactly one vertex, and the rigid pieces of the group in that stabiliser are the
rigid pieces of the stabiliser.  So the rigid pieces of the group of a closed three-manifold can
be read from any cut along tori, with no need of a least one.

## Main definitions

* `UniversalPairing.IsCommutativeTree`: actions on trees with commutative stabilisers of edges.
* `UniversalPairing.IsUnsplit`: the groups that fix exactly one vertex in all of them.
* `UniversalPairing.IsRigidPiece`: the maximal unsplit subgroups.
* `UniversalPairing.IsRigidMarking`: the isomorphisms of a given group with rigid pieces.

## Main results

* `UniversalPairing.IsUnsplit.existsUnique_le_stabilizer`: the vertex of an unsplit subgroup.
* `UniversalPairing.isRigidPiece_map_iff`: the rigid pieces of a vertex group.
-/

open MulAction Function

namespace UniversalPairing

/-- An action on a tree in which two elements that fix one edge commute. -/
structure IsCommutativeTree (G : Type*) [Group G] {V : Type*} [MulAction G V]
    (T : SimpleGraph V) : Prop where
  /-- The graph is a tree. -/
  isTree : T.IsTree
  /-- The action keeps adjacency. -/
  adj_smul : ∀ (g : G) ⦃a b : V⦄, T.Adj a b → T.Adj (g • a) (g • b)
  /-- Elements fixing one edge commute. -/
  commute : ∀ ⦃a b : V⦄, T.Adj a b → ∀ g k : G, g • a = a → g • b = b → k • a = a → k • b = b →
    Commute g k

variable {G H : Type*} [Group G] [Group H]

/-- The condition passes to groups that map injectively to the group. -/
theorem IsCommutativeTree.comp {V : Type*} [MulAction G V] {T : SimpleGraph V}
    (h : IsCommutativeTree G T) (f : H →* G) (hf : Injective f) :
    letI := MulAction.compHom V f
    IsCommutativeTree H T := by
  let _ := MulAction.compHom V f
  exact
    { isTree := h.isTree
      adj_smul := fun g => h.adj_smul (f g)
      commute := fun a b hab g k h1 h2 h3 h4 =>
        hf (by rw [map_mul, map_mul]; exact h.commute hab (f g) (f k) h1 h2 h3 h4) }

/-- **An unsplit group**: it fixes exactly one vertex in every action on a tree in which two
elements that fix one edge commute. -/
def IsUnsplit (G : Type*) [Group G] : Prop :=
  ∀ (V : Type) [MulAction G V] (T : SimpleGraph V), IsCommutativeTree G T →
    ∃! v : V, ∀ g : G, g • v = v

/-- Being unsplit is kept by isomorphisms. -/
theorem IsUnsplit.congr (hG : IsUnsplit G) (e : G ≃* H) : IsUnsplit H := fun V _ T hT => by
  let _ := MulAction.compHom V e.toMonoidHom
  obtain ⟨v, hv, huniq⟩ := hG V T (hT.comp e.toMonoidHom e.injective)
  exact ⟨v, fun g => by rw [← e.apply_symm_apply g]; exact hv (e.symm g),
    fun w hw => huniq w fun g => hw (e g)⟩

/-- An injective map carries a subgroup to an unsplit one exactly when it is unsplit. -/
theorem isUnsplit_map_iff {f : H →* G} (hf : Injective f) {K : Subgroup H} :
    IsUnsplit (K.map f) ↔ IsUnsplit K :=
  ⟨fun h => h.congr (K.equivMapOfInjective f hf).symm,
    fun h => h.congr (K.equivMapOfInjective f hf)⟩

/-- **A rigid piece**: a maximal unsplit subgroup. -/
def IsRigidPiece (K : Subgroup G) : Prop :=
  Maximal (fun L : Subgroup G => IsUnsplit L) K

/-- Isomorphisms match rigid pieces. -/
theorem isRigidPiece_map_equiv_iff (e : H ≃* G) {K : Subgroup H} :
    IsRigidPiece (K.map e.toMonoidHom) ↔ IsRigidPiece K := by
  refine ⟨fun h => ⟨(isUnsplit_map_iff e.injective).1 h.1, fun L hL hKL => ?_⟩,
    fun h => ⟨(isUnsplit_map_iff e.injective).2 h.1, fun L hL hKL => ?_⟩⟩
  · exact (Subgroup.map_le_map_iff_of_injective e.injective).1
      (h.2 ((isUnsplit_map_iff e.injective).2 hL) (Subgroup.map_mono hKL))
  · have hL' : L = (L.comap e.toMonoidHom).map e.toMonoidHom :=
      (Subgroup.map_comap_eq_self_of_surjective e.surjective L).symm
    rw [hL'] at hL hKL ⊢
    exact Subgroup.map_mono (h.2 ((isUnsplit_map_iff e.injective).1 hL)
      ((Subgroup.map_le_map_iff_of_injective e.injective).1 hKL))

variable {V : Type} [MulAction G V] {T : SimpleGraph V}

/-- **An unsplit subgroup lies in the stabiliser of exactly one vertex.** -/
theorem IsUnsplit.existsUnique_le_stabilizer {K : Subgroup G} (hK : IsUnsplit K)
    (hT : IsCommutativeTree G T) : ∃! v : V, K ≤ stabilizer G v := by
  obtain ⟨v, hv, huniq⟩ := hK V T (hT.comp K.subtype K.subtype_injective)
  exact ⟨v, fun g hg => hv ⟨g, hg⟩, fun w hw => huniq w fun g => hw g.2⟩

/-- **The rigid pieces of a vertex group**: an injective map onto the stabiliser of a vertex
matches rigid pieces. -/
theorem isRigidPiece_map_iff (hT : IsCommutativeTree G T) {f : H →* G} (hf : Injective f) {v : V}
    (hv : f.range = stabilizer G v) {K : Subgroup H} :
    IsRigidPiece (K.map f) ↔ IsRigidPiece K := by
  refine ⟨fun h => ⟨(isUnsplit_map_iff hf).1 h.1, fun L hL hKL => ?_⟩,
    fun h => ⟨(isUnsplit_map_iff hf).2 h.1, fun L hL hKL => ?_⟩⟩
  · exact (Subgroup.map_le_map_iff_of_injective hf).1
      (h.2 ((isUnsplit_map_iff hf).2 hL) (Subgroup.map_mono hKL))
  · -- the larger subgroup fixes the same vertex
    obtain ⟨w, hw, -⟩ := IsUnsplit.existsUnique_le_stabilizer hL hT
    have hKv : K.map f ≤ stabilizer G v := hv ▸ Subgroup.map_le_range f K
    have hvw : w = v := (IsUnsplit.existsUnique_le_stabilizer ((isUnsplit_map_iff hf).2 h.1)
      hT).unique (hKL.trans hw) hKv
    have hL' : L = (L.comap f).map f :=
      (Subgroup.map_comap_eq_self (by rw [hv, ← hvw]; exact hw)).symm
    rw [hL'] at hL hKL ⊢
    exact Subgroup.map_mono (h.2 ((isUnsplit_map_iff hf).1 hL)
      ((Subgroup.map_le_map_iff_of_injective hf).1 hKL))

/-- A marking of a rigid piece: an injective homomorphism onto it. -/
def IsRigidMarking {Q : Type*} [Group Q] (θ : Q →* G) : Prop :=
  Injective θ ∧ IsRigidPiece θ.range

/-- Isomorphisms match markings. -/
theorem isRigidMarking_equiv_comp_iff {Q : Type*} [Group Q] (e : H ≃* G) {θ : Q →* H} :
    IsRigidMarking (e.toMonoidHom.comp θ) ↔ IsRigidMarking θ := by
  rw [IsRigidMarking, MonoidHom.range_comp, isRigidPiece_map_equiv_iff]
  exact and_congr_left' (e.injective.of_comp_iff θ)

/-- **The markings in a vertex group.** -/
theorem isRigidMarking_comp_iff {Q : Type*} [Group Q] (hT : IsCommutativeTree G T) {f : H →* G}
    (hf : Injective f) {v : V} (hv : f.range = stabilizer G v) {θ : Q →* H} :
    IsRigidMarking (f.comp θ) ↔ IsRigidMarking θ := by
  rw [IsRigidMarking, MonoidHom.range_comp, isRigidPiece_map_iff hT hf hv]
  exact and_congr_left' (hf.of_comp_iff θ)

end UniversalPairing
