/-
Primed state systems and their clusters.
-/
import Canon.Lemmas.Combinatorics.ForestCount
import Canon.Lemmas.CombinatorialMap.GenusZeroSplit
import Canon.Lemmas.FurtherTheory.UpperPolyhedron.Clusters

/-!
# Primed state systems

The slots of a state system carry the walk `σ` round the white faces, the gaps `τ` and the circle
`lo`.  The polyhedra below the plane are the pieces of the map `(σ, τ)`.  Compressing splits a
face and a piece at two slots of one face on one circle.  Through all compressions the map has
genus zero, a face is where a face of the first system meets a piece, a vertex is where a circle
meets a piece, and circles and pieces, or first faces and pieces, are joined without cycles.

A system that cannot be compressed further is a system of clusters.

## Main definitions

* `SkeinStructure.Guts.IsPrimed`: what compressions keep.
* `SkeinStructure.Guts.IsUpperNodes`: the nodes of the upper ball of the first system.
* `SkeinStructure.Guts.IsPrimed.clusters`: the clusters of a fully compressed system.

## Main results

* `SkeinStructure.Guts.IsPrimed.base_of_euler`: the first system is primed.
* `SkeinStructure.Guts.IsPrimed.swap`: a compression keeps the invariants.
-/

open Equiv Equiv.Perm

namespace SkeinStructure.Guts

variable {S γ N : Type*}

/-- The slots of one polyhedron below the plane. -/
abbrev pieces (σ τ : Perm S) : Setoid S :=
  SameCycle.setoid σ ⊔ SameCycle.setoid τ

/-- A step of the face walk stays in a piece. -/
theorem pieces_apply (σ τ : Perm S) (x : S) : pieces σ τ x (σ x) :=
  (le_sup_left : SameCycle.setoid σ ≤ pieces σ τ) (sameCycle_apply_right.2 SameCycle.rfl)

/-- The invariants of a state system with face walk `σ`, compressed from one with face walk
`σ₀`. -/
structure IsPrimed (σ₀ σ τ : Perm S) (lo : S → γ) : Prop where
  genusZero : CombinatorialMapB.IsGenusZero σ τ
  faces : SameCycle.setoid σ = SameCycle.setoid σ₀ ⊓ pieces σ τ
  vertices : SameCycle.setoid (σ * τ) = Setoid.ker lo ⊓ pieces σ τ
  lo_next : ∀ x, lo (σ x) = lo (σ₀ x)
  card_faces : Nat.card (Quotient (SameCycle.setoid σ₀)) + Nat.card (Quotient (pieces σ τ)) =
    Nat.card (Quotient (SameCycle.setoid σ)) +
      Nat.card (Quotient (SameCycle.setoid σ₀ ⊔ pieces σ τ))
  card_vertices : Nat.card (Quotient (Setoid.ker lo)) + Nat.card (Quotient (pieces σ τ)) =
    Nat.card (Quotient (SameCycle.setoid (σ * τ))) +
      Nat.card (Quotient (Setoid.ker lo ⊔ pieces σ τ))

namespace IsPrimed

variable {σ₀ σ τ : Perm S} {lo : S → γ}

/-- **The first system is primed** if it satisfies Euler's inequality: the two inequalities, of
the genus and of the graph of circles and pieces, then are equalities, and a circle meets a piece
in one vertex. -/
theorem base_of_euler [Finite S] [DecidableEq S] (hlo : ∀ x, lo (σ₀ (τ x)) = lo x)
    (he : Nat.card S + Nat.card (Quotient (SameCycle.setoid (σ₀ * τ))) +
        2 * Nat.card (Quotient (Setoid.ker lo ⊔ pieces σ₀ τ)) ≤
      Nat.card (Quotient (SameCycle.setoid σ₀)) + Nat.card (Quotient (SameCycle.setoid τ)) +
        2 * Nat.card (Quotient (Setoid.ker lo))) :
    IsPrimed σ₀ σ₀ τ lo := by
  have hle : SameCycle.setoid (σ₀ * τ) ≤ Setoid.ker lo ⊓ pieces σ₀ τ :=
    le_inf (sameCycle_setoid_le_of_step _ _ fun x => (hlo x).symm) (sameCycle_setoid_mul_le _ _)
  have hcard := Setoid.card_quotient_le_of_le hle
  have hgenus : _ ≤ _ + 2 * Nat.card (Quotient (pieces σ₀ τ)) := card_cycles_add_le σ₀ τ
  have hforest := Setoid.card_quotient_add_le_inf_add_sup (Setoid.ker lo) (pieces σ₀ τ)
  have hv : SameCycle.setoid (σ₀ * τ) = Setoid.ker lo ⊓ pieces σ₀ τ :=
    Setoid.eq_of_le_of_card_le hle (by omega)
  refine ⟨?_, (inf_eq_left.2 le_sup_left).symm, hv, fun _ => rfl,
    by rw [sup_eq_right.2 (le_sup_left : _ ≤ pieces σ₀ τ)], ?_⟩
  · rw [CombinatorialMapB.isGenusZero_iff]
    show _ = Nat.card S + 2 * Nat.card (Quotient (pieces σ₀ τ))
    omega
  · omega

/-- The pieces refine those of the first system. -/
theorem pieces_le (h : IsPrimed σ₀ σ τ lo) : pieces σ τ ≤ pieces σ₀ τ :=
  sup_le_sup_right (h.faces.le.trans inf_le_left) _

/-- **A compression keeps the invariants.** -/
theorem swap [Finite S] [DecidableEq S] (h : IsPrimed σ₀ σ τ lo) {p q : S} (hne : p ≠ q)
    (hpq : σ.SameCycle p q) (hlo : lo p = lo q) :
    IsPrimed σ₀ (Equiv.swap p q * σ) τ lo ∧ ¬pieces (Equiv.swap p q * σ) τ p q := by
  have hν : (σ * τ).SameCycle p q :=
    h.vertices.ge ⟨hlo, (le_sup_left : _ ≤ pieces σ τ) hpq⟩
  obtain ⟨hg, hn, hk'⟩ := h.genusZero.swap_mul_split hne hpq hν
  have hk : Nat.card (Quotient (pieces (Equiv.swap p q * σ) τ)) =
      Nat.card (Quotient (pieces σ τ)) + 1 := hk'
  have hR : pieces (Equiv.swap p q * σ) τ ≤ pieces σ τ :=
    sup_le_sup_right (setoid_swap_mul_le hpq) _
  -- joining a setoid that relates `p` and `q` makes no difference
  have hsup : ∀ r : Setoid S, r p q → r ⊔ pieces (Equiv.swap p q * σ) τ = r ⊔ pieces σ τ := by
    intro r hr
    refine le_antisymm (sup_le_sup_left hR _) (sup_le le_sup_left (sup_le ?_ ?_))
    · intro u v huv
      have hle : pieces (Equiv.swap p q * σ) τ ≤ r ⊔ pieces (Equiv.swap p q * σ) τ := le_sup_right
      have hr' : (r ⊔ pieces (Equiv.swap p q * σ) τ) p q :=
        (le_sup_left : r ≤ r ⊔ pieces (Equiv.swap p q * σ) τ) hr
      rcases sameCycle_of_swap_mul (pieces (Equiv.swap p q * σ) τ) le_sup_left huv with
        e | ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
      · exact hle e
      · exact Setoid.trans' _ (hle e₁) (Setoid.trans' _ hr' (Setoid.symm' _ (hle e₂)))
      · exact Setoid.trans' _ (hle e₁)
          (Setoid.trans' _ (Setoid.symm' _ hr') (Setoid.symm' _ (hle e₂)))
    · exact (le_sup_right : SameCycle.setoid τ ≤ pieces (Equiv.swap p q * σ) τ).trans le_sup_right
  refine ⟨⟨hg, setoid_swap_mul_eq_inf h.faces hpq hR le_sup_left hn, ?_, fun x => ?_, ?_, ?_⟩, hn⟩
  · rw [mul_assoc]
    exact setoid_swap_mul_eq_inf h.vertices hν hR
      (by rw [← mul_assoc]; exact sameCycle_setoid_mul_le _ _) hn
  · rw [mul_apply, swap_apply_def]
    split_ifs with e₁ e₂
    · rw [← hlo, ← e₁]; exact h.lo_next x
    · rw [hlo, ← e₂]; exact h.lo_next x
    · exact h.lo_next x
  · have := card_cycles_swap_mul_of_sameCycle σ hpq hne
    rw [hsup _ (h.faces.le hpq).1, hk, this]
    have := h.card_faces
    omega
  · have := card_cycles_swap_mul_of_sameCycle (σ * τ) hν hne
    rw [← mul_assoc] at this
    rw [hsup _ hlo, hk, this]
    have := h.card_vertices
    omega

end IsPrimed

/-- The nodes of the upper ball: corners of one first face at one circle make a node, and the
band of an edge ends at its parent, across the next circle. -/
structure IsUpperNodes (σ₀ τ : Perm S) (lo : S → γ) (node parent : S → N) (circ : N → γ)
    (nodeSide : N → Bool) : Prop where
  node_eq_iff : ∀ a b, node a = node b ↔ σ₀.SameCycle a b ∧ lo a = lo b
  circ_node : ∀ a, circ (node a) = lo a
  circ_parent : ∀ a, circ (parent a) = lo (σ₀ a)
  nodeSide_eq : ∀ a b, lo a = lo b → pieces σ₀ τ a b → nodeSide (node a) = nodeSide (node b)
  nodeSide_parent : ∀ a, nodeSide (parent a) = !nodeSide (node (σ₀ a))
  lo_next_ne : ∀ a, lo (σ₀ a) ≠ lo a

namespace IsPrimed

variable {σ₀ σ τ : Perm S} {lo : S → γ} {node parent : S → N} {circ : N → γ}
  {nodeSide : N → Bool}

open Classical in
/-- The clusters of a state system that is compressed as far as possible. -/
noncomputable def clusters [Finite S] (h : IsPrimed σ₀ σ τ lo)
    (hN : IsUpperNodes σ₀ τ lo node parent circ nodeSide)
    (hinj : ∀ a b, σ.SameCycle a b → lo a = lo b → a = b) :
    Clusters S (Quotient (SameCycle.setoid σ)) (Quotient (pieces σ τ)) γ N where
  disc a := Quotient.mk _ a
  ball := Quotient.map id fun _ _ e => (le_sup_left : _ ≤ pieces σ τ) e
  succ := σ
  lo := lo
  node := node
  parent := parent
  circ := circ
  nodeSide := nodeSide
  side c K := decide (∃ a, lo a = c ∧ Quotient.mk _ a = K ∧ nodeSide (node a) = true)
  disc_succ a := Quotient.sound (sameCycle_apply_left.2 SameCycle.rfl)
  sameCycle_of_disc_eq e := Quotient.exact e
  lo_inj e := hinj _ _ (Quotient.exact e)
  lo_succ_ne a := by rw [h.lo_next]; exact hN.lo_next_ne a
  circ_node := hN.circ_node
  nodeSide_node a := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    exact ⟨fun e => ⟨a, rfl, rfl, e⟩, fun ⟨b, hb, hb', e⟩ =>
      (hN.nodeSide_eq a b hb.symm (h.pieces_le (Setoid.symm' _ (Quotient.exact hb')))).trans e⟩
  circ_parent a := by rw [hN.circ_parent, h.lo_next]
  nodeSide_parent a := by
    rw [hN.nodeSide_parent]
    congr 1
    have h₀ : pieces σ₀ τ (σ a) (σ₀ a) :=
      Setoid.trans' _ (h.pieces_le (Setoid.symm' _ (pieces_apply σ τ a))) (pieces_apply σ₀ τ a)
    rw [← hN.nodeSide_eq _ _ (h.lo_next a) h₀, Bool.eq_iff_iff, decide_eq_true_iff]
    exact ⟨fun e => ⟨σ a, rfl,
        Quotient.sound (Setoid.symm' _ (pieces_apply σ τ a)), e⟩,
      fun ⟨b, hb, hb', e⟩ => (hN.nodeSide_eq _ b hb.symm (h.pieces_le (Setoid.symm' _
        (Setoid.trans' _ (Quotient.exact hb') (pieces_apply σ τ a))))).trans e⟩
  node_inj {a b} e e' := hinj a b
    (h.faces.ge ⟨((hN.node_eq_iff a b).1 e).1, Quotient.exact e'⟩) ((hN.node_eq_iff a b).1 e).2
  isAcyclic_tree := by
    have hcard := h.card_vertices
    rw [h.vertices] at hcard
    simpa using Setoid.isAcyclic_fromRel_of_card hcard lo
      (fun a => Quotient.mk (pieces σ τ) a) (T := Set.univ) (fun _ _ _ _ => Iff.rfl)
      fun _ _ _ _ => Quotient.eq
  isAcyclic_nodes c := by
    have hcard := h.card_faces
    rw [h.faces] at hcard
    simpa using Setoid.isAcyclic_fromRel_of_card hcard node
      (fun a => Quotient.mk (pieces σ τ) a) (T := {a | lo a = c})
      (fun a ha b hb => (hN.node_eq_iff a b).trans (and_iff_left (ha.trans hb.symm)))
      fun _ _ _ _ => Quotient.eq

end IsPrimed

end SkeinStructure.Guts
