/-
Faces and genus of the combinatorial maps of the proofs.
-/
import Canon.Lemmas.Links2.Proofs.CombinatorialMap.Basic
import Canon.Published2.FatGraph.Corner
import Canon.Published2.RibbonGraph.Permutations

/-!
# Combinatorial maps of the proofs and official fat graphs

A combinatorial map of the proofs is an official fat graph without marked points: a dart is the link
that points to its initial vertex. The two have the same faces, the same corners of faces, the same
Euler characteristic and the same genus. The fat graphs that arise are the finite connected ones.

## Main statements

* `Published2.Links.CombinatorialMap.vertexOf_eq_vertexOf`: the vertices.
* `Published2.Links.CombinatorialMap.faceEquiv_faceOf`: the faces.
* `Published2.Links.CombinatorialMap.isCorner_iff`: the corners.
* `Published2.Links.CombinatorialMap.eulerChar_eq_eulerChar`: the Euler characteristic.
* `Published2.Links.CombinatorialMap.genus_eq_genus`: the genus.
* `Published2.Links.CombinatorialMap.exists_toFatGraph_equiv`: the fat graphs that arise.
-/

open Equiv.Perm

namespace Published2.Links.CombinatorialMap

variable (m : Canon.CombinatorialMap)

/-- The vertices of a combinatorial map of the proofs are those of the official ribbon graph with
the same half-edges and the same rotation. -/
theorem vertex_eq_vertex : m.Vertex = RibbonGraph.Vertex m.rotation := rfl

/-- A dart has the same initial vertex in the proofs and in the official ribbon graph. -/
theorem vertexOf_eq_vertexOf : m.vertexOf = RibbonGraph.vertexOf m.rotation := rfl

/-- The official fat graph of a combinatorial map of the proofs. Its links are the darts, and each
points to the initial vertex of the dart. No face has a marked point. -/
def toFatGraph : _root_.FatGraph m.Vertex m.Dart where
  reverse := m.edgeFlip
  reverse_reverse := m.edgeFlip_edgeFlip
  reverse_ne := m.edgeFlip_ne
  target := m.vertexOf
  next := m.rotation.symm
  target_next _ := RibbonGraph.vertexOf_eq_iff.2 (sameCycle_symm_apply_left.2 (SameCycle.refl _ _))
  sameCycle _ _ h := (RibbonGraph.vertexOf_eq_iff.1 h).inv
  finite_links := inferInstance
  finite_vertices := inferInstance
  marked := ∅
  marked_face _ := Iff.rfl
  markedVertices := ∅
  target_ne_markedVertices _ _ h := h.elim

/-- The step along the boundary of a face of the fat graph is the inverse of that of the proofs. -/
theorem facePerm_toFatGraph : (toFatGraph m).facePerm = m.facePerm⁻¹ := by
  refine eq_inv_of_mul_eq_one_left (Equiv.ext fun d => ?_)
  change m.edgeFlip (m.rotation.symm (m.rotation (m.edgeFlip d))) = d
  rw [Equiv.symm_apply_apply, m.edgeFlip_edgeFlip]

/-- The faces of a combinatorial map of the proofs are those of its official fat graph. -/
def faceEquiv : m.Face ≃ FatGraph.Face (toFatGraph m) :=
  Equiv.sumCongr
    (Quotient.congr (Equiv.refl _) fun d d' => by
      change m.facePerm.SameCycle d d' ↔ (toFatGraph m).facePerm.SameCycle d d'
      rw [facePerm_toFatGraph, sameCycle_inv])
    { toFun h := ⟨Sum.inr h, fun _ => Sum.inl_ne_inr⟩
      invFun x := ⟨⟨fun d => by
        obtain ⟨q | h, hx⟩ := x
        · obtain ⟨d, rfl⟩ := Quotient.exists_rep q
          exact hx d rfl
        · exact h.down.false d⟩⟩
      left_inv _ := rfl
      right_inv x := by
        obtain ⟨q | h, hx⟩ := x
        · obtain ⟨d, rfl⟩ := Quotient.exists_rep q
          exact (hx d rfl).elim
        · rfl }

/-- A dart has the same face in the proofs and in the official fat graph. -/
theorem faceEquiv_faceOf (d : m.Dart) :
    faceEquiv m (m.faceOf d) = FatGraph.faceOf (toFatGraph m) d := rfl

/-- The corners of the faces are the same in both notions. -/
theorem isCorner_iff (v : m.Vertex) (p : m.Face) :
    m.IsCorner v p ↔ FatGraph.IsCorner (toFatGraph m) v (faceEquiv m p) := by
  constructor
  · rintro (h | ⟨d, rfl, rfl⟩)
    · obtain q | ⟨⟨hv⟩⟩ := v
      · obtain ⟨d, rfl⟩ := Quotient.exists_rep q
        exact (h.false d).elim
      obtain q | ⟨⟨hp⟩⟩ := p
      · obtain ⟨d, rfl⟩ := Quotient.exists_rep q
        exact (h.false d).elim
      · exact Or.inr ⟨fun _ => Sum.inl_ne_inr, rfl⟩
    · exact Or.inl ⟨d, rfl, rfl⟩
  · rintro (⟨d, rfl, hd⟩ | ⟨h, -⟩)
    · exact Or.inr ⟨d, rfl, (faceEquiv m).injective hd⟩
    · obtain q | hv := v
      · obtain ⟨d, rfl⟩ := Quotient.exists_rep q
        exact (h d rfl).elim
      · exact Or.inl hv.down

/-- A combinatorial map of the proofs and its fat graph have the same Euler characteristic. -/
theorem eulerChar_eq_eulerChar : m.eulerChar = FatGraph.eulerChar (toFatGraph m) := by
  have h : Nat.card m.Dart / 2 = Nat.card m.Edge := by
    rw [Nat.card_eq_fintype_card, m.card_dart, Nat.mul_div_cancel_left _ two_pos]
  have h' : Nat.card m.Face = Nat.card (toFatGraph m).Plaquette := Nat.card_congr (faceEquiv m)
  rw [Canon.CombinatorialMap.eulerChar, FatGraph.eulerChar, _root_.FatGraph.eulerChar, h, h']

/-- A combinatorial map of the proofs and its fat graph have the same genus. -/
theorem genus_eq_genus : (m.genus : ℤ) = (toFatGraph m).genus := by
  have h : m.eulerChar = (toFatGraph m).eulerChar := eulerChar_eq_eulerChar m
  rw [_root_.FatGraph.genus, ← h, m.eulerChar_eq_two_sub, sub_sub_cancel,
    Int.mul_ediv_cancel_left _ two_ne_zero]

/-- The fat graphs of the combinatorial maps of the proofs are, up to the names of the vertices and
the links, the finite connected ones, if one forgets the marked points. -/
theorem exists_toFatGraph_equiv {V : Type*} {L : Type} (Γ : _root_.FatGraph V L)
    (hΓ : Γ.IsFiniteConnected) :
    ∃ (m : Canon.CombinatorialMap) (δ : L ≃ m.Dart) (ν : V ≃ m.Vertex),
      (∀ i, δ (Γ.next i) = (toFatGraph m).next (δ i)) ∧
        (∀ i, δ (Γ.reverse i) = (toFatGraph m).reverse (δ i)) ∧
          ∀ i, ν (Γ.target i) = (toFatGraph m).target (δ i) := by
  classical
  obtain ⟨hL, ⟨x₀⟩, hconn⟩ := hΓ
  let ρ : Equiv.Perm L := Γ.next.symm
  let τ : Equiv.Perm L := Function.Involutive.toPerm Γ.reverse Γ.reverse_reverse
  let G := Subgroup.closure ({ρ, τ} : Set (Equiv.Perm L))
  have hρ : ρ ∈ G := Subgroup.subset_closure (Or.inl rfl)
  have hτ : τ ∈ G := Subgroup.subset_closure (Or.inr rfl)
  have hsame : ∀ i j, Γ.target i = Γ.target j → ∃ g ∈ G, g i = j := fun i j h => by
    obtain ⟨n, hn⟩ := (Γ.sameCycle i j h).inv
    exact ⟨ρ ^ n, G.zpow_mem hρ n, hn⟩
  have hnext : ∀ n i, Γ.target ((Γ.next ^ n) i) = Γ.target i := fun n i => by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', mul_apply, Γ.target_next, ih]
  have hpath : ∀ i y, Relation.ReflTransGen
      (fun a b => ∃ i, Γ.source i = a ∧ Γ.target i = b) (Γ.target i) y →
        ∀ j, Γ.target j = y → ∃ g ∈ G, g i = j := fun i y h => by
    induction h with
    | refl => exact fun j hj => hsame i j hj.symm
    | tail _ hk ih =>
      obtain ⟨k, rfl, rfl⟩ := hk
      intro j hj
      obtain ⟨g, hg, hgi⟩ := ih (Γ.reverse k) rfl
      obtain ⟨g', hg', hgj⟩ := hsame k j hj.symm
      refine ⟨g' * (τ * g), G.mul_mem hg' (G.mul_mem hτ hg), ?_⟩
      change g' (Γ.reverse (g i)) = j
      rw [hgi, Γ.reverse_reverse, hgj]
  let m : Canon.CombinatorialMap :=
    { Dart := L
      fintypeDart := Fintype.ofFinite L
      rotation := ρ
      edgeFlip := τ
      edgeFlip_edgeFlip := Γ.reverse_reverse
      edgeFlip_ne := Γ.reverse_ne
      connected := fun i j => hpath i _ (hconn _ _) j rfl }
  have hν : ∃ ν : V ≃ m.Vertex, ∀ i, ν (Γ.target i) = (toFatGraph m).target i := by
    rcases isEmpty_or_nonempty L with h | ⟨⟨i₀⟩⟩
    · have hV : ∀ x, x = x₀ := fun x => by
        rcases (hconn x₀ x).cases_tail with hx | ⟨_, -, i, -⟩
        · exact hx
        · exact h.elim i
      have : Unique V := ⟨⟨x₀⟩, hV⟩
      have : Unique m.Vertex := ⟨⟨Sum.inr ⟨h⟩⟩, fun v => by
        obtain q | ⟨_⟩ := v
        · obtain ⟨i, rfl⟩ := Quotient.exists_rep q
          exact h.elim i
        · rfl⟩
      exact ⟨Equiv.ofUnique V m.Vertex, fun i => h.elim i⟩
    · refine exists_equiv_of_eq_iff (fun x => ?_) (fun v => ?_) fun i j => ?_
      · rcases (hconn (Γ.target i₀) x).cases_tail with hx | ⟨_, -, i, -, hi⟩
        · exact ⟨i₀, hx.symm⟩
        · exact ⟨i, hi⟩
      · obtain q | ⟨⟨h⟩⟩ := v
        · obtain ⟨i, rfl⟩ := Quotient.exists_rep q
          exact ⟨i, rfl⟩
        · exact (h.false i₀).elim
      · refine ⟨fun h => RibbonGraph.vertexOf_eq_iff.2 (Γ.sameCycle i j h).inv, fun h => ?_⟩
        obtain ⟨n, rfl⟩ := (RibbonGraph.vertexOf_eq_iff.1 h).inv.exists_nat_pow_eq
        exact (hnext n i).symm
  obtain ⟨ν, hν⟩ := hν
  exact ⟨m, Equiv.refl L, ν, fun _ => rfl, fun _ => rfl, hν⟩

end Published2.Links.CombinatorialMap
