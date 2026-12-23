/-
The truncation of a combinatorial map of genus zero as a planar edge list.
-/
import Canon.Graph.EdgeList
import Canon.Lemmas.CombinatorialMap.Truncation
import Canon.Lemmas.Diagram.Checkerboard
import Canon.Lemmas.Graph.PlanarRotation

/-!
# The truncation of a map of genus zero is a planar multigraph

The truncation of a combinatorial map (`Canon/Lemmas/CombinatorialMap/Truncation.lean`) replaces
every dart by a vertex of valency three. This file writes it as an edge list and shows that the
multigraph of the list is planar when the map has genus zero.

* `Graph.isPlanar_toGraph_truncation`: a list of pairs that joins, in either order inside each
  pair, the two darts of every edge of a map of genus zero and then every dart to the next dart
  about its vertex is the edge list of a planar multigraph.
* `Diagram.PD.isGenusZero`: the map of a diagram code (rotation about the crossings, pairing by
  the arcs) has genus zero, so the statement applies to the darts of a code.
-/

namespace Graph

open CombinatorialMapB Equiv

variable {X : Type*}

/-- The dart of the truncation that is the end `b` of the `k`-th edge of the list
`P.map _ ++ l.map _`: the edges of the first part are the old edges, one for each dart of `P`,
and the edges of the second part join each dart of `l` to the next dart about its vertex. -/
def truncDart (ρ ε : Perm X) (P l : List X) (x : Fin (P.length + l.length) × Bool) :
    X ⊕ X × Bool :=
  if h : (x.1 : ℕ) < P.length then
    Sum.inl (cond x.2 (ε P[x.1]) P[x.1])
  else
    Sum.inr (cond x.2 (ρ (l[(x.1 : ℕ) - P.length]'(by omega)), false)
      (l[(x.1 : ℕ) - P.length]'(by omega), true))

/-- The two ends of an edge of the list are exchanged by the pairing of the truncation. -/
theorem truncDart_not (ρ ε : Perm X) (hε : ∀ d, ε (ε d) = d) (P l : List X)
    (k : Fin (P.length + l.length)) (b : Bool) :
    truncDart ρ ε P l (k, !b) = truncFlip ρ ε (truncDart ρ ε P l (k, b)) := by
  unfold truncDart
  by_cases h : (k : ℕ) < P.length
  · rw [dif_pos h, dif_pos h]
    cases b
    · rfl
    · exact congrArg Sum.inl (hε _).symm
  · rw [dif_neg h, dif_neg h]
    cases b
    · rfl
    · change _ = Sum.inr (ρ⁻¹ (ρ _), true)
      rw [show ∀ d, ρ⁻¹ (ρ d) = d from fun d => ρ.symm_apply_apply d]
      rfl

/-- Every dart of the truncation is the end of exactly one edge of the list, when `P` lists one
dart of every old edge and `l` lists every dart once. -/
theorem truncDart_bijective [Finite X] (ρ ε : Perm X) (hε : ∀ d, ε (ε d) = d) {P l : List X}
    (hP : P.Nodup) (hP' : ∀ d, d ∈ P ↔ ε d ∉ P) (hl : l.Nodup) (hl' : ∀ d, d ∈ l) :
    Function.Bijective (truncDart ρ ε P l) := by
  constructor
  · rintro ⟨k, b⟩ ⟨k', b'⟩ h
    unfold truncDart at h
    by_cases hk : (k : ℕ) < P.length <;> by_cases hk' : (k' : ℕ) < P.length
    · rw [dif_pos hk, dif_pos hk'] at h
      have h1 := Sum.inl_injective h
      cases b <;> cases b'
      · have := (hP.getElem_inj_iff).1 h1
        exact Prod.ext (Fin.ext this) rfl
      · exfalso
        have h2 : ε P[(k' : ℕ)] ∈ P := by
          change P[(k : ℕ)] = ε P[(k' : ℕ)] at h1
          rw [← h1]
          exact List.getElem_mem _
        exact (hP' P[(k' : ℕ)]).1 (List.getElem_mem _) h2
      · exfalso
        have h2 : ε P[(k : ℕ)] ∈ P := by
          change ε P[(k : ℕ)] = P[(k' : ℕ)] at h1
          rw [h1]
          exact List.getElem_mem _
        exact (hP' P[(k : ℕ)]).1 (List.getElem_mem _) h2
      · have := (hP.getElem_inj_iff).1 (ε.injective h1)
        exact Prod.ext (Fin.ext this) rfl
    · rw [dif_pos hk, dif_neg hk'] at h
      exact absurd h (by simp)
    · rw [dif_neg hk, dif_pos hk'] at h
      exact absurd h (by simp)
    · rw [dif_neg hk, dif_neg hk'] at h
      have h1 := Sum.inr_injective h
      cases b <;> cases b'
      · have h2 := (Prod.ext_iff.1 h1).1
        have h3 := (hl.getElem_inj_iff).1 h2
        dsimp only at h3
        have h4 : (k : ℕ) = k' := by omega
        exact Prod.ext (Fin.ext h4) rfl
      · exact absurd (Prod.ext_iff.1 h1).2 (by simp)
      · exact absurd (Prod.ext_iff.1 h1).2 (by simp)
      · have h2 := ρ.injective (Prod.ext_iff.1 h1).1
        have h3 := (hl.getElem_inj_iff).1 h2
        dsimp only at h3
        have h4 : (k : ℕ) = k' := by omega
        exact Prod.ext (Fin.ext h4) rfl
  · rintro (d | ⟨d, _ | _⟩)
    · by_cases hd : d ∈ P
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
        refine ⟨(⟨i, by omega⟩, false), ?_⟩
        unfold truncDart
        rw [dif_pos (show i < P.length from hi)]
        rfl
      · have hd' : ε d ∈ P := by
          by_contra hc
          exact hd ((hP' d).2 hc)
        obtain ⟨i, hi, hid⟩ := List.getElem_of_mem hd'
        refine ⟨(⟨i, by omega⟩, true), ?_⟩
        unfold truncDart
        rw [dif_pos (show i < P.length from hi)]
        change Sum.inl (ε P[i]) = _
        rw [hid, hε]
    · obtain ⟨i, hi, hid⟩ := List.getElem_of_mem (hl' (ρ⁻¹ d))
      refine ⟨(⟨P.length + i, by omega⟩, true), ?_⟩
      unfold truncDart
      rw [dif_neg (show ¬ P.length + i < P.length by omega)]
      change Sum.inr (ρ (l[P.length + i - P.length]'(by omega)), false) = _
      have e : l[P.length + i - P.length]'(by omega) = ρ⁻¹ d := by
        rw [← hid]
        congr 1
        omega
      rw [e, show ρ (ρ⁻¹ d) = d from ρ.apply_symm_apply d]
    · obtain ⟨i, hi, hid⟩ := List.getElem_of_mem (hl' d)
      refine ⟨(⟨P.length + i, by omega⟩, false), ?_⟩
      unfold truncDart
      rw [dif_neg (show ¬ P.length + i < P.length by omega)]
      change Sum.inr (l[P.length + i - P.length]'(by omega), true) = _
      have e : l[P.length + i - P.length]'(by omega) = d := by
        rw [← hid]
        congr 1
        omega
      rw [e]

/-- A pairing of a type in bijection with `E × Bool` that exchanges the two ends of every edge has
one cycle for each edge. -/
theorem numOrbits_of_equiv_prod_bool {D₀ E : Type*} (e : D₀ ≃ E × Bool) (α₀ : Perm D₀)
    (hflip : ∀ d, e (α₀ d) = ((e d).1, !(e d).2)) :
    numOrbits ({α₀} : Set (Perm D₀)) = Nat.card E := by
  refine numOrbits_singleton_eq_card_of_classifier α₀ (fun d => (e d).1)
    (fun d => by rw [hflip]) (fun x => ⟨e.symm (x, false), by simp⟩) fun d d' hdd' => ?_
  by_cases hb : (e d).2 = (e d').2
  · rw [show d = d' from e.injective (Prod.ext hdd' hb)]
  · refine ⟨1, ?_⟩
    rw [zpow_one]
    refine e.injective ?_
    rw [hflip]
    refine Prod.ext hdd' ?_
    revert hb
    cases (e d).2 <;> cases (e d').2 <;> simp

/-- **The truncation of a map of genus zero is a planar multigraph.** Let `ρ` and `ε` be the
rotation and the pairing of a map of genus zero on a finite type `X` of darts, numbered by an
injective `ν : X → Fin N`, let `P` list one dart of every edge and `l` list every dart once. Then
a list `es` of pairs that joins, up to the order inside each pair, first `d` to `ε d` for every
`d` in `P` and then `d` to `ρ d` for every `d` in `l`, is the edge list of a planar
multigraph. -/
theorem isPlanar_toGraph_truncation [Finite X] {ρ ε : Perm X} (h : IsGenusZero ρ ε)
    (hε : ∀ d, ε (ε d) = d) {N : ℕ} {ν : X → Fin N} (hν : Function.Injective ν) {P l : List X}
    (hP : P.Nodup) (hP' : ∀ d, d ∈ P ↔ ε d ∉ P) (hl : l.Nodup) (hl' : ∀ d, d ∈ l)
    (es : List (Fin N × Fin N))
    (hes : es.map (fun p => s(p.1, p.2)) =
      P.map (fun d => s(ν d, ν (ε d))) ++ l.map fun d => s(ν d, ν (ρ d))) :
    (Code.toGraph es).IsPlanar := by
  have hlen : es.length = P.length + l.length := by
    have h1 := congrArg List.length hes
    rwa [List.length_map, List.length_append, List.length_map, List.length_map] at h1
  have hbij := truncDart_bijective ρ ε hε hP hP' hl hl'
  let eE : Fin (P.length + l.length) ≃ ↥(Code.toGraph es).edgeSet :=
    (finCongr hlen.symm).trans (Equiv.Set.univ (Fin es.length)).symm
  let e : X ⊕ X × Bool ≃ ↥(Code.toGraph es).edgeSet × Bool :=
    (Equiv.ofBijective _ hbij).symm.trans (Equiv.prodCongr eE (Equiv.refl Bool))
  have he : ∀ x : Fin (P.length + l.length) × Bool, e (truncDart ρ ε P l x) = (eE x.1, x.2) := by
    intro x
    change (Equiv.prodCongr eE (Equiv.refl Bool))
      ((Equiv.ofBijective _ hbij).symm (truncDart ρ ε P l x)) = _
    rw [show truncDart ρ ε P l x = Equiv.ofBijective _ hbij x from rfl, Equiv.symm_apply_apply]
    rfl
  -- the vertex of a dart of the truncation
  let base₀ : X ⊕ X × Bool → Fin N := fun y => ν (Sum.elim id Prod.fst y)
  have hfst : ∀ k : Fin (P.length + l.length),
      s(base₀ (truncDart ρ ε P l (k, false)), base₀ (truncDart ρ ε P l (k, true))) =
        s((es[(k : ℕ)]'(by omega)).1, (es[(k : ℕ)]'(by omega)).2) := by
    intro k
    have h1 : (es.map fun p => s(p.1, p.2))[(k : ℕ)]'(by rw [List.length_map]; omega) =
        s((es[(k : ℕ)]'(by omega)).1, (es[(k : ℕ)]'(by omega)).2) := List.getElem_map _
    rw [← h1]
    simp only [hes]
    unfold truncDart
    by_cases hk : (k : ℕ) < P.length
    · rw [dif_pos hk, dif_pos hk,
        List.getElem_append_left (by rw [List.length_map]; exact hk), List.getElem_map]
      rfl
    · rw [dif_neg hk, dif_neg hk,
        List.getElem_append_right (by rw [List.length_map]; omega), List.getElem_map]
      simp only [List.length_map]
      rfl
  have hflip : ∀ y, e (truncFlip ρ ε y) = (Code.toGraph es).dartFlip (e y) := by
    intro y
    obtain ⟨⟨k, b⟩, rfl⟩ := hbij.2 y
    rw [← truncDart_not ρ ε hε, he, he]
    rfl
  refine isPlanar_of_dartEquiv (Code.toGraph es) Set.finite_univ e truncRot (truncFlip ρ ε) base₀
    hflip (fun y => ?_) (fun y => ?_) (fun y y' hyy' => ?_) ?_
  · obtain ⟨⟨k, b⟩, rfl⟩ := hbij.2 y
    rw [← truncDart_not ρ ε hε, he]
    change s(_, _) = s((es[(k : ℕ)]'(by omega)).1, (es[(k : ℕ)]'(by omega)).2)
    rw [← hfst k]
    cases b
    · rfl
    · exact Sym2.eq_swap
  · rcases y with d | ⟨d, _ | _⟩ <;> rfl
  · have hd : Sum.elim id Prod.fst y = Sum.elim id Prod.fst y' := hν hyy'
    have h0 : ∀ d : X, (truncRot : Perm (X ⊕ X × Bool)).SameCycle (Sum.inl d)
        (Sum.inr (d, true)) := fun d => ⟨1, rfl⟩
    have h1 : ∀ d : X, (truncRot : Perm (X ⊕ X × Bool)).SameCycle (Sum.inr (d, true))
        (Sum.inr (d, false)) := fun d => ⟨1, rfl⟩
    have h2 : ∀ y : X ⊕ X × Bool, (truncRot : Perm (X ⊕ X × Bool)).SameCycle
        (Sum.inl (Sum.elim id Prod.fst y)) y := by
      rintro (d | ⟨d, _ | _⟩)
      · exact Perm.SameCycle.refl _ _
      · exact (h0 d).trans (h1 d)
      · exact h0 d
    have h3 := h2 y
    rw [hd] at h3
    exact h3.symm.trans (h2 y')
  · have hg := h.truncation
    unfold IsGenusZero at hg
    have hα := numOrbits_of_equiv_prod_bool e (truncFlip ρ ε) hflip
    have hcard : Nat.card (X ⊕ X × Bool) = 2 * Nat.card ↥(Code.toGraph es).edgeSet := by
      rw [Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool),
        Fintype.card_bool, mul_comm]
    rw [hα, hcard] at hg
    rw [← Nat.card_coe_set_eq]
    omega

end Graph

namespace Diagram

namespace PD

open CombinatorialMapB

/-- **The map of a diagram code has genus zero**: the rotation about the crossings and the
pairing of the darts by the arcs satisfy Euler's formula, by the count of the faces of the
code. -/
theorem isGenusZero (D : PD) : IsGenusZero D.rotPerm D.edgePerm := by
  unfold IsGenusZero
  have h := D.numFaces_eq
  unfold numFaces at h
  rw [numCycles_eq_numOrbits] at h
  rw [D.numOrbits_rotPerm, D.numOrbits_edgePerm, h, D.numOrbits_rotPerm_edgePerm,
    Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, ZMod.card]
  omega

end PD

end Diagram
