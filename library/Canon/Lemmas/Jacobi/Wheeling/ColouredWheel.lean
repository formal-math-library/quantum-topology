import Canon.Jacobi.WheelDiagram
import Canon.Lemmas.Jacobi.TangleSpace
import Canon.Lemmas.Jacobi.TangleIso

/-!
# Wheels with coloured legs

The wheel with `n` spokes whose `i`-th leg is placed at the site `c i`. For free colours its
class depends on the colouring only up to rotation, and the reflected colouring gives the class
multiplied by the sign `(-1) ^ n`.
-/

namespace Jacobi

open TangleDiagram

variable {S : Type} [DecidableEq S]

/-- The wheel with `n` spokes in which the leg of the `i`-th spoke is placed at the site `c i`;
the legs at one site are listed in the order of the rim. -/
def colouredWheel {n : ℕ} (c : Fin n → S) : TangleDiagram S where
  V := Fin n
  L := Fin n
  graph := wheelGraph n
  legs := fun s => (List.finRange n).filter fun i => c i = s
  legs_nodup := fun s => (List.nodup_finRange n).filter _
  legs_disjoint := fun s t hst => by
    intro a ha hb
    rw [List.mem_filter] at ha hb
    exact hst ((of_decide_eq_true ha.2).symm.trans (of_decide_eq_true hb.2))
  legs_cover := fun l => ⟨c l, List.mem_filter.mpr ⟨List.mem_finRange l, by simp⟩⟩
  linked_leg := fun v => ⟨v, Relation.ReflTransGen.single ⟨Sum.inl (v, 0), rfl, rfl⟩⟩

/-- A leg of a coloured wheel lies at a site exactly when it has the colour of the site. -/
theorem mem_colouredWheel_legs {n : ℕ} (c : Fin n → S) (s : S) (i : Fin n) :
    i ∈ (colouredWheel c).legs s ↔ c i = s := by
  change i ∈ (List.finRange n).filter (fun i => c i = s) ↔ _
  simp

/-- The number of trivalent vertices of a coloured wheel. -/
theorem card_V_colouredWheel {n : ℕ} (c : Fin n → S) :
    Fintype.card (colouredWheel c).V = n :=
  Fintype.card_fin n

/-- A coloured wheel with `n` spokes has degree `n`. -/
theorem colouredWheel_degree {n : ℕ} (c : Fin n → S) : (colouredWheel c).degree = n := by
  change (Fintype.card (Fin n) + Fintype.card (Fin n)) / 2 = n
  rw [Fintype.card_fin]
  omega

/-- A coloured wheel has no leg at a site that is not a colour of one of its spokes. -/
theorem colouredWheel_legs_eq_nil {n : ℕ} (c : Fin n → S) {s : S} (hs : ∀ i, c i ≠ s) :
    (colouredWheel c).legs s = [] := by
  change (List.finRange n).filter (fun i => c i = s) = []
  rw [List.filter_eq_nil_iff]
  intro i _
  simpa using hs i

/-- Two lists without repetition that have the same members place the legs in the same way at a
site that is a free colour. -/
theorem SiteKind.SameLegs.of_nodup {α : Type*} {k : SiteKind} {l l' : List α}
    (hk : k = SiteKind.asterisk ∨ k = SiteKind.circledAsterisk) (hl : l.Nodup) (hl' : l'.Nodup)
    (h : ∀ a, a ∈ l ↔ a ∈ l') : k.SameLegs l l' := by
  have hp : l.Perm l' := (List.perm_ext_iff_of_nodup hl hl').mpr h
  rcases hk with rfl | rfl <;> exact hp

/-- A bijection of the spokes that carries one colouring to another carries the lists of legs of
the first colouring to lists that place the legs in the same way, when all colours are free. -/
theorem sameLegs_filter_colour (κ : S → SiteKind) {n : ℕ} (c c' : Fin n → S)
    (τ : Equiv.Perm (Fin n))
    (hκ : ∀ i, κ (c i) = SiteKind.asterisk ∨ κ (c i) = SiteKind.circledAsterisk)
    (hc : ∀ i, c' (τ i) = c i) (s : S) :
    (κ s).SameLegs ((List.finRange n).filter fun i => c' i = s)
      (((List.finRange n).filter fun i => c i = s).map τ) := by
  by_cases hs : ∃ i, c i = s
  · obtain ⟨i, rfl⟩ := hs
    refine SiteKind.SameLegs.of_nodup (hκ i) ((List.nodup_finRange n).filter _)
      (((List.nodup_finRange n).filter _).map τ.injective) fun a => ?_
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, List.mem_map]
    constructor
    · intro ha
      exact ⟨τ.symm a, by rw [← hc, τ.apply_symm_apply, ha], τ.apply_symm_apply a⟩
    · rintro ⟨b, hb, rfl⟩
      rw [hc, hb]
  · have h1 : ((List.finRange n).filter fun i => c i = s) = [] := by
      rw [List.filter_eq_nil_iff]
      intro i _
      simpa using fun hi => hs ⟨i, hi⟩
    have h2 : ((List.finRange n).filter fun i => c' i = s) = [] := by
      rw [List.filter_eq_nil_iff]
      intro i _
      have : c' i ≠ s := fun hi => hs ⟨τ.symm i, by rw [← hc, τ.apply_symm_apply, hi]⟩
      simpa using this
    rw [h1, h2]
    exact SiteKind.SameLegs.refl _ _

/-- A bijection of the spokes that commutes with the pairing of the wheel and carries one
colouring to another identifies the two coloured wheels, when all colours are free and the
bijection is applied to vertices and legs alike. -/
theorem colouredWheel_iso_of_perm (κ : S → SiteKind) {n : ℕ} (c c' : Fin n → S)
    (τ : Equiv.Perm (Fin n))
    (hκ : ∀ i, κ (c i) = SiteKind.asterisk ∨ κ (c i) = SiteKind.circledAsterisk)
    (hc : ∀ i, c' (τ i) = c i)
    (hpair : ∀ x, wheelFun n (halfEdgeEquiv τ τ x) = halfEdgeEquiv τ τ (wheelFun n x)) :
    Iso κ (colouredWheel c) (colouredWheel c') :=
  Iso.of_pair (D := colouredWheel c) (E := colouredWheel c') τ τ hpair
    (sameLegs_filter_colour κ c c' τ hκ hc)

/-- The pairing of the wheel commutes with the rotation of its spokes. -/
theorem wheelFun_rotate (n : ℕ) (x : HalfEdge (Fin n) (Fin n)) :
    wheelFun n (halfEdgeEquiv (finRotate n) (finRotate n) x)
      = halfEdgeEquiv (finRotate n) (finRotate n) (wheelFun n x) := by
  rcases x with ⟨i, j⟩ | i
  · fin_cases j
    · rfl
    · rfl
    · change (Sum.inl ((finRotate n).symm (finRotate n i), 1) : HalfEdge (Fin n) (Fin n))
        = Sum.inl (finRotate n ((finRotate n).symm i), 1)
      rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  · rfl

/-- A coloured wheel is identified with the wheel whose colouring is rotated by one spoke, when
all colours are free. -/
theorem colouredWheel_iso_rotate (κ : S → SiteKind) {n : ℕ} (c : Fin n → S)
    (hκ : ∀ i, κ (c i) = SiteKind.asterisk ∨ κ (c i) = SiteKind.circledAsterisk) :
    Iso κ (colouredWheel c) (colouredWheel (c ∘ (finRotate n).symm)) :=
  colouredWheel_iso_of_perm κ c _ (finRotate n) hκ
    (fun i => congrArg c ((finRotate n).symm_apply_apply i)) (wheelFun_rotate n)

/-- Reversing the order of the spokes turns the rotation by one spoke into the opposite
rotation. -/
theorem finRotate_rev_finRotate (n : ℕ) (j : Fin n) :
    finRotate n (Fin.rev (finRotate n j)) = Fin.rev j := by
  rcases n with _ | m
  · exact j.elim0
  · by_cases hj : j = Fin.last m
    · subst hj
      rw [finRotate_last, Fin.rev_zero m, finRotate_last, Fin.rev_last]
    · have h1 : (finRotate (m + 1) j).val = j.val + 1 := coe_finRotate_of_ne_last hj
      have h2 : Fin.rev (finRotate (m + 1) j) ≠ Fin.last m := by
        intro h
        have := congrArg Fin.val h
        simp only [Fin.val_rev, Fin.val_last, h1] at this
        omega
      apply Fin.ext
      rw [coe_finRotate_of_ne_last h2, Fin.val_rev, Fin.val_rev, h1]
      have := j.isLt
      have hj' : j.val ≠ m := fun h => hj (Fin.ext h)
      omega

/-- The pairing of the mirror image of the wheel: at the vertex `i` slot `0` carries the spoke,
slot `2` carries the rim edge to the next vertex, where it enters slot `1`. -/
def mirrorWheelFun (n : ℕ) : HalfEdge (Fin n) (Fin n) → HalfEdge (Fin n) (Fin n)
  | Sum.inl (i, j) =>
    if j = 0 then Sum.inr i
    else if j = 1 then Sum.inl ((finRotate n).symm i, 2)
    else Sum.inl (finRotate n i, 1)
  | Sum.inr i => Sum.inl (i, 0)

/-- The pairing of the mirror image of a coloured wheel. -/
theorem mirror_colouredWheel_pair {n : ℕ} (c : Fin n → S) (x : HalfEdge (Fin n) (Fin n)) :
    (colouredWheel c).mirror.graph.pair x = mirrorWheelFun n x := by
  rcases x with ⟨i, j⟩ | i
  · refine (mirror_pair_inl (colouredWheel c) i j).trans ?_
    fin_cases j
    · exact flipPerm_inr (colouredWheel c) _ i
    · exact flipPerm_univ_inl (colouredWheel c) ((finRotate n).symm i) 1
    · exact flipPerm_univ_inl (colouredWheel c) (finRotate n i) 2
  · refine (mirror_pair_inr (colouredWheel c) i).trans ?_
    exact flipPerm_univ_inl (colouredWheel c) i 0

/-- The mirror image of a coloured wheel is identified with the wheel whose colouring is read in
the opposite direction, when all colours are free. -/
theorem colouredWheel_mirror_iso (κ : S → SiteKind) {n : ℕ} (c : Fin n → S)
    (hκ : ∀ i, κ (c i) = SiteKind.asterisk ∨ κ (c i) = SiteKind.circledAsterisk) :
    Iso κ (colouredWheel c).mirror (colouredWheel (c ∘ Fin.rev)) := by
  have hσ : ∀ j : Fin n, (finRotate n).symm (Fin.rev j) = Fin.rev (finRotate n j) := by
    intro j
    rw [Equiv.symm_apply_eq, finRotate_rev_finRotate]
  have hσ' : ∀ j : Fin n, finRotate n (Fin.rev j) = Fin.rev ((finRotate n).symm j) := by
    intro j
    have h := finRotate_rev_finRotate n ((finRotate n).symm j)
    rwa [Equiv.apply_symm_apply] at h
  have key : ∀ x : HalfEdge (Fin n) (Fin n),
      wheelFun n (halfEdgeEquiv (Fin.revPerm : Equiv.Perm (Fin n)) Fin.revPerm x)
        = halfEdgeEquiv (Fin.revPerm : Equiv.Perm (Fin n)) Fin.revPerm (mirrorWheelFun n x) := by
    intro x
    rcases x with ⟨i, j⟩ | i
    · fin_cases j
      · rfl
      · change (Sum.inl (finRotate n (Fin.rev i), 2) : HalfEdge (Fin n) (Fin n))
          = Sum.inl (Fin.rev ((finRotate n).symm i), 2)
        rw [hσ']
      · change (Sum.inl ((finRotate n).symm (Fin.rev i), 1) : HalfEdge (Fin n) (Fin n))
          = Sum.inl (Fin.rev (finRotate n i), 1)
        rw [hσ]
    · rfl
  exact Iso.of_pair (D := (colouredWheel c).mirror) (E := colouredWheel (c ∘ Fin.rev))
    (Fin.revPerm : Equiv.Perm (Fin n)) (Fin.revPerm : Equiv.Perm (Fin n))
    (fun x => (key x).trans (congrArg _ (mirror_colouredWheel_pair c x).symm))
    (sameLegs_filter_colour κ c (c ∘ Fin.rev) Fin.revPerm hκ
      (fun i => congrArg c (Fin.rev_rev i)))

namespace TangleSpace

variable {k : Type*} [CommRing k]

/-- The class of a coloured wheel does not change when its colouring is rotated by one spoke. -/
theorem of_colouredWheel_rotate (κ : S → SiteKind) {n : ℕ} (c : Fin n → S)
    (hκ : ∀ i, κ (c i) = SiteKind.asterisk ∨ κ (c i) = SiteKind.circledAsterisk) :
    of k κ (colouredWheel (c ∘ (finRotate n).symm)) = of k κ (colouredWheel c) :=
  of_iso (colouredWheel_iso_rotate κ c hκ)

/-- The class of the coloured wheel with `n` spokes whose colouring is read in the opposite
direction is the class of the wheel multiplied by `(-1) ^ n`. -/
theorem of_colouredWheel_rev (κ : S → SiteKind) {n : ℕ} (c : Fin n → S)
    (hκ : ∀ i, κ (c i) = SiteKind.asterisk ∨ κ (c i) = SiteKind.circledAsterisk) :
    of k κ (colouredWheel (c ∘ Fin.rev)) = (-1) ^ n • of k κ (colouredWheel c) := by
  rw [of_iso (colouredWheel_mirror_iso κ c hκ), of_mirror, card_V_colouredWheel]

end TangleSpace

end Jacobi
