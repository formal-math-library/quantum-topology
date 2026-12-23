import Canon.Lemmas.Links3.Proofs.Diagram.Flypes
import Canon.Published3.Diagram.FlypingCircle

/-!
# Flyping circles

The proof of the flyping theorem cuts the code of a link diagram along a circle that passes through
a crossing and crosses two edges (`Canon.UnorientedDiagram.FlypeCut`).  This is an official flyping
circle, with the side of the cut as its chosen side.

## Main results

* `Published3.Links.FlypingCircle.ofCut`: the flyping circle of a cut.
* `Published3.Links.FlypingCircle.ofCut_eq_iff`, `exists_ofCut_eq_iff`, `surjective_ofCut`: the cuts
  are the flyping circles that meet two different faces at their crossing; on a reduced code, these
  are all flyping circles.
-/

namespace Published3.Links.FlypingCircle

open Diagram Diagram.PD Links.UnorientedDiagram

variable {U : Canon.UnorientedDiagram} (hp : U.IsPlanar)

/-- Slots on one face of the code are darts on one face of the official code. -/
theorem sameCycle_of_faceAt_eq {a b : Fin U.numCrossings × Fin 4} (h : U.faceAt a = U.faceAt b) :
    ((ofUnoriented U hp).rotPerm * (ofUnoriented U hp).edgePerm).SameCycle a b := by
  have h' : Relation.EqvGen _ a b := Quotient.exact h
  clear h
  induction h' with
  | rel x y h =>
    rcases h with rfl | rfl
    · exact Equiv.Perm.sameCycle_apply_right.2 (.refl _ _)
    · exact .refl _ _
  | refl x => exact .refl _ _
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Two slots are on one face of the code exactly when they are on one face of the official code. -/
theorem sameCycle_iff {a b : Fin U.numCrossings × Fin 4} :
    ((ofUnoriented U hp).rotPerm * (ofUnoriented U hp).edgePerm).SameCycle a b ↔
      U.faceAt a = U.faceAt b :=
  ⟨faceAt_eq_of_sameCycle hp, sameCycle_of_faceAt_eq hp⟩

/-- The crossings on the side of a cut. -/
def crossingsInside (C : U.FlypeCut) : Finset (Fin U.numCrossings) :=
  {d | d ≠ C.c ∧ C.side d = true}

/-- The crossing of a cut does not lie on its side. -/
theorem notMem_crossingsInside (C : U.FlypeCut) : C.c ∉ crossingsInside C := by
  simp [crossingsInside]

/-- The slots on the side of a cut are the darts on the chosen side of its circle. -/
theorem flypeSide_eq (C : U.FlypeCut) (z : Fin U.numCrossings × Fin 4) :
    (ofUnoriented U hp).flypeSide C.c (C.k + 3 : Fin 4) (crossingsInside C) z =
      U.inSide C.c C.k C.side z := by
  obtain ⟨d, s⟩ := z
  have key : ∀ k s : Fin 4, (decide (s = k + 3 + 1) || decide (s = k + 3 + 2)) =
      decide (s = k ∨ s = k + 1) := by decide
  have hd : ∀ t : Fin 4, decide ((d, s) = (C.c, t)) = (decide (d = C.c) && decide (s = t)) := by
    simp
  have h : (ofUnoriented U hp).flypeSide C.c (C.k + 3 : Fin 4) (crossingsInside C) (d, s) =
      (decide (d ∈ crossingsInside C) || (decide (d = C.c) && decide (s = C.k + 3 + 1)) ||
        (decide (d = C.c) && decide (s = C.k + 3 + 2))) :=
    congrArg₂ (fun a b => decide (d ∈ crossingsInside C) || a || b) (hd _) (hd _)
  refine h.trans ?_
  rw [Canon.UnorientedDiagram.inSide]
  by_cases hc : d = C.c
  · subst hc
    simp [crossingsInside, ← key]
  · simp [crossingsInside, hc]

/-- **The flyping circle of a cut**, with the side of the cut as its chosen side. -/
def ofCut (C : U.FlypeCut) : FlypingCircle (ofUnoriented U hp) where
  crossing := C.c
  corner := (C.k + 3 : Fin 4)
  first := C.x
  second := C.y
  inside := crossingsInside C
  isFlypingCircle := by
    refine ⟨(C.x_ne_y hp).symm, (sameCycle_iff hp).2 ?_, (sameCycle_iff hp).2 ?_,
      (sameCycle_iff hp).2 ?_⟩
    · refine Eq.trans (congrArg (fun s => U.faceAt (C.c, s)) ?_) C.faceAt_x.symm
      exact (by decide : ∀ k : Fin 4, k + 3 + 1 = k) C.k
    · exact (U.faceAt_edge _).trans C.faceAt_turn_x
    · refine (U.faceAt_edge _).trans
        (C.faceAt_turn_y.trans (congrArg (fun s => U.faceAt (C.c, s)) ?_))
      exact (by decide : ∀ k : Fin 4, k + 2 = k + 3 + 3) C.k
  isFlypeTangle := by
    have hne : C.y ≠ U.edge C.x := fun h => by
      have hy := C.inSide_y
      rw [h, C.inSide_edge_x] at hy
      exact Bool.false_ne_true hy
    refine ⟨notMem_crossingsInside C, fun d h₁ h₂ h₃ h₄ => ?_, ?_⟩
    · refine (flypeSide_eq hp C _).trans (Eq.trans ?_ (flypeSide_eq hp C _).symm)
      by_contra h
      exact ((C.cut_iff d).1 h).elim h₁ fun h => h.elim h₂ fun h => h.elim h₃ h₄
    · refine (if_neg hne).mpr ⟨?_, ?_, ?_, ?_⟩
      · exact (flypeSide_eq hp C _).trans C.inSide_x
      · exact (flypeSide_eq hp C _).trans C.inSide_y
      · exact (flypeSide_eq hp C _).trans C.inSide_edge_x
      · exact (flypeSide_eq hp C _).trans C.inSide_edge_y

/-- Two cuts have the same flyping circle exactly when they agree, apart from the side that they
name for the crossing on the circle, which has no meaning. -/
theorem ofCut_eq_iff {C C' : U.FlypeCut} : ofCut hp C = ofCut hp C' ↔
    C.c = C'.c ∧ C.k = C'.k ∧ C.x = C'.x ∧ C.y = C'.y ∧ ∀ d, d ≠ C.c → C.side d = C'.side d := by
  constructor
  · intro h
    have hc : C.c = C'.c := congrArg FlypingCircle.crossing h
    have hs : crossingsInside C = crossingsInside C' := congrArg FlypingCircle.inside h
    have hk : C.k + 3 = C'.k + 3 := congrArg FlypingCircle.corner h
    refine ⟨hc, add_right_cancel hk, congrArg FlypingCircle.first h,
      congrArg FlypingCircle.second h, fun d hd => Bool.eq_iff_iff.2 ?_⟩
    have h' := Finset.ext_iff.1 hs d
    simpa [crossingsInside, hd, ← hc] using h'
  · obtain ⟨c, k, s, x, y, _, _, _, _, _, _, _⟩ := C
    obtain ⟨c', k', s', x', y', _, _, _, _, _, _, _⟩ := C'
    rintro ⟨h₁, h₂, h₃, h₄, h₅⟩
    dsimp only at h₁ h₂ h₃ h₄ h₅
    subst h₁ h₂ h₃ h₄
    have hs : ({d | d ≠ c ∧ s d = true} : Finset (Fin U.numCrossings)) =
        ({d | d ≠ c ∧ s' d = true} : Finset (Fin U.numCrossings)) := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact and_congr_right fun hd => by rw [h₅ d hd]
    simp only [ofCut, crossingsInside, hs]

/-- The slots on the chosen side of a flyping circle. -/
theorem inSide_eq_flypeSide {c : Fin U.numCrossings} {j : Fin 4} {S : Finset (Fin U.numCrossings)}
    (hcS : c ∉ S) (z : Fin U.numCrossings × Fin 4) :
    U.inSide c (j + 1) (fun d => decide (d ∈ S)) z = (ofUnoriented U hp).flypeSide c j S z := by
  have key : ∀ j s : Fin 4, decide (s = j + 1 ∨ s = j + 1 + 1) =
      !decide (s = j + 3 ∨ s = j + 3 + 1) := by decide
  have h := UnorientedDiagram.inSide_eq hp (j := j) hcS z
  rw [Bool.eq_not_iff] at h
  refine Eq.trans ?_ (Bool.eq_not_iff.2 h.symm).symm
  unfold Canon.UnorientedDiagram.inSide
  split_ifs
  · exact key _ _
  · exact (Bool.not_not _).symm

/-- A flyping circle that meets two different faces at its crossing comes from a cut. -/
theorem exists_cut {c : Fin U.numCrossings} {j : Fin 4} {y₁ y₂ : Fin U.numCrossings × Fin 4}
    {S : Finset (Fin U.numCrossings)} (h₁ : (ofUnoriented U hp).IsFlypingCircle c j y₁ y₂)
    (h₂ : (ofUnoriented U hp).IsFlypeTangle c j y₁ y₂ S)
    (hne : U.faceAt (c, j + 1) ≠ U.faceAt (c, j + 3)) :
    ∃ C : U.FlypeCut, C.c = c ∧ C.k = j + 1 ∧ (C.side = fun d => decide (d ∈ S)) ∧
      C.x = y₁ ∧ C.y = y₂ := by
  obtain ⟨hy, f₁, f₂, f₃⟩ := h₁
  obtain ⟨hcS, hside, hcut⟩ := h₂
  have g₁ : U.faceAt (c, j + 1) = U.faceAt y₁ := faceAt_eq_of_sameCycle hp f₁
  have g₂ : U.faceAt (U.edge y₁) = U.faceAt y₂ := faceAt_eq_of_sameCycle hp f₂
  have g₃ : U.faceAt (U.edge y₂) = U.faceAt (c, j + 3) := faceAt_eq_of_sameCycle hp f₃
  have hyy : y₂ ≠ U.edge y₁ := fun e => hne (by rw [← g₃, e, U.edge_edge, g₁])
  obtain ⟨s₁, s₂, s₃, s₄⟩ := (if_neg hyy).mp hcut
  have hin := inSide_eq_flypeSide hp (j := j) hcS
  refine ⟨
    { c := c
      k := j + 1
      side := fun d => decide (d ∈ S)
      x := y₁
      y := y₂
      inSide_x := (hin _).trans s₁
      inSide_y := (hin _).trans s₂
      cut_iff := fun z => ?_
      faceAt_x := g₁.symm
      faceAt_turn_x := (U.faceAt_edge _).symm.trans g₂
      faceAt_turn_y := (U.faceAt_edge _).symm.trans (g₃.trans ?_)
      faceAt_ne := ?_ }, rfl, rfl, rfl, rfl, rfl⟩
  · rw [hin, hin]
    constructor
    · intro h
      by_contra hz
      push Not at hz
      exact h (hside z hz.1 hz.2.1 hz.2.2.1 hz.2.2.2)
    · rintro (rfl | rfl | rfl | rfl)
      · exact ne_of_eq_of_ne s₃ (ne_of_ne_of_eq (by decide : false ≠ true) s₁.symm)
      · exact ne_of_eq_of_ne s₄ (ne_of_ne_of_eq (by decide : false ≠ true) s₂.symm)
      · rw [U.edge_edge]
        exact ne_of_eq_of_ne s₁ (ne_of_ne_of_eq (by decide : true ≠ false) s₃.symm)
      · rw [U.edge_edge]
        exact ne_of_eq_of_ne s₂ (ne_of_ne_of_eq (by decide : true ≠ false) s₄.symm)
  · rw [(by decide : ∀ j : Fin 4, j + 3 = j + 1 + 2) j]
  · rwa [← (by decide : ∀ j : Fin 4, j + 3 = j + 1 + 2) j]

/-- **Cuts and flyping circles.** The flyping circles of cuts are those that meet two different
faces at their crossing. -/
theorem exists_ofCut_eq_iff (γ : FlypingCircle (ofUnoriented U hp)) : (∃ C, ofCut hp C = γ) ↔
    ¬ ((ofUnoriented U hp).rotPerm * (ofUnoriented U hp).edgePerm).SameCycle
      (γ.crossing, γ.corner + 1) (γ.crossing, γ.corner + 3) := by
  constructor
  · rintro ⟨C, rfl⟩ h
    have h₁ : U.faceAt (C.c, C.k + 3 + 1) = U.faceAt (C.c, C.k + 3 + 3) :=
      faceAt_eq_of_sameCycle hp h
    rw [(by decide : ∀ k : Fin 4, k + 3 + 1 = k) C.k,
      (by decide : ∀ k : Fin 4, k + 3 + 3 = k + 2) C.k] at h₁
    exact C.faceAt_ne h₁
  · intro hne
    obtain ⟨c, j, y₁, y₂, S, h₁, h₂⟩ := γ
    obtain ⟨C, hc, hk, hs, hx, hy⟩ := exists_cut hp h₁ h₂ fun h => hne (sameCycle_of_faceAt_eq hp h)
    refine ⟨C, ?_⟩
    have hj : C.k + 3 = j := by rw [hk]; exact (by decide : ∀ j : Fin 4, j + 1 + 3 = j) j
    have hS : crossingsInside C = S := by
      ext d
      simp only [crossingsInside, hs, hc, Finset.mem_filter, Finset.mem_univ, true_and,
        decide_eq_true_eq, and_iff_right_iff_imp]
      rintro hd rfl
      exact h₂.1 hd
    subst hj hS hx hy hc
    rfl

/-- On a reduced code every flyping circle is that of a cut. -/
theorem surjective_ofCut (hr : U.IsReduced) : Function.Surjective (ofCut hp) := by
  rintro ⟨c, j, y₁, y₂, S, h₁, h₂⟩
  refine (exists_ofCut_eq_iff hp _).2 fun h => ?_
  change Fin U.numCrossings at c
  change Fin 4 at j
  have h' : U.faceAt (c, j + 1) = U.faceAt (c, j + 3) := faceAt_eq_of_sameCycle hp h
  rw [(by decide : ∀ j : Fin 4, j + 3 = j + 1 + 2) j] at h'
  exact hp.not_faceSetoid_opposite (hr c) (j + 1) (Quotient.exact h')

end Published3.Links.FlypingCircle
