/-
Stacking three slab foams.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.SlabFoamExchange

/-!
# The ends and the association of stacks of slab foams

A stack of slab foams puts on its outer webs what its parts put there, and three slab foams stacked
in either order differ by a relabelling, with the same weights.

* `GlFoam.SlabFoam.topPigments_stack`, `GlFoam.SlabFoam.bottomPigments_stack`: the outer webs.
* `GlFoam.SlabFoam.restrict_stackAssoc`: the two orders.
-/

namespace GlFoam

open Triangulation

namespace SlabFoam

variable {Γ₀ Γ₁ Γ₂ Γ₃ : PlaneWeb} (F : SlabFoam Γ₀ Γ₁) (G : SlabFoam Γ₁ Γ₂) {N : ℕ}

/-- The side of a stack over a segment of its top web comes from the upper foam. -/
theorem topSide_stack (e : Fin Γ₂.numEdges) :
    (F.stack G).topSide e = F.upperSide G (G.topSide e) := by
  obtain ⟨t₀, t₁, -⟩ := G.topSide_spec e
  have ht : tail (F.stackVertex G) (F.upperSide G (G.topSide e)) = (Γ₂.tail e, 1) := by
    rw [tail_upperSide, t₀]; simp [upperHalf]
  have hh : head (F.stackVertex G) (F.upperSide G (G.topSide e)) = (Γ₂.head e, 1) := by
    rw [head_upperSide, t₁]; simp [upperHalf]
  obtain ⟨e', he'⟩ := (F.stack G).exists_topSide.choose_spec.2.1 (F.upperSide G (G.topSide e))
    (congrArg Prod.snd ht) (congrArg Prod.snd hh)
  obtain rfl : e' = e := Γ₂.eq_of_ends (by
    have h₀ : tail (F.stackVertex G) ((F.stack G).topSide e') = (Γ₂.tail e', 1) :=
      ((F.stack G).topSide_spec e').1
    have h₁ : head (F.stackVertex G) ((F.stack G).topSide e') = (Γ₂.head e', 1) :=
      ((F.stack G).topSide_spec e').2.1
    rw [show (F.stack G).topSide e' = F.upperSide G (G.topSide e) from he'.symm, ht] at h₀
    rw [show (F.stack G).topSide e' = F.upperSide G (G.topSide e) from he'.symm, hh] at h₁
    simp only [Prod.mk.injEq, and_true] at h₀ h₁
    rw [h₀, h₁])
  exact he'.symm

/-- The side of a stack over a segment of its bottom web comes from the lower foam. -/
theorem bottomSide_stack (e : Fin Γ₀.numEdges) :
    (F.stack G).bottomSide e = F.lowerSide G (F.bottomSide e) := by
  obtain ⟨t₀, t₁, -⟩ := F.bottomSide_spec e
  have ht : tail (F.stackVertex G) (F.lowerSide G (F.bottomSide e)) = (Γ₀.head e, 0) := by
    rw [tail_lowerSide, t₀]; simp [lowerHalf]
  have hh : head (F.stackVertex G) (F.lowerSide G (F.bottomSide e)) = (Γ₀.tail e, 0) := by
    rw [head_lowerSide, t₁]; simp [lowerHalf]
  obtain ⟨e', he'⟩ := (exists_bottomSide (F.stack G)).choose_spec.2.1
    (F.lowerSide G (F.bottomSide e)) (congrArg Prod.snd ht) (congrArg Prod.snd hh)
  obtain rfl : e' = e := Γ₀.eq_of_ends (by
    have h₀ : tail (F.stackVertex G) ((F.stack G).bottomSide e') = (Γ₀.head e', 0) :=
      ((F.stack G).bottomSide_spec e').1
    have h₁ : head (F.stackVertex G) ((F.stack G).bottomSide e') = (Γ₀.tail e', 0) :=
      ((F.stack G).bottomSide_spec e').2.1
    rw [show (F.stack G).bottomSide e' = F.lowerSide G (F.bottomSide e) from he'.symm, ht] at h₀
    rw [show (F.stack G).bottomSide e' = F.lowerSide G (F.bottomSide e) from he'.symm, hh] at h₁
    simp only [Prod.mk.injEq, and_true] at h₀ h₁
    rw [h₀, h₁])
  exact he'.symm

/-- A stack puts on its top web what its upper foam puts there. -/
theorem topPigments_stack (c : Colouring N (F.stack G).toFoam) :
    (F.stack G).topPigments c = G.topPigments (F.upperColouring G c) := by
  funext e
  show c.pigments ((F.stack G).topSide e).1 = _
  rw [topSide_stack]
  rfl

/-- A stack puts on its bottom web what its lower foam puts there. -/
theorem bottomPigments_stack (c : Colouring N (F.stack G).toFoam) :
    (F.stack G).bottomPigments c = F.bottomPigments (F.lowerColouring G c) := by
  funext e
  show c.pigments ((F.stack G).bottomSide e).1 = _
  rw [bottomSide_stack]
  rfl

variable (W : SlabFoam Γ₁ Γ₂) (H : SlabFoam Γ₂ Γ₃)

/-- The triangles of three stacked foams in the two orders. -/
def assocTriangle :
    Fin (F.numTriangles + W.numTriangles + H.numTriangles) ≃
      Fin (F.numTriangles + (W.numTriangles + H.numTriangles)) :=
  finCongr (Nat.add_assoc F.numTriangles W.numTriangles H.numTriangles)

/-- A triangle of the lowest of three foams. -/
theorem assocTriangle_lowest (t : Fin F.numTriangles) :
    F.assocTriangle W H (Fin.castAdd H.numTriangles (Fin.castAdd W.numTriangles t)) =
      Fin.castAdd (W.numTriangles + H.numTriangles) t :=
  Fin.ext rfl

/-- A triangle of the middle of three foams. -/
theorem assocTriangle_middle (t : Fin W.numTriangles) :
    F.assocTriangle W H (Fin.castAdd H.numTriangles (Fin.natAdd F.numTriangles t)) =
      Fin.natAdd F.numTriangles (Fin.castAdd H.numTriangles t) :=
  Fin.ext rfl

/-- A triangle of the highest of three foams. -/
theorem assocTriangle_highest (t : Fin H.numTriangles) :
    F.assocTriangle W H (Fin.natAdd (F.numTriangles + W.numTriangles) t) =
      Fin.natAdd F.numTriangles (Fin.natAdd W.numTriangles t) :=
  Fin.ext (Nat.add_assoc F.numTriangles W.numTriangles t)

/-- Stacking three foams in either order gives the same triangles, at other heights. -/
noncomputable def stackAssoc :
    ((F.stack W).stack H).toFoam.Relabelling (F.stack (W.stack H)).toFoam where
  tri := F.assocTriangle W H
  point := regroup
  shift _ := 0
  injOn := regroup_injective.injOn
  vertex_eq t k := by
    show F.stackVertex (W.stack H) _ (k + 0) = regroup ((F.stack W).stackVertex H t k)
    induction t using Fin.addCases with
    | left t =>
      induction t using Fin.addCases with
      | left t =>
        erw [assocTriangle_lowest]
        simpa [stackVertex, stack] using (regroup_lower_lower (F.height_mem t k).2).symm
      | right t =>
        erw [assocTriangle_middle]
        simpa [stackVertex, stack] using
          (regroup_lower_upper (W.height_mem t k).1 (W.height_mem t k).2).symm
    | right t =>
      erw [assocTriangle_highest]
      simpa [stackVertex, stack] using
        (regroup_upper (H.height_mem t k).1).symm
  next_eq := by
    rintro ⟨t, k⟩
    show F.stackNext (W.stack H) (F.assocTriangle W H t, k + 0) =
      (F.assocTriangle W H ((F.stack W).stackNext H (t, k)).1,
        ((F.stack W).stackNext H (t, k)).2 + 0)
    rw [add_zero, add_zero]
    induction t using Fin.addCases with
    | left t =>
      induction t using Fin.addCases with
      | left t =>
        have hn : (F.stack W).prev (F.lowerSide W (t, k)) = F.lowerSide W (F.prev (t, k)) :=
          F.stackNext_lowerSide W (t, k)
        erw [(F.stack W).stackNext_lowerSide H (F.lowerSide W (t, k)), hn, assocTriangle_lowest,
          assocTriangle_lowest]
        exact F.stackNext_lowerSide (W.stack H) (t, k)
      | right t =>
        have hn : (F.stack W).prev (F.upperSide W (t, k)) = F.upperSide W (W.prev (t, k)) :=
          F.stackNext_upperSide W (t, k)
        erw [(F.stack W).stackNext_lowerSide H (F.upperSide W (t, k)), hn, assocTriangle_middle,
          assocTriangle_middle]
        exact (F.stackNext_upperSide (W.stack H) (W.lowerSide H (t, k))).trans
          (congrArg _ (W.stackNext_lowerSide H (t, k)))
    | right t =>
      erw [(F.stack W).stackNext_upperSide H (t, k), assocTriangle_highest, assocTriangle_highest]
      exact (F.stackNext_upperSide (W.stack H) (W.upperSide H (t, k))).trans
        (congrArg _ (W.stackNext_upperSide H (t, k)))
  thickness_eq t := by
    show F.stackLabel (W.stack H) (F.assocTriangle W H t) = (F.stack W).stackLabel H t
    induction t using Fin.addCases with
    | left t =>
      induction t using Fin.addCases with
      | left t =>
        erw [assocTriangle_lowest]
        exact (F.stackLabel_lowerSide (W.stack H) (t, 0)).trans
          (((F.stack W).stackLabel_lowerSide H (F.lowerSide W (t, 0))).trans
            (F.stackLabel_lowerSide W (t, 0))).symm
      | right t =>
        erw [assocTriangle_middle]
        exact ((F.stackLabel_upperSide (W.stack H) (W.lowerSide H (t, 0))).trans
            (W.stackLabel_lowerSide H (t, 0))).trans
          (((F.stack W).stackLabel_lowerSide H (F.upperSide W (t, 0))).trans
            (F.stackLabel_upperSide W (t, 0))).symm
    | right t =>
      erw [assocTriangle_highest]
      exact ((F.stackLabel_upperSide (W.stack H) (W.upperSide H (t, 0))).trans
          (W.stackLabel_upperSide H (t, 0))).trans
        ((F.stack W).stackLabel_upperSide H (t, 0)).symm


/-- A colouring of three stacked foams in the two orders: one weight and the same three parts. -/
theorem restrict_stackAssoc (c : Colouring N ((F.stack W).stack H).toFoam) :
    let d := (F.stackAssoc W H).colouringEquiv N c
    F.lowerColouring (W.stack H) d = F.lowerColouring W ((F.stack W).lowerColouring H c) ∧
      W.lowerColouring H (F.upperColouring (W.stack H) d) =
        F.upperColouring W ((F.stack W).lowerColouring H c) ∧
      W.upperColouring H (F.upperColouring (W.stack H) d) = (F.stack W).upperColouring H c ∧
      d.colourWeight = c.colourWeight := by
  intro d
  have hc := (F.stackAssoc W H).pigments_colouringEquiv c
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine Subtype.ext (funext fun f => ?_)
    induction f using Quot.inductionOn with
    | h t =>
      have := hc (Fin.castAdd H.numTriangles (Fin.castAdd W.numTriangles t))
      erw [assocTriangle_lowest] at this
      exact this
  · refine Subtype.ext (funext fun f => ?_)
    induction f using Quot.inductionOn with
    | h t =>
      have := hc (Fin.castAdd H.numTriangles (Fin.natAdd F.numTriangles t))
      erw [assocTriangle_middle] at this
      exact this
  · refine Subtype.ext (funext fun f => ?_)
    induction f using Quot.inductionOn with
    | h t =>
      have := hc (Fin.natAdd (F.numTriangles + W.numTriangles) t)
      erw [assocTriangle_highest] at this
      exact this
  · show (-1) ^ d.sign / d.denominator = _
    rw [Foam.Relabelling.sign_colouringEquiv, Foam.Relabelling.denominator_colouringEquiv]
    rfl

end SlabFoam

end GlFoam
