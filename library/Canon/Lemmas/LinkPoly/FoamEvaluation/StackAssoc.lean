/-
Stacking three foams between webs in either order.
-/
import Canon.LinkPoly.FoamEvaluation.Stack
import Canon.Lemmas.LinkPoly.FoamEvaluation.EvaluationIso

/-!
# Stacking is associative up to relabelling

A colouring of a stack restricts to colourings of the two foams, and its numerator is the product
of theirs.  Stacking three foams in either order gives foams that differ by a piecewise affine
change of the height, so that the evaluations agree.

* `GlFoam.FoamBetween.lowerColouring`, `GlFoam.FoamBetween.upperColouring`: the restrictions of a
  colouring of a stack.
* `GlFoam.FoamBetween.numerator_stack`: the numerator of a stack.
* `GlFoam.FoamBetween.evaluation_stack_assoc`: associativity of stacking under the evaluation.
-/

namespace GlFoam

open Triangulation

/-- The change of the height from the lower, lower and upper halves of the slab to its lower,
upper and upper halves. -/
noncomputable def regroupHeight (z : ℝ) : ℝ :=
  if z ≤ 1 / 4 then 2 * z else if z ≤ 1 / 2 then z + 1 / 4 else (z + 1) / 2

/-- The change of the height is strictly increasing. -/
theorem regroupHeight_strictMono : StrictMono regroupHeight := by
  intro x y h
  unfold regroupHeight
  split_ifs <;> linarith

/-- The change of the height, applied to the points of space. -/
noncomputable def regroup (v : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ := (v.1, regroupHeight v.2)

/-- The regrouping is injective. -/
theorem regroup_injective : Function.Injective regroup := fun v w h => by
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
  exact Prod.ext h₁ (regroupHeight_strictMono.injective h₂)

/-- The lowest of three foams stays below. -/
theorem regroup_lower_lower {v : (ℝ × ℝ) × ℝ} (hv : v.2 ≤ 1) :
    regroup (lowerHalf (lowerHalf v)) = lowerHalf v := by
  refine Prod.ext rfl ?_
  show regroupHeight (v.2 / 2 / 2) = v.2 / 2
  unfold regroupHeight
  split_ifs <;> linarith

/-- The middle of three foams goes to the lower part of the upper half. -/
theorem regroup_lower_upper {v : (ℝ × ℝ) × ℝ} (h₀ : 0 ≤ v.2) (h₁ : v.2 ≤ 1) :
    regroup (lowerHalf (upperHalf v)) = upperHalf (lowerHalf v) := by
  refine Prod.ext rfl ?_
  show regroupHeight ((v.2 + 1) / 2 / 2) = (v.2 / 2 + 1) / 2
  unfold regroupHeight
  split_ifs <;> linarith

/-- The highest of three foams is squeezed twice upwards. -/
theorem regroup_upper {v : (ℝ × ℝ) × ℝ} (h₀ : 0 ≤ v.2) :
    regroup (upperHalf v) = upperHalf (upperHalf v) := by
  refine Prod.ext rfl ?_
  show regroupHeight ((v.2 + 1) / 2) = ((v.2 + 1) / 2 + 1) / 2
  unfold regroupHeight
  split_ifs <;> linarith

/-- Renaming a recast decoration to the pigments of a facet. -/
theorem rename_castDecoration {l l' N : ℕ} (h : l = l') (s : Finset (Fin N)) (hs : s.card = l')
    (p : MvPolynomial.symmetricSubalgebra (Fin l) ℤ) :
    MvPolynomial.rename (s.orderEmbOfFin hs) (castDecoration h p).1 =
      MvPolynomial.rename (s.orderEmbOfFin (hs.trans h.symm)) p.1 := by
  subst h
  rfl

namespace FoamBetween

variable {Γ₀ Γ₁ Γ₂ Γ₃ : PlaneWeb} (F : FoamBetween Γ₀ Γ₁) (G : FoamBetween Γ₁ Γ₂) {N : ℕ}

/-- A colouring of a stack restricted to the lower foam. -/
noncomputable def lowerColouring (c : Colouring N (F.stack G).toFoam) :
    Colouring N F.toFoam :=
  ⟨fun f => c.1 (F.lowerPart G f),
    fun f => (c.2.1 _).trans (F.stackThickness_lowerPart G f).symm, fun s hs => by
    have h := c.2.2 (F.lowerSide G s) ((F.isThick_lowerSide G s).2 hs)
    simp only [show (F.stack G).prev = F.stackNext G from rfl, stackNext_lowerSide] at h
    exact h⟩

/-- A colouring of a stack restricted to the upper foam. -/
noncomputable def upperColouring (c : Colouring N (F.stack G).toFoam) :
    Colouring N G.toFoam :=
  ⟨fun f => c.1 (F.upperPart G f),
    fun f => (c.2.1 _).trans (F.stackThickness_upperPart G f).symm, fun s hs => by
    have h := c.2.2 (F.upperSide G s) ((F.isThick_upperSide G s).2 hs)
    simp only [show (F.stack G).prev = F.stackNext G from rfl, stackNext_upperSide] at h
    exact h⟩

/-- The numerator of a stack is the product of the numerators of the two foams. -/
theorem numerator_stack (c : Colouring N (F.stack G).toFoam) :
    (F.stack G).numerator c =
      F.numerator (F.lowerColouring G c) * G.numerator (F.upperColouring G c) := by
  classical
  let _ : Fintype (Facet (F.stackVertex G)) := Fintype.ofFinite _
  let _ : Fintype (Facet F.vertex) := Fintype.ofFinite _
  let _ : Fintype (Facet G.vertex) := Fintype.ofFinite _
  show ∏ f : Facet (F.stackVertex G),
      MvPolynomial.rename ((c.1 f).orderEmbOfFin (c.2.1 f)) (F.stackDecoration G f).1 =
    (∏ g : Facet F.vertex, MvPolynomial.rename (((F.lowerColouring G c).1 g).orderEmbOfFin
        ((F.lowerColouring G c).2.1 g)) (F.decoration g).1) *
      ∏ g : Facet G.vertex, MvPolynomial.rename (((F.upperColouring G c).1 g).orderEmbOfFin
        ((F.upperColouring G c).2.1 g)) (G.decoration g).1
  rw [← Finset.prod_fiberwise Finset.univ (F.lowerPart G),
    ← Finset.prod_fiberwise Finset.univ (F.upperPart G), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun f _ => ?_
  unfold stackDecoration
  rw [MulMemClass.coe_mul]
  refine (map_mul _ _ _).trans ?_
  simp only [finprod_eq_prod_of_fintype, SubmonoidClass.coe_finsetProd]
  refine congrArg₂ (· * ·) ?_ ?_
  all_goals
    refine (map_prod _ _ _).trans ?_
    rw [Finset.prod_filter]
    refine Finset.prod_congr rfl fun g _ => ?_
  · by_cases hg : F.lowerPart G g = f
    · rw [if_pos hg]
      erw [finprod_eq_dif, dif_pos hg]
      subst hg
      exact rename_castDecoration _ _ _ _
    · rw [if_neg hg]
      erw [finprod_eq_dif, dif_neg hg]
      exact map_one _
  · by_cases hg : F.upperPart G g = f
    · rw [if_pos hg]
      erw [finprod_eq_dif, dif_pos hg]
      subst hg
      exact rename_castDecoration _ _ _ _
    · rw [if_neg hg]
      erw [finprod_eq_dif, dif_neg hg]
      exact map_one _

variable (W : FoamBetween Γ₁ Γ₂) (H : FoamBetween Γ₂ Γ₃)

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

/-- Stacking three foams in either order gives the same evaluation. -/
theorem evaluation_stack_assoc (N : ℕ) :
    ((F.stack W).stack H).evaluation N = (F.stack (W.stack H)).evaluation N := by
  refine (Foam.Relabelling.evaluation_eq_of_numerator (F.stackAssoc W H) N fun c => ?_).symm
  rw [numerator_stack, numerator_stack, numerator_stack, numerator_stack, mul_assoc]
  have hc := (F.stackAssoc W H).pigments_colouringEquiv c
  congr 1
  · refine congrArg F.numerator (Subtype.ext (funext fun f => ?_))
    induction f using Quot.inductionOn with
    | h t =>
      have := hc (Fin.castAdd H.numTriangles (Fin.castAdd W.numTriangles t))
      erw [assocTriangle_lowest] at this
      exact this
  congr 1
  · refine congrArg W.numerator (Subtype.ext (funext fun f => ?_))
    induction f using Quot.inductionOn with
    | h t =>
      have := hc (Fin.castAdd H.numTriangles (Fin.natAdd F.numTriangles t))
      erw [assocTriangle_middle] at this
      exact this
  · refine congrArg H.numerator (Subtype.ext (funext fun f => ?_))
    induction f using Quot.inductionOn with
    | h t =>
      have := hc (Fin.natAdd (F.numTriangles + W.numTriangles) t)
      erw [assocTriangle_highest] at this
      exact this

end FoamBetween

end GlFoam
