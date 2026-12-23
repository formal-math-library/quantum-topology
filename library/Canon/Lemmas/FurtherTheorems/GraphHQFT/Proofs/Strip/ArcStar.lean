/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Cone.Extend
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Cone.Linear
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.ArcChange
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Matched

/-!
# The triangles in front of an arc of a dressed graph

The triangles on the front sides of the four sheets at an arc have one vertex in common, in front of
the arc.  When the labels of the edges at this vertex and the states of these triangles change, the
weight of the graph becomes that of the changed labels and states of the strands along the arc.

## Main results

* `FurtherTheory.GraphHQFT.Dress.weight_extend`
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT.StateSum Function
open FieldTheoryResults.DeltaSurface (sideMiddlePoint)
open _root_.FurtherTheorems.GraphHQFT (Region coneSum isLinearMap_coneSum)

universe w w' v' v v'' u u'

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsAdditiveSpherical k C] {D : Type u'} [Category.{v''} D]
  [MonoidalCategory D] [RightRigidCategory D] [PivotalCategoryB D] {F : D ⥤ C} [F.Monoidal]
  {G : Type w'} [Group G] {γ : Grading G C} (R : Reps k γ) {X : Type v'} [TopologicalSpace X]
  {x : X} {P : Region X x} {Γ : RibbonGraph P.around} {ι : Type} {tip : ι → Fin Γ.arcs × Bool}
  {r₀ : Fin Γ.arcs}

/-- **The weight of a dressed graph** for other labels and states at the vertex in front of an
arc. -/
theorem Dress.weight_extend (hP : P.IsRegular) (A : Γ.StripMap) (ρ : Γ.Flank → Bool)
    {tri : Γ.Flank × Bool → P.Index} (htri : ∀ a, P.face (tri a) = A.face ρ a)
    (hinj : Injective tri) {w : P.around.W} (K : P.Star w 1 (Bool × Bool) Bool Bool)
    (hK : ∀ i, K.tri i = tri (((r₀, i.1), !i.2), false)) (hfst : ∀ i, K.fst i = i.1)
    (hsnd : ∀ i, K.snd i = (i.2 == i.1)) (d : Dress F Γ tip) (out : ι → Bool) (b : ι → ℕ)
    (χ : P.around.W → R.Label) (s : P.around.W → ℕ) (μ ν : Bool → R.Label) (r : Bool × Bool → ℕ) :
    d.weight (k := k) ρ out b R (A.face ρ) (extend K.mid (Sum.elim μ ν) χ) (extend K.centre r s) =
      d.openWeight ρ out b (fun h near o i => R.obj (changeFar tip r₀ (fun h near o i =>
          χ (A.face ρ ((endOf tip h, !o), near) (sideMiddlePoint i))) μ ν h near o i))
        (changeState tip r₀ (fun h near o =>
          s (A.face ρ ((endOf tip h, !o), near) stdSimplex.barycenter)) r) := by
  let lab (h : Γ.Leg ⊕ ι) near o i := χ (A.face ρ ((endOf tip h, !o), near) (sideMiddlePoint i))
  let st (h : Γ.Leg ⊕ ι) near o := s (A.face ρ ((endOf tip h, !o), near) stdSimplex.barycenter)
  have hoff : ∀ (h : Fin Γ.arcs × Bool) o near, ¬(near = false ∧ h.1 = r₀) →
      tri ((h, !o), near) ∉ range K.tri := by
    rintro h o near hn ⟨i, hi⟩
    rw [hK] at hi
    have := hinj hi
    simp only [Prod.mk.injEq] at this
    exact hn ⟨this.2.symm, (congrArg Prod.fst this.1.1).symm⟩
  have hon : ∀ h o, (endOf tip h).1 = r₀ →
      A.face ρ ((endOf tip h, !o), false) = P.face (K.tri ((endOf tip h).2, o)) := fun h o hr => by
    rw [hK, ← hr, htri]
  have h₁ : ∀ h near o i, extend K.mid (Sum.elim μ ν) χ
      (A.face ρ ((endOf tip h, !o), near) (sideMiddlePoint i)) =
        changeFar tip r₀ lab μ ν h near o i := by
    intro h near o i
    cases near
    · by_cases hr : (endOf tip h).1 = r₀
      · have h₂ : changeFar tip r₀ lab μ ν h false o = _ := if_pos hr
        rw [h₂, hon h o hr]
        fin_cases i
        · exact (K.extend_mid_face _ _ (_, o) 0).trans (congrArg μ (hfst _))
        · exact (K.extend_mid_self hP _ _ (_, o)).trans
            (congrArg (fun f => χ (f (sideMiddlePoint 1))) (hon h o hr).symm)
        · exact (K.extend_mid_face _ _ (_, o) 1).trans (congrArg ν (hsnd _))
      · have h₂ : changeFar tip r₀ lab μ ν h false o = lab h false o := if_neg hr
        rw [h₂]
        simp only [lab, ← htri]
        exact K.extend_mid_of_notMem hP _ _ (hoff _ _ _ fun h => hr h.2) i
    · change _ = lab h true o i
      simp only [lab, ← htri]
      exact K.extend_mid_of_notMem hP _ _ (hoff _ _ _ (by simp)) i
  have h₂ : ∀ h near o, extend K.centre r s
      (A.face ρ ((endOf tip h, !o), near) stdSimplex.barycenter) =
        changeState tip r₀ st r h near o := by
    intro h near o
    cases near
    · by_cases hr : (endOf tip h).1 = r₀
      · have h₂ : changeState tip r₀ st r h false o = _ := if_pos hr
        rw [h₂, hon h o hr]
        exact K.extend_centre_face hP _ _ _
      · have h₂ : changeState tip r₀ st r h false o = st h false o := if_neg hr
        rw [h₂]
        simp only [st, ← htri]
        exact K.extend_centre_of_notMem hP _ _ (hoff _ _ _ fun h => hr h.2)
    · change _ = st h true o
      simp only [st, ← htri]
      exact K.extend_centre_of_notMem hP _ _ (hoff _ _ _ (by simp))
  exact congrArg₂ (d.openWeight ρ out b)
    (funext₂ fun h near => funext₂ fun o i => congrArg R.obj (h₁ h near o i))
    (funext₃ h₂)

end FurtherTheory.GraphHQFT

end
