/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Cone.Extend
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Cone.Linear
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.ArcBehind
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Matched

/-!
# The cone on the triangles behind an arc of a dressed graph

The triangles on the back sides of the four sheets at an arc have one vertex in common, behind the
arc.  The weight of the graph is its own sum over a cone on these triangles.

## Main results

* `FurtherTheory.GraphHQFT.Dress.coneSum_weight_behind_arc`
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
  {r₀ : Fin Γ.arcs} (hP : P.IsRegular) (A : Γ.StripMap) (ρ : Γ.Flank → Bool)
  {tri : Γ.Flank × Bool → P.Index} (htri : ∀ a, P.face (tri a) = A.face ρ a)
  (hinj : Injective tri) {w : P.around.W} (K : P.Star w 1 (Bool × Bool) Bool Bool)
  (hK : ∀ i, K.tri i = tri (((r₀, i.1), !i.2), false)) (hfst : ∀ i, K.fst i = (i.2 == i.1))
  (hsnd : ∀ i, K.snd i = i.1) (d : Dress F Γ tip) (out : ι → Bool) (b : ι → ℕ)
  (χ : P.around.W → R.Label) (s : P.around.W → ℕ)

include hP htri hinj hK hfst hsnd in
/-- **The weight of a dressed graph** for other labels and states at the vertex behind an arc. -/
theorem Dress.weight_extend_behind (μ ν : Bool → R.Label) (r : Bool × Bool → ℕ) :
    d.weight (k := k) ρ out b R (A.face ρ) (extend K.mid (Sum.elim μ ν) χ) (extend K.centre r s) =
      d.openWeight ρ out b (fun h near o i => R.obj (changeBehind tip r₀ (fun h near o i =>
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
        changeBehind tip r₀ lab μ ν h near o i := by
    intro h near o i
    cases near
    · by_cases hr : (endOf tip h).1 = r₀
      · have h₂ : changeBehind tip r₀ lab μ ν h false o = _ := if_pos hr
        rw [h₂, hon h o hr]
        fin_cases i
        · exact (K.extend_mid_face _ _ (_, o) 0).trans (congrArg μ (hfst _))
        · exact (K.extend_mid_self hP _ _ (_, o)).trans
            (congrArg (fun f => χ (f (sideMiddlePoint 1))) (hon h o hr).symm)
        · exact (K.extend_mid_face _ _ (_, o) 1).trans (congrArg ν (hsnd _))
      · have h₂ : changeBehind tip r₀ lab μ ν h false o = lab h false o := if_neg hr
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

include hP htri hinj hK hfst hsnd in
/-- **The cone on the triangles behind an arc** does not change the weight of the graph. -/
theorem Dress.coneSum_weight_behind_arc [Finite ι] (hγ : γ.IsGFusion k) (ht : Bijective (endOf tip))
    (hρ : ∀ e o, ρ ((r₀, e), o) = true) (hdim : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0)
    (hB : ∀ a b c i, R.B a b c i = vec k (R.obj b) (R.obj a ⊗ R.obj c) i)
    (hB' : ∀ a b c i, R.B' a b c i = covec k (R.obj b) (R.obj a ⊗ R.obj c) i) {g h : G}
    (hV : γ.component h (F.obj (d.mid r₀))) (Φ : (P.around.W → R.Label) → (P.around.W → ℕ) → k)
    (hΦ : ∀ μ r, Φ (extend K.mid μ χ) (extend K.centre r s) = Φ χ s) :
    coneSum R 1 true (fun i => !i.2) K.fst K.snd g
        (fun i => χ (P.face (K.tri i) (sideMiddlePoint 1))) (fun a => χ (K.mid (.inl a)))
        (fun b => χ (K.mid (.inr b))) (fun i => s (K.centre i))
        (fun μ ν r => Φ (extend K.mid (Sum.elim μ ν) χ) (extend K.centre r s) *
          d.weight ρ out b R (A.face ρ) (extend K.mid (Sum.elim μ ν) χ) (extend K.centre r s)) =
      Φ χ s * d.weight ρ out b R (A.face ρ) χ s := by
  obtain ⟨l, hl⟩ : ∃ l : Bool → Γ.Leg ⊕ ι, ∀ e, endOf tip (l e) = (r₀, e) :=
    ⟨fun e => (ht.surjective (r₀, e)).choose, fun e => (ht.surjective (r₀, e)).choose_spec⟩
  have hl' : ∀ h, (endOf tip h).1 = r₀ → h = l (endOf tip h).2 := fun h hr =>
    ht.injective ((Prod.ext hr rfl : _ = (r₀, (endOf tip h).2)).trans (hl _).symm)
  let lab (h : Γ.Leg ⊕ ι) near o i := χ (A.face ρ ((endOf tip h, !o), near) (sideMiddlePoint i))
  let st (h : Γ.Leg ⊕ ι) near o := s (A.face ρ ((endOf tip h, !o), near) stdSimplex.barycenter)
  have hon : ∀ e o, A.face ρ ((endOf tip (l e), !o), false) = P.face (K.tri (e, o)) := fun e o => by
    rw [hK, hl, htri]
  have key := d.coneSum_openWeight_behind (k := k) ρ out b (st := st) hγ ht.surjective hρ l hl hl'
    hB hB' hdim (g := g) hV lab (x₀ := fun e => χ (K.mid (.inl e)))
    (x₁ := fun e => χ (K.mid (.inr e))) (isMatched R.obj χ A ρ)
    (fun e o => congrArg χ ((congrArg (fun f => f (sideMiddlePoint 0)) (hon e o)).trans
      ((K.face_fst (e, o)).trans (congrArg (fun e => K.mid (.inl e)) (hfst _)))))
    (fun e o => congrArg χ ((congrArg (fun f => f (sideMiddlePoint 2)) (hon e o)).trans
      ((K.face_snd (e, o)).trans (congrArg (fun e => K.mid (.inr e)) (hsnd _)))))
  refine Eq.trans ?_ (congrArg (Φ χ s * ·) key)
  have h₁ : (fun i => lab (l i.1) false i.2 1) =
      fun i => χ (P.face (K.tri i) (sideMiddlePoint 1)) :=
    funext fun i => congrArg (fun f => χ (f (sideMiddlePoint 1))) (hon i.1 i.2)
  have h₂ : (fun i => st (l i.1) false i.2) = fun i => s (K.centre i) :=
    funext fun i => congrArg (fun f => s (f stdSimplex.barycenter)) (hon i.1 i.2)
  rw [show K.fst = fun i => i.2 == i.1 from funext hfst, show K.snd = Prod.fst from funext hsnd, h₁,
    h₂]
  refine Eq.trans ?_ ((isLinearMap_coneSum R 1 true (fun i : Bool × Bool => !i.2)
    (fun i => i.2 == i.1) Prod.fst _ _ _ _ _).map_smul (Φ χ s) _)
  refine congrArg _ (funext₃ fun μ ν r => congrArg₂ (· * ·) (hΦ _ _) ?_)
  exact Dress.weight_extend_behind R hP A ρ htri hinj K hK hfst hsnd _ out b χ s μ ν r

end FurtherTheory.GraphHQFT

end
