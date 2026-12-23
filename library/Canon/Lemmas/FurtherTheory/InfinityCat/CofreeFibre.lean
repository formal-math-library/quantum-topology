import Canon.Lemmas.FurtherTheory.InfinityCat.NerveFibre
import Canon.Lemmas.InfinityCat.CatElements.FibreEquivalence
import Canon.Lemmas.TangleGeneral.Fibration.Cofree

/-!
# A fibre of elements that is not isomorphic to the value

An element over a degenerate simplex may treat two paths between the same vertices differently.
When the value is a cofree simplicial set, which is a contractible Kan complex, such an element
marks the chains of stages in which a later start lies off an earlier path.  It does not come from
the value, since it depends on more than the starts of the stages.

## Main results

* `FurtherTheory.InfinityCat.offPath`: the element, as a diagram on stages.
* `FurtherTheory.InfinityCat.not_fibreInclusion_surjective`: it does not come from the value.
-/

universe v

open CategoryTheory Simplicial Opposite SSet
open InfinityCat CoherentNerve TangleGeneral

namespace FurtherTheory.InfinityCat

section OffPath

variable {J : Type v} [LinearOrder J] {i j : J} {d : SimplexCategoryᵒᵖ}

/-- In a chain of stages a later start lies off an earlier path. -/
def IsOffPath (v : (StageChains j).obj d) : Prop :=
  ∃ k l, k ≤ l ∧ (v.obj l).start.as ∉ (v.obj k).path.I

/-- Extending the stages changes nothing. -/
theorem isOffPath_comp_iff (v : (StageChains i).obj d) (w : (Chains i j).obj d) :
    IsOffPath (StageChains.comp v w) ↔ IsOffPath v :=
  exists_congr fun k => exists_congr fun l => and_congr_right fun _ =>
    not_congr ⟨fun h => h.elim id fun h => by
      rw [le_antisymm (v.obj l).start_le ((w.obj k).left_le _ h)]
      exact (v.obj k).path.right, Or.inl⟩

/-- For an arrow between two stages: the second start lies off the first path. -/
theorem isOffPath_stageEdge_iff {s t : Stage (SimplicialThickening.mk j)} (h : s ≤ t) :
    IsOffPath (stageEdge h) ↔ t.start.as ∉ s.path.I := by
  refine ⟨?_, fun h' => ⟨0, 1, Fin.zero_le _, h'⟩⟩
  rintro ⟨k, l, hkl, h'⟩
  fin_cases k <;> fin_cases l
  · exact absurd s.path.left h'
  · exact h'
  · exact absurd hkl (by decide)
  · exact absurd t.path.left h'

end OffPath

variable {κ : Type v}

open Classical in
/-- The family of maps from the chains of stages to a cofree simplicial set that takes the chains
in which a later start lies off an earlier path to `a` and the others to `b`. -/
noncomputable def offPath (a b : κ) (e : SimplexCategoryᵒᵖ) : StageDiagram (cofree κ) e :=
  ⟨fun j => cofreeLift fun m (v : (StageChains j).obj (op m)) => if IsOffPath v then a else b,
    fun i j _ v w => funext fun _ => funext fun φ => if_congr
      (isOffPath_comp_iff ((StageChains i).map φ.op v) ((Chains i j).map φ.op w)) rfl rfl⟩

/-- The chains that go to `a`. -/
theorem offPath_app_eq_iff {a b : κ} (hab : a ≠ b) {e : SimplexCategoryᵒᵖ} (j : Idx.{v} e)
    {m : SimplexCategory} (v : (StageChains j).obj (op m)) :
    ((offPath a b e).1 j).app _ v m (𝟙 m) = a ↔ IsOffPath v := by
  unfold offPath
  rw [cofreeLift_app_id]
  split_ifs with h <;> simp [h, hab.symm]

/-- Over a triangle this family does not come from a simplex of the value. -/
theorem not_toStageDiagrams_surjective [Nontrivial κ] {X : SSet.{v}} (i : X ≅ cofree κ) :
    ¬ Function.Surjective ((toStageDiagrams X).app (op ⦋2⦌)) := by
  intro h
  obtain ⟨a, b, hab⟩ := exists_pair_ne κ
  obtain ⟨D, hD⟩ : ∃ D : StageDiagram (cofree κ) (op ⦋2⦌),
      ∀ v : (StageChains (⟨Fin.last 2⟩ : Idx.{v} (op ⦋2⦌))) _⦋1⦌,
        (D.1 _).app _ v ⦋1⦌ (𝟙 _) = a ↔ IsOffPath v := ⟨_, offPath_app_eq_iff hab _⟩
  obtain ⟨x, hx⟩ := h ⟨fun j => D.1 j ≫ i.inv, fun j j' d v w =>
    congrArg (i.inv.app d) (D.2 j j' d v w)⟩
  have key : ∀ v : (StageChains (⟨Fin.last 2⟩ : Idx.{v} (op ⦋2⦌))) _⦋1⦌, (D.1 _).app _ v =
      (cofree κ).map (startOperator v) (i.hom.app _ x) := fun v => by
    have h₁ := congrArg (fun D : StageDiagram X (op ⦋2⦌) => i.hom.app _ ((D.1 _).app _ v)) hx
    refine Eq.trans ?_ (h₁.symm.trans (NatTrans.naturality_apply i.hom _ x))
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app i.inv_hom_id (op ⦋1⦌)) _).symm
  let j : Idx.{v} (op ⦋2⦌) := ⟨Fin.last 2⟩
  let s : Stage (SimplicialThickening.mk j) := Stage.short ⟨0⟩ (Fin.zero_le (2 : Fin 3))
  let t : Stage (SimplicialThickening.mk j) := Stage.short ⟨1⟩ (Fin.le_last (1 : Fin 3))
  have h₁ : s.addVertex ⟨1⟩ ≤ t := ⟨Fin.zero_le (1 : Fin 3), fun y hy hty => by
    rcases hy with (rfl | rfl) | ⟨rfl, -⟩
    · exact absurd hty (show ¬ (1 : Fin 3) ≤ 0 by decide)
    · exact Or.inr rfl
    · exact Or.inl rfl⟩
  have h₀ : s ≤ t := le_trans (show s ≤ s.addVertex ⟨1⟩ from ⟨le_rfl, fun _ hy _ => Or.inl hy⟩) h₁
  have hs : IsOffPath (stageEdge h₀) := (isOffPath_stageEdge_iff h₀).2 fun h => by
    rcases h with h | h <;> exact absurd (congrArg ULift.down h) (by decide)
  have hst : startOperator (stageEdge h₁) = startOperator (stageEdge h₀) :=
    congrArg Quiver.Hom.op (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun l => by fin_cases l <;> rfl)))
  have h₂ := (key (stageEdge h₁)).trans (((congrArg (fun θ => (cofree κ).map θ _) hst)).trans
    (key (stageEdge h₀)).symm)
  refine (isOffPath_stageEdge_iff h₁).1 ((hD _).1 ?_)
    (Or.inr ⟨rfl, Fin.zero_le (1 : Fin 3), Fin.le_last _⟩)
  rw [h₂]
  exact (hD _).2 hs

/-- **The fibre is equivalent to the value, but not always isomorphic to it.** -/
theorem not_fibreInclusion_surjective [Nontrivial κ] {K : SSet.{v}}
    (p : SSet.uliftFunctor.{v + 1, v}.obj K ⟶ CatInfty.{v}) (k : K _⦋0⦌)
    (i : (vertexValue p k).carrier ≅ cofree κ) :
    ¬ Function.Surjective ((elements.fibreInclusion CatObj.forget p k).app (op ⦋2⦌)) := by
  intro h
  refine not_toStageDiagrams_surjective i ?_
  rw [← fibreInclusion_comp_catElementsFibreIso]
  exact ((isIso_iff_bijective ((catElementsFibreIso p k).hom.app (op ⦋2⦌))).1
    inferInstance).surjective.comp h

end FurtherTheory.InfinityCat
