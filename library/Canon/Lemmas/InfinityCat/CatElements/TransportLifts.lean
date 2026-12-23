import Canon.Lemmas.InfinityCat.CatElements.HornLifts

/-!
# The elements of a diagram of infinity-categories form a coCartesian fibration

An edge of the shape has a lift with any given start that is a transport edge: at the end of
the edge it is constant at the image of the start.

## Main results

* `InfinityCat.exists_transportEdge_lift`.
* `InfinityCat.isCoCartesianFibration_catElementsProj`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet CoherentNerve

namespace InfinityCat

variable {K : SSet.{u}} (p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u})

/-- The vertices of an edge. -/
theorem idxOne_cases (j : Idx.{u} (op ⦋1⦌)) : j = ⟨(0 : Fin 2)⟩ ∨ j = ⟨(1 : Fin 2)⟩ := by
  obtain ⟨j⟩ := j
  rcases Fin.exists_fin_two.1 ⟨j, rfl⟩ with h | h
  · exact Or.inl (congrArg ULift.up h)
  · exact Or.inr (congrArg ULift.up h)

/-- Degeneracies of a vertex along any operators agree. -/
theorem const_comp_op {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') :
    (SimplexCategory.const d.unop ⦋0⦌ 0).op ≫ θ = (SimplexCategory.const d'.unop ⦋0⦌ 0).op :=
  Quiver.Hom.unop_inj (Subsingleton.elim _ _)

/-- A chain of paths of an edge from its start to its end is constant. -/
theorem chains_edge_eq {d : SimplexCategoryᵒᵖ}
    (w : (Chains (⟨(0 : Fin 2)⟩ : Idx.{u} (op ⦋1⦌)) ⟨(1 : Fin 2)⟩).obj d) :
    w = (Chains _ _).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
      (Chains.edge (⟨(0 : Fin 2)⟩ : Idx.{u} (op ⦋1⦌)) ⟨(1 : Fin 2)⟩
        (Fin.zero_le (1 : Fin 2)) (op ⦋0⦌)) := by
  refine Chains.ext fun l => Set.ext fun t => ⟨fun _ => ?_, fun ht => ?_⟩
  · exact idxOne_cases t
  · rcases (show t = (⟨(0 : Fin 2)⟩ : Idx.{u} (op ⦋1⦌)) ∨ t = ⟨(1 : Fin 2)⟩ from ht) with rfl | rfl
    · exact (w.obj l).left
    · exact (w.obj l).right

/-- An edge of the shape lifts to a transport edge with any given start. -/
theorem exists_transportEdge_lift (x : (catElements p) _⦋0⦌) (f : K _⦋1⦌)
    (hf : K.δ 1 f = (catElements.proj p).app _ x) :
    ∃ c : (catElements p) _⦋1⦌, (catElements p).δ 1 c = x ∧
      (catElements.proj p).app _ c = f ∧ IsTransportEdge CatObj.forget p c := by
  classical
  let i₀ : Idx.{u} (op ⦋1⦌) := ⟨(0 : Fin 2)⟩
  let i₁ : Idx.{u} (op ⦋1⦌) := ⟨(1 : Fin 2)⟩
  let j₀ : Idx.{u} (op ⦋0⦌) := ⟨(0 : Fin 1)⟩
  have hne : i₁ ≠ i₀ := fun e => absurd (congrArg ULift.down e) (by decide : (1 : Fin 2) ≠ 0)
  have hobj : (simplexValue p x.1).obj ⟨j₀⟩ = (simplexValue p f).obj ⟨i₀⟩ := by
    rw [show x.1 = K.map (SimplexCategory.δ (1 : Fin 2)).op f from hf.symm, simplexValue_map]
    rfl
  let a : (StageChains j₀) _⦋0⦌ :=
    (Functor.const _).obj (⟨⟨j₀⟩, 𝟙 _⟩ : Stage (SimplicialThickening.mk j₀))
  let x₀ : ((simplexValue p f).obj ⟨i₀⟩).carrier _⦋0⦌ := CatObj.castPt hobj (catValue x j₀ a)
  let y : ((simplexValue p f).obj ⟨i₁⟩).carrier _⦋0⦌ :=
    CatObj.act (((simplexValue p f).map ⟨i₀⟩ ⟨i₁⟩).app _
      (Chains.edge i₀ i₁ (Fin.zero_le (1 : Fin 2)) (op ⦋0⦌))) x₀
  let pt : ∀ j : Idx.{u} (op ⦋1⦌), ((simplexValue p f).obj ⟨j⟩).carrier _⦋0⦌ := fun j =>
    if h : j = i₀ then h.symm ▸ x₀ else ((idxOne_cases j).resolve_left h).symm ▸ y
  have hpt₀ : pt i₀ = x₀ := dif_pos rfl
  have hpt₁ : pt i₁ = y := dif_neg hne
  let val (j : Idx.{u} (op ⦋1⦌)) {d : SimplexCategoryᵒᵖ} (_ : (StageChains j).obj d) :
      ((simplexValue p f).obj ⟨j⟩).carrier.obj d :=
    ((simplexValue p f).obj ⟨j⟩).carrier.map (SimplexCategory.const d.unop ⦋0⦌ 0).op (pt j)
  let c : (catElements p) _⦋1⦌ := catElement p f val
    (fun j d d' θ v => by
      refine (congrArg (fun φ => ((simplexValue p f).obj ⟨j⟩).carrier.map φ (pt j))
        (const_comp_op θ).symm).trans ?_
      exact Functor.map_comp_apply ((simplexValue p f).obj ⟨j⟩).carrier
        (SimplexCategory.const d.unop ⦋0⦌ 0).op θ (pt j))
    fun i j d v w => by
      have hle : i ≤ j := Chains.le_of_chain w
      rcases idxOne_cases i with rfl | rfl <;> rcases idxOne_cases j with rfl | rfl
      · rw [Chains.eq_id w, map_app_chainsId, CatObj.act_sId]
      · change ((simplexValue p f).obj ⟨i₁⟩).carrier.map _ (pt i₁) = CatObj.act _
          (((simplexValue p f).obj ⟨i₀⟩).carrier.map _ (pt i₀))
        rw [hpt₁, hpt₀, chains_edge_eq w,
          NatTrans.naturality_apply ((simplexValue p f).map ⟨i₀⟩ ⟨i₁⟩), CatObj.act_map]
      · exact absurd hle (by
          intro h
          exact absurd (show (1 : Fin 2) ≤ 0 from h) (by decide))
      · rw [Chains.eq_id w, map_app_chainsId, CatObj.act_sId]
  refine ⟨c, ?_, rfl, ?_⟩
  · refine catElements_ext hf fun d j v => ?_
    refine (catValue_push (SimplexCategory.δ (1 : Fin 2)).op c j v).trans ?_
    obtain rfl : j = j₀ := ULift.ext _ _ (Subsingleton.elim (α := Fin 1) _ _)
    have hv : v = (StageChains j₀).map (SimplexCategory.const d.unop ⦋0⦌ 0).op a := by
      refine StageChains.ext (fun l => ULift.ext _ _ (Subsingleton.elim (α := Fin 1) _ _))
        fun l => Set.ext fun t => ?_
      obtain rfl : t = j₀ := ULift.ext _ _ (Subsingleton.elim (α := Fin 1) _ _)
      exact iff_of_true (v.obj l).path.right rfl
    rw [hv, catValue_map]
    refine CatObj.map_congr (X := (simplexValue p f).obj ⟨i₀⟩) _ ?_
    exact (congrArg (Sigma.mk ((simplexValue p f).obj ⟨i₀⟩)) hpt₀).trans (CatObj.mk_castPt hobj _)
  · refine ⟨(Edge.InvStruct.invStructId (pt i₁)).ofEq ?_⟩
    change ((simplexValue p f).obj ⟨i₁⟩).carrier.σ 0 (pt i₁) =
      ((simplexValue p f).obj ⟨i₁⟩).carrier.map _ (pt i₁)
    exact congrArg (fun φ => ((simplexValue p f).obj ⟨i₁⟩).carrier.map φ (pt i₁))
      (Quiver.Hom.unop_inj (Subsingleton.elim _ _))

/-- The projection of the elements of a diagram of infinity-categories is a coCartesian
fibration. -/
theorem isCoCartesianFibration_catElementsProj :
    IsCoCartesianFibration (catElements.proj p) :=
  ⟨innerFibration_catElementsProj p, fun x f hf =>
    let ⟨c, h₁, h₂, h₃⟩ := exists_transportEdge_lift p x f hf
    ⟨c, h₁, h₂, isCoCartesianEdge_of_isTransportEdge p h₃⟩⟩

end InfinityCat
