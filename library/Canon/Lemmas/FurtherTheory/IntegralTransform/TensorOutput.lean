import Canon.Lemmas.FurtherTheory.ExteriorProduct.Pairs
import Canon.Lemmas.FurtherTheory.IntegralTransform.Squares
import Canon.Lemmas.InfinityCat.PullbackHomotopyIndex

/-!
# The output of a square is the tensor product of object and kernel

A square that defines an integral transform has a module over `E`, a kernel in the underlying
infinity-category of `E` and an output.  Over the empty family of algebras both inputs and the
output are objects of that infinity-category, and a family of squares is a family of objects over
`[2]`: its values under the functors of the first and the second interval are the two inputs, and
its value under the functor of the edge from the first to the last vertex is the output.  So the
output is the product of the inputs for the monoidal structure, naturally in the square.

## Main results

* `areNaturallyEquivalent_tensor_of_values`: three functors out of one family over `[2]`.
* `areNaturallyEquivalent_output`: the output of squares over `[0]`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat

namespace FurtherTheory.IntegralTransform

variable {E K : SSet.{u}} {qE : E ⟶ NDelta.{u} 1}

/-- With a marked vertex added, the inclusion of `[0]` in `[1]` leaves out the middle vertex. -/
theorem addMarked_map_skipMarked_zero :
    (DeltaN.addMarked.{u}.map (DeltaN.skipMarked.{u}.app (DeltaN.of.{u} fun _ : Fin 1 => ⦋0⦌))).op =
      Quiver.Hom.op (show DeltaN.of.{u} (fun _ : Fin 1 => ⦋1⦌) ⟶ DeltaN.of fun _ => ⦋2⦌ from
        fun _ => SimplexCategory.δ (1 : Fin 3)) := by
  refine congrArg Quiver.Hom.op (funext fun k => ?_)
  ext i : 3
  fin_cases i
  · exact SimplexCategory.addTop_map_apply_castSucc _ (Fin.last 0)
  · exact SimplexCategory.addTop_map_apply_last _

/-- Out of one family over `[2]`, the functors of both intervals and of the edge from the first to
the last vertex have a pair and its tensor product as values. -/
theorem areNaturallyEquivalent_tensor_of_values
    {T : (deltaUnderlying 1 qE : SSet.{u}) ⊗ (deltaUnderlying 1 qE : SSet.{u}) ⟶
      (deltaUnderlying 1 qE : SSet.{u})} (hT : IsMonoidalProduct qE T)
    {v : K ⟶ (fibre qE (NDelta.pt fun _ => ⦋2⦌) : SSet.{u})}
    {b c t : K ⟶ (deltaUnderlying 1 qE : SSet.{u})}
    (hb : ∀ {F}, IsAssociatedFunctor qE (NDelta.cellEdge (fun _ => ⦋2⦌) fun _ => (0 : Fin 2)) F →
      AreNaturallyEquivalent (v ≫ F) b)
    (hc : ∀ {F}, IsAssociatedFunctor qE (NDelta.cellEdge (fun _ => ⦋2⦌) fun _ => (1 : Fin 2)) F →
      AreNaturallyEquivalent (v ≫ F) c)
    (ht : ∀ {F}, IsAssociatedFunctor qE (NDelta.edgeOf (SimplexCategory.δ 1)) F →
      AreNaturallyEquivalent (v ≫ F) t) :
    AreNaturallyEquivalent (lift b c ≫ T) t := by
  obtain ⟨hq, F₀, F₁, D, G, hF₀, hF₁, hD, hG, -, hT⟩ := hT
  have := hq.isCoCartesianFibration.1
  have := quasicategory_fibre qE (NDelta.corolla 1)
  have := quasicategory_fibre qE (NDelta.pt fun _ : Fin 1 => ⦋2⦌)
  have := quasicategory_tensorObj (deltaUnderlying 1 qE : SSet.{u})
    (deltaUnderlying 1 qE : SSet.{u})
  have h : AreNaturallyEquivalent (lift b c) (v ≫ lift F₀ F₁) := by
    rw [comp_lift]
    exact ((hb hF₀).symm.lift_left c).trans ((hc hF₁).symm.lift _)
  have h' := (hG.comp_left v).comp_right D
  rw [Category.comp_id] at h'
  have h'' := (h.comp_right G).comp_right D
  simp only [Category.assoc] at h' h''
  exact (hT.symm.comp_left _).trans (h''.trans (h'.symm.trans (ht hD)))

/-- **The output of a square is a tensor product.**  For a family of squares over `[0]` the output
is the tensor product of the object and the kernel. -/
theorem areNaturallyEquivalent_output
    {T : (deltaUnderlying 1 qE : SSet.{u}) ⊗ (deltaUnderlying 1 qE : SSet.{u}) ⟶
      (deltaUnderlying 1 qE : SSet.{u})} (hT : IsMonoidalProduct qE T)
    (d : K ⟶ transformSquares qE)
    (hd : d ≫ transformSquares.output qE ≫ selfTensored.toBase qE =
      SSet.const (NDelta.pt fun _ => ⦋0⦌))
    {b k t : K ⟶ (deltaUnderlying 1 qE : SSet.{u})}
    (hb : b ≫ (deltaUnderlying 1 qE).ι =
      d ≫ transformSquares.inputs qE ≫ fst _ _ ≫ arrowEnd E 0)
    (hk : k ≫ (deltaUnderlying 1 qE).ι = d ≫ transformSquares.inputs qE ≫ snd _ _)
    (ht : t ≫ (deltaUnderlying 1 qE).ι =
      d ≫ transformSquares.output qE ≫ selfTensored.source qE) :
    AreNaturallyEquivalent (lift b k ≫ T) t := by
  have hq := hT.1.isCoCartesianFibration
  obtain ⟨M, hM⟩ : ∃ M, d ≫ pullback.snd _ _ = M := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, d ≫ pullback.fst _ _ ≫ (coCartesianArrows qE).ι = r := ⟨_, rfl⟩
  have hM₀ : M ≫ selfTensored.toBase (selfTensored.toBase qE) =
      SSet.const (NDelta.pt fun _ => ⦋0⦌) := by
    rw [← hd, ← hM, transformSquares.output, Category.assoc, Category.assoc]
    rfl
  have hv : (M ≫ selfTensored.source _ ≫ selfTensored.source qE) ≫ qE =
      SSet.const (NDelta.pt fun _ => ⦋2⦌) := by
    simp only [Category.assoc, selfTensored.source_comp]
    rw [reassoc_of% selfTensored.source_comp (p := selfTensored.toBase qE), reassoc_of% hM₀,
      SSet.const_comp]
    exact congrArg SSet.const (nerveEquiv.injective rfl)
  have hcond := d ≫= pullback.condition (f := (coCartesianArrows qE).ι ≫
      CartesianMonoidalCategory.lift (arrowEnd E 0) ((ihom (Δ[1] : SSet.{u})).map qE))
    (g := CartesianMonoidalCategory.lift
      (selfTensored.source (selfTensored.toBase qE) ≫ selfTensored.source qE)
      (selfTensored.toBase (selfTensored.toBase qE) ≫ NDelta.lastIntervalArrow))
  refine areNaturallyEquivalent_tensor_of_values hT
    (v := Subcomplex.lift _ (range_le_fibre qE _ _ hv)) (fun hF => ?_) (fun hF => ?_) fun hF => ?_
  · refine ExteriorProduct.areNaturallyEquivalent_of_edges hq hF
      (k := M ≫ selfTensored.source _ ≫ (selfTensored qE).ι)
      (z := NDelta.markedArrow.{u}.app _ (NDelta.pt fun _ => ⦋1⦌))
      ((ihomEdge_markedArrow _).trans
        (congrArg ComposableArrows.mk₁ ExteriorProduct.skipMarked_app_one)) ?_
      (fun y => selfTensored.isCoCartesianEdge_vertex _) (Subcomplex.lift_ι _ _) (hb.trans ?_)
    · rw [Category.assoc, Category.assoc, selfTensored.ι_map,
        reassoc_of% selfTensored.source_comp (p := selfTensored.toBase qE), reassoc_of% hM₀,
        SSet.const_comp, ← LanglandsTheory.RankOne.addMarked_app_pt]
      rfl
    · rw [transformSquares.inputs, lift_fst_assoc, Category.assoc, Category.assoc, map_arrowEnd,
        reassoc_of% hM]
      rfl
  · refine ExteriorProduct.areNaturallyEquivalent_of_edges hq hF (k := r)
      (z := NDelta.lastIntervalArrow.{u}.app _ (NDelta.pt fun _ => ⦋0⦌))
      (ihomEdge_lastIntervalArrow_pt 0) ?_ (fun y => ?_) ((Subcomplex.lift_ι _ _).trans ?_)
      (hk.trans ?_)
    · have := congrArg (· ≫ snd _ _) hcond
      simp only [Category.assoc, lift_snd, reassoc_of% hM, reassoc_of% hM₀, SSet.const_comp] at this
      rw [← this, ← hr, Category.assoc, Category.assoc]
    · rw [← hr]
      exact (vertex_mem_fullSubcomplex_iff _).1 ((d ≫ pullback.fst _ _).app _ y).2
    · have := congrArg (· ≫ fst _ _) hcond
      simp only [Category.assoc, lift_fst, reassoc_of% hM] at this
      rw [← this, ← hr, Category.assoc, Category.assoc]
    · rw [transformSquares.inputs, lift_snd, ← hr, Category.assoc, Category.assoc]
  · refine ExteriorProduct.areNaturallyEquivalent_of_edges hq hF
      (k := M ≫ (selfTensored _).ι ≫ (ihom (Δ[1] : SSet.{u})).map (selfTensored.source qE))
      (z := ((ihom (Δ[1] : SSet.{u})).map NDelta.addMarked).app _
        (NDelta.markedArrow.{u}.app _ (NDelta.pt fun _ => ⦋0⦌))) ?_ ?_ (fun y => ?_)
      ((Subcomplex.lift_ι _ _).trans ?_) (ht.trans ?_)
    · rw [ihomEdge_map_app]
      exact (congrArg _ (ihomEdge_markedArrow _)).trans ((InfinityCat.nerveMap_app_mk₁ _ _).trans
        (congrArg ComposableArrows.mk₁ addMarked_map_skipMarked_zero))
    · rw [Category.assoc, Category.assoc, ← Functor.map_comp, selfTensored.source_comp,
        Functor.map_comp, ← Category.assoc (selfTensored _).ι, selfTensored.ι_map, Category.assoc,
        reassoc_of% hM₀, SSet.const_comp]
      rfl
    · rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply, ihomEdge_map_app]
      exact selfTensored.isCoCartesianEdge_source hq (selfTensored.isCoCartesianEdge_vertex _)
    · rw [Category.assoc, Category.assoc, map_arrowEnd]
      rfl
    · rw [transformSquares.output, Category.assoc, reassoc_of% hM, Category.assoc, Category.assoc,
        map_arrowEnd]
      rfl

end FurtherTheory.IntegralTransform
