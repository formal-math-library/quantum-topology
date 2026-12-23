import Canon.InfinityCat.MonoidalTensor
import Canon.Lemmas.FurtherTheory.ExteriorProduct.Squares

/-!
# The tensor product of the two entries of a square

Let `q : E ⟶ N(Δᵒᵖ)` be a monoidal infinity-category.  A coCartesian square of families of `E`
whose last corner lies over `[0]` has a top family over `[2]`, with the two other corners as its
entries; so the transport of the top family along the first and the last vertex of `[2]` is the
tensor product of these corners.

## Main results

* `FurtherTheory.ExteriorProduct.areNaturallyEquivalent_tensor`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat

namespace FurtherTheory.ExteriorProduct

/-- The first two vertices of `[2]` are the first interval. -/
theorem skipMarked_app_one :
    (DeltaN.skipMarked.{u}.app (DeltaN.of.{u} fun _ : Fin 1 => ⦋1⦌)).op =
      (DeltaN.cellHom.{u} (fun _ : Fin 1 => ⦋2⦌) fun _ => 0).op := by
  refine congrArg Quiver.Hom.op (funext fun k => ?_)
  ext i : 3
  fin_cases i <;> rfl

/-- The last two vertices of `[2]` are the last interval. -/
theorem addMarked_map_skipMarkedFirst_zero :
    (DeltaN.addMarked.{u}.map (DeltaN.skipMarkedFirst.{u}.app
      (DeltaN.of.{u} fun _ : Fin 1 => ⦋0⦌))).op =
      (DeltaN.cellHom.{u} (fun _ : Fin 1 => ⦋2⦌) fun _ => 1).op := by
  refine congrArg Quiver.Hom.op (funext fun k => ?_)
  ext i : 3
  fin_cases i
  · exact SimplexCategory.addTop_map_apply_castSucc _ (Fin.last 0)
  · exact SimplexCategory.addTop_map_apply_last _

variable {E K : SSet.{u}} {q : E ⟶ NDelta.{u} 1}

/-- A family of coCartesian edges over one edge computes the functors associated to it. -/
theorem areNaturallyEquivalent_of_edges (hq : IsCoCartesianFibration q) {s t : (NDelta.{u} 1) _⦋0⦌}
    {e : Edge s t} {F : (fibre q s : SSet.{u}) ⟶ fibre q t} (hF : IsAssociatedFunctor q e F)
    {k : K ⟶ (ihom (Δ[1] : SSet.{u})).obj E}
    {z : ((ihom (Δ[1] : SSet.{u})).obj (NDelta.{u} 1)) _⦋0⦌} (hz : ihomEdge z = e.edge)
    (hk : k ≫ (ihom (Δ[1] : SSet.{u})).map q = SSet.const z)
    (hc : ∀ y : K _⦋0⦌, IsCoCartesianEdge q (ihomEdge (k.app _ y)))
    {a : K ⟶ (fibre q s : SSet.{u})} {b : K ⟶ (fibre q t : SSet.{u})}
    (ha : a ≫ (fibre q s).ι = k ≫ arrowEnd E 0) (hb : b ≫ (fibre q t).ι = k ≫ arrowEnd E 1) :
    AreNaturallyEquivalent (a ≫ F) b := by
  obtain ⟨H, hH, h₀, h₁⟩ := exists_transformation k hk hc
  exact hF.areNaturallyEquivalent_comp_of_transformation hq (hz ▸ hH) (h₀.trans ha.symm)
    (h₁.trans hb.symm)

/-- **The top of a square over `[0]` has the two other corners as its entries**: its transport
along the first and the last vertex of `[2]` is their tensor product. -/
theorem areNaturallyEquivalent_tensor
    {T : (deltaUnderlying 1 q : SSet.{u}) ⊗ (deltaUnderlying 1 q : SSet.{u}) ⟶
      (deltaUnderlying 1 q : SSet.{u})} (hT : IsMonoidalProduct q T)
    {t : K ⟶ (rightSelfTensored (selfTensored.toBase q) : SSet.{u})}
    (ht : t ≫ rightSelfTensored.toBase (selfTensored.toBase q) =
      SSet.const (NDelta.pt fun _ => ⦋0⦌))
    {k : K ⟶ (ihom (Δ[1] : SSet.{u})).obj E}
    {z : ((ihom (Δ[1] : SSet.{u})).obj (NDelta.{u} 1)) _⦋0⦌}
    (hz : ihomEdge z = (NDelta.edgeOf (SimplexCategory.δ (1 : Fin 3))).edge)
    (hk : k ≫ (ihom (Δ[1] : SSet.{u})).map q = SSet.const z)
    (hkc : ∀ y : K _⦋0⦌, IsCoCartesianEdge q (ihomEdge (k.app _ y)))
    (hk₀ : k ≫ arrowEnd E 0 = t ≫ rightSelfTensored.source _ ≫ selfTensored.source q)
    {b c P : K ⟶ (deltaUnderlying 1 q : SSet.{u})}
    (hb : b ≫ (deltaUnderlying 1 q).ι = t ≫ rightSelfTensored.source _ ≫ selfTensored.toOperad q)
    (hc : c ≫ (deltaUnderlying 1 q).ι = t ≫ rightSelfTensored.toOperad _ ≫ selfTensored.source q)
    (hP : P ≫ (deltaUnderlying 1 q).ι = k ≫ arrowEnd E 1) :
    AreNaturallyEquivalent (CartesianMonoidalCategory.lift b c ≫ T) P := by
  obtain ⟨hq, F₀, F₁, D, G, hF₀, hF₁, hD, hG, -, hT⟩ := hT
  have hf := hq.isCoCartesianFibration
  have := hf.1
  have := quasicategory_fibre q (NDelta.corolla 1)
  have := quasicategory_fibre q (NDelta.pt fun _ : Fin 1 => ⦋2⦌)
  have := quasicategory_tensorObj (deltaUnderlying 1 q : SSet.{u}) (deltaUnderlying 1 q : SSet.{u})
  have hsrc : (t ≫ rightSelfTensored.source _ ≫ selfTensored.source q) ≫ q =
      SSet.const (NDelta.pt fun _ => ⦋2⦌) := by
    simp only [Category.assoc, selfTensored.source_comp]
    rw [← Category.assoc (rightSelfTensored.source _), rightSelfTensored.source_comp,
      Category.assoc, reassoc_of% ht, SSet.const_comp]
    exact congrArg SSet.const (nerveEquiv.injective rfl)
  let v : K ⟶ fibre q (NDelta.pt fun _ => ⦋2⦌) := Subcomplex.lift _ (range_le_fibre q _ _ hsrc)
  have hv : v ≫ (fibre q _).ι = t ≫ rightSelfTensored.source _ ≫ selfTensored.source q :=
    Subcomplex.lift_ι _ _
  have e₀ : AreNaturallyEquivalent (v ≫ F₀) b := by
    refine areNaturallyEquivalent_of_edges hf hF₀
      (k := t ≫ rightSelfTensored.source _ ≫ (selfTensored q).ι)
      (z := NDelta.markedArrow.{u}.app _ (NDelta.pt fun _ => ⦋1⦌))
      ?_ ?_ (fun y => selfTensored.isCoCartesianEdge_vertex _) (hv.trans ?_) (hb.trans ?_)
    · exact (ihomEdge_markedArrow _).trans (congrArg ComposableArrows.mk₁ skipMarked_app_one)
    · simp only [Category.assoc, selfTensored.ι_map]
      rw [← Category.assoc (rightSelfTensored.source _), rightSelfTensored.source_comp,
        Category.assoc, reassoc_of% ht, SSet.const_comp]
      exact congrArg (fun x => SSet.const (NDelta.markedArrow.{u}.app _ x))
        (nerveEquiv.injective rfl)
    · simp only [Category.assoc, selfTensored.source]
    · simp only [Category.assoc, selfTensored.toOperad]
  have e₁ : AreNaturallyEquivalent (v ≫ F₁) c := by
    refine areNaturallyEquivalent_of_edges hf hF₁
      (k := t ≫ (rightSelfTensored _).ι ≫ (ihom (Δ[1] : SSet.{u})).map (selfTensored.source q))
      (z := ((ihom (Δ[1] : SSet.{u})).map NDelta.addMarked).app _
        (NDelta.markedFirstArrow.{u}.app _ (NDelta.pt fun _ => ⦋0⦌)))
      ?_ ?_ (fun y => ?_) (hv.trans ?_) (hc.trans ?_)
    · rw [ihomEdge_map_app]
      exact (congrArg _ (ihomEdge_markedFirstArrow _)).trans ((nerveMap_app_mk₁ _ _).trans
        (congrArg ComposableArrows.mk₁ addMarked_map_skipMarkedFirst_zero))
    · simp only [Category.assoc, ← Functor.map_comp, selfTensored.source_comp]
      rw [Functor.map_comp, ← Category.assoc (rightSelfTensored _).ι, rightSelfTensored.ι_map,
        Category.assoc, reassoc_of% ht, SSet.const_comp]
      rfl
    · simp only [NatTrans.comp_app_apply, ihomEdge_map_app]
      exact selfTensored.isCoCartesianEdge_source hf (rightSelfTensored.isCoCartesianEdge_vertex _)
    · simp only [Category.assoc, map_arrowEnd, rightSelfTensored.source]
    · simp only [Category.assoc, map_arrowEnd, rightSelfTensored.toOperad]
  have e₂ : AreNaturallyEquivalent (v ≫ D) P :=
    areNaturallyEquivalent_of_edges hf hD hz hk hkc (hv.trans hk₀.symm) hP
  have e₃ : AreNaturallyEquivalent (CartesianMonoidalCategory.lift b c)
      (v ≫ CartesianMonoidalCategory.lift F₀ F₁) := by
    rw [comp_lift]
    exact (e₀.symm.lift_left c).trans (e₁.symm.lift _)
  have e₄ := (e₃.comp_right G).comp_right D
  have e₅ := (hG.comp_left v).comp_right D
  rw [Category.comp_id] at e₅
  simp only [Category.assoc] at e₄ e₅
  exact (hT.symm.comp_left _).trans (e₄.trans (e₅.symm.trans e₂))

end FurtherTheory.ExteriorProduct
