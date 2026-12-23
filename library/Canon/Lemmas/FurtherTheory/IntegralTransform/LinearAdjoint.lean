import Canon.Lemmas.FurtherTheory.IntegralTransform.AdjointValues
import Canon.Lemmas.FurtherTheory.IntegralTransform.FinalArrows
import Canon.Lemmas.FurtherTheory.IntegralTransform.TensorFamily
import Canon.Lemmas.FurtherTheory.IntegralTransform.ValueInvariance
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.ExchangeAcrossEquivalences
import Canon.Lemmas.InfinityCat.RelativeAdjoint.FibreRestriction

/-!
# Values of a linear right adjoint

Let the monoidal functor `hC : C ⟶ E` induce `φ` on infinity-categories tensored over `A`, and let
`φ` have a right adjoint among linear functors.  The components of its counit at the objects of the
underlying infinity-category are values of a right adjoint of `hC`.

## Main results

* `isRightAdjointValue_counit`
* `isRightAdjointValue_counit_of_isInvertibleEdge`: the same along an invertible edge.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat leftModuleOfFunctor

namespace FurtherTheory.IntegralTransform

section

variable {C D : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C} (adj : InfinityCat.Adjunction F G)
  {C' D' : SSet.{u}} {F' : C' ⟶ D'} {a : C.obj ⟶ C'} {b : D.obj ⟶ D'} (w : F.hom ≫ b = a ≫ F')
  (d : D.obj _⦋0⦌)

/-- The image of a value of a right adjoint. -/
theorem base_mapSquare_counitObject :
    (overObjects.base F' _).app _ ((overObjects.mapSquare a b w rfl).app _ (adj.counitObject d)) =
      a.app _ (G.hom.app _ d) := by
  rw [InfinityCat.Adjunction.counitObject, ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp,
    Category.assoc, overObjects.comp_mapSquare_base, reassoc_of% overObjects.mk_base, const_comp,
    SSet.yonedaEquiv_const]

/-- The counit of the image of a value of a right adjoint. -/
theorem counitEdge_mapSquare_counitObject :
    counitEdge ((overObjects.mapSquare a b w rfl).app _ (adj.counitObject d)) =
      lift (SSet.const d) (𝟙 Δ[1]) ≫ adj.counit ≫ b := by
  rw [counitEdge, InfinityCat.Adjunction.counitObject, ← SSet.yonedaEquiv_comp,
    Equiv.symm_apply_apply, overObjects.homotopy_comp_mapSquare, overObjects.homotopy_mk,
    Category.assoc, lift_whiskerRight_assoc, const_comp,
    InfinityCat.const_app_vertex]

end

variable {A C E : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {qC : C ⟶ NDelta.{u} 1}
  {qE : E ⟶ NDelta.{u} 1} {g : A ⟶ C} {hC : C ⟶ E}

/-- **The counit of a linear adjunction gives values of a right adjoint.** -/
theorem isRightAdjointValue_counit (hp : IsDeltaMonoidal 1 p) (hqC : IsDeltaMonoidal 1 qC)
    (hqE : IsDeltaMonoidal 1 qE) (hg : IsMonoidalFunctor p qC g) (hh : IsMonoidalFunctor qC qE hC)
    {φ : leftModuleOfFunctor qC g ⟶ leftModuleOfFunctor qE (g ≫ hC)}
    (hφa : φ ≫ arrow qE (g ≫ hC) = arrow qC g ≫ (ihom (Δ[1] : SSet.{u})).map hC)
    {hM : Quasicategory (leftModuleOfFunctor qC g)}
    {hN : Quasicategory (leftModuleOfFunctor qE (g ≫ hC))}
    {R : leftModuleOfFunctor qE (g ≫ hC) ⟶ leftModuleOfFunctor qC g}
    {adj : InfinityCat.Adjunction (C := ⟨_, hM⟩) (D := ⟨_, hN⟩) (ObjectProperty.homMk φ)
      (ObjectProperty.homMk R)}
    (hadj : IsLinearAdjunction p (M := ⟨_, hM⟩) (N := ⟨_, hN⟩) (toAlgebra qC g)
      (toAlgebra qE (g ≫ hC)) adj)
    (n : (leftModuleOfFunctor qE (g ≫ hC)) _⦋0⦌)
    (hn : (toAlgebra qE (g ≫ hC) ≫ p).app _ n = NDelta.pt (fun _ => ⦋0⦌)) :
    IsRightAdjointValue hC hh.1 ((source qC g).app _ (R.app _ n))
      (SSet.yonedaEquiv (lift (SSet.const n) (𝟙 Δ[1]) ≫ adj.counit ≫ source qE (g ≫ hC))) := by
  obtain ⟨hφ, hR, hη, hε, ⟨σ, hσ, hσ'⟩, τ, hτ, hτ'⟩ := hadj
  have hA := hp.isCoCartesianFibration
  have hgE := isMonoidalFunctor_comp hg hh
  have := (hg.isCoCartesianFibration_module hA hqC.isCoCartesianFibration).1
  have := (hgE.isCoCartesianFibration_module hA hqE.isCoCartesianFibration).1
  have := quasicategory_nDelta_one.{u}
  have := hqC.isCoCartesianFibration.1
  have := hqE.isCoCartesianFibration.1
  let n₀ : (NDelta.{u} 1) _⦋0⦌ := NDelta.pt fun _ => ⦋0⦌
  have hM₀ : Quasicategory (fibre (toAlgebra qC g ≫ p) n₀ : SSet.{u}) := quasicategory_fibre _ _
  have hN₀ : Quasicategory (fibre (toAlgebra qE (g ≫ hC) ≫ p) n₀ : SSet.{u}) :=
    quasicategory_fibre _ _
  have hC₀ : Quasicategory (fibre qC (NDelta.corolla 1) : SSet.{u}) := quasicategory_fibre _ _
  have hE₀ : Quasicategory (deltaUnderlying 1 qE : SSet.{u}) := quasicategory_fibre _ _
  obtain ⟨adj', hadj'⟩ := exists_adjunction_fibreMap (qC := toAlgebra qC g ≫ p)
    (qD := toAlgebra qE (g ≫ hC) ≫ p)
    (by rw [← Category.assoc]; exact congrArg (· ≫ p) hφ.1)
    (by rw [← Category.assoc]; exact congrArg (· ≫ p) hR.1) adj
    (by rw [← Category.assoc, hη, Category.assoc]) (by rw [← Category.assoc, hε, Category.assoc])
    ⟨σ, by rw [← Category.assoc, hσ, Category.assoc], hσ'⟩
    ⟨τ, by rw [← Category.assoc, hτ, Category.assoc], hτ'⟩ n₀
  -- the marked sources identify the two maps of underlying infinity-categories
  have eC : IsEquivalence (marked (p := p) (qB := qC) hg.1) :=
    ModuleAlong.isEquivalence_fibreSource_zero hp hqC hg.1
  have eE : IsEquivalence (marked hgE.1) := ModuleAlong.isEquivalence_fibreSource_zero hp hqE hgE.1
  have w : hφ.underlying ≫ marked hgE.1 = marked hg.1 ≫ fibreMap hC hh.1 (NDelta.corolla 1) := by
    have h₁ : hφ.underlying ≫ (tensoredUnderlying p (toAlgebra qE (g ≫ hC))).ι =
      (tensoredUnderlying p (toAlgebra qC g)).ι ≫ φ := rfl
    have h₂ : fibreMap hC hh.1 (NDelta.corolla 1) ≫ (deltaUnderlying 1 qE).ι =
      (fibre qC (NDelta.corolla 1)).ι ≫ hC := Subcomplex.lift_ι _ _
    refine (cancel_mono (deltaUnderlying 1 qE).ι).1 ?_
    simp only [Category.assoc, marked_ι, h₂, reassoc_of% h₁, reassoc_of% marked_ι]
    rw [moduleMap_source hφa]
  obtain ⟨G, ⟨adjC⟩⟩ : ∃ G, Nonempty (InfinityCat.Adjunction (C := ⟨_, hC₀⟩) (D := ⟨_, hE₀⟩)
      (ObjectProperty.homMk (fibreMap hC hh.1 (NDelta.corolla 1))) G) := by
    obtain ⟨-, -, iC, hi₁, hi₂⟩ := id eC
    obtain ⟨-, -, iE, hj₁, hj₂⟩ := id eE
    refine exists_rightAdjoint_of_equivalence _ adj' (ΦC := ObjectProperty.homMk iC)
      (ΦD := ObjectProperty.homMk iE) ⟨hC₀, hM₀, _, hi₂.symm, hi₁.symm⟩
      ⟨hE₀, hN₀, _, hj₂.symm, hj₁.symm⟩ ?_
    have h := (hi₂.comp_right (fibreMap hC hh.1 (NDelta.corolla 1))).comp_right iE
    rw [Category.assoc iC, ← w, Category.id_comp] at h
    refine h.symm.trans ?_
    have h' := hj₁.comp_left (iC ≫ hφ.underlying)
    simp only [Category.assoc, Category.comp_id] at h' ⊢
    exact h'.symm
  let n' : (tensoredUnderlying p (toAlgebra qE (g ≫ hC)) : SSet.{u}) _⦋0⦌ :=
    ⟨n, (vertex_mem_fibre_iff _ _ _).2 hn⟩
  have hv := adj'.isStronglyFinal_mapSquare_counitObject_of_equivalences adjC
    (eA := ObjectProperty.homMk (marked hg.1)) (eB := ObjectProperty.homMk (marked hgE.1)) eC eE w
    n'
  have := quasicategory_overObjects (fibreMap hC hh.1 (NDelta.corolla 1))
    ((marked hgE.1).app _ n')
  refine (isRightAdjointValue_iff _ _).2 ⟨(marked hgE.1).app _ n', _,
    (isStronglyFinal_iff_isHomTerminal _).1 hv, ?_, ?_⟩
  · exact congrArg Subtype.val (base_mapSquare_counitObject adj' w n')
  · refine congrArg SSet.yonedaEquiv ((congrArg (· ≫ (deltaUnderlying 1 qE).ι)
      (counitEdge_mapSquare_counitObject adj' w n')).trans ?_)
    have h := congrArg (lift (SSet.const n') (𝟙 Δ[1]) ≫ · ≫ source qE (g ≫ hC)) hadj'
    simp only [Category.assoc, lift_whiskerRight_assoc, const_comp] at h ⊢
    rw [marked_ι]
    exact h

/-- **The counit along an invertible edge.**  The source of an invertible edge with the component
of the counit that follows the edge is a value at its end. -/
theorem isRightAdjointValue_counit_of_isInvertibleEdge (hp : IsDeltaMonoidal 1 p)
    (hqC : IsDeltaMonoidal 1 qC) (hqE : IsDeltaMonoidal 1 qE) (hg : IsMonoidalFunctor p qC g)
    (hh : IsMonoidalFunctor qC qE hC)
    {φ : leftModuleOfFunctor qC g ⟶ leftModuleOfFunctor qE (g ≫ hC)}
    (hφa : φ ≫ arrow qE (g ≫ hC) = arrow qC g ≫ (ihom (Δ[1] : SSet.{u})).map hC)
    {hM : Quasicategory (leftModuleOfFunctor qC g)}
    {hN : Quasicategory (leftModuleOfFunctor qE (g ≫ hC))}
    {R : leftModuleOfFunctor qE (g ≫ hC) ⟶ leftModuleOfFunctor qC g}
    {adj : InfinityCat.Adjunction (C := ⟨_, hM⟩) (D := ⟨_, hN⟩) (ObjectProperty.homMk φ)
      (ObjectProperty.homMk R)}
    (hadj : IsLinearAdjunction p (M := ⟨_, hM⟩) (N := ⟨_, hN⟩) (toAlgebra qC g)
      (toAlgebra qE (g ≫ hC)) adj)
    (H : Δ[1] ⟶ leftModuleOfFunctor qE (g ≫ hC)) {a : A _⦋0⦌}
    (hH : H ≫ toAlgebra qE (g ≫ hC) = SSet.const a) (ha : p.app _ a = NDelta.pt fun _ => ⦋0⦌)
    (hHi : IsInvertibleEdge (Edge.mk' (SSet.yonedaEquiv H))) :
    IsRightAdjointValue hC hh.1
      ((source qC g).app _ (R.app _ (H.app _ (stdSimplex.obj₀Equiv.symm 0))))
      (SSet.yonedaEquiv (lift H (𝟙 Δ[1]) ≫ adj.counit ≫ source qE (g ≫ hC))) := by
  have := quasicategory_nDelta_one.{u}
  have := hqE.isCoCartesianFibration.1
  have := hqC.isCoCartesianFibration.1
  have hgE := isMonoidalFunctor_comp hg hh
  have hR : R ≫ toAlgebra qC g = toAlgebra qE (g ≫ hC) := hadj.2.1.1
  have hκ : adj.counit ≫ toAlgebra qE (g ≫ hC) = fst _ _ ≫ toAlgebra qE (g ≫ hC) := hadj.2.2.2.1
  have hκ₀ : ι₀ ≫ adj.counit = R ≫ φ := adj.ι₀_counit
  have hκ₁ : ι₁ ≫ adj.counit = 𝟙 _ := adj.ι₁_counit
  have hpt : (p ≫ NDelta.addMarked.{u}).app (op ⦋0⦌) a = NDelta.corolla 1 := by
    rw [NatTrans.comp_app_apply, ha, LanglandsTheory.RankOne.addMarked_app_pt]
    rfl
  let n := H.app _ (stdSimplex.obj₀Equiv.symm 1)
  have hn : (toAlgebra qE (g ≫ hC) ≫ p).app _ n = NDelta.pt (fun _ => ⦋0⦌) := by
    rw [← ha, ← SSet.const_app_vertex (Z := (Δ[1] : SSet.{u})) a (stdSimplex.obj₀Equiv.symm 1),
      ← hH]
    rfl
  refine isRightAdjointValue_of_square
    (isRightAdjointValue_counit hp hqC hqE hg hh hφa hadj n hn) (H ≫ R ≫ source qC g)
    (lift (supSquare ≫ H) (snd _ _) ≫ adj.counit ≫ source qE (g ≫ hC))
    ((source qE (g ≫ hC)).app _ n) ?_ ?_ ?_ ?_ rfl rfl ?_ ?_ ?_
  · rw [Category.assoc, Category.assoc, ModuleAlong.source_comp hg.1, Category.assoc,
      reassoc_of% hR, reassoc_of% hH, const_comp, hpt]
  · rw [Category.assoc, Category.assoc, ModuleAlong.source_comp hgE.1, Category.assoc,
      reassoc_of% hκ, lift_fst_assoc, Category.assoc, reassoc_of% hH, const_comp, comp_const, hpt]
  · have h : lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
        lift (supSquare ≫ H) (snd _ _) = H ≫ ι₀ := by
      rw [comp_lift, reassoc_of% lift_const_zero_supSquare, lift_snd, ι₀, comp_lift, comp_const,
        Category.comp_id, Category.id_comp]
    rw [reassoc_of% h, reassoc_of% hκ₀, moduleMap_source hφa]
    simp only [Category.assoc]
  · have h : lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫
        lift (supSquare ≫ H) (snd _ _) = SSet.const n ≫ ι₁ := by
      rw [comp_lift, reassoc_of% lift_const_one_supSquare, lift_snd, ι₁, comp_lift, comp_const,
        Category.comp_id, const_comp]
    rw [reassoc_of% h, reassoc_of% hκ₁, const_comp]
  · rw [Equiv.symm_apply_apply, comp_lift_assoc, reassoc_of% lift_zero_const_supSquare, lift_snd,
      Category.id_comp]
  · rw [Equiv.symm_apply_apply, comp_lift_assoc, reassoc_of% lift_one_const_supSquare, lift_snd,
      const_comp]
  · exact isInvertibleEdge_of_edge_eq (by
      rw [Edge.map_edge, Edge.mk'_edge, Edge.mk'_edge, ← SSet.yonedaEquiv_comp])
      (hHi.map (R ≫ source qC g))

end FurtherTheory.IntegralTransform
