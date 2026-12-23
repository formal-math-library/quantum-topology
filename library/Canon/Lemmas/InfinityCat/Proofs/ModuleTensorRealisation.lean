import Canon.InfinityCat.TensorColimits
import Canon.Lemmas.InfinityCat.BarCorolla
import Canon.Lemmas.InfinityCat.ColimitIso
import Canon.Lemmas.InfinityCat.CutBaseChange
import Canon.Lemmas.InfinityCat.Proofs.ColimitFibreTransport

/-!
# Relative tensor products from colimit cones relative to the fibration

Let `X` be an object of `Mod_A(C)^⊗` over `⟨2⟩`.  If the bar construction of its pair of modules
is the restriction along a cofinal functor of a diagram with a colimit cone relative to `q`,
whose apex is over `⟨1⟩` and whose legs are active, then the apex is the relative tensor product
of the pair: the cone moves along coCartesian edges to the fibre over `⟨1⟩` and stays a colimit
cone there (compare Lurie, *Higher algebra*, Theorem 4.5.2.1).

## Main results

* `InfinityCat.exists_isRelativeTensorProduct_of_isColimitOver`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat.NerveCone

noncomputable section

namespace InfinityCat

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}} {A : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌}

/-- The active morphisms into the bar construction go, under the cut functor, to the arrows to
the apex of a cone with active legs over the same diagram. -/
theorem whiskerRight_barToCorolla_cut {K : Type u} [Category.{0} K] (w : (DeltaN.{u} 1)ᵒᵖ ⥤ K)
    (γ : Join K (Fin 1) ⥤ FinPtd.{u}) (hγ : γ.obj (.right 0) = FinPtd.of 1)
    (hactive : ∀ Δ i, γ.map (Join.edge (w.obj Δ) 0) i ≠ none)
    (hsrc : barShape ⋙ DeltaN.cut.{u} 1 = (w ⋙ Join.inclLeft K (Fin 1)) ⋙ γ) :
    leftHomotopy (Functor.whiskerRight barToCorolla.{u} (DeltaN.cut.{u} 1)) =
      leftHomotopy (Functor.whiskerLeft (w ⋙ Join.inclLeft K (Fin 1))
        (Functor.whiskerRight (toPosition K 0) γ)) := by
  have hobj : (DeltaN.cut.{u} 1).obj (op (DeltaN.corolla.{u} 1)) = γ.obj (.right 0) :=
    (congrArg FinPtd.of (DeltaN.numCells_corolla.{u} 1)).trans hγ.symm
  refine leftHomotopy_congr (hsrc.trans rfl) ?_ fun Δ ↦ ?_
  · have key : ∀ {a b : FinPtd.{u}}, a = b → HEq (𝟙 a) (𝟙 b) := by rintro a b rfl; rfl
    refine CategoryTheory.Functor.hext (fun _ ↦ hobj) fun _ _ _ ↦ ?_
    change HEq ((DeltaN.cut.{u} 1).map (𝟙 _)) (γ.map _)
    exact (heq_of_eq ((DeltaN.cut.{u} 1).map_id _)).trans ((key hobj).trans
      (heq_of_eq ((congrArg γ.map (ULift.down_injective (Subsingleton.elim _ _))).trans
        (γ.map_id _)).symm))
  exact heq_of_ne_none _ _ (congrArg (fun Φ ↦ Φ.obj Δ) hsrc) hobj
    (DeltaN.numCells_corolla.{u} 1)
    (fun i ↦ DeltaN.cut_map_ne_none_of_isActive (fun _ ↦ isActiveMap_barActive _) i)
    (hactive Δ)

/-- **A colimit cone over `q` on a cofinal refinement of the bar construction has the relative
tensor product as apex**, and so every object with an invertible edge from the apex is one. -/
theorem exists_isRelativeTensorProduct_of_isColimitOver [IsSymmetricMonoidal q]
    (hq : HasColimitsOfShape (NDelta.{u} 1) (fibre q (NFin.pt 1) : SSet.{u}))
    (X : (fibre (commutativeModulesOver.proj q A) (NFin.pt 2) : SSet.{u}) _⦋0⦌)
    {K : Type u} [Category.{0} K] (w : (DeltaN.{u} 1)ᵒᵖ ⥤ K) (hw : IsCofinal (nerveMap w))
    (γ : Join K (Fin 1) ⥤ FinPtd.{u}) (hγ : γ.obj (.right 0) = FinPtd.of 1)
    (hactive : ∀ Δ i, γ.map (Join.edge (w.obj Δ) 0) i ≠ none)
    (Fc : nerve (Join K (Fin 1)) ⟶ C) (hFq : Fc ≫ q = nerveMap γ) (hcol : IsColimitOver q Fc)
    (hbar : nerveMap w ≫ nerveMap (Join.inclLeft K (Fin 1)) ≫ Fc =
      NDelta.bar ≫ bimodulePair q A X ≫ Limits.pullback.snd (NDelta.cut.{u} 1) q)
    (x y : (fibre q (NFin.pt 1) : SSet.{u}) _⦋0⦌) (hx : x.1 = Fc.app _ (rightVertex K 0 0))
    (v : Edge x y) (hv : IsInvertibleEdge v) :
    ∃ z, IsRelativeTensorProduct (Limits.pullback.fst (NDelta.cut.{u} 1) q)
        (bimodulePair q A X) z ∧
      (Limits.pullback.snd (NDelta.cut.{u} 1) q).app _ z.1 = y.1 := by
  obtain ⟨H, c, hHq, hH₀, hH, hcy, hc⟩ := exists_colimitCocone_of_isColimitOver
    IsSymmetricMonoidal.isCoCartesianFibration γ (congrArg nerveEquiv.symm hγ) hq w
    ((Export.isCofinal_iff_o _).1 hw) Fc hFq hcol x y hx v hv
  have sq : IsPullback (Limits.pullback.snd (NDelta.cut.{u} 1) q)
      (Limits.pullback.fst (NDelta.cut.{u} 1) q) q (NDelta.cut.{u} 1) :=
    (IsPullback.of_hasPullback _ _).flip
  obtain ⟨e, heι⟩ := exists_deltaUnderlying_iso_of_isPullback_cut sq
  have heι' : e.inv ≫ (deltaUnderlying 1 (Limits.pullback.fst (NDelta.cut.{u} 1) q)).ι ≫
      Limits.pullback.snd (NDelta.cut.{u} 1) q = (fibre q (NFin.pt 1)).ι := by
    rw [← heι, Iso.inv_hom_id_assoc]
  let W : (DeltaN.{u} 1)ᵒᵖ ⥤ Join K (Fin 1) := w ⋙ Join.inclLeft K (Fin 1)
  let B₀ : Δ[1] ⊗ NDelta.{u} 1 ⟶ NDelta.{u} 1 := leftHomotopy barToCorolla
  let G₀ : Δ[1] ⊗ NDelta.{u} 1 ⟶ C := Δ[1] ◁ nerveMap W ≫ H
  have hsrc : barShape ⋙ DeltaN.cut.{u} 1 = W ⋙ γ := by
    refine nerveMap_injective ?_
    refine Eq.trans ?_ (congrArg (fun φ ↦ nerveMap w ≫ nerveMap (Join.inclLeft K (Fin 1)) ≫ φ) hFq)
    rw [reassoc_of% hbar]
    refine Eq.trans ?_ ((congrArg (fun φ ↦ NDelta.bar ≫ bimodulePair q A X ≫ φ)
      (Limits.pullback.condition (f := NDelta.cut.{u} 1) (g := q))))
    rw [reassoc_of% (bar_bimodulePair_fst X)]
    rfl
  have hBG : B₀ ≫ NDelta.cut 1 = G₀ ≫ q := by
    refine Eq.trans ?_ (Eq.symm ((Category.assoc _ _ _).trans
      ((congrArg (Δ[1] ◁ nerveMap W ≫ ·) hHq).trans (whiskerLeft_comp_leftHomotopy W _))))
    refine Eq.trans ?_ (whiskerRight_barToCorolla_cut w γ hγ hactive hsrc)
    exact (Category.assoc _ _ _).trans (congrArg (lift (snd _ _) (fst _ _) ≫ ·)
      (nerveHomotopy_comp_nerveMap_eq_whiskerRight barToCorolla (DeltaN.cut.{u} 1)))
  let G : NDelta.{u} 1 ⊗ Δ[1] ⟶ Limits.pullback (NDelta.cut.{u} 1) q :=
    lift (snd _ _) (fst _ _) ≫ Limits.pullback.lift B₀ G₀ hBG
  have hGfst : G ≫ Limits.pullback.fst (NDelta.cut.{u} 1) q = lift (snd _ _) (fst _ _) ≫ B₀ :=
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Limits.pullback.lift_fst _ _ _))
  have hGsnd : G ≫ Limits.pullback.snd (NDelta.cut.{u} 1) q = lift (snd _ _) (fst _ _) ≫ G₀ :=
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Limits.pullback.lift_snd _ _ _))
  refine ⟨e.inv.app _ y, ⟨isDeltaMonoidal_of_isPullback_cut sq inferInstance,
    isDeltaAlg_bimodulePair_of_pullback X, (ι₀ ≫ c) ≫ e.inv, G, c ≫ e.inv, ?_, ?_, ?_,
    (Category.assoc _ _ _).symm, hcy.comp_iso e.symm⟩,
    congrArg (fun ψ ↦ ψ.app (op ⦋0⦌) y) heι'⟩
  · intro k
    obtain ⟨Δ, rfl⟩ := nerveEquiv.symm.surjective k
    refine ⟨IsCoCartesianEdge.of_isPullback sq ?_, ?_⟩
    · rw [← SSet.yonedaEquiv_comp, Category.assoc, hGsnd, comp_lift_assoc, lift_snd, lift_fst]
      exact hH ((nerveMap W).app _ (nerveEquiv.symm Δ))
    · rw [← SSet.yonedaEquiv_comp, Category.assoc, hGfst, comp_lift_assoc, lift_snd, lift_fst]
      exact Eq.mpr (congrArg NDelta.IsActiveEdge (component_leftHomotopy barToCorolla Δ))
        (fun _ ↦ isActiveMap_barActive _)
  · apply Limits.pullback.hom_ext
    · refine ((Category.assoc _ _ _).trans (congrArg (ι₀ ≫ ·) hGfst)).trans ?_
      exact (atEnd_zero_leftHomotopy barToCorolla).trans (bar_bimodulePair_fst X).symm
    · refine ((Category.assoc _ _ _).trans (congrArg (ι₀ ≫ ·) hGsnd)).trans
        (Eq.trans ?_ hbar)
      exact (atEnd_whiskerLeft 0 (nerveMap W) H).trans (congrArg (nerveMap W ≫ ·) hH₀)
  · apply Limits.pullback.hom_ext
    · refine ((Category.assoc _ _ _).trans (congrArg (ι₁ ≫ ·) hGfst)).trans (Eq.trans ?_
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (fibre_ι_comp _ _)).trans
          (comp_const _ _))).symm)
      exact (atEnd_one_leftHomotopy barToCorolla).trans (nerveMap_const _)
    · refine ((Category.assoc _ _ _).trans (congrArg (ι₁ ≫ ·) hGsnd)).trans (Eq.trans ?_
        ((Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
          ((congrArg (fun φ ↦ ι₀ ≫ c ≫ φ) heι').trans hc)))).symm)
      exact atEnd_whiskerLeft 1 (nerveMap W) H

end InfinityCat
