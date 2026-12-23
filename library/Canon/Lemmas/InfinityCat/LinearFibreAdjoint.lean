import Canon.InfinityCat.LeftTensored
import Canon.InfinityCat.PrL
import Canon.Lemmas.InfinityCat.AdjunctionTransport
import Canon.Lemmas.InfinityCat.CoCartesianTransformationUnique
import Canon.Lemmas.IntegralTransform.BaseChange.Product

/-!
# Adjoints of a linear functor on all fibres

By Segal's condition the fibre over `[n]` of a tensored infinity-category is the product of the
underlying infinity-category and of the fibre of the monoidal infinity-category, compatibly with
linear functors.  So an adjoint of the underlying functor of a linear functor gives adjoints of
its functors of fibres over every `[n]`.

## Main results

* `InfinityCat.IsLinearFunctor.areNaturallyEquivalent_segal`: compatibility with Segal's
  equivalences.
* `InfinityCat.IsLinearFunctor.exists_fibre_rightAdjoint`: right adjoints on all fibres.
* `InfinityCat.IsLinearFunctor.exists_fibre_leftAdjoint`: left adjoints on all fibres.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

open TwoCells

attribute [local instance] TwoCells.homCategoryQCat

/-- The fibre of an inner fibration, as a quasicategory. -/
noncomputable abbrev fibreQCatAt {X S : SSet.{u}} (q : X ⟶ S) [InnerFibration q]
    (s : S _⦋0⦌) : SSet.QCat.{u} :=
  ⟨(fibre q s : SSet.{u}), quasicategory_fibre q s⟩

variable {A M N : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {r' : N ⟶ A} {F : M ⟶ N}
  [InnerFibration p] [InnerFibration (r ≫ p)] [InnerFibration (r' ≫ p)]

/-- A linear functor as a functor of the fibres over `[n]`. -/
noncomputable abbrev IsLinearFunctor.fibreFunctor (hF : IsLinearFunctor p r r' F) (n : ℕ) :
    fibreQCatAt (r ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋n⦌) ⟶
      fibreQCatAt (r' ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋n⦌) :=
  ObjectProperty.homMk (fibreMap F (by rw [← Category.assoc, hF.1]) _)

omit [InnerFibration p] [InnerFibration (r ≫ p)] in
/-- Segal's condition as an equivalence with the product that keeps the marked entry first. -/
theorem IsLeftTensored.exists_segal_swap (h : IsLeftTensored p r) (n : ℕ) :
    ∃ T : (fibre (r ≫ p) (NDelta.pt fun _ => ⦋n⦌) : SSet.{u}) ⟶ tensoredUnderlying p r,
      IsAssociatedFunctor (r ≫ p) (NDelta.lastVertexEdge n) T ∧
        IsEquivalence (lift T (fibreMap r rfl (NDelta.pt fun _ : Fin 1 => ⦋n⦌))) := by
  obtain ⟨T, hT, heq⟩ := h.segal n
  refine ⟨T, hT, ?_⟩
  have := heq.2.1
  have e := heq.comp (isEquivalence_of_isIso (β_ (fibre p (NDelta.pt fun _ : Fin 1 => ⦋n⦌) :
    SSet.{u}) (tensoredUnderlying p r : SSet.{u})).hom)
  simpa using e

/-- The pairs of an associated functor along the last vertex and of the map to `A` commute with
a linear functor. -/
theorem IsLinearFunctor.areNaturallyEquivalent_segal (hN : IsLeftTensored p r')
    (hF : IsLinearFunctor p r r' F) (n : ℕ)
    {T : (fibre (r ≫ p) (NDelta.pt fun _ => ⦋n⦌) : SSet.{u}) ⟶ tensoredUnderlying p r}
    (hT : IsAssociatedFunctor (r ≫ p) (NDelta.lastVertexEdge n) T)
    {T' : (fibre (r' ≫ p) (NDelta.pt fun _ => ⦋n⦌) : SSet.{u}) ⟶ tensoredUnderlying p r'}
    (hT' : IsAssociatedFunctor (r' ≫ p) (NDelta.lastVertexEdge n) T') :
    AreNaturallyEquivalent
      ((hF.fibreFunctor n).hom ≫ lift T' (fibreMap r' rfl (NDelta.pt fun _ : Fin 1 => ⦋n⦌)))
      (lift T (fibreMap r rfl (NDelta.pt fun _ : Fin 1 => ⦋n⦌)) ≫
        (timesMap (hF.fibreFunctor 0) (fibreQCatAt p (NDelta.pt fun _ => ⦋n⦌))).hom) := by
  have hFp : F ≫ r' ≫ p = r ≫ p := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ p) hF.1)
  obtain ⟨h, h₀, h₁, hh⟩ := hT.areNaturallyEquivalent_fibreMap hN.isCoCartesianFibration F
    hFp hF.2 hT'
  have hr : fibreMap F hFp _ ≫
      fibreMap r' rfl (NDelta.pt fun _ : Fin 1 => ⦋n⦌) = fibreMap r rfl _ := by
    rw [← cancel_mono (fibre p (NDelta.pt fun _ : Fin 1 => ⦋n⦌)).ι]
    simp only [Category.assoc, fibreMap, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc, hF.1]
  refine ⟨lift h (fst _ _ ≫ fibreMap r rfl _), ?_, ?_, fun k => ?_⟩
  · change ι₀ ≫ lift h _ = fibreMap F hFp _ ≫ lift T' (fibreMap r' rfl _)
    exact (comp_lift _ _ _).trans
      ((congrArg₂ lift h₀ ((ι₀_fst_assoc _ _).trans hr.symm)).trans (comp_lift _ _ _).symm)
  · change ι₁ ≫ lift h _ = lift T (fibreMap r rfl _) ≫ fibreMap F hFp _ ▷ _
    exact (comp_lift _ _ _).trans
      ((congrArg₂ lift h₁ (ι₁_fst_assoc _ _)).trans (lift_whiskerRight _ _ _).symm)
  · refine IsInvertibleEdge.of_prod ?_ ?_
    · refine isInvertibleEdge_of_edge_eq (f := Edge.mk' _) ?_ (hh k)
      change _ = (fst (tensoredUnderlying p r' : SSet.{u})
        (fibre p (NDelta.pt fun _ : Fin 1 => ⦋n⦌) : SSet.{u})).app _ (yonedaEquiv _)
      exact (congrArg SSet.yonedaEquiv ((congrArg (_ ≫ ·) (lift_fst h _).symm).trans
        (Category.assoc _ _ _).symm)).trans (SSet.yonedaEquiv_comp _ _)
    · refine isInvertibleEdge_of_edge_eq ?_ (isInvertibleEdge_id ((fibreMap r rfl _).app _ k))
      change _ = (snd (tensoredUnderlying p r' : SSet.{u})
        (fibre p (NDelta.pt fun _ : Fin 1 => ⦋n⦌) : SSet.{u})).app _ (yonedaEquiv _)
      exact ((component_fst_comp (fibreMap r rfl (NDelta.pt fun _ : Fin 1 => ⦋n⦌)) k).symm.trans
        (congrArg SSet.yonedaEquiv
        ((congrArg (_ ≫ ·) (lift_snd h _).symm).trans (Category.assoc _ _ _).symm))).trans
          (SSet.yonedaEquiv_comp _ _)

/-- Under Segal's equivalences the functor of fibres over `[n]` of a linear functor is the product
of the underlying functor and the identity. -/
theorem IsLinearFunctor.exists_segal_square (hM : IsLeftTensored p r)
    (hN : IsLeftTensored p r') (hF : IsLinearFunctor p r r' F) (n : ℕ) :
    ∃ (ΦM : fibreQCatAt (r ≫ p) (NDelta.pt fun _ => ⦋n⦌) ⟶
        timesQCat (fibreQCatAt (r ≫ p) (NDelta.pt fun _ => ⦋0⦌))
          (fibreQCatAt p (NDelta.pt fun _ => ⦋n⦌)))
      (ΦN : fibreQCatAt (r' ≫ p) (NDelta.pt fun _ => ⦋n⦌) ⟶
        timesQCat (fibreQCatAt (r' ≫ p) (NDelta.pt fun _ => ⦋0⦌))
          (fibreQCatAt p (NDelta.pt fun _ => ⦋n⦌))),
      IsEquivalence ΦM.hom ∧ IsEquivalence ΦN.hom ∧
        AreNaturallyEquivalent ((hF.fibreFunctor n).hom ≫ ΦN.hom)
          (ΦM.hom ≫
            (timesMap (hF.fibreFunctor 0) (fibreQCatAt p (NDelta.pt fun _ => ⦋n⦌))).hom) := by
  obtain ⟨T, hT, hTe⟩ := hM.exists_segal_swap n
  obtain ⟨T', hT', hTe'⟩ := hN.exists_segal_swap n
  exact ⟨ObjectProperty.homMk (lift T (fibreMap r rfl _)),
    ObjectProperty.homMk (lift T' (fibreMap r' rfl _)), hTe, hTe',
    hF.areNaturallyEquivalent_segal hN n hT hT'⟩

/-- A right adjoint of the underlying functor gives right adjoints on all fibres. -/
theorem IsLinearFunctor.exists_fibre_rightAdjoint (hM : IsLeftTensored p r)
    (hN : IsLeftTensored p r') (hF : IsLinearFunctor p r r' F)
    {G : fibreQCatAt (r' ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋0⦌) ⟶
      fibreQCatAt (r ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋0⦌)}
    (adj : InfinityCat.Adjunction (hF.fibreFunctor 0) G) (n : ℕ) :
    ∃ Gn, Nonempty (InfinityCat.Adjunction (hF.fibreFunctor n) Gn) := by
  obtain ⟨ΦM, ΦN, hM', hN', e⟩ := hF.exists_segal_square hM hN n
  obtain ⟨a⟩ := (Adjunction.nonempty_iff_bicategory _ _).1 ⟨adj⟩
  obtain ⟨a', -⟩ := exists_timesAdjunction a (fibreQCatAt p (NDelta.pt fun _ => ⦋n⦌))
  obtain ⟨b⟩ := (Adjunction.nonempty_iff_bicategory _ _).2 ⟨a'⟩
  exact exists_rightAdjoint_of_equivalence _ b hM' hN' e

/-- A left adjoint of the underlying functor gives left adjoints on all fibres. -/
theorem IsLinearFunctor.exists_fibre_leftAdjoint (hM : IsLeftTensored p r)
    (hN : IsLeftTensored p r') (hF : IsLinearFunctor p r r' F)
    {L : fibreQCatAt (r' ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋0⦌) ⟶
      fibreQCatAt (r ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋0⦌)}
    (adj : InfinityCat.Adjunction L (hF.fibreFunctor 0)) (n : ℕ) :
    ∃ Ln, Nonempty (InfinityCat.Adjunction Ln (hF.fibreFunctor n)) := by
  obtain ⟨ΦM, ΦN, hM', hN', e⟩ := hF.exists_segal_square hM hN n
  obtain ⟨a⟩ := (Adjunction.nonempty_iff_bicategory _ _).1 ⟨adj⟩
  obtain ⟨a', -⟩ := exists_timesAdjunction a (fibreQCatAt p (NDelta.pt fun _ => ⦋n⦌))
  obtain ⟨b⟩ := (Adjunction.nonempty_iff_bicategory _ _).2 ⟨a'⟩
  exact exists_leftAdjoint_of_equivalence _ b hM' hN' e

end InfinityCat
