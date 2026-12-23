import Canon.LanglandsStatement.TwistedCohomology
import Canon.Lemmas.DerivedGeometry.QCohSymmetricMonoidal
import Canon.Lemmas.InfinityCat.FoldTransport

/-!
# Tensor products with a sheaf

The functors `F ↦ Q F ⊗ x` are unique up to natural equivalence, compose associatively, are
neutral at the structure sheaf and commute with pullback along maps of prestacks.

## Main results

* `LanglandsStatement.IsTensorWith.unique`, `LanglandsStatement.IsTensorWith.congr`: uniqueness.
* `LanglandsStatement.IsTensorWith.comp_left`, `LanglandsStatement.IsTensorWith.pullback`:
  restriction and pullback.
* `LanglandsStatement.IsTensorWith.assoc`, `LanglandsStatement.IsTensorWith.comm`,
  `LanglandsStatement.IsTensorWith.unit`: the laws.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

noncomputable section

namespace LanglandsStatement

open DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k] {X Y : SSet.{u + 1}} {Z : Prestack k}
  {x x' y : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌} {Q Q' T T' U : X ⟶ Prestack.QCoh Z}

/-- Tensor products restrict along maps of the parameters. -/
theorem IsTensorWith.comp_left (h : IsTensorWith x Q T) (g : Y ⟶ X) :
    IsTensorWith x (g ≫ Q) (g ≫ T) := by
  obtain ⟨W, F, G₀, G₁, hF, hG₀, hG₁, h₀, h₁, hT⟩ := h
  refine ⟨g ≫ W, F, G₀, G₁, hF, hG₀, hG₁, ?_, ?_, ?_⟩
  · simpa only [Category.assoc] using h₀.comp_left g
  · simpa only [Category.assoc, comp_const] using h₁.comp_left g
  · simpa only [Category.assoc] using hT.comp_left g

/-- A family of pairs with any chosen transports computes the tensor product. -/
theorem IsTensorWith.exists_family (hZ : IsSymmetricMonoidal (Prestack.qcohProj Z))
    (h : IsTensorWith x Q T)
    {F G₀ G₁ : (fibre (Prestack.qcohProj Z) (NFin.pt 2) : SSet.{u + 1}) ⟶ Prestack.QCoh Z}
    (hF : IsAssociatedFunctor (Prestack.qcohProj Z) (NFin.fold 2) F)
    (hG₀ : IsAssociatedFunctor (Prestack.qcohProj Z) (NFin.rho 2 0) G₀)
    (hG₁ : IsAssociatedFunctor (Prestack.qcohProj Z) (NFin.rho 2 1) G₁) :
    ∃ W : X ⟶ fibre (Prestack.qcohProj Z) (NFin.pt 2), AreNaturallyEquivalent (W ≫ G₀) Q ∧
      AreNaturallyEquivalent (W ≫ G₁) (SSet.const x) ∧ AreNaturallyEquivalent (W ≫ F) T := by
  have hq := hZ.isCoCartesianFibration
  have := hq.1
  have : Quasicategory (Prestack.QCoh Z : SSet.{u + 1}) :=
    quasicategory_fibre (Prestack.qcohProj Z) _
  obtain ⟨W, F', G₀', G₁', hF', hG₀', hG₁', h₀, h₁, hT⟩ := h
  exact ⟨W, ((hG₀.areNaturallyEquivalent hq rfl hG₀').comp_left W).trans h₀,
    ((hG₁.areNaturallyEquivalent hq rfl hG₁').comp_left W).trans h₁,
    ((hF.areNaturallyEquivalent hq rfl hF').comp_left W).trans hT⟩

/-- **Tensor products with equivalent members are equivalent.** -/
theorem IsTensorWith.unique (hZ : IsSymmetricMonoidal (Prestack.qcohProj Z))
    (h : IsTensorWith x Q T) (h' : IsTensorWith x' Q' T') (hQ : AreNaturallyEquivalent Q Q')
    (hx : AreNaturallyEquivalent (SSet.const x : X ⟶ Prestack.QCoh Z) (SSet.const x')) :
    AreNaturallyEquivalent T T' := by
  have hq := hZ.isCoCartesianFibration
  have := hq.1
  have : Quasicategory (Prestack.QCoh Z : SSet.{u + 1}) :=
    quasicategory_fibre (Prestack.qcohProj Z) _
  obtain ⟨W, F, G₀, G₁, hF, hG₀, hG₁, h₀, h₁, hT⟩ := h
  obtain ⟨W', h₀', h₁', hT'⟩ := h'.exists_family hZ hF hG₀ hG₁
  exact hT.symm.trans ((hZ.areNaturallyEquivalent_fold_congr hF hF hG₀ hG₁ hG₀ hG₁
    (h₀.trans (hQ.trans h₀'.symm)) (h₁.trans (hx.trans h₁'.symm))).trans hT')

/-- Being a tensor product is invariant under natural equivalence. -/
theorem IsTensorWith.congr (hZ : IsSymmetricMonoidal (Prestack.qcohProj Z))
    (h : IsTensorWith x Q T) (hQ : AreNaturallyEquivalent Q Q')
    (hx : AreNaturallyEquivalent (SSet.const x : X ⟶ Prestack.QCoh Z) (SSet.const x'))
    (hT : AreNaturallyEquivalent T T') : IsTensorWith x' Q' T' := by
  have := hZ.isCoCartesianFibration.1
  have : Quasicategory (Prestack.QCoh Z : SSet.{u + 1}) :=
    quasicategory_fibre (Prestack.qcohProj Z) _
  obtain ⟨W, F, G₀, G₁, hF, hG₀, hG₁, h₀, h₁, h₂⟩ := h
  exact ⟨W, F, G₀, G₁, hF, hG₀, hG₁, h₀.trans hQ, h₁.trans hx, h₂.trans hT⟩

/-- Tensoring with a unit does nothing. -/
theorem IsTensorWith.unit (hZ : IsSymmetricMonoidal (Prestack.qcohProj Z))
    (h : IsTensorWith x Q T) (hx : IsUnitVertex (Prestack.qcohProj Z) x.1) :
    AreNaturallyEquivalent T Q := by
  have := hZ.isCoCartesianFibration.1
  have : Quasicategory (Prestack.QCoh Z : SSet.{u + 1}) :=
    quasicategory_fibre (Prestack.qcohProj Z) _
  obtain ⟨W, F, G₀, G₁, hF, hG₀, hG₁, h₀, h₁, hT⟩ := h
  exact hT.symm.trans (hZ.areNaturallyEquivalent_fold_unit hF hG₀ hG₁ hx h₀ h₁)

/-- The tensor product of two sheaves is symmetric. -/
theorem IsTensorWith.comm (hZ : IsSymmetricMonoidal (Prestack.qcohProj Z))
    (h : IsTensorWith x' (SSet.const x : X ⟶ Prestack.QCoh Z) T) :
    IsTensorWith x (SSet.const x' : X ⟶ Prestack.QCoh Z) T := by
  have hq := hZ.isCoCartesianFibration
  have := hq.1
  have : Quasicategory (Prestack.QCoh Z : SSet.{u + 1}) :=
    quasicategory_fibre (Prestack.qcohProj Z) _
  obtain ⟨W, F, G₀, G₁, hF, hG₀, hG₁, h₀, h₁, hT⟩ := h
  obtain ⟨W', hW'⟩ := hZ.exists_family_of_members (G := ![G₀, G₁])
    (fun i => by fin_cases i <;> assumption) ![SSet.const x', (SSet.const x : X ⟶ _)]
  exact ⟨W', F, G₀, G₁, hF, hG₀, hG₁, hW' 0, hW' 1,
    (hZ.areNaturallyEquivalent_fold_comm hF hG₀ hG₁ ((hW' 0).trans h₁.symm)
      ((hW' 1).trans h₀.symm)).trans hT⟩

/-- **Tensor products are associative**: `(Q ⊗ x) ⊗ x'` is `Q ⊗ y` for `y` the product of `x`
and `x'`. -/
theorem IsTensorWith.assoc (hZ : IsSymmetricMonoidal (Prestack.qcohProj Z))
    (h : IsTensorWith x Q T) (h' : IsTensorWith x' T U)
    (hy : IsTensorWith x' (SSet.const x : X ⟶ Prestack.QCoh Z) (SSet.const y)) :
    IsTensorWith y Q U := by
  have hq := hZ.isCoCartesianFibration
  have := hq.1
  have : Quasicategory (Prestack.QCoh Z : SSet.{u + 1}) :=
    quasicategory_fibre (Prestack.qcohProj Z) _
  obtain ⟨W₁, F, G₀, G₁, hF, hG₀, hG₁, a₀, a₁, aT⟩ := h
  obtain ⟨W₂, b₀, b₁, bT⟩ := h'.exists_family hZ hF hG₀ hG₁
  obtain ⟨W₃, c₀, c₁, cT⟩ := hy.exists_family hZ hF hG₀ hG₁
  obtain ⟨W₄, hW₄⟩ := hZ.exists_family_of_members (G := ![G₀, G₁])
    (fun i => by fin_cases i <;> assumption) ![Q, SSet.const y]
  refine ⟨W₄, F, G₀, G₁, hF, hG₀, hG₁, hW₄ 0, hW₄ 1, AreNaturallyEquivalent.trans
    (AreNaturallyEquivalent.symm ?_) bT⟩
  exact hZ.areNaturallyEquivalent_fold_assoc hF hG₀ hG₁ (b₀.trans aT.symm) (b₁.trans c₁.symm)
    (c₀.trans a₁.symm) ((hW₄ 0).trans a₀.symm) ((hW₄ 1).trans cT.symm)

/-- **Pullback commutes with tensor products.** -/
theorem IsTensorWith.pullback [Quasicategory (DGAlgebra k)]
    (hq : IsCoCartesianFamily (moduleFamilyProj k)) {Z' : Prestack k} (f : Z' ⟶ Z)
    (h : IsTensorWith x Q T) :
    IsTensorWith ((Prestack.underlyingPullback f).app _ x) (Q ≫ Prestack.underlyingPullback f)
      (T ≫ Prestack.underlyingPullback f) := by
  have hq' := (Prestack.isSymmetricMonoidal_qcohProj hq Z').isCoCartesianFibration
  have hq₀ := (Prestack.isSymmetricMonoidal_qcohProj hq Z).isCoCartesianFibration
  have := hq'.1
  have : Quasicategory (Prestack.QCoh Z' : SSet.{u + 1}) :=
    quasicategory_fibre (Prestack.qcohProj Z') _
  have hΦ := Prestack.isSymMonFunctor_pullback hq f
  have hπ : Prestack.underlyingPullback f ≫ (Prestack.QCoh Z').ι =
      (Prestack.QCoh Z).ι ≫ Prestack.pullback f := Subcomplex.lift_ι _ _
  have hπ₂ : fibreMap (Prestack.pullback f) hΦ.1 (NFin.pt.{u + 1} 2) ≫
      (fibre (Prestack.qcohProj Z') (NFin.pt 2)).ι =
        (fibre (Prestack.qcohProj Z) (NFin.pt 2)).ι ≫ Prestack.pullback f := Subcomplex.lift_ι _ _
  obtain ⟨W, F, G₀, G₁, hF, hG₀, hG₁, h₀, h₁, hT⟩ := h
  obtain ⟨F', hF'⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hq' (NFin.fold.{u + 1} 2)
  obtain ⟨G₀', hG₀'⟩ :=
    IsAssociatedFunctor.exists_of_isCoCartesianFibration hq' (NFin.rho.{u + 1} 2 0)
  obtain ⟨G₁', hG₁'⟩ :=
    IsAssociatedFunctor.exists_of_isCoCartesianFibration hq' (NFin.rho.{u + 1} 2 1)
  have key : ∀ {G : (fibre (Prestack.qcohProj Z) (NFin.pt 2) : SSet.{u + 1}) ⟶ Prestack.QCoh Z}
      {G' : (fibre (Prestack.qcohProj Z') (NFin.pt 2) : SSet.{u + 1}) ⟶ Prestack.QCoh Z'}
      {e : Edge (NFin.pt.{u + 1} 2) (NFin.pt 1)} {P : X ⟶ Prestack.QCoh Z},
      IsAssociatedFunctor (Prestack.qcohProj Z) e G →
      IsAssociatedFunctor (Prestack.qcohProj Z') e G' → AreNaturallyEquivalent (W ≫ G) P →
      AreNaturallyEquivalent ((W ≫ fibreMap (Prestack.pullback f) hΦ.1 _) ≫ G')
        (P ≫ Prestack.underlyingPullback f) := fun hG hG' hP => by
    rw [Category.assoc]
    refine ((hΦ.areNaturallyEquivalent_transport hq' hπ₂ hπ hG hG').comp_left W).trans ?_
    rw [← Category.assoc]
    exact hP.comp_right _
  refine ⟨W ≫ fibreMap (Prestack.pullback f) hΦ.1 _, F', G₀', G₁', hF', hG₀', hG₁',
    key hG₀ hG₀' h₀, ?_, key hF hF' hT⟩
  simpa only [const_comp] using key hG₁ hG₁' h₁

end LanglandsStatement

end
