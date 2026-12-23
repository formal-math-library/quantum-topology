import Canon.InfinityCat.SymmetricMonoidalFamily
import Canon.Lemmas.InfinityCat.CoCartesianBaseEquivalence
import Canon.Lemmas.InfinityCat.LocalizationExistence
import Canon.Lemmas.InfinityCat.Thickening

/-!
# CoCartesian families of symmetric monoidal infinity-categories over an equivalent base

The base change of a coCartesian family of symmetric monoidal infinity-categories is one.  In
particular a family over `S` gives one over any quasicategory equivalent to `S`, with equivalent
total space.

## Main results

* `InfinityCat.IsSymmetricMonoidal.of_isPullback_id`
* `InfinityCat.IsCoCartesianFamily.of_isPullback`
* `InfinityCat.IsEquivalence.whiskerRight`
* `InfinityCat.IsCoCartesianFamily.exists_replacement`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {X X' Y S S' A : SSet.{u}}

/-- A map to `N(Fin_*)` isomorphic over it to a symmetric monoidal infinity-category is one. -/
theorem IsSymmetricMonoidal.of_isPullback_id {t : X' ⟶ X} {p' : X' ⟶ NFin.{u}}
    {p : X ⟶ NFin.{u}} (sq : IsPullback t p' p (𝟙 NFin.{u})) (hp : IsSymmetricMonoidal p) :
    IsSymmetricMonoidal p' := by
  refine ⟨IsCoCartesianFibration.of_isPullback sq hp.isCoCartesianFibration, fun n => ?_⟩
  obtain ⟨F, hF, hE⟩ := hp.segal n
  exact exists_isAssociatedFunctor_of_isPullback_of_eq sq (NFin.rho n) (NFin.rho n)
    (fun _ => rfl) rfl (fun _ => rfl) F hF hE

/-- The base change of a coCartesian family of symmetric monoidal infinity-categories along a map
of parameters is one. -/
theorem IsCoCartesianFamily.of_isPullback {t : X ⟶ Y} {q : X ⟶ S' ⊗ NFin.{u}}
    {p : Y ⟶ S ⊗ NFin.{u}} {g : S' ⟶ S} (sq : IsPullback t q p (g ▷ NFin.{u}))
    (hp : IsCoCartesianFamily p) : IsCoCartesianFamily q := by
  refine ⟨IsCoCartesianFibration.of_isPullback sq hp.1, fun s => ?_⟩
  have sq' : IsPullback (g ▷ NFin.{u}) (fst S' NFin.{u}) (fst S NFin.{u}) g := by
    refine IsPullback.of_isLimit (c := PullbackCone.mk (g ▷ NFin.{u}) (fst S' NFin.{u})
      (whiskerRight_fst g NFin.{u})) (PullbackCone.IsLimit.mk _
        (fun c => lift c.snd (c.fst ≫ snd S NFin.{u}))
        (fun c => CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
        (fun c => lift_fst _ _) fun c m h₁ h₂ => ?_)
    · rw [Category.assoc, whiskerRight_fst, lift_fst_assoc, c.condition]
    · rw [Category.assoc, whiskerRight_snd, lift_snd]
    · apply CartesianMonoidalCategory.hom_ext
      · rw [lift_fst, ← h₂]
      · rw [lift_snd, ← h₁, Category.assoc, whiskerRight_snd]
  obtain ⟨e, he⟩ := exists_fibre_iso_of_isPullback (sq.paste_vert sq') (s := s) rfl
  refine IsSymmetricMonoidal.of_isPullback_id (t := e.hom) (p := familyFibreProj p (g.app _ s))
    (IsPullback.of_horiz_isIso ⟨?_⟩) (hp.2 _)
  rw [← Category.assoc, he]
  simp only [familyFibreProj, Category.assoc, Category.comp_id]
  rw [sq.w_assoc, whiskerRight_snd]

/-- An edge of a product made of an invertible edge and a degenerate one is invertible. -/
theorem isInvertibleEdge_pairEdge_id {x y : X _⦋0⦌} {f : Edge x y} (hf : IsInvertibleEdge f)
    (z : Y _⦋0⦌) : IsInvertibleEdge (LocalizationExistence.pairEdge f (Edge.id z)) := by
  obtain ⟨g, l, ⟨c⟩, ⟨d⟩⟩ := hf
  exact ⟨LocalizationExistence.pairEdge g (Edge.id z),
    LocalizationExistence.pairEdge l (Edge.id z),
    ⟨Edge.CompStruct.ofEq
      (LocalizationExistence.pairCompStruct c (Edge.CompStruct.idCompId z)) rfl rfl rfl⟩,
    ⟨Edge.CompStruct.ofEq
      (LocalizationExistence.pairCompStruct d (Edge.CompStruct.idCompId z)) rfl rfl rfl⟩⟩

/-- Naturally equivalent maps stay naturally equivalent after a product with an object. -/
theorem AreNaturallyEquivalent.whiskerRight {f g : X ⟶ Y} (h : AreNaturallyEquivalent f g)
    (Z : SSet.{u}) : AreNaturallyEquivalent (f ▷ Z) (g ▷ Z) := by
  obtain ⟨H, h₀, h₁, hH⟩ := h
  refine ⟨lift (fst X Z ▷ Δ[1] ≫ H) (fst (X ⊗ Z) Δ[1] ≫ snd X Z), ?_, ?_, fun k => ?_⟩
  · apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, ι₀_comp_assoc, h₀, whiskerRight_fst]
    · rw [Category.assoc, lift_snd, ι₀_fst_assoc, whiskerRight_snd]
  · apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, ι₁_comp_assoc, h₁, whiskerRight_fst]
    · rw [Category.assoc, lift_snd, ι₁_fst_assoc, whiskerRight_snd]
  refine isInvertibleEdge_of_edge_eq ?_ (isInvertibleEdge_pairEdge_id (hH k.1) k.2)
  refine Prod.ext ?_ ?_
  · change SSet.yonedaEquiv _ = SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫
      fst X Z ▷ Δ[1] ≫ H)
    rw [lift_whiskerRight_assoc, const_comp]
    rfl
  · change Z.σ 0 k.2 = SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫
      fst (X ⊗ Z) Δ[1] ≫ snd X Z)
    rw [component_fst_comp]
    rfl

/-- A product of two quasicategories is a quasicategory. -/
theorem quasicategory_tensorObj (S K : SSet.{u}) [Quasicategory S] [Quasicategory K] :
    Quasicategory (S ⊗ K : SSet.{u}) :=
  have := innerFibration_fst S K
  quasicategory_of_innerFibration (fst S K)

/-- The product of an equivalence with a quasicategory is an equivalence. -/
theorem IsEquivalence.whiskerRight {F : X ⟶ Y} (h : IsEquivalence F) (Z : SSet.{u})
    [Quasicategory Z] : IsEquivalence (F ▷ Z) := by
  obtain ⟨_, _, G, h₁, h₂⟩ := h
  refine ⟨quasicategory_tensorObj X Z, quasicategory_tensorObj Y Z, G ▷ Z, ?_, ?_⟩
  · rw [← MonoidalCategory.id_whiskerRight, ← comp_whiskerRight]
    exact h₁.whiskerRight Z
  · rw [← MonoidalCategory.id_whiskerRight, ← comp_whiskerRight]
    exact h₂.whiskerRight Z

/-- A coCartesian family over `S` is equivalent, over an equivalence `E : S ⟶ A` of the
parameters, to a coCartesian family over `A`, by a map commuting exactly with the projections. -/
theorem IsCoCartesianFamily.exists_replacement {p : Y ⟶ S ⊗ NFin.{u}}
    (hp : IsCoCartesianFamily p) {E : S ⟶ A} (hE : IsEquivalence E) :
    ∃ (X : SSet.{u}) (q : X ⟶ A ⊗ NFin.{u}) (j : Y ⟶ X),
      IsCoCartesianFamily q ∧ IsEquivalence j ∧ j ≫ q = p ≫ E ▷ NFin.{u} := by
  obtain ⟨hS, hA, G, h₁, h₂⟩ := id hE
  have hG : IsEquivalence G := ⟨hA, hS, E, h₂.symm, h₁.symm⟩
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have sq : IsPullback (pullback.fst p (G ▷ NFin.{u})) (pullback.snd p (G ▷ NFin.{u})) p
      (G ▷ NFin.{u}) := IsPullback.of_hasPullback _ _
  have hunit : AreNaturallyEquivalent (𝟙 (S ⊗ NFin.{u}))
      (E ▷ NFin.{u} ≫ G ▷ NFin.{u}) := by
    rw [← comp_whiskerRight, ← MonoidalCategory.id_whiskerRight]
    exact h₁.whiskerRight _
  obtain ⟨-, j, hj, hjE⟩ := hp.1.exists_isEquivalence_lift_of_isPullback sq
    (hG.whiskerRight NFin.{u}) hunit
  exact ⟨_, _, j, hp.of_isPullback sq, hjE, hj⟩

end InfinityCat
