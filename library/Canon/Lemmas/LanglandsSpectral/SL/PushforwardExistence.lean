import Canon.Lemmas.InfinityCat.CartesianEdgeOp
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.AffineSection
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.InitialTriples
import Canon.Lemmas.LanglandsSpectral.SL.PushforwardArrows

/-!
# Pushforwards of units exist

One Cartesian composite at a point makes all composites there Cartesian, since composites are
unique up to homotopy.  So, when arrows of the base have Cartesian transports, restriction of
scalars along a map with initial commas gives a family with a structure map whose composites are
Cartesian at initial points: the pushforward of the unit.

## Main results

* `LanglandsSpectral.StructureArrows.hasCartesianComposites_of_isComposite`: one composite
  suffices.
* `LanglandsSpectral.StructureArrows.exists_pushforward`: the pushforward of the unit.
-/

universe u

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat SSet.ArrowRetraction

noncomputable section

namespace LanglandsSpectral.StructureArrows

variable {E D K T : SSet.{u}} {p : E ⟶ D} {s : D ⟶ E} {v : K ⟶ D} {C : K ⟶ E} {h : T ⟶ K}

/-- Triangles with the same short sides have long sides that are Cartesian together. -/
theorem isCartesianEdge_δ_one_of_eq [Quasicategory D] [InnerFibration p] {σ σ' : E _⦋2⦌}
    (h₂ : E.δ 2 σ = E.δ 2 σ') (h₀ : E.δ 0 σ = E.δ 0 σ')
    (hσ : SSet.IsCartesianEdge p (E.δ 1 σ)) : SSet.IsCartesianEdge p (E.δ 1 σ') := by
  have : Quasicategory E := quasicategory_of_innerFibration p
  have e₁ : ∀ τ : E _⦋2⦌, E.δ 1 (E.δ 1 τ) = E.δ 1 (E.δ 2 τ) := fun τ =>
    δ_comp_δ_self_apply (i := (1 : Fin 2)) τ
  have e₀ : ∀ τ : E _⦋2⦌, E.δ 0 (E.δ 1 τ) = E.δ 0 (E.δ 0 τ) := fun τ =>
    (δ_comp_δ_self_apply (i := (0 : Fin 2)) τ).symm
  have e₂ : ∀ τ : E _⦋2⦌, E.δ 1 (E.δ 0 τ) = E.δ 0 (E.δ 2 τ) := fun τ =>
    (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) τ).symm
  let x : Edge (E.δ 1 (E.δ 2 σ)) (E.δ 0 (E.δ 2 σ)) := Edge.mk (E.δ 2 σ) rfl rfl
  let y : Edge (E.δ 0 (E.δ 2 σ)) (E.δ 0 (E.δ 0 σ)) := Edge.mk (E.δ 0 σ) (e₂ σ) rfl
  let w : Edge (E.δ 1 (E.δ 2 σ)) (E.δ 0 (E.δ 0 σ)) := Edge.mk (E.δ 1 σ) (e₁ σ) (e₀ σ)
  let w' : Edge (E.δ 1 (E.δ 2 σ)) (E.δ 0 (E.δ 0 σ)) := Edge.mk (E.δ 1 σ')
    (by rw [e₁, ← h₂]) (by rw [e₀, ← h₀])
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff w (Edge.id _) w').2 (by
    have hw := (TwoCells.nonempty_compStruct_iff x y w).1 ⟨Edge.CompStruct.mk σ rfl rfl rfl⟩
    have hw' := (TwoCells.nonempty_compStruct_iff x y w').1
      ⟨Edge.CompStruct.mk σ' h₂.symm h₀.symm rfl⟩
    exact ((congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id _)).trans
      (Category.comp_id _)).trans (hw.symm.trans hw'))
  have : Quasicategory D.op := SSet.JoyalHorn.quasicategory_op
  have hp : InnerFibration (opFunctor.map p) := SSet.JoyalHorn.innerFibration_op
  refine isCartesianEdge_of_isCoCartesianEdge_op ?_
  have h := IsCoCartesianEdge.long_of_triangle hp (opObjEquiv.symm t.simplex)
    (by
      rw [op_δ, Equiv.apply_symm_apply, show (2 : Fin 3).rev = 0 from rfl, t.d₀]
      convert isCoCartesianEdge_σ hp (opObjEquiv.symm (E.δ 0 (E.δ 0 σ))) using 1
      rw [op_σ]
      rfl)
    (by
      rw [op_δ, Equiv.apply_symm_apply, show (0 : Fin 3).rev = 2 from rfl, t.d₂]
      exact isCoCartesianEdge_op_of_isCartesianEdge hσ)
  rwa [op_δ, Equiv.apply_symm_apply, show (1 : Fin 3).rev = 1 from rfl, t.d₁] at h

/-- **One Cartesian composite suffices.** -/
theorem hasCartesianComposites_of_isComposite [Quasicategory D] [InnerFibration p] {y : K _⦋0⦌}
    {c : (Δ[0] : SSet.{u}) ⟶ arrowsUnder p s v C y} {π : (Δ[0] : SSet.{u}) ⊗ Δ[2] ⟶ E}
    (hπ : IsComposite c π) (hc : SSet.IsCartesianEdge p (SSet.yonedaEquiv
      (lift (stdSimplex.isTerminalObj₀.from _) (stdSimplex.δ (1 : Fin 3)) ≫ π))) :
    HasCartesianComposites c := by
  intro π' hπ'
  let L : (Δ[2] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[2] := lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _)
  have hL : ∀ (i : Fin 3) (ρ : (Δ[0] : SSet.{u}) ⊗ Δ[2] ⟶ E),
      E.δ i (SSet.yonedaEquiv (L ≫ ρ)) = SSet.yonedaEquiv
        (lift (stdSimplex.isTerminalObj₀.from _) (stdSimplex.δ i) ≫ ρ) := fun i ρ => by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, comp_lift, Category.comp_id,
      stdSimplex.isTerminalObj₀.comp_from]
  have hside : ∀ (i : Fin 3), (Δ[0] : SSet.{u}) ◁ stdSimplex.δ i ≫ π =
      Δ[0] ◁ stdSimplex.δ i ≫ π' → E.δ i (SSet.yonedaEquiv (L ≫ π)) =
        E.δ i (SSet.yonedaEquiv (L ≫ π')) := fun i hi => by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp, lift_δ_comp,
      lift_δ_comp, hi]
  rw [← hL] at hc ⊢
  exact isCartesianEdge_δ_one_of_eq (hside 2 (hπ.d₂.trans hπ'.d₂.symm))
    (hside 0 (hπ.d₀.trans hπ'.d₀.symm)) hc

/-- **The pushforward of the unit.**  Along a map with initial commas there is a family with a
structure map whose composites at initial points are Cartesian. -/
theorem exists_pushforward [Quasicategory D] [Quasicategory K] [Quasicategory T]
    [InnerFibration p] (hp : IsCoCartesianFibration (opFunctor.map p)) (hs : s ≫ p = 𝟙 D)
    (hh : ∀ y, ∃ u : (underObjects h y) _⦋0⦌, IsStronglyInitial u) (v : K ⟶ D) :
    ∃ (C : K ⟶ E) (_ : C ≫ p = v) (mC : T ⟶ sectionArrows p C (v ≫ s))
      (hmC : mC ≫ sectionArrows.proj p C (v ≫ s) = h),
      ∀ y, ∃ u : (Δ[0] : SSet.{u}) ⟶ underObjects h y,
        IsStronglyInitial (SSet.yonedaEquiv u) ∧
          HasCartesianComposites (u ≫ structureUnder mC hmC y) := by
  obtain ⟨f, g, hg₀, hg, C, -, ε, -, ⟨hC, hε₀, hε₁, hεq⟩, hy⟩ :=
    exists_restricted_section p hp v h hh (h ≫ v ≫ s)
      (by simp only [Category.assoc, hs, Category.comp_id])
  obtain ⟨mC, hmC, hmε⟩ := sectionArrows.exists_lift (q := p) (a := C) (b := v ≫ s) h
    ((β_ Δ[1] T).hom ≫ ε)
    (by rw [← Category.assoc, (endIncl_braiding T).1, hε₀])
    (by rw [← Category.assoc, (endIncl_braiding T).2, hε₁])
    (by rw [Category.assoc, hεq, hC, braiding_hom_fst_assoc])
  refine ⟨C, hC, mC, hmC, fun y => ?_⟩
  obtain ⟨hanodyne, σ, hσ₂, hσ₀, hσp, hσ⟩ := hy y
  let k : (Δ[0] : SSet.{u}) ⟶ K := SSet.const y
  have h₀ : ι₀ ≫ toHomotopy (k ≫ g) = SSet.const y := by
    rw [← comp_source, Category.assoc, hg₀, Category.comp_id]
  have h₁ : ι₁ ≫ toHomotopy (k ≫ g) = (k ≫ f) ≫ h := by
    rw [← comp_target, Category.assoc, hg, Category.assoc]
  let u : (Δ[0] : SSet.{u}) ⟶ underObjects h y :=
    underObjects.mk (k ≫ f) (toHomotopy (k ≫ g)) h₀ h₁
  refine ⟨u, ?_, ?_⟩
  · have := underObjects.quasicategory h y
    have := isIso_underPairs h y
    refine isStronglyInitial_of_leftAnodyne ?_
    rw [Equiv.symm_apply_apply, ← MorphismProperty.cancel_right_of_respectsIso SSet.leftAnodyne u
      (underPairs h y)]
    convert hanodyne using 1
    refine pullback.hom_ext (pullback.hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_) ?_
    · simp only [underPairs, u, underObjects.mk, Category.assoc, pullback.lift_fst,
        pullback.lift_snd]
      refine toHomotopy_injective ?_
      rw [toHomotopy]
      simp only [MonoidalClosed.uncurry_curry, ← Category.assoc]
      refine (congrArg (· ≫ toHomotopy (k ≫ g)) ?_).trans (Category.id_comp _)
      exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
    · simp only [underPairs, u, Category.assoc, pullback.lift_snd, underObjects.mk_base, k]
  have hsnd : ∀ {Y : SSet.{u}} (F : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ Y),
      snd _ _ ≫ lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ F = F := fun F => by
    rw [← Category.assoc]
    refine (congrArg (· ≫ F) ?_).trans (Category.id_comp _)
    exact CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp)
  have hu₁ : (u ≫ structureUnder mC hmC y) ≫ pullback.fst _ _ = (k ≫ f) ≫ mC := by
    simp only [structureUnder, u, Category.assoc, pullback.lift_fst]
    rw [← Category.assoc, underObjects.mk_base, Category.assoc]
  have hu₂ : underObjects.homotopy ((u ≫ structureUnder mC hmC y) ≫ pullback.snd _ _) =
      toHomotopy (k ≫ g) := by
    rw [structureUnder, Category.assoc, pullback.lift_snd, underObjects.homotopy_comp,
      underObjects.toArrowsUnder, underObjects.homotopy_mk, ← underObjects.homotopy_comp,
      Category.comp_id, underObjects.homotopy_mk]
  refine hasCartesianComposites_of_isComposite (π := snd _ _ ≫ σ) ⟨?_, ?_, ?_⟩ ?_
  · rw [whiskerLeft_snd_assoc, hσ₂, hsnd, first, hu₂]
  · rw [whiskerLeft_snd_assoc, hσ₀, hsnd, second, hu₁, sectionArrows.arrow_comp, hmε,
      ← Category.assoc (β_ (Δ[0] : SSet.{u}) Δ[1]).hom,
      ← BraidedCategory.braiding_naturality_left, Category.assoc, SymmetricCategory.symmetry_assoc]
  · rw [Category.assoc, hσp, hu₂]
    simp only [← Category.assoc]
    congr 2
    refine CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    simp
  · rw [lift_snd_assoc]
    exact hσ

end LanglandsSpectral.StructureArrows

end
