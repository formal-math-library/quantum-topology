import Canon.Lemmas.InfinityCat.PointwiseAdjoint.EdgeFinal
import Canon.Lemmas.LanglandsSpectral.SL.PushforwardExistence

/-!
# Cartesian composites move along edges of the base

For left fibrations `v : K ⟶ D`, `h : T ⟶ K` the initial points of the commas at the two ends of
an edge span a pushout square in `D`, and a coCartesian family with a structure map of `h` has a
square over it whose sides are Cartesian exactly when the composites at the ends of the edge are.

## Main results

* `LanglandsSpectral.StructureArrows.exists_square_of_edge`.
-/

universe u

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat SSet.ArrowRetraction
open InfinityCat.LocalComma (intervalStart edgeStart isStronglyInitial_edgeStart)

noncomputable section

namespace LanglandsSpectral.StructureArrows

variable {E D K T : SSet.{u}} {p : E ⟶ D} {s : D ⟶ E} {v : K ⟶ D} {C : K ⟶ E} {h : T ⟶ K}
  [InnerFibration p] [Quasicategory D] [Quasicategory K]

omit [InnerFibration p] [Quasicategory D] [Quasicategory K] in
/-- The arrow of a point of the comma read as a triple. -/
theorem underPairs_tripleArrow (y : K _⦋0⦌) :
    underPairs h y ≫ tripleArrow (SSet.const y : (Δ[0] : SSet.{u}) ⟶ K) h = pullback.fst _ _ :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ pullback.snd _ _) (pullback.lift_fst _ _ _)).trans (pullback.lift_snd _ _ _))

/-- **The square of an edge.**  The initial points at the ends of an edge span a square over a
pushout square: the family and the section are its horizontal sides, and composites are Cartesian
at an end exactly when its vertical side there is. -/
theorem exists_square_of_edge
    (hsc : ∀ e : D _⦋1⦌, IsCoCartesianEdge p (s.app _ e)) (hC : C ≫ p = v)
    (hv : SSet.leftFibrations v) (hh : SSet.leftFibrations h)
    {mC : T ⟶ sectionArrows p C (v ≫ s)} {hmC : mC ≫ sectionArrows.proj p C (v ≫ s) = h}
    {y y' : K _⦋0⦌} (σ : Edge y y') {u : (Δ[0] : SSet.{u}) ⟶ underObjects h y}
    (hu : IsStronglyInitial (SSet.yonedaEquiv u))
    {u' : (Δ[0] : SSet.{u}) ⟶ underObjects h y'} (hu' : IsStronglyInitial (SSet.yonedaEquiv u')) :
    ∃ zz : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ E,
      IsPushoutSquare ((unitSquareTriangle 0 1).map (zz ≫ p))
        ((unitSquareTriangle 1 0).map (zz ≫ p)) ∧
      SSet.yonedaEquiv (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ zz) =
        C.app _ σ.edge ∧
      IsCoCartesianEdge p (SSet.yonedaEquiv
        (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ zz)) ∧
      (HasCartesianComposites (u ≫ structureUnder mC hmC y) ↔
        SSet.IsCartesianEdge p (SSet.yonedaEquiv
          (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ zz))) ∧
      (HasCartesianComposites (u' ≫ structureUnder mC hmC y') ↔
        SSet.IsCartesianEdge p (SSet.yonedaEquiv
          (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ zz))) := by
  let σm : (Δ[1] : SSet.{u}) ⟶ K := SSet.yonedaEquiv.symm σ.edge
  have hy₀ : intervalStart ≫ σm = SSet.const y := by
    rw [intervalStart, const_comp, SSet.yonedaEquiv_symm_app_vertex_zero, σ.src_eq]
  have hy₁ : (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ σm =
      SSet.const y' := by
    rw [const_comp, SSet.yonedaEquiv_symm_app_vertex_one, σ.tgt_eq]
  have := isIso_underPairs h y
  have := isIso_underPairs h y'
  let c : (arrowTriples (SSet.const y : (Δ[0] : SSet.{u}) ⟶ K) h) _⦋0⦌ :=
    SSet.yonedaEquiv (u ≫ underPairs h y)
  let c' : (arrowTriples (SSet.const y' : (Δ[0] : SSet.{u}) ⟶ K) h) _⦋0⦌ :=
    SSet.yonedaEquiv (u' ≫ underPairs h y')
  have hc : IsStronglyInitial c := (isStronglyInitial_app_iff_of_isIso _ _).2 hu
  have hc' : IsStronglyInitial c' := (isStronglyInitial_app_iff_of_isIso _ _).2 hu'
  obtain ⟨e, he₀, he₁, hept⟩ := exists_edge_over_interval hh hy₀ hy₁ hc c'
  have hx₀ : IsStronglyInitial ((arrowTriplesMap intervalStart hy₀ h).app _ c) := by
    have key : ∀ {q : (Δ[0] : SSet.{u}) ⟶ K} (hq : intervalStart ≫ σm = q)
        (c : (arrowTriples q h) _⦋0⦌), IsStronglyInitial c →
        IsStronglyInitial ((arrowTriplesMap intervalStart hq h).app _ c) := by
      rintro _ rfl c hc
      have h' := isStronglyInitial_edgeStart h σm hh _ hc.leftAnodyne
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h'
      exact h'
    exact key hy₀ c hc
  let g : (Δ[1] : SSet.{u}) ⟶ (ihom Δ[1]).obj K := e ≫ tripleArrow σm h
  let w : (Δ[1] : SSet.{u}) ⟶ T := e ≫ tripleEnd σm h
  have hgw : g ≫ target K = w ≫ h :=
    (Category.assoc _ _ _).trans
      ((congrArg (e ≫ ·) (tripleArrow_comp σm h)).trans (Category.assoc _ _ _).symm)
  have hgσ : g ≫ source K = σm :=
    (Category.assoc _ _ _).trans ((congrArg (e ≫ ·) (triplePoint_comp σm h).symm).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ σm) hept).trans (Category.id_comp _))))
  have hw₀ : ι₁ ≫ toHomotopy g ≫ C = ι₀ ≫ w ▷ Δ[1] ≫ (β_ T Δ[1]).hom ≫
      sectionArrows.arrow mC := by
    rw [← Category.assoc, ← comp_target, hgw, ι₀_comp_assoc,
      show ι₀ ≫ (β_ T Δ[1]).hom ≫ sectionArrows.arrow mC = endIncl 0 T ≫ sectionArrows.arrow mC
        from rfl, sectionArrows.endIncl_zero_arrow, reassoc_of% hmC, Category.assoc]
  have hmp : (β_ T Δ[1]).hom ≫ sectionArrows.arrow mC ≫ p = fst _ _ ≫ h ≫ v := by
    rw [sectionArrows.arrow_comp_proj, braiding_hom_snd_assoc, reassoc_of% hmC, hC]
  obtain ⟨π, hπ₂, hπ₀, hπ⟩ := exists_prism_over (q := p) (toHomotopy g ≫ C)
    (w ▷ Δ[1] ≫ (β_ T Δ[1]).hom ≫ sectionArrows.arrow mC) hw₀
    ((Δ[1] : SSet.{u}) ◁ stdSimplex.σ 1 ≫ toHomotopy g ≫ v)
    (by rw [reassoc_of% δ_two_σ_one (Δ[1] : SSet.{u}), Category.assoc, hC])
    (by
      rw [reassoc_of% δ_zero_σ_one (Δ[1] : SSet.{u}), ← Category.assoc ι₁, ← comp_target, hgw]
      simp only [Category.assoc, hmp, whiskerRight_fst_assoc])
  let zz : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ E := (Δ[1] : SSet.{u}) ◁ stdSimplex.δ 1 ≫ π
  have hzz : zz ≫ p = e ▷ Δ[1] ≫ toHomotopy (tripleArrow σm h) ≫ v := by
    rw [Category.assoc, hπ, reassoc_of% δ_one_σ_one (Δ[1] : SSet.{u})]
    simp only [g, toHomotopy_comp, Category.assoc]
  have hrestrict : ∀ (k : Fin 2) (y : K _⦋0⦌) (u : (Δ[0] : SSet.{u}) ⟶ underObjects h y)
      (hy : (SSet.const (stdSimplex.obj₀Equiv.symm k) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ σm =
        SSet.const y),
      (SSet.const (stdSimplex.obj₀Equiv.symm k) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ e =
        (u ≫ underPairs h y) ≫ arrowTriplesMap _ hy h →
      IsComposite (u ≫ structureUnder mC hmC y)
          ((SSet.const (stdSimplex.obj₀Equiv.symm k) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ Δ[2] ≫ π) ∧
        SSet.yonedaEquiv (lift (stdSimplex.isTerminalObj₀.from _) (stdSimplex.δ (1 : Fin 3)) ≫
            (SSet.const (stdSimplex.obj₀Equiv.symm k) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ Δ[2] ≫ π) =
          SSet.yonedaEquiv (lift (SSet.const (stdSimplex.obj₀Equiv.symm k)) (𝟙 _) ≫ zz) := by
    intro k y u hy he
    have hg' : (SSet.const (stdSimplex.obj₀Equiv.symm k) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ g =
        u ≫ pullback.fst _ _ := by
      simp only [g]
      rw [reassoc_of% he, arrowTriplesMap_arrow]
      exact congrArg (u ≫ ·) (underPairs_tripleArrow y)
    have hw' : (SSet.const (stdSimplex.obj₀Equiv.symm k) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ w =
        u ≫ underObjects.base h y := by
      simp only [w]
      rw [reassoc_of% he, arrowTriplesMap_end]
      exact congrArg (u ≫ ·) (pullback.lift_snd _ _ _)
    have hu₂ : underObjects.homotopy ((u ≫ structureUnder mC hmC y) ≫ pullback.snd _ _) =
        toHomotopy (u ≫ pullback.fst _ _) := by
      rw [structureUnder, Category.assoc, pullback.lift_snd, underObjects.homotopy_comp,
        underObjects.toArrowsUnder, underObjects.homotopy_mk, ← underObjects.homotopy_comp,
        Category.comp_id]
      rfl
    have hu₁ : (u ≫ structureUnder mC hmC y) ≫ pullback.fst _ _ =
        (u ≫ underObjects.base h y) ≫ mC := by
      rw [structureUnder, Category.assoc, pullback.lift_fst, Category.assoc]
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · rw [whisker_exchange_assoc, hπ₂, ← Category.assoc, ← toHomotopy_comp, hg', first, hu₂]
    · rw [whisker_exchange_assoc, hπ₀, ← comp_whiskerRight_assoc, hw', second, hu₁,
        sectionArrows.arrow_comp, BraidedCategory.braiding_naturality_left_assoc]
    · rw [Category.assoc, hπ, ← whisker_exchange_assoc, ← Category.assoc (_ ▷ Δ[1]),
        ← toHomotopy_comp, hg', hu₂]
    · simp only [zz, lift_whiskerRight_assoc, lift_whiskerLeft_assoc, comp_const, Category.id_comp]
  obtain ⟨h₀, h₀'⟩ := hrestrict 0 y u hy₀ (by
    rw [InfinityCat.LocalComma.const_comp_edge hy₀ he₀, Equiv.symm_apply_apply])
  obtain ⟨h₁, h₁'⟩ := hrestrict 1 y' u' hy₁ (by
    rw [InfinityCat.LocalComma.const_comp_edge hy₁ he₁, Equiv.symm_apply_apply])
  refine ⟨zz, ?_, ?_, ?_, ⟨fun hc => h₀' ▸ hc _ h₀, fun hc => ?_⟩,
    ⟨fun hc => h₁' ▸ hc _ h₁, fun hc => ?_⟩⟩
  · rw [hzz]
    exact isPushoutSquare_toHomotopy_of_initial_triples hv hh hy₁ hx₀ hc' e he₀ he₁ hept
  · change SSet.yonedaEquiv (ι₀ ≫ _) = _
    rw [reassoc_of% ι₀_δ_one (Δ[1] : SSet.{u}), hπ₂, ← Category.assoc, ← comp_source, hgσ,
      SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  · change IsCoCartesianEdge p (SSet.yonedaEquiv (ι₁ ≫ _))
    rw [reassoc_of% ι₁_δ_one (Δ[1] : SSet.{u}), hπ₀, ι₁_comp_assoc,
      show ι₁ ≫ (β_ T Δ[1]).hom ≫ sectionArrows.arrow mC = endIncl 1 T ≫ sectionArrows.arrow mC
        from rfl, sectionArrows.endIncl_one_arrow, reassoc_of% hmC,
      ← Category.assoc, ← Category.assoc, SSet.yonedaEquiv_comp]
    exact hsc _
  · exact hasCartesianComposites_of_isComposite h₀ (h₀'.symm ▸ hc)
  · exact hasCartesianComposites_of_isComposite h₁ (h₁'.symm ▸ hc)

end LanglandsSpectral.StructureArrows

end
