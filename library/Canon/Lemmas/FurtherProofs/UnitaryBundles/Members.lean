/-
Flat bundles in the charts of the moduli space.
-/
import Canon.Lemmas.FurtherProofs.BundleQuotient.ComplexPoints
import Canon.Lemmas.FurtherProofs.BundleQuotient.SemistableFamilies
import Canon.Lemmas.FurtherProofs.BundleQuotient.ThetaAtlas
import Canon.Lemmas.FurtherProofs.UnitaryBundles.Isomorphisms
import Canon.Lemmas.FurtherProofs.UnitaryBundles.Member

/-!
# Points of flat bundles

The flat bundle of a representation is a member of the family over a chart exactly if it maps to the
chart.  So its points in all charts have one image in the moduli space, and it has a point in every
chart that contains this image.

## Main results

* `UnitaryBundles.Cover.isMember_iff`: the family over a chart may be read in any two-chart torsor.
* `UnitaryBundles.Cover.IsMember.point_eq`: one representation has one point.
* `UnitaryBundles.Cover.IsMember.exists_isMember`: its charts.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry ClassicalLanglands BundleQuotient.Setting
open ClassicalLanglands.BunG (TwoChartTorsor Model nonempty_model exists_model_hom)
open ClassicalLanglands.Picard (TwoChartCover)
open scoped MatrixGroups

namespace UnitaryBundles

variable {Γ : Type} [Group Γ] {j : Γ →* SL(2, ℝ)} {X : Over (Spec (CommRingCat.of ℂ))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom} {U : Cover j C.toTwoChartCurve}
  {A : Type} [CommRing A] [HopfAlgebra ℂ A] [Algebra.FinitePresentation ℂ A] {G : Type} [Group G]
  {ι : G →* WithConv (A →ₐ[ℂ] ℂ)} {ρ : Γ →* G} {L J : Type} [CommRing L] [HopfAlgebra ℂ L]
  {𝒜 : QuotientCharts L (ObjectProperty.ι (Bun.HasSemistableAdjoint (C := X) (H := A)) ⋙
    Bun.toBase) J}

/-- The family over a chart may be read in any two-chart torsor. -/
theorem Cover.isMember_iff {i : J} {x : 𝒜.B i →ₐ[ℂ] ℂ}
    {T : TwoChartTorsor A C.toTwoChartCurve (𝒜.B i)} {M : Model T} {f : M.obj ≅ (𝒜.obj i).obj}
    (hf : Bun.toBase.map f.hom ≫ (𝒜.base i).hom = 𝟙 _) :
    U.IsMember ι ρ x ↔ U.IsFlatAt ι ρ T x := by
  refine ⟨fun ⟨T', M', f', hf', h⟩ => ?_, fun h => ⟨T, M, f, hf, h⟩⟩
  have h1 : f'.hom.base = (𝒜.base i).inv := ((Iso.eq_comp_inv _).2 hf').trans (Category.id_comp _)
  have h2 : 𝒜.LiesOver (𝒜.base i) (𝟙 _) (AlgHom.id ℂ _) := by
    rw [QuotientCharts.LiesOver, CategoryTheory.Functor.map_id, algHomEquivSpec_id,
      Category.comp_id, Category.id_comp]
  obtain ⟨φ⟩ := nonempty_hom_of_liesOver M f hf M' f'.hom h1 h2
  exact (Cover.isFlatAt_comp_iff φ x).2 h

variable (𝒜) in
/-- The family over a chart is a family on the two charts of the curve. -/
theorem exists_model (i : J) : ∃ (T : TwoChartTorsor A C.toTwoChartCurve (𝒜.B i)) (M : Model T)
    (f : M.obj ≅ (𝒜.obj i).obj), Bun.toBase.map f.hom ≫ (𝒜.base i).hom = 𝟙 _ := by
  obtain ⟨T, M, u, hu⟩ := exists_model_hom C (𝒜.obj i).obj (𝒜.base i).inv
  have : IsIso (Bun.toBase.map u) := by
    rw [show Bun.toBase.map u = (𝒜.base i).inv from hu]
    exact (𝒜.base i).isIso_inv
  have := Functor.IsFiberedInGroupoids.isIso_of_isIso_map (p := Bun.toBase) u
  exact ⟨T, M, asIso u, (congrArg (· ≫ (𝒜.base i).hom) hu).trans (𝒜.base i).inv_hom_id⟩

variable {T₀ : TwoChartTorsor A C.toTwoChartCurve ℂ}

/-- A flat bundle that maps to a chart is a member of it. -/
theorem isMember_of_liesOver (h₀ : U.IsFlatAt ι ρ T₀ (AlgHom.id ℂ ℂ)) (N : Model T₀)
    {z : ObjectProperty.FullSubcategory (Bun.HasSemistableAdjoint (C := X) (H := A))}
    (u : N.obj ⟶ z.obj)
    {e : (ObjectProperty.ι Bun.HasSemistableAdjoint ⋙ Bun.toBase).obj z ≅
      (Spec (.of ℂ)).asOver (Spec (.of ℂ))} (hu : u.base = e.inv) {i : J} {f : z ⟶ 𝒜.obj i}
    {x : 𝒜.B i →ₐ[ℂ] ℂ} (hf : 𝒜.LiesOver e f x) : U.IsMember ι ρ x := by
  obtain ⟨T, M, f', hf'⟩ := exists_model 𝒜 i
  obtain ⟨φ⟩ := nonempty_hom_of_liesOver M f' hf' N u hu hf
  have h := (Cover.isFlatAt_comp_iff φ (AlgHom.id ℂ ℂ)).2 h₀
  rw [AlgHom.id_comp] at h
  exact ⟨T, M, f', hf', h⟩

/-- The flat bundle of a member. -/
theorem Cover.IsMember.exists_isFlatAt {i : J} {x : 𝒜.B i →ₐ[ℂ] ℂ} (hx : U.IsMember ι ρ x) :
    ∃ T₀ : TwoChartTorsor A C.toTwoChartCurve ℂ, U.IsFlatAt ι ρ T₀ (AlgHom.id ℂ ℂ) := by
  obtain ⟨T, M, f, hf, h⟩ := hx
  obtain ⟨T₀, ⟨φ⟩⟩ := T.exists_hom x
  exact ⟨T₀, (Cover.isFlatAt_comp_iff φ (AlgHom.id ℂ ℂ)).1 (by rwa [AlgHom.id_comp])⟩

/-- The flat bundle of a member maps to the chart. -/
theorem Cover.IsMember.exists_liesOver {i : J} {x : 𝒜.B i →ₐ[ℂ] ℂ} (hx : U.IsMember ι ρ x)
    (h₀ : U.IsFlatAt ι ρ T₀ (AlgHom.id ℂ ℂ)) (N : Model T₀) :
    ∃ (hN : Bun.HasSemistableAdjoint N.obj)
      (f : (⟨N.obj, hN⟩ : ObjectProperty.FullSubcategory _) ⟶ 𝒜.obj i),
      𝒜.LiesOver (Iso.refl _) f x := by
  obtain ⟨T, M, f, hf, h⟩ := hx
  obtain ⟨ψ⟩ := h.nonempty_hom h₀
  have hN : Bun.HasSemistableAdjoint N.obj := .of_hom (M.map N ψ ≫ f.hom) (𝒜.obj i).property
  exact ⟨hN, exists_liesOver_of_hom M f hf N hN ψ⟩

/-- **One representation has one point.** -/
theorem Cover.IsMember.point_eq (Q : 𝒜.Quotient) {i j : J} {x : 𝒜.B i →ₐ[ℂ] ℂ}
    {y : 𝒜.B j →ₐ[ℂ] ℂ} (hx : U.IsMember ι ρ x) (hy : U.IsMember ι ρ y) :
    Q.point i x = Q.point j y := by
  obtain ⟨T₀, h₀⟩ := hx.exists_isFlatAt
  obtain ⟨N⟩ := nonempty_model T₀
  obtain ⟨hN, f, hf⟩ := hx.exists_liesOver h₀ N
  obtain ⟨hN', f', hf'⟩ := hy.exists_liesOver h₀ N
  have h := (Q.q_app hf).symm.trans (Q.q_app hf')
  exact Subtype.ext (congrArg Over.Hom.left ((Category.id_comp _).symm.trans
    (h.trans (Category.id_comp _))))

/-- The flat bundle of a point that lies in two charts has points in both. -/
theorem Cover.IsMember.exists_isMember (hA : 𝒜.IsAtlas) (Q : 𝒜.Quotient) {i j : J}
    {x : 𝒜.B i →ₐ[ℂ] ℂ} {y : 𝒜.B j →ₐ[ℂ] ℂ} (hx : U.IsMember ι ρ x)
    (h : Q.point j y = Q.point i x) : ∃ y' : 𝒜.B j →ₐ[ℂ] ℂ, U.IsMember ι ρ y' := by
  obtain ⟨T₀, h₀⟩ := hx.exists_isFlatAt
  obtain ⟨N⟩ := nonempty_model T₀
  obtain ⟨hN, f, hf⟩ := hx.exists_liesOver h₀ N
  have := Bun.isFiberedInGroupoids_hasSemistableAdjoint A X
  let z : ObjectProperty.FullSubcategory (Bun.HasSemistableAdjoint (C := X) (H := A)) := ⟨N.obj, hN⟩
  have : Subsingleton ((ObjectProperty.ι Bun.HasSemistableAdjoint ⋙ Bun.toBase).obj z).left :=
    inferInstanceAs (Subsingleton (PrimeSpectrum ℂ))
  have h1 : (Q.q.app z).left (⊥ : PrimeSpectrum ℂ) ∈ Set.range (Q.chartMap j) := by
    have h2 : (Q.q.app z).left = (Q.point j y).1 := (congrArg Over.Hom.left ((Q.q_app hf).trans
      (Category.id_comp _))).trans (congrArg Subtype.val h.symm)
    rw [h2]
    exact ⟨(algHomEquivSpec (y.comp (𝒜.invariants j).val)).left (⊥ : PrimeSpectrum ℂ), rfl⟩
  obtain ⟨f'⟩ := Q.nonempty_hom_chart hA h1
  obtain ⟨y', hy'⟩ := QuotientCharts.exists_liesOver (A := 𝒜) (z := z) (Iso.refl _) f'
  exact ⟨y', isMember_of_liesOver h₀ N (z := z) (𝟙 N.obj) rfl hy'⟩

end UnitaryBundles
