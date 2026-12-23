import Canon.Lemmas.ClassicalLanglands.BunG.Atlas.Agrees
import Canon.Lemmas.ClassicalLanglands.BunG.Atlas.Model
import Canon.Lemmas.ClassicalLanglands.BunG.Atlas.Product
import Canon.ClassicalLanglands.AlgebraicStack
import Canon.Lemmas.ClassicalLanglands.BunG.StackAtlas.AffineSchematic

/-!
# The fibre products of an affine smooth chart of bundles, in families on two charts

If a family over `R` on a two-chart cover of the curve is affine and smooth over the stack of
bundles then its fibre product with a family over `S` is the spectrum of an algebra smooth over
`S` that carries the universal pair of maps out of the two families.

## Main results

* `LanglandsSpectral.exists_smooth_square`: the universal pair of maps.
* `LanglandsSpectral.exists_lift_chart`: maps from the chart lift along nilpotent thickenings.
* `LanglandsSpectral.exists_model_isSchematicAt`: a chart of bundles as a family on two charts.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry
open ClassicalLanglands ClassicalLanglands.BunG ClassicalLanglands.BunG.TwoChartTorsor
open ClassicalLanglands.Picard (TwoChartCover)

namespace LanglandsSpectral

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom} {R S : Type u} [CommRing R]
  [Algebra k R] [CommRing S] [Algebra k S] {TR : TwoChartTorsor H C.toTwoChartCurve R}

/-- **A chart times a family over the stack of bundles**: for a family over `R` affine and smooth
over the stack and any family over `S`, a smooth `S`-algebra carries the universal family with
maps from both. -/
theorem exists_smooth_square (M : Model TR)
    (hM : (Bun.toBase : Bun X ((Spec (.of H)).asOver (Spec (.of k))) ⥤ _).IsSchematicAt
      (@IsAffineHom ⊓ @Smooth) M.obj) (TS : TwoChartTorsor H C.toTwoChartCurve S) :
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra k A) (a : R →ₐ[k] A) (b : S →ₐ[k] A)
      (U : TwoChartTorsor H C.toTwoChartCurve A) (u : Hom a TR U) (v : Hom b TS U),
      b.toRingHom.Smooth ∧
      ∀ (A' : Type u) [CommRing A'] [Algebra k A'] (a' : R →ₐ[k] A') (b' : S →ₐ[k] A')
        (U' : TwoChartTorsor H C.toTwoChartCurve A') (u' : Hom a' TR U') (v' : Hom b' TS U'),
        ∃! g : A →ₐ[k] A', ∃ w : Hom g U U', (w.comp u).Agrees u' ∧ (w.comp v).Agrees v' := by
  obtain ⟨MS⟩ := nonempty_model TS
  obtain ⟨c, φ, ψ, ⟨hlim⟩, haff, hsm⟩ := hM MS.obj
  have : IsAffineHom ψ.base.left := haff
  have : IsAffine MS.obj.base.left := inferInstanceAs (IsAffine (Spec (CommRingCat.of S)))
  have : IsAffine c.base.left := isAffine_of_isAffineHom ψ.base.left
  obtain ⟨A, _, _, U, MU, ⟨e⟩⟩ := exists_model_iso C c
  obtain ⟨a, u, hu⟩ := M.exists_map MU (e.hom ≫ φ)
  obtain ⟨b, v, hv⟩ := MS.exists_map MU (e.hom ≫ ψ)
  refine ⟨A, inferInstance, inferInstance, a, b, U, u, v, ?_, fun A' _ _ a' b' U' u' v' ↦ ?_⟩
  · have he : IsIso e.hom.base.left :=
      inferInstanceAs (IsIso ((Over.forget _).map (Bun.toBase.map e.hom)))
    have hb : Spec.map (CommRingCat.ofHom b.toRingHom) = e.hom.base.left ≫ ψ.base.left :=
      congrArg (fun m : MU.obj ⟶ MS.obj ↦ m.base.left) hv
    refine (HasRingHomProperty.Spec_iff (P := @Smooth) (φ := CommRingCat.ofHom b.toRingHom)).1 ?_
    rw [hb]
    have : MorphismProperty.RespectsIso (@Smooth : MorphismProperty Scheme.{u}) :=
      smooth_isStableUnderBaseChange.respectsIso
    exact (MorphismProperty.cancel_left_of_respectsIso @Smooth e.hom.base.left _).2 hsm
  obtain ⟨MU'⟩ := nonempty_model U'
  obtain ⟨l, hl₁, hl₂⟩ := BinaryFan.IsLimit.lift' hlim (M.map MU' u') (MS.map MU' v')
  replace hl₁ : l ≫ φ = M.map MU' u' := hl₁
  replace hl₂ : l ≫ ψ = MS.map MU' v' := hl₂
  obtain ⟨g, w, hw⟩ := MU.exists_map MU' (l ≫ e.inv)
  have hwu : M.map MU' (w.comp u) = M.map MU' u' := by
    rw [M.map_comp MU MU', hw, hu, Category.assoc, e.inv_hom_id_assoc, hl₁]
  have hwv : MS.map MU' (w.comp v) = MS.map MU' v' := by
    rw [MS.map_comp MU MU', hw, hv, Category.assoc, e.inv_hom_id_assoc, hl₂]
  refine ⟨g, ⟨w, M.map_injective MU' _ _ hwu, MS.map_injective MU' _ _ hwv⟩, ?_⟩
  rintro g' ⟨w', hu', hv'⟩
  have hl : MU.map MU' w' ≫ e.hom = l := by
    refine BinaryFan.IsLimit.hom_ext hlim ?_ ?_
    · change (MU.map MU' w' ≫ e.hom) ≫ φ = l ≫ φ
      rw [Category.assoc, ← hu, ← M.map_comp, hl₁, M.map_congr MU' hu']
    · change (MU.map MU' w' ≫ e.hom) ≫ ψ = l ≫ ψ
      rw [Category.assoc, ← hv, ← MS.map_comp, hl₂, MS.map_congr MU' hv']
  refine (MU.map_injective MU' w' w ?_).1
  rw [hw, ← hl, Category.assoc, e.hom_inv_id, Category.comp_id]

/-- **Maps from a chart lift along nilpotent thickenings** of the test algebras. -/
theorem exists_lift_chart (M : Model TR)
    (hM : (Bun.toBase : Bun X ((Spec (.of H)).asOver (Spec (.of k))) ⥤ _).IsSchematicAt
      (@IsAffineHom ⊓ @Smooth) M.obj) {S₀ : Type u} [CommRing S₀] [Algebra k S₀] {g : S →ₐ[k] S₀}
    (hg : Function.Surjective g) (hg' : IsNilpotent (RingHom.ker g))
    {TS : TwoChartTorsor H C.toTwoChartCurve S} {TS₀ : TwoChartTorsor H C.toTwoChartCurve S₀}
    (r : Hom g TS TS₀) {a₀ : R →ₐ[k] S₀} (u₀ : Hom a₀ TR TS₀) :
    ∃ (a : R →ₐ[k] S) (u : Hom a TR TS), (r.comp u).Agrees u₀ := by
  obtain ⟨A, _, _, a, b, U, u, v, hb, huniv⟩ := exists_smooth_square M hM TS
  obtain ⟨χ, w₀, hu₀, hv₀⟩ := (huniv S₀ a₀ g TS₀ u₀ r).exists
  let := b.toRingHom.toAlgebra
  let := g.toRingHom.toAlgebra
  have : Algebra.Smooth S A := RingHom.smooth_algebraMap.1 hb
  let χ' : A →ₐ[S] S₀ := ⟨χ.toRingHom, fun y ↦ DFunLike.congr_fun hv₀.1 y⟩
  let σ' : A →ₐ[S] S := Algebra.FormallySmooth.liftOfSurjective χ' (Algebra.ofId S S₀) hg hg'
  let σ : A →ₐ[k] S :=
    { σ'.toRingHom with
      commutes' := fun x ↦ by
        change σ' (algebraMap k A x) = algebraMap k S x
        rw [← b.commutes x]
        exact σ'.commutes _ }
  have hσb : σ.comp b = AlgHom.id k S := AlgHom.ext σ'.commutes
  have hσ : g.comp σ = χ := AlgHom.ext fun y ↦
    Algebra.FormallySmooth.liftOfSurjective_apply χ' (Algebra.ofId S S₀) hg hg' y
  obtain ⟨T', ⟨w⟩⟩ := U.exists_hom σ
  obtain ⟨e, he⟩ := (w.comp v).exists_agrees_factor
    (χ := AlgHom.id k S) ((AlgHom.id_comp _).trans hσb) (Hom.id TS)
  have key : (r.comp (e.comp w)).Agrees w₀ :=
    v.agrees_of_comp (by rw [AlgHom.id_comp]; exact hσ) ((he.comp_left r).trans hv₀.symm)
  exact ⟨_, (e.comp w).comp u, (key.comp_right u).trans hu₀⟩

/-- A chart of bundles on an affine scheme is the bundle of a family on two charts. -/
theorem exists_model_isSchematicAt (C : TwoChartCover X.hom)
    (P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
      (X ⊗ (Spec (.of R)).asOver (Spec (.of k))))
    (hP : (Bun.toBase : Bun X ((Spec (.of H)).asOver (Spec (.of k))) ⥤ _).IsSchematicAt
      (@IsAffineHom ⊓ @Smooth) ⟨(Spec (.of R)).asOver (Spec (.of k)), P⟩) :
    ∃ (TR : TwoChartTorsor H C.toTwoChartCurve R) (M : Model TR)
      (e : M.obj ≅ ⟨(Spec (.of R)).asOver (Spec (.of k)), P⟩),
      e.hom.base = 𝟙 _ ∧
        (Bun.toBase : Bun X ((Spec (.of H)).asOver (Spec (.of k))) ⥤ _).IsSchematicAt
          (@IsAffineHom ⊓ @Smooth) M.obj := by
  let p := (Bun.toBase : Bun X ((Spec (.of H)).asOver (Spec (.of k))) ⥤ _)
  have hp : p.IsStackInGroupoids _ := isStackInGroupoids_spec
  obtain ⟨TR, M, u, hu⟩ := exists_model_hom C
    (⟨(Spec (.of R)).asOver (Spec (.of k)), P⟩ : Bun X ((Spec (.of H)).asOver (Spec (.of k))))
    (R := R) (𝟙 _)
  have : IsIso (p.map u) := by
    change IsIso u.base
    rw [hu]
    infer_instance
  have := Functor.IsFiberedInGroupoids.isIso_of_isIso_map (p := p) u
  exact ⟨TR, M, asIso u, hu, hP.of_iso (asIso u)⟩

end LanglandsSpectral

end
