import Canon.Lemmas.ClassicalLanglands.BunG.Atlas.FiniteUnion
import Canon.Lemmas.LanglandsSpectral.SL.FrameScheme.FieldPoints
import Canon.Lemmas.LanglandsSpectral.SL.FrameScheme.Universal

/-!
# The union of the parts as a chart of the stack of bundles

The spectrum of the product of the parts of a scheme of framed families is their disjoint union,
so it is smooth, and the bundle of its family is affine and smooth over the stack of bundles.

Original citation: Faltings, Stable G-bundles and projective connections.
See more: Wang, The moduli stack of G-bundles, arXiv:1104.4828, Lemmas 4.1.5 and 4.1.11 (after
Faltings, 1993); Drinfeld, Gaitsgory, On some finiteness questions for algebraic stacks,
arXiv:1108.5351.

## Main results

* `LanglandsSpectral.FrameScheme.smooth_unionAlgebra`: the union is smooth.
* `LanglandsSpectral.FrameScheme.isSchematicAt_unionPoint`: it is a chart.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite AlgebraicGeometry
open ClassicalLanglands ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)

namespace LanglandsSpectral

open AlgebraicGeometry

/-- The spectra of the factors of a finite product of rings cover that of the product
disjointly. -/
theorem isDisjointCover_specMap_evalRingHom {ι : Type u} [Finite ι] (B : ι → Type u)
    [∀ i, CommRing (B i)] :
    Functor.IsDisjointCover fun i ↦ Spec.map (CommRingCat.ofHom (Pi.evalRingHom B i)) := by
  have h := Functor.isDisjointCover_sigmaι fun i ↦ Spec (CommRingCat.of (B i))
  let e := sigmaSpec fun i ↦ CommRingCat.of (B i)
  have he : ∀ i, Sigma.ι (fun i ↦ Spec (CommRingCat.of (B i))) i ≫ e =
      Spec.map (CommRingCat.ofHom (Pi.evalRingHom B i)) :=
    fun i ↦ ι_sigmaSpec (fun i ↦ CommRingCat.of (B i)) i
  refine ⟨fun i ↦ he i ▸ inferInstance, fun {i j a b} hab ↦ ?_, fun s ↦ ?_⟩
  · refine h.eq_of_mem (a := a) (b := b) (e.homeomorph.injective ?_)
    simp only [← he, Scheme.Hom.comp_apply] at hab
    exact hab
  · obtain ⟨i, z, hz⟩ := h.exists_mem ((CategoryTheory.inv e) s)
    refine ⟨i, z, ?_⟩
    rw [← he i, Scheme.Hom.comp_apply, hz, ← Scheme.Hom.comp_apply, IsIso.inv_hom_id]
    rfl

end LanglandsSpectral

namespace LanglandsSpectral.FrameScheme

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {n : ℕ} {c : Fin n → Fin n → H} {m : ℤ} {a : ℕ}

/-- **The union of the parts is smooth.** -/
theorem smooth_unionAlgebra [Algebra.Smooth k H] {C : TwoChartCurve k}
    (hc : FDComod.IsComatrix (k := k) c) {μ : H →ₗ[k] k}
    (hμ : RightComodule.IsNormalizedIntegral μ) (Q : FrameScheme C c m a) :
    Algebra.Smooth k Q.unionAlgebra := by
  have : IsZariskiLocalAtSource @Smooth :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Smooth)
  have hB : ∀ i, Algebra.Smooth k (Localization.Away (Q.f i)) := Q.smooth_away hc hμ
  have hm := isDisjointCover_specMap_evalRingHom fun i ↦ Localization.Away (Q.f i)
  refine RingHom.smooth_algebraMap.1 ((HasRingHomProperty.Spec_iff (P := @Smooth)
    (φ := CommRingCat.ofHom (algebraMap k (∀ i, Localization.Away (Q.f i))))).1
      ((IsZariskiLocalAtSource.iff_of_openCover (P := @Smooth)
        (Scheme.Cover.mkOfCovers Q.ι _ _ hm.exists_mem hm.isOpenImmersion)).2 fun (i : Q.ι) ↦ ?_))
  change Smooth (Spec.map _ ≫ Spec.map _)
  rw [← Spec.map_comp]
  exact (HasRingHomProperty.Spec_iff (P := @Smooth)
    (φ := CommRingCat.ofHom (algebraMap k (Localization.Away (Q.f i))))).2
      (RingHom.smooth_algebraMap.2 (hB i))

/-- The family of the union restricts to the family of a part. -/
theorem exists_hom_partFamily {C : TwoChartCurve k} (Q : FrameScheme C c m a) (i : Q.ι) :
    Nonempty (TwoChartTorsor.Hom (Pi.evalAlgHom k (fun j ↦ Localization.Away (Q.f j)) i)
      (Q.family Q.unionPoint) (Q.partFamily i)) :=
  let ⟨h, _⟩ := Q.exists_hom (S := Q.unionAlgebra)
    (Pi.evalAlgHom k (fun j ↦ Localization.Away (Q.f j)) i)
    (Q.surjective_cech_family Q.unionPoint) (Q.isFrame_frame Q.unionPoint)
    (Q.isPoint_frame Q.unionPoint) (Q.partFamily_spec i).1 (Q.partFamily_spec i).2.1
    (Q.partFamily_spec i).2.2
  ⟨h⟩

variable [IsAlgClosed k] [Algebra.FinitePresentation k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}

/-- **The bundle of the union of the parts is affine and smooth over the stack of bundles.** -/
theorem isSchematicAt_unionPoint (hc : FDComod.IsComatrix (k := k) c)
    (Q : FrameScheme C.toTwoChartCurve c m a) (M₀ : Model (Q.family Q.unionPoint)) :
    (Bun.toBase : Bun X ((Spec (.of H)).asOver (Spec (.of k))) ⥤ _).IsSchematicAt
      (@IsAffineHom ⊓ @Smooth) M₀.obj := by
  let p := (Bun.toBase : Bun X ((Spec (.of H)).asOver (Spec (.of k))) ⥤ _)
  have hp : p.IsStackInGroupoids _ := isStackInGroupoids_spec
  have hJ := Functor.zariskiTopology_over_le_etaleTopology_over (Spec (CommRingCat.of k))
  let M := fun i ↦ (nonempty_model (Q.partFamily i)).some
  let u := fun i ↦ M₀.map (M i) (Q.exists_hom_partFamily i).some
  have hm : Functor.IsDisjointCover fun i ↦ (p.map (u i)).left :=
    isDisjointCover_specMap_evalRingHom fun i ↦ Localization.Away (Q.f i)
  have : IsZariskiLocalAtSource @Smooth :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Smooth)
  have : MorphismProperty.RespectsIso (@Smooth : MorphismProperty Scheme.{u}) :=
    smooth_isStableUnderBaseChange.respectsIso
  have hΔ : p.HasSchematicDiagonal @IsAffineHom := Bun.hasSchematicDiagonal_isAffineHom
  have hM : ∀ i, p.IsSchematicAt @Smooth (M i).obj := fun i t ↦ by
    obtain ⟨d, φ, ψ, h, hψ⟩ := (Q.universalFrames hc).isSchematicAt hc (i := i) (M i) t
    exact ⟨d, φ, ψ, h, hψ.smooth⟩
  have : IsAffineHom (p.obj M₀.obj).hom := inferInstanceAs (IsAffineHom (Spec.map _))
  exact (Functor.isSchematicAt_of_isDisjointCover hp hJ hm hM).inf_isAffineHom hΔ

end LanglandsSpectral.FrameScheme

end
