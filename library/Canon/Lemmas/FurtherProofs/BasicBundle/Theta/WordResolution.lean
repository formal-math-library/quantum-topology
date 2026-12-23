/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.AffineGrassmannian.PointLattice
import Canon.Lemmas.FurtherProofs.BasicBundle.Determinants.Coordinates
import Canon.Lemmas.FurtherProofs.BasicBundle.Determinants.Resolutions
import Canon.Lemmas.FurtherProofs.BasicBundle.Theta.Coordinates
import Canon.Lemmas.FurtherProofs.BasicBundle.Theta.RootMatrix
import Canon.Lemmas.FurtherProofs.BasicBundle.WordValue

/-!
# Resolutions of twisted bundles glued by words

Over the base of a bundle `P` glued by a word the direct image of `V_P ⊗ L` has a resolution, whose
determinant is that of the corner of the word in the representation `V`.

## Main results

* `HopfAlgebra.CellDatum.coeff_word`: the product of a word acts by a product of exponentials.
* `HopfAlgebra.CellDatum.WordBundle.exists_resolution`: the resolution.
-/

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry HopfAlgebra TensorProduct
open ClassicalLanglands ClassicalLanglands.BunG BasicBundle.Theta
open ClassicalLanglands.Picard (TwoChartCover)
open AlgebraicGeometry.DetCohomology
open scoped PowerSeries

namespace HopfAlgebra.CellDatum

variable {H ι X Y : Type} [CommRing H] [HopfAlgebra ℂ H] [AddCommGroup X] [AddCommGroup Y]
  {D : CellDatum ℂ H ι X Y}

attribute [local instance 1100] HahnSeries.powerSeriesAlgebra in
/-- **The product of the root elements of a word acts by a product of exponentials.** -/
theorem coeff_word {n : ℕ} {c : Fin n → Fin n → H} (hc : FDComod.IsComatrix (k := ℂ) c)
    {R A : Type} [CommRing R] [Algebra ℂ R] [CommRing A] [Algebra ℂ A]
    (e : A →ₐ[ℂ] LaurentSeries R) (w : List (ι × A)) :
    (Matrix.of fun i j => (D.word w).toAlgHom (c i j)).map e =
      (w.map fun x => expMatrix (Matrix.of fun a b =>
        PointDerivation.toForm ℂ H (D.rootVector x.1) (c a b)) (e x.2)).prod := by
  induction w with
  | nil =>
    exact (congrArg (Matrix.map · e) (map_comatrix_convOne hc)).trans
      (Matrix.map_one _ (map_zero _) (map_one _))
  | cons x w ih =>
    rw [List.map_cons, List.prod_cons, ← ih, ← D.coeff_x hc]
    refine (congrArg (Matrix.map · e) (map_comatrix_convMul hc (D.x x.1 x.2).val
      (D.word w).val)).trans (Matrix.map_mul.trans (congrArg (· * _) ?_))
    ext1 i j
    exact DFunLike.congr_fun (congrArg Points.toAlgHom (D.map_x e x.1 x.2)) (c i j)

variable [Algebra.FinitePresentation ℂ H] {Z : Over (Spec (CommRingCat.of ℂ))}
  [IsSmoothProjectiveCurve Z.hom] {C : TwoChartCover Z.hom}

/-- **A resolution of `V_P ⊗ L` over a bundle glued by a word**, whose determinant is that of the
corner of the word. -/
theorem WordBundle.exists_resolution (W : D.WordBundle C) (E : C.toTwoChartCurve.Disc)
    {L : Z.left.Modules} (hL : Scheme.Modules.IsLocallyFreeOfRank 1 L) {l : Γ(L, C.U₁)}
    (hl : Scheme.Modules.IsGenerator L l)
    (hN : IsCompl (firstChartSections C l) (Subalgebra.toSubmodule C.toTwoChartCurve.i₁.range))
    (V : FDComod.{0, 0} ℂ H) {n : ℕ} (b : Module.Basis (Fin n) ℂ V) {q : ℕ → ℂ⟦X⟧}
    (hq : ∀ n : ℕ, ∃ c ∈ firstChartSections C l,
      E.exp c = HahnSeries.single (-(n : ℤ) - 1) 1 - (q n : LaurentSeries ℂ)) {p : ℕ}
    {w : List (Matrix (Fin n) (Fin n) (LaurentSeries W.R))ˣ}
    (hw : w.map Units.val = W.w.map (fun x => expMatrix (Matrix.of fun a c =>
      PointDerivation.toForm ℂ H (D.rootVector x.1) (FDComod.coeff V b a c))
        (LaurentSeries.expand E.exp W.R x.2)))
    (hp : ∀ a ∈ w, ∀ i j, ((-p : ℤ) : WithTop ℤ) ≤ (((a⁻¹ : (Matrix (Fin n) (Fin n)
      (LaurentSeries W.R))ˣ) : Matrix (Fin n) (Fin n) (LaurentSeries W.R)) i j).orderTop)
    (hwt : ∀ a ∈ w, ∃ wt : Fin n → ℕ, ∀ i j, (((a⁻¹ : (Matrix (Fin n) (Fin n)
      (LaurentSeries W.R))ˣ) : Matrix (Fin n) (Fin n) (LaurentSeries W.R)) - 1) i j ≠ 0 →
        wt j < wt i) {δ : W.R} (hδ : HasDet (twistedCorner q p w) δ) :
    ∃ ρ : Resolution (Bun.twistedBundle V L W.M.obj) ⟨⊤, isAffineOpen_top (Spec (.of W.R))⟩,
      ρ.res.1.cx.squareDet = (Scheme.ΓSpecIso (.of W.R)).inv δ := by
  obtain ⟨x₀, x₁, x, hx₀, hx₁, hx, h₀, h₁, h₀', h₁', hd⟩ :=
    exists_coordinates W.M W.isGluedBy V b hL hl
  have hc := FDComod.isComatrix_coeff V b
  let S := (Spec (.of W.R)).asOver (Spec (.of ℂ))
  let F : (Total Z.hom S).Modules := Bun.twistedBundle V L W.M.obj
  let σ : W.R ≃+* Γ(S.left, ⊤) := (Scheme.ΓSpecIso (.of W.R)).commRingCatIsoToRingEquiv.symm
  obtain ⟨r, hr⟩ := exists_res_of_coordinates E hN hq σ
    (g := Matrix.of fun i j => (D.word W.w).toAlgHom (FDComod.coeff V b i j))
    (IsUnit.of_mul_eq_one _ (pointMatrix_mul_inv hc (D.word W.w).toAlgHom))
    (pairDiff F ⊤ C.U₀ C.U₁) x₀ x₁ x hx₀ hx₁ hx h₀ h₁ h₀' h₁' hd hp hwt
    ((D.coeff_word hc (LaurentSeries.expand E.exp W.R) W.w).trans (congrArg List.prod hw.symm)) hδ
  have hF : F.IsQuasicoherent :=
    (Bun.isVectorBundle_twistedBundle W.M.obj V hL.isVectorBundle).isQuasicoherent
  have : RingHomInvPair σ.toRingHom σ.symm.toRingHom := RingHomInvPair.of_ringEquiv σ
  have : RingHomInvPair σ.symm.toRingHom σ.toRingHom := RingHomInvPair.of_ringEquiv σ.symm
  let y : (Fin n → W.R ⊗[ℂ] C.toTwoChartCurve.A) ≃ₛₗ[σ.toRingHom]
      Γ(F, box Z.hom S (C.U₀ ⊓ C.U₁) ⊤) :=
    { x.symm with map_smul' := fun r v => x.symm_apply_eq.2 ((hx r _).trans
      (congrArg (r • ·) (x.apply_symm_apply v))).symm }
  have : Module.Projective Γ(S.left, ⊤) Γ(F, box Z.hom S (C.U₀ ⊓ C.U₁) ⊤) :=
    .of_equiv y
  obtain ⟨ρ, hρ⟩ := exists_resolution_squareDet (S := S) (U₀ := ⟨C.U₀, C.isAffineOpen₀⟩)
    (U₁ := ⟨C.U₁, C.isAffineOpen₁⟩) C.sup_eq_top ⟨⊤, isAffineOpen_top (Spec (.of W.R))⟩ r
  exact ⟨ρ, hρ.trans hr⟩

end HopfAlgebra.CellDatum
