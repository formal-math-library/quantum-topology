/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ClassicalLanglands.DetCohomology
import Canon.Lemmas.ClassicalLanglands.AssociatedBundle.ComparisonFrame
import Canon.Lemmas.ClassicalLanglands.BunG.Atlas.Model
import Canon.Lemmas.ClassicalLanglands.BunG.Charts.OpenPair
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.SectionRowsMaps
import Canon.Lemmas.FurtherProofs.BasicBundle.Words

/-!
# Frames of the bundle of a representation from trivialisations of the torsor

A trivialisation of a torsor over an affine chart gives a frame of the vector bundle of a
representation with a basis.  For a bundle on a curve glued by a point of the group over the overlap
of two charts the frames over the charts are related by the matrix of this point.

## Main results

* `LanglandsSpectral.exists_isFrame_of_hom`: the frame of a trivialisation over a chart.
* `ClassicalLanglands.BunG.Model.exists_frames`: the frames over the two charts of a curve.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry HopfAlgebra
open BeilinsonDrinfeldGrassmannian ClassicalLanglands ClassicalLanglands.BunG LanglandsSpectral
open ClassicalLanglands.BunG.Chart TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve TwoChartCover)
open ClassicalLanglands.CurveBridge (IsFrame)
open AlgebraicGeometry.DetCohomology

namespace HopfAlgebra.AffineTorsor

variable {k H B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  {T : AffineTorsor k H B} {n : ℕ} {c : Fin n → Fin n → H}

/-- The entries of a row of a comatrix at a trivialisation are a row. -/
theorem comp_mem_rows (hc : FDComod.IsComatrix (k := k) c)
    (τ : Hom (Algebra.ofId k B) (unit k H) T) (i : Fin n) :
    (fun j => τ.toAlgHom (c i j)) ∈ T.rows c := by
  refine (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).2 fun j => ?_
  refine (τ.isEquivariant.apply (c i j)).symm.trans ?_
  have h : (RightComodule.self k H).coact (c i j) = ∑ l, c i l ⊗ₜ c l j := hc.1 i j
  rw [h]
  simp

/-- The rows of a trivialisation in terms of those of a translate. -/
theorem toAlgHom_eq_sum_translateLeft (hc : FDComod.IsComatrix (k := k) c) (γ : Points k H B)
    (τ : Hom (Algebra.ofId k B) (unit k H) T) (j l : Fin n) :
    τ.toAlgHom (antipode k (c l j)) = ∑ i, algebraMap B T (γ.toAlgHom (c i j)) *
      (translateLeft γ τ).toAlgHom (antipode k (c l i)) := by
  have h (i) : (translateLeft γ τ).toAlgHom (antipode k (c l i)) =
      ∑ p, algebraMap B T (γ.toAlgHom (antipode k (c p i))) * τ.toAlgHom (antipode k (c l p)) := by
    refine (AlgHom.convMul_apply _ _ _).trans ?_
    have h' : Coalgebra.comul (R := k) (antipode k (c l i)) =
        ∑ p, antipode k (c p i) ⊗ₜ antipode k (c l p) := hc.transpose_antipode.1 i l
    rw [h', map_sum]
    exact Finset.sum_congr rfl fun p _ => Algebra.TensorProduct.lift_tmul ..
  simp only [h, Finset.mul_sum, ← mul_assoc, ← map_mul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, ← map_sum, mul_comm (c _ j), hc.sum_antipode_mul]
  rw [Finset.sum_eq_single j (fun p _ hp => by simp [hp]) (by simp)]
  simp

end HopfAlgebra.AffineTorsor

namespace LanglandsSpectral

variable {k H B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
  [CommRing B] [Algebra k B] {Y : Over (Spec (CommRingCat.of k))}
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y} {T : AffineTorsor k H B}
  {j : (Spec (.of B)).asOver (Spec (.of k)) ⟶ Y}
  {q : (Spec (.of T)).asOver (Spec (.of k)) ⟶ P.tot}

/-- **A trivialisation over a chart gives a frame** of the bundle of a representation with a
basis. -/
theorem exists_isFrame_of_hom (hq : IsBaseChange T.torsor P j q) {U : Y.left.Opens}
    (hU : ∀ x, j.left x ∈ U) (hj : IsOpenImmersion j.left) (hU' : U ≤ j.left.opensRange)
    {V : FDComod.{u, u} k H} {n : ℕ} (b : Module.Basis (Fin n) k V)
    (τ : AffineTorsor.Hom (Algebra.ofId k B) (AffineTorsor.unit k H) T) :
    ∃ e : Fin n → Γ(P.associatedBundle V, U), IsFrame _ e ∧ ∀ i l,
      (bundleRows hq hU b (e i) : Fin n → T) l =
        τ.toAlgHom (antipode k (FDComod.coeff V b l i)) := by
  have hc := FDComod.isComatrix_coeff V b
  choose e he using fun i => (bijective_bundleRows hq hU b hj hU').2
    ⟨_, AffineTorsor.comp_mem_rows hc.transpose_antipode τ i⟩
  have he' (i l) : (bundleRows hq hU b (e i) : Fin n → T) l =
      τ.toAlgHom (antipode k (FDComod.coeff V b l i)) := by rw [he]
  refine ⟨e, ?_, he'⟩
  obtain rfl : n = Module.finrank k V := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  refine P.isFrame_of_span ?_
  have hf := bijective_funMap hq hU hj hU'
  choose a ha using fun l i => hf.2 (τ.toAlgHom (FDComod.coeff V b i l))
  have hrow (i l) : funMap hq hU (TensorProduct.equivFinsuppOfBasisRight b (show equivariantSections
      Y.hom P.proj.left P.schemeAct P.schemeAct_proj V U from e i).1 l) =
      τ.toAlgHom (antipode k (FDComod.coeff V b l i)) := he' i l
  have hsmul (r : totalSections Y.hom P.proj.left U) (z : totalSections Y.hom P.proj.left U ⊗[k] V)
      (i) : TensorProduct.equivFinsuppOfBasisRight b (r • z) i =
        r * TensorProduct.equivFinsuppOfBasisRight b z i := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [smul_add, map_add, Finsupp.add_apply, hx, hy, mul_add]
    | tmul x v =>
      rw [TensorProduct.smul_tmul', TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply,
        TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply, smul_eq_mul, mul_smul_comm]
  rw [AlgebraicGeometry.SchemeTorsor.IsSpanning, ← top_le_iff,
    ← (Algebra.TensorProduct.basis (totalSections Y.hom P.proj.left U) b).span_eq,
    Submodule.span_le]
  rintro _ ⟨l, rfl⟩
  rw [SetLike.mem_coe, Algebra.TensorProduct.basis_apply,
    show (1 : totalSections Y.hom P.proj.left U) ⊗ₜ[k] b l = ∑ i, a l i •
      (show equivariantSections Y.hom P.proj.left P.schemeAct P.schemeAct_proj V U from e i).1 from
      (TensorProduct.equivFinsuppOfBasisRight b).injective (Finsupp.ext fun i => hf.1 ?_)]
  · exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · simp only [map_sum, Finsupp.finsetSum_apply, hsmul, map_mul, hrow, ha]
    simp only [← map_mul, ← map_sum, mul_comm (FDComod.coeff V b _ l), hc.sum_antipode_mul]
    rw [TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply, b.repr_self,
      Finsupp.single_apply]
    rcases eq_or_ne l i with rfl | h
    · simp
    · simp [h, h.symm]

end LanglandsSpectral

variable {k H R : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom} [CommRing R] [Algebra k R]
  {T : TwoChartTorsor H C.toTwoChartCurve R}

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- The image of a chart of a product. -/
theorem AlgebraicGeometry.coe_box_eq_range_prodChart {A : Type u} [CommRing A] [Algebra k A]
    (ι : (Spec (.of A)).asOver (Spec (.of k)) ⟶ X) {U : X.left.Opens}
    (hU : Set.range ι.left = U) :
    (box X.hom ((Spec (.of R)).asOver (Spec (.of k))) U ⊤ : Set (Total X.hom _)) =
      Set.range (prodChart ι R).left := by
  have h := Scheme.image_preimage_eq_of_isPullback
    ((isPullback_prodChart ι R).map (Over.forget _)).flip Set.univ
  rw [Set.preimage_univ, Set.image_univ, Set.image_univ] at h
  refine Eq.trans ?_ h.symm
  refine Eq.trans ?_ (congrArg (Set.preimage _) hU).symm
  exact Set.inter_univ _

variable (C R) in
/-- The overlap of the charts, as a chart of `X × Spec R`. -/
abbrev ClassicalLanglands.Picard.TwoChartCover.overlapChart :
    (Spec (.of (R ⊗[k] C.toTwoChartCurve.A))).asOver (Spec (.of k)) ⟶
      X ⊗ (Spec (.of R)).asOver (Spec (.of k)) :=
  algHomEquivSpec ((C.toTwoChartCurve.res₀ R).restrictScalars k) ≫ C.chart₀ R

namespace ClassicalLanglands.BunG.Model

/-- **Frames of the bundle of a representation over the charts**, for a bundle glued by the point
`γ`: on the overlap they are related by the matrix of `γ`. -/
theorem exists_frames (M : Model T) {γ : Points k H (R ⊗[k] C.toTwoChartCurve.A)}
    (hT : T.IsGluedBy γ) (V : FDComod.{u, u} k H) {n : ℕ} (b : Module.Basis (Fin n) k V)
    (hU : ∀ x, (C.overlapChart R).left x ∈
      box X.hom ((Spec (.of R)).asOver (Spec (.of k))) (C.U₀ ⊓ C.U₁) ⊤) :
    ∃ (e₀ : Fin n → Γ(M.E.associatedBundle V,
        box X.hom ((Spec (.of R)).asOver (Spec (.of k))) C.U₀ ⊤))
      (e₁ : Fin n → Γ(M.E.associatedBundle V,
        box X.hom ((Spec (.of R)).asOver (Spec (.of k))) C.U₁ ⊤))
      (g : Fin n → Fin n → Γ(Total X.hom ((Spec (.of R)).asOver (Spec (.of k))),
        box X.hom ((Spec (.of R)).asOver (Spec (.of k))) (C.U₀ ⊓ C.U₁) ⊤)),
      IsFrame _ e₀ ∧ IsFrame _ e₁ ∧
      (∀ i j, LanglandsSpectral.chartFunction (C.overlapChart R) hU (g i j) =
        γ.toAlgHom (FDComod.coeff V b i j)) ∧
      ∀ j, (M.E.associatedBundle V).res (box_mono inf_le_right le_rfl) (e₁ j) =
        ∑ i, g i j • (M.E.associatedBundle V).res (box_mono inf_le_left le_rfl) (e₀ i) := by
  obtain ⟨τ₀, τ₁, hτ⟩ := hT
  have hj := C.isOpenPair_chart R
  have hr₀ := coe_box_eq_range_prodChart (R := R) C.ι₀ C.isAffineOpen₀.range_fromSpec
  have hr₁ := coe_box_eq_range_prodChart (R := R) C.ι₁ C.isAffineOpen₁.range_fromSpec
  obtain ⟨e₀, he₀, hrow₀⟩ := exists_isFrame_of_hom M.isRealisation.isBaseChange₀
    (fun x => hr₀.ge ⟨x, rfl⟩) hj.left (fun x hx => hr₀.le hx) b τ₀
  obtain ⟨e₁, he₁, hrow₁⟩ := exists_isFrame_of_hom M.isRealisation.isBaseChange₁
    (fun x => hr₁.ge ⟨x, rfl⟩) hj.right (fun x hx => hr₁.le hx) b τ₁
  have hover : IsOpenImmersion (C.overlapChart R).left :=
    isOpenImmersion_inter hj (C.isPullback_chart R)
  have hrange : box X.hom ((Spec (.of R)).asOver (Spec (.of k))) (C.U₀ ⊓ C.U₁) ⊤ ≤
      (C.overlapChart R).left.opensRange := fun x hx =>
    (coe_openLeft_inf_openRight hj (C.isPullback_chart R)).le
      ⟨hr₀.le (box_mono inf_le_left le_rfl hx), hr₁.le (box_mono inf_le_right le_rfl hx)⟩
  have hbij := bijective_chartFunction (j := C.overlapChart R) hU hrange
  choose g hg using fun i j => hbij.2 (γ.toAlgHom (FDComod.coeff V b i j))
  refine ⟨e₀, e₁, g, he₀, he₁, hg, fun j => ?_⟩
  have hq := T.ι₀.isBaseChange.comp M.isRealisation.isBaseChange₀
  refine (bijective_bundleRows hq hU b hover hrange).1 ?_
  have h₁ := bundleRows_map M.isRealisation.isBaseChange₁ (fun x => hr₁.ge ⟨x, rfl⟩) b hq hU T.ι₁
    M.isRealisation.comm.symm (box_mono inf_le_right le_rfl) (e₁ j)
  have h₀ (i) := bundleRows_map M.isRealisation.isBaseChange₀ (fun x => hr₀.ge ⟨x, rfl⟩) b hq hU
    T.ι₀ rfl (box_mono inf_le_left le_rfl) (e₀ i)
  refine h₁.trans (.trans ?_ ((map_sum _ _ _).trans (Finset.sum_congr rfl fun i _ =>
    (bundleRows_smul hq hU b _ _).trans (congrArg₂ (· • ·) (hg i j) (h₀ i)))).symm)
  refine Subtype.ext (funext fun l => ?_)
  have key := AffineTorsor.toAlgHom_eq_sum_translateLeft (FDComod.isComatrix_coeff V b) γ
    (T.ι₁.comp τ₁ fun _ => (AlgHom.commutes _ _).symm) j l
  rw [hτ] at key
  refine (congrArg T.ι₁.toAlgHom (hrow₁ j l)).trans (key.trans ?_)
  rw [Submodule.coe_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => (congrArg (_ * ·) (congrArg T.ι₀.toAlgHom
    (hrow₀ i l)).symm).trans (Algebra.smul_def _ _).symm

end ClassicalLanglands.BunG.Model
