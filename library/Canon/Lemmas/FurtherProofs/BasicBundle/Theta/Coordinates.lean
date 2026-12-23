/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Cohomology.AssociatedBundle
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BunBundle
import Canon.Lemmas.FurtherProofs.BasicBundle.Theta.ChartSections
import Canon.Lemmas.FurtherProofs.BasicBundle.Theta.FirstChart
import Canon.Lemmas.FurtherProofs.BasicBundle.Theta.OverlapChart

/-!
# Coordinates of the sections of a twisted bundle over the charts of a curve

Let `P` be a bundle on a curve glued by a point `γ` of the group over the overlap of two charts, `V`
a representation with a basis and `L` a line bundle with a generator over the second chart.  The
sections of `V_P ⊗ L` over the charts and their overlap are vectors of functions on the overlap, and
the difference of the restrictions is given by the matrix of `γ`.

## Main results

* `BasicBundle.Theta.exists_coordinates`: the coordinates.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry HopfAlgebra
open ClassicalLanglands ClassicalLanglands.BunG TensorProduct LanglandsSpectral
open ClassicalLanglands.Picard (TwoChartCurve TwoChartCover)
open ClassicalLanglands.CurveBridge (IsFrame HasFrames)
open AlgebraicGeometry.DetCohomology

namespace ClassicalLanglands.Picard.TwoChartCover

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (C : TwoChartCover X.hom) {R : Type u} [CommRing R] [Algebra k R]

/-- Multiplication by functions in the overlap of the charts. -/
theorem apply_chartFunction_mul {L : X.left.Modules} {l : Γ(L, C.U₀ ⊓ C.U₁)}
    {Θ : R ⊗[k] C.toTwoChartCurve.A ≃+ Γ((Scheme.Modules.pullback (Limits.pullback.fst X.hom
      ((Spec (.of R)).asOver (Spec (.of k))).hom)).obj L, box X.hom _ (C.U₀ ⊓ C.U₁) ⊤)}
    (hΘ : ∀ (r : R) (a : C.toTwoChartCurve.A), Θ (r ⊗ₜ a) =
      (show Γ(((Spec (.of R)).asOver (Spec (.of k))).left, ⊤) from
        (Scheme.ΓSpecIso (.of R)).inv r) •
          pullbackFst L _ ⊤ ((show Γ(X.left, C.U₀ ⊓ C.U₁) from a) • l))
    (g : Γ(Total X.hom ((Spec (.of R)).asOver (Spec (.of k))), box X.hom _ (C.U₀ ⊓ C.U₁) ⊤))
    (z : R ⊗[k] C.toTwoChartCurve.A) :
    Θ (chartFunction (C.overlapChart R) C.overlapChart_mem g * z) = g • Θ z := by
  let S := (Spec (.of R)).asOver (Spec (.of k))
  let W := box X.hom S (C.U₀ ⊓ C.U₁) ⊤
  let σ : R →+* Γ(Total X.hom S, W) :=
    ((snd X S).left.appLE ⊤ W (box_le_preimage _ _)).hom.comp (Scheme.ΓSpecIso (.of R)).inv.hom
  let α : C.toTwoChartCurve.A →+* Γ(Total X.hom S, W) :=
    ((fst X S).left.appLE _ W (box_le_preimage_fst _ _)).hom
  have h (r : R) (a : C.toTwoChartCurve.A) :
      Θ (r ⊗ₜ a) = (σ r * α a) • pullbackFst L _ ⊤ l := by
    rw [hΘ, mul_smul]
    exact congrArg (_ • ·) (Scheme.Modules.pullbackSection_smul L _ _ l)
  have key (w : R ⊗[k] C.toTwoChartCurve.A) : ∃ g : Γ(Total X.hom S, W),
      chartFunction (C.overlapChart R) C.overlapChart_mem g = w ∧ ∀ z, Θ (w * z) = g • Θ z := by
    induction w with
    | zero => exact ⟨0, map_zero _, fun z => by rw [zero_mul, map_zero, zero_smul]⟩
    | add v w hv hw =>
      obtain ⟨g, rfl, hg⟩ := hv
      obtain ⟨h, rfl, hh⟩ := hw
      exact ⟨g + h, map_add _ _ _, fun z => by rw [add_mul, map_add, add_smul, hg, hh]⟩
    | tmul r a =>
      refine ⟨σ r * α a, (map_mul _ _ _).trans ((congrArg₂ (· * ·) (C.chartFunction_snd r _)
        (C.chartFunction_fst a _)).trans (by simp)), fun z => ?_⟩
      induction z with
      | zero => rw [mul_zero, map_zero, smul_zero]
      | add y z hy hz => rw [mul_add, map_add, map_add, smul_add, hy, hz]
      | tmul s b =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, h, h, smul_smul, map_mul, map_mul,
          mul_mul_mul_comm]
  obtain ⟨g', hg, h⟩ := key (chartFunction (C.overlapChart R) C.overlapChart_mem g)
  rw [h, C.bijective_chartFunction_overlapChart.1 hg]

end ClassicalLanglands.Picard.TwoChartCover

namespace BasicBundle.Theta

variable {H R : Type} [CommRing H] [HopfAlgebra ℂ H] [Algebra.FinitePresentation ℂ H]
  {X : Over (Spec (CommRingCat.of ℂ))} [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  [CommRing R] [Algebra ℂ R] {T : TwoChartTorsor H C.toTwoChartCurve R}

/-- **Coordinates of the sections of `V_P ⊗ L`** over the charts. -/
theorem exists_coordinates (M : Model T) {γ : Points ℂ H (R ⊗[ℂ] C.toTwoChartCurve.A)}
    (hT : T.IsGluedBy γ) (V : FDComod.{0, 0} ℂ H) {n : ℕ} (b : Module.Basis (Fin n) ℂ V)
    {L : X.left.Modules} (hL : Scheme.Modules.IsLocallyFreeOfRank 1 L) {l : Γ(L, C.U₁)}
    (hl : Scheme.Modules.IsGenerator L l) :
    let S := (Spec (.of R)).asOver (Spec (.of ℂ))
    let E := Bun.twistedBundle V L M.obj
    let σ (r : R) : Γ(S.left, ⊤) := (Scheme.ΓSpecIso (.of R)).inv r
    ∃ (x₀ : Γ(E, box X.hom S C.U₀ ⊤) →+ (Fin n → R ⊗[ℂ] C.toTwoChartCurve.A))
      (x₁ : Γ(E, box X.hom S C.U₁ ⊤) →+ (Fin n → R ⊗[ℂ] C.toTwoChartCurve.A))
      (x : Γ(E, box X.hom S (C.U₀ ⊓ C.U₁) ⊤) ≃+ (Fin n → R ⊗[ℂ] C.toTwoChartCurve.A)),
      (∀ r m, x₀ (σ r • m) = r • x₀ m) ∧ (∀ r m, x₁ (σ r • m) = r • x₁ m) ∧
      (∀ r m, x (σ r • m) = r • x m) ∧ Function.Injective x₀ ∧ Function.Injective x₁ ∧
      (∀ v, v ∈ Set.range x₀ ↔
        ∀ i, v i ∈ LinearMap.range ((firstChartSections C l).subtype.lTensor R)) ∧
      (∀ v, v ∈ Set.range x₁ ↔
        ∀ i, v i ∈ LinearMap.range (C.toTwoChartCurve.i₁.toLinearMap.lTensor R)) ∧
      ∀ m, x (pairDiff E ⊤ C.U₀ C.U₁ m) =
        (Matrix.of fun i j => γ.toAlgHom (FDComod.coeff V b i j)).mulVec (x₁ m.2) - x₀ m.1 := by
  intro S E σ
  have hLq : L.IsQuasicoherent := hL.isVectorBundle.isQuasicoherent
  let P := (Scheme.Modules.pullback (Limits.pullback.fst X.hom S.hom)).obj L
  let F : (Total X.hom S).Modules := M.E.associatedBundle V
  have hF : F.IsQuasicoherent := M.E.isQuasicoherent_associatedBundle V
  have hP : P.IsQuasicoherent := Scheme.Modules.isQuasicoherent_pullback_obj _ L
  let W := box X.hom S (C.U₀ ⊓ C.U₁) ⊤
  let ρ (U : X.left.Opens) (r : R) : Γ(Total X.hom S, box X.hom S U ⊤) :=
    (snd X S).left.appLE ⊤ _ (box_le_preimage U ⊤) (σ r)
  obtain ⟨e₀, e₁, g, he₀, he₁, hg, hge⟩ := M.exists_frames hT V b C.overlapChart_mem
  have hl' : Function.Bijective fun a : Γ(X.left, C.U₀ ⊓ C.U₁) => a • L.res inf_le_right l :=
    hl _ inf_le_right
  have hinj {U : X.left.Opens} (h : C.U₀ ⊓ C.U₁ ≤ U) : Function.Injective (L.res h) := by
    have := CurveBridge.isIntegral X.hom
    have := C.nonempty_inf
    have : Nonempty U := C.nonempty_inf.map fun x => ⟨x.1, h x.2⟩
    have hf := CurveBridge.toFibre_injective (CurveBridge.hasFrames_of_isVectorBundle
      hL.isVectorBundle) U
    exact fun s t hst => hf ((CurveBridge.toFibre_res h s).symm.trans
      ((congrArg _ hst).trans (CurveBridge.toFibre_res h t)))
  let inst : Algebra ℂ Γ(X.left, C.U₀ ⊓ C.U₁) := inferInstanceAs (Algebra ℂ C.toTwoChartCurve.A)
  have halg : algebraMap ℂ Γ(X.left, C.U₀ ⊓ C.U₁) = CurveBridge.constants X.hom _ := rfl
  obtain ⟨Θ, hΘ⟩ := exists_function_equiv (L := L) C.isAffineOpen_inf R halg hl'
  obtain ⟨y₀, hy₀, hr₀, hs₀, hres₀⟩ := exists_restriction C.isAffineOpen₀ halg inf_le_left hl'
    (hinj _) (N := firstChartSections C l) (fun a => Iff.rfl) Θ hΘ
  obtain ⟨y₁, hy₁, hr₁, hs₁, hres₁⟩ := exists_restriction C.isAffineOpen₁ halg inf_le_right hl'
    (hinj _) (N := LinearMap.range C.toTwoChartCurve.i₁.toLinearMap) (fun a => by
      constructor
      · rintro ⟨c, rfl⟩
        exact ⟨(show Γ(X.left, C.U₁) from c) • l, Scheme.Modules.res_smul _ _ _⟩
      · rintro ⟨c, hc⟩
        obtain ⟨d, rfl⟩ := (hl C.U₁ le_rfl).2 c
        exact ⟨d, hl'.1 (.trans ((Scheme.Modules.res_smul _ _ _).trans
          (congrArg _ (Scheme.Modules.res_res _ _ l))).symm hc)⟩)
    Θ hΘ
  have hS : IsAffineOpen (⊤ : S.left.Opens) := isAffineOpen_top (Spec (.of R))
  obtain ⟨B₀, hB₀', hB₀⟩ := Scheme.Modules.exists_tensorObj_equiv (N := P) he₀ le_rfl
    (isAffineOpen_box C.isAffineOpen₀ hS)
  obtain ⟨B₁, hB₁', hB₁⟩ := Scheme.Modules.exists_tensorObj_equiv (N := P) he₁ le_rfl
    (isAffineOpen_box C.isAffineOpen₁ hS)
  obtain ⟨B, hB', hB⟩ := Scheme.Modules.exists_tensorObj_equiv (N := P) he₀
    (box_mono inf_le_left le_rfl) (isAffineOpen_box C.isAffineOpen_inf hS)
  let x : Γ(E, W) ≃+ (Fin n → R ⊗[ℂ] C.toTwoChartCurve.A) :=
    B.symm.trans (AddEquiv.piCongrRight fun _ => Θ.symm)
  let x₀ : Γ(E, box X.hom S C.U₀ ⊤) →+ (Fin n → R ⊗[ℂ] C.toTwoChartCurve.A) :=
    (y₀.compLeft (Fin n)).comp B₀.symm.toAddMonoidHom
  let x₁ : Γ(E, box X.hom S C.U₁ ⊤) →+ (Fin n → R ⊗[ℂ] C.toTwoChartCurve.A) :=
    (y₁.compLeft (Fin n)).comp B₁.symm.toAddMonoidHom
  have hx v : x (B fun i => Θ (v i)) = v :=
    (congrArg (fun a i => Θ.symm (a i)) (B.symm_apply_apply _)).trans
      (funext fun i => Θ.symm_apply_apply _)
  have hΘg := C.apply_chartFunction_mul (Θ := Θ) hΘ
  have hΘr r z : Θ (r • z) = σ r • Θ z := by
    refine Eq.trans ?_ (hΘg (ρ _ r) z)
    refine congrArg Θ (Eq.trans ?_ (congrArg (· * z) (C.chartFunction_snd r _).symm))
    exact Algebra.smul_def r z
  have h₀ m : x (resBox inf_le_left m) = x₀ m := by
    obtain ⟨a, rfl⟩ := B₀.surjective m
    refine Eq.trans (congrArg x ?_) ((hx fun i => y₀ (a i)).trans ?_)
    · rw [hB, hB₀]
      refine (map_sum _ _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
      refine (Scheme.Modules.res_tensorProductSection_tmul F P _ _ _).trans (congrArg _ ?_)
      exact congrArg₂ (· ⊗ₜ ·) (Scheme.Modules.res_res _ _ _) (hres₀ _)
    · exact congrArg (fun a i => y₀ (a i)) (B₀.symm_apply_apply a).symm
  have h₁ m : x (resBox inf_le_right m) =
      (Matrix.of fun i j => γ.toAlgHom (FDComod.coeff V b i j)).mulVec (x₁ m) := by
    obtain ⟨a, rfl⟩ := B₁.surjective m
    refine Eq.trans (congrArg x ?_) ((hx ((Matrix.of fun i j =>
      γ.toAlgHom (FDComod.coeff V b i j)).mulVec fun j => y₁ (a j))).trans ?_)
    · rw [hB, hB₁]
      refine (map_sum _ _ _).trans (Eq.trans (Finset.sum_congr rfl fun j _ => ?_)
        ((Scheme.Modules.sum_tensorProductSection_change hge fun j => Θ (y₁ (a j))).trans
          (Finset.sum_congr rfl fun i _ => ?_)))
      · refine (Scheme.Modules.res_tensorProductSection_tmul F P _ _ _).trans (congrArg _ ?_)
        exact congrArg₂ (· ⊗ₜ ·) (Scheme.Modules.res_res _ _ _) (hres₁ _)
      · refine congrArg _ (congrArg (_ ⊗ₜ ·) ((map_sum Θ _ _).trans
          (Finset.sum_congr rfl fun j _ => ?_)).symm)
        exact (congrArg (fun c => Θ (c * y₁ (a j))) (hg i j).symm).trans (hΘg _ _)
    · exact congrArg (fun a => Matrix.mulVec _ fun i => y₁ (a i)) (B₁.symm_apply_apply a).symm
  refine ⟨x₀, x₁, x, fun r m => ?_, fun r m => ?_, fun r m => ?_, ?_, ?_, fun v => ?_, fun v => ?_,
    fun m => ?_⟩
  · have h : B₀.symm (σ r • m) = ρ _ r • B₀.symm m := B₀.symm_apply_eq.2
      ((hB₀' (ρ _ r) _).trans (congrArg (ρ _ r • ·) (B₀.apply_symm_apply m))).symm
    exact funext fun i => (congrArg (fun a => y₀ (a i)) h).trans (hs₀ r _)
  · have h : B₁.symm (σ r • m) = ρ _ r • B₁.symm m := B₁.symm_apply_eq.2
      ((hB₁' (ρ _ r) _).trans (congrArg (ρ _ r • ·) (B₁.apply_symm_apply m))).symm
    exact funext fun i => (congrArg (fun a => y₁ (a i)) h).trans (hs₁ r _)
  · obtain ⟨v, rfl⟩ := x.symm.surjective m
    refine Eq.trans (congrArg x ((hB' (ρ _ r) fun i => Θ (v i)).symm.trans
      (congrArg B (funext fun i => (hΘr r (v i)).symm)))) ((hx (r • v)).trans ?_)
    exact congrArg (r • ·) (x.apply_symm_apply v).symm
  · exact fun m m' h => B₀.symm.injective (funext fun i => hy₀ (congrFun h i))
  · exact fun m m' h => B₁.symm.injective (funext fun i => hy₁ (congrFun h i))
  · constructor
    · rintro ⟨m, rfl⟩ i
      exact hr₀.le ⟨_, rfl⟩
    · intro h
      choose a ha using fun i => hr₀.ge (h i)
      exact ⟨B₀ a, funext fun i =>
        (congrArg (fun a => y₀ (a i)) (B₀.symm_apply_apply a)).trans (ha i)⟩
  · have hr := hr₁.trans (congrArg SetLike.coe (LinearMap.lTensor_range (Q := R)
      (g := C.toTwoChartCurve.i₁.toLinearMap)).symm)
    constructor
    · rintro ⟨m, rfl⟩ i
      exact hr.le ⟨_, rfl⟩
    · intro h
      choose a ha using fun i => hr.ge (h i)
      exact ⟨B₁ a, funext fun i =>
        (congrArg (fun a => y₁ (a i)) (B₁.symm_apply_apply a)).trans (ha i)⟩
  · exact (map_sub x _ _).trans (congrArg₂ (· - ·) (h₁ m.2) (h₀ m.1))

end BasicBundle.Theta
