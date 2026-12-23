import Canon.Published2.DehnTwist.Band
import Mathlib

/-!
# Two annular bands in the torus

## Main definitions and results

* `Published2.Links.firstBand`, `Published2.Links.secondBand`: bands round the two factors.
* `Published2.Links.firstBand_apply`, `Published2.Links.secondBand_apply`: their values.
* `Published2.Links.exists_square`: the two bands overlap in a square.
* `Published2.Links.exists_square_symm`: overlapping in a square is symmetric.
-/

open scoped Manifold ContDiff
open Published2.DehnTwist Set Topology

noncomputable section

namespace Published2.Links

local notation "𝔼₁" => EuclideanSpace ℝ (Fin 1)

private theorem bijective_of_comp {A : 𝔼₁ →L[ℝ] 𝔼₁} {C : 𝔼₁ →L[ℝ] ℂ} {B : 𝔼₁ →L[ℝ] ℝ}
    {M G : ℝ →L[ℝ] ℂ} {v : 𝔼₁} (h : C.comp A = M.comp B) (hM : M = G) (hG : G 1 ≠ 0)
    (hB : B v = 1) : Function.Bijective A := by
  have hv : A v ≠ 0 := fun h0 => hG <| calc
    G 1 = M (B v) := by rw [hM, hB]
    _ = C (A v) := (DFunLike.congr_fun h v).symm
    _ = 0 := by rw [h0, map_zero]
  have hw : A v 0 ≠ 0 := fun h0 => hv (by
    ext i
    rw [Subsingleton.elim i 0]
    first
    | exact h0
    | simpa using h0)
  have hs : Function.Surjective A := fun y => ⟨(y 0 / A v 0) • v, by
    rw [map_smul]
    ext i
    rw [Subsingleton.elim i 0]
    first
    | exact div_mul_cancel₀ _ hw
    | simp [hw]⟩
  exact ⟨(LinearMap.injective_iff_surjective (f := (A : 𝔼₁ →ₗ[ℝ] 𝔼₁))).2 hs, hs⟩

private theorem bijective_of_prod {D : 𝔼₁ × 𝔼₁ →L[ℝ] 𝔼₁ × 𝔼₁} {A : 𝔼₁ →L[ℝ] 𝔼₁}
    {P₁ Q₁ P₂ Q₂ : 𝔼₁ × 𝔼₁ →L[ℝ] 𝔼₁}
    (hP₁ : P₁ = ContinuousLinearMap.fst ℝ 𝔼₁ 𝔼₁) (hQ₁ : Q₁ = ContinuousLinearMap.fst ℝ 𝔼₁ 𝔼₁)
    (hP₂ : P₂ = ContinuousLinearMap.snd ℝ 𝔼₁ 𝔼₁) (hQ₂ : Q₂ = ContinuousLinearMap.snd ℝ 𝔼₁ 𝔼₁)
    (h₁ : Q₁ = P₁.comp D) (h₂ : A.comp Q₂ = P₂.comp D) (hA : Function.Bijective A) :
    Function.Bijective D := by
  rw [hP₁, hQ₁] at h₁
  rw [hP₂, hQ₂] at h₂
  have a₁ : ∀ w, (D w).1 = w.1 := fun w => (DFunLike.congr_fun h₁ w).symm
  have a₂ : ∀ w, (D w).2 = A w.2 := fun w => (DFunLike.congr_fun h₂ w).symm
  refine ⟨fun w w' h => Prod.ext ?_ (hA.1 ?_), fun y => ?_⟩
  · exact (a₁ w).symm.trans ((congrArg Prod.fst h).trans (a₁ w'))
  · exact (a₂ w).symm.trans ((congrArg Prod.snd h).trans (a₂ w'))
  · obtain ⟨u, hu⟩ := hA.2 y.2
    exact ⟨(y.1, u), Prod.ext (a₁ _) ((a₂ _).trans hu)⟩

private def bandArc (t : Icc (0 : ℝ) 1) : Circle := Circle.exp (t - 1 / 2)

private def bandExp (s : ℝ) : ℂ := ((Circle.exp (s - 1 / 2) : Circle) : ℂ)

private def bandMap (p : Circle × Icc (0 : ℝ) 1) : Circle × Circle := (p.1, bandArc p.2)

private theorem hasDerivAt_bandExp (s : ℝ) : HasDerivAt bandExp
    (Complex.exp (((s - 1 / 2 : ℝ) : ℂ) * Complex.I) * (((1 : ℝ) : ℂ) * Complex.I)) s := by
  have h : bandExp = fun s : ℝ => Complex.exp (((s - 1 / 2 : ℝ) : ℂ) * Complex.I) :=
    funext fun s => Circle.coe_exp _
  rw [h]
  exact (((hasDerivAt_id s).sub_const (1 / 2)).ofReal_comp.mul_const Complex.I).cexp

private theorem contMDiff_val :
    ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ (Subtype.val : Icc (0 : ℝ) 1 → ℝ) :=
  contMDiff_subtype_coe_Icc

private theorem contMDiff_bandArc : ContMDiff (𝓡∂ 1) (𝓡 1) ∞ bandArc := by
  have hexp : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ (fun s : ℝ => Circle.exp s) := by
    first
    | exact contMDiff_circleExp
    | exact contMDiff_circleExp.of_le le_top
  have hsub : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun s : ℝ => s - 1 / 2) :=
    (contDiff_id.sub contDiff_const).contMDiff
  exact (hexp.comp hsub).comp contMDiff_val

private theorem contMDiff_circle_coe :
    ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle => (z : ℂ)) := by
  haveI : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  first
  | exact contMDiff_coe_sphere
  | exact contMDiff_coe_sphere (E := ℂ) (n := 1)
  | exact contMDiff_coe_sphere.of_le le_top
  | (set_option backward.isDefEq.respectTransparency false in exact contMDiff_coe_sphere)

private theorem bijective_bandArc (t : Icc (0 : ℝ) 1) :
    Function.Bijective (mfderiv (𝓡∂ 1) (𝓡 1) bandArc t) := by
  have hG : fderiv ℝ bandExp (t : ℝ) 1 ≠ 0 := by
    change deriv bandExp (t : ℝ) ≠ 0
    rw [(hasDerivAt_bandExp t).deriv]
    exact mul_ne_zero (Complex.exp_ne_zero _) (by simp)
  have hg₁ : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) (bandArc t) :=
    contMDiff_circle_coe.mdifferentiable (by simp) _
  have hg₂ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) bandExp (Subtype.val t) :=
    (hasDerivAt_bandExp t).differentiableAt.mdifferentiableAt
  have h₁ := mfderiv_comp (f := bandArc) t hg₁ (contMDiff_bandArc.mdifferentiable (by simp) t)
  have h₂ := mfderiv_comp (f := (Subtype.val : Icc (0 : ℝ) 1 → ℝ)) t hg₂
    (contMDiff_val.mdifferentiable (by simp) t)
  have h₃ : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) bandExp (Subtype.val t) = fderiv ℝ bandExp (Subtype.val t) :=
    mfderiv_eq_fderiv
  exact bijective_of_comp (A := mfderiv (𝓡∂ 1) (𝓡 1) bandArc t)
    (C := mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) (bandArc t))
    (B := mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) t)
    (M := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) bandExp (Subtype.val t))
    (G := fderiv ℝ bandExp (Subtype.val t))
    (h₁.symm.trans h₂) h₃ hG (mfderiv_subtype_coe_Icc_one t)

private theorem contMDiff_bandMap :
    ContMDiff ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡 1)) ∞ bandMap :=
  ContMDiff.prodMk contMDiff_fst (contMDiff_bandArc.comp contMDiff_snd)

private theorem injective_bandArc : Function.Injective bandArc := fun s t h => by
  have h' : Real.sin ((s : ℝ) - 1 / 2) = Real.sin ((t : ℝ) - 1 / 2) := by
    have h2 : ((Circle.exp ((s : ℝ) - 1 / 2) : Circle) : ℂ).im =
        ((Circle.exp ((t : ℝ) - 1 / 2) : Circle) : ℂ).im :=
      congrArg (fun z : Circle => (z : ℂ).im) h
    rwa [Circle.coe_exp, Circle.coe_exp, Complex.exp_ofReal_mul_I_im,
      Complex.exp_ofReal_mul_I_im] at h2
  have hpi := Real.pi_gt_three
  have hs0 := s.2.1
  have hs1 := s.2.2
  have ht0 := t.2.1
  have ht1 := t.2.2
  have h3 := Real.injOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ h'
  exact Subtype.ext (by linarith)

private theorem isEmbedding_bandMap : IsEmbedding bandMap := by
  have hinj : Function.Injective bandMap := fun p q h => by
    simp only [bandMap, Prod.mk.injEq] at h
    exact Prod.ext h.1 (injective_bandArc h.2)
  exact (Continuous.isClosedEmbedding contMDiff_bandMap.continuous hinj).isEmbedding

private theorem bijective_bandMap (p : Circle × Icc (0 : ℝ) 1) : Function.Bijective
    (mfderiv ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡 1)) bandMap p) := by
  have hd := contMDiff_bandMap.mdifferentiable (by simp) p
  have hf : MDifferentiableAt ((𝓡 1).prod (𝓡 1)) (𝓡 1)
      (Prod.fst : Circle × Circle → Circle) (bandMap p) := mdifferentiableAt_fst
  have hs : MDifferentiableAt ((𝓡 1).prod (𝓡 1)) (𝓡 1)
      (Prod.snd : Circle × Circle → Circle) (bandMap p) := mdifferentiableAt_snd
  have hs' : MDifferentiableAt ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 1)
      (Prod.snd : Circle × Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1) p := mdifferentiableAt_snd
  have ha : MDifferentiableAt (𝓡∂ 1) (𝓡 1) bandArc (Prod.snd p) :=
    contMDiff_bandArc.mdifferentiable (by simp) _
  have h₁ := mfderiv_comp (f := bandMap) p hf hd
  have h₂ := mfderiv_comp (f := bandMap) p hs hd
  have h₃ := mfderiv_comp (f := (Prod.snd : Circle × Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1)) p ha hs'
  have e₁ : mfderiv ((𝓡 1).prod (𝓡 1)) (𝓡 1) (Prod.fst : Circle × Circle → Circle) (bandMap p) =
      ContinuousLinearMap.fst ℝ (TangentSpace (𝓡 1) (bandMap p).1)
        (TangentSpace (𝓡 1) (bandMap p).2) := mfderiv_fst
  have e₂ : mfderiv ((𝓡 1).prod (𝓡∂ 1)) (𝓡 1) (Prod.fst : Circle × Icc (0 : ℝ) 1 → Circle) p =
      ContinuousLinearMap.fst ℝ (TangentSpace (𝓡 1) p.1) (TangentSpace (𝓡∂ 1) p.2) := mfderiv_fst
  have e₃ : mfderiv ((𝓡 1).prod (𝓡 1)) (𝓡 1) (Prod.snd : Circle × Circle → Circle) (bandMap p) =
      ContinuousLinearMap.snd ℝ (TangentSpace (𝓡 1) (bandMap p).1)
        (TangentSpace (𝓡 1) (bandMap p).2) := mfderiv_snd
  have e₄ : mfderiv ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 1)
      (Prod.snd : Circle × Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1) p =
      ContinuousLinearMap.snd ℝ (TangentSpace (𝓡 1) p.1) (TangentSpace (𝓡∂ 1) p.2) := mfderiv_snd
  exact bijective_of_prod
    (D := mfderiv ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡 1)) bandMap p)
    (A := mfderiv (𝓡∂ 1) (𝓡 1) bandArc p.2)
    (P₁ := mfderiv ((𝓡 1).prod (𝓡 1)) (𝓡 1) (Prod.fst : Circle × Circle → Circle) (bandMap p))
    (Q₁ := mfderiv ((𝓡 1).prod (𝓡∂ 1)) (𝓡 1) (Prod.fst : Circle × Icc (0 : ℝ) 1 → Circle) p)
    (P₂ := mfderiv ((𝓡 1).prod (𝓡 1)) (𝓡 1) (Prod.snd : Circle × Circle → Circle) (bandMap p))
    (Q₂ := mfderiv ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 1)
      (Prod.snd : Circle × Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1) p)
    e₁ e₂ e₃ e₄ h₁ (h₃.symm.trans h₂) (bijective_bandArc p.2)

/-- The band of width one radian round the first factor of the torus. -/
def firstBand : AnnularBand ((𝓡 1).prod (𝓡 1)) (Circle × Circle) where
  toFun := bandMap
  isEmbedding := isEmbedding_bandMap
  contMDiff := contMDiff_bandMap
  bijective_mfderiv := bijective_bandMap

/-- The band of width one radian round the second factor of the torus. -/
def secondBand : AnnularBand ((𝓡 1).prod (𝓡 1)) (Circle × Circle) where
  toFun := Diffeomorph.prodComm (𝓡 1) (𝓡 1) Circle Circle ∞ ∘ firstBand
  isEmbedding := (Homeomorph.prodComm Circle Circle).isEmbedding.comp firstBand.isEmbedding
  contMDiff := (Diffeomorph.prodComm (𝓡 1) (𝓡 1) Circle Circle ∞).contMDiff.comp firstBand.contMDiff
  bijective_mfderiv p := by
    rw [mfderiv_comp p ((Diffeomorph.prodComm (𝓡 1) (𝓡 1) Circle Circle ∞).mdifferentiable
      (by simp) _) (firstBand.contMDiff.mdifferentiable (by simp) p)]
    exact ((Diffeomorph.prodComm (𝓡 1) (𝓡 1) Circle Circle ∞).mfderivToContinuousLinearEquiv
      (by simp) (firstBand p)).bijective.comp (firstBand.bijective_mfderiv p)

theorem firstBand_apply (z : Circle) (t : Icc (0 : ℝ) 1) :
    firstBand (z, t) = (z, Circle.exp (t - 1 / 2)) :=
  rfl

theorem secondBand_apply (z : Circle) (t : Icc (0 : ℝ) 1) :
    secondBand (z, t) = (Circle.exp (t - 1 / 2), z) := by
  change (firstBand (z, t)).swap = _
  rw [firstBand_apply]
  rfl

/-- The two bands overlap in a square, on which their parametrisations differ by a quarter turn. -/
theorem exists_square : ∃ α α' : Icc (0 : ℝ) 1 → Circle, IsEmbedding α ∧ IsEmbedding α' ∧
    (∀ s t, firstBand (α s, t) = secondBand (α' t, unitInterval.symm s)) ∧
    range firstBand ∩ range secondBand =
      range fun q : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 => firstBand (α q.1, q.2) := by
  have harc : IsEmbedding fun t : Icc (0 : ℝ) 1 => Circle.exp (t - 1 / 2) := by
    have hinj : Function.Injective fun t : Icc (0 : ℝ) 1 => Circle.exp (t - 1 / 2) := fun s t h =>
      congrArg Prod.snd (firstBand.isEmbedding.injective (a₁ := (1, s)) (a₂ := (1, t)) (by
        rw [firstBand_apply, firstBand_apply]
        exact congrArg (Prod.mk 1) h))
    exact (Continuous.isClosedEmbedding (by fun_prop) hinj).isEmbedding
  have hb : ∀ s t : Icc (0 : ℝ) 1,
      firstBand (Circle.exp (unitInterval.symm s - 1 / 2), t) =
        secondBand (Circle.exp (t - 1 / 2), unitInterval.symm s) := fun s t => by
    rw [firstBand_apply, secondBand_apply]
  refine ⟨(fun t : Icc (0 : ℝ) 1 => Circle.exp (t - 1 / 2)) ∘ unitInterval.symm,
    fun t => Circle.exp (t - 1 / 2), harc.comp unitInterval.symmHomeomorph.isEmbedding, harc, hb,
    Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨⟨⟨z, t⟩, rfl⟩, ⟨w, u⟩, h⟩
    rw [firstBand_apply, secondBand_apply] at h
    refine ⟨(unitInterval.symm u, t), ?_⟩
    have h2 : Circle.exp (u - 1 / 2) = z := congrArg Prod.fst h
    change firstBand (Circle.exp (unitInterval.symm (unitInterval.symm u) - 1 / 2), t) = _
    rw [unitInterval.symm_symm, h2]
  · rintro _ ⟨⟨s, t⟩, rfl⟩
    exact ⟨mem_range_self _, _, (hb s t).symm⟩

/-- Overlapping in a square is symmetric. -/
theorem exists_square_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
    {b b' : AnnularBand I S}
    (h : ∃ α α' : Icc (0 : ℝ) 1 → Circle, IsEmbedding α ∧ IsEmbedding α' ∧
      (∀ s t, b (α s, t) = b' (α' t, unitInterval.symm s)) ∧
      range b ∩ range b' = range fun q : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 => b (α q.1, q.2)) :
    ∃ α α' : Icc (0 : ℝ) 1 → Circle, IsEmbedding α ∧ IsEmbedding α' ∧
      (∀ s t, b' (α s, t) = b (α' t, unitInterval.symm s)) ∧
      range b' ∩ range b = range fun q : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 => b' (α q.1, q.2) := by
  obtain ⟨α, α', hα, hα', hb, hr⟩ := h
  refine ⟨α' ∘ unitInterval.symm, α ∘ unitInterval.symm,
    hα'.comp unitInterval.symmHomeomorph.isEmbedding,
    hα.comp unitInterval.symmHomeomorph.isEmbedding, fun s t => ?_, ?_⟩
  · simpa using (hb (unitInterval.symm t) (unitInterval.symm s)).symm
  · rw [inter_comm, hr]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨s, t⟩, rfl⟩
      exact ⟨(unitInterval.symm t, unitInterval.symm s), by simpa using (hb s t).symm⟩
    · rintro _ ⟨⟨s, t⟩, rfl⟩
      exact ⟨(unitInterval.symm t, unitInterval.symm s), by
        simpa using hb (unitInterval.symm t) (unitInterval.symm s)⟩

end Published2.Links
