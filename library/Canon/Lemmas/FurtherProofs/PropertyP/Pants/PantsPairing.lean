/-
Closed two-forms on the product of the plane without two points and a surface.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.CoveredForm
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.Half
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.LabelCover
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.PlaneCover
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.CoverMap

/-!
# Closed two-forms on the product of a pair of pants and a surface

A covering of the covering of the product of the plane without two points and a surface `R`, with
four sheets, is an open part of the product of a surface and the plane: where `z` and `1 - z` have
square roots `s` and `t`, the number `s + i t` is a coordinate of the first factor.  So closed
two-forms of compact support have no pairing with themselves.

## Main definition

* `FurtherProofs.PropertyP.liftedPlaneRoots α`: the functions `z` and `1 - z`.

## Main results

* `FurtherProofs.PropertyP.IsClosedTwoForm.integral_eq_zero_pants`: closed two-forms of compact
  support on the covering of the product have no pairing with themselves.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

variable {R : Type} [TopologicalSpace R] (α : Fin 2 → C(R, Circle))

/-- The functions `z` and `1 - z` on the covering of the product. -/
def liftedPlaneRoots : RootData (Fin 2) (pantsRoots α).Cover where
  toFun i x := planeRoots.toFun i (pantsProj x).1
  continuous_toFun i := (planeRoots.continuous_toFun i).comp (continuous_fst.comp
    (PantsProduct.continuous_proj.comp RootData.continuous_proj))
  ne_zero i _ := planeRoots.ne_zero i _

variable {α}

/-- The coordinate of the first factor. -/
def planeCoordinate (p : (liftedPlaneRoots α).Cover) : ℂ :=
  (liftedPlaneRoots α).root 0 p + Complex.I * (liftedPlaneRoots α).root 1 p

theorem planeCoordinate_mul (p : (liftedPlaneRoots α).Cover) : planeCoordinate p *
    ((liftedPlaneRoots α).root 0 p - Complex.I * (liftedPlaneRoots α).root 1 p) = 1 := by
  have h0 := RootData.root_sq 0 p
  have h1 := RootData.root_sq 1 p
  have h2 : (liftedPlaneRoots α).toFun 0 (RootData.proj _ p) +
      (liftedPlaneRoots α).toFun 1 (RootData.proj _ p) = 1 := by
    simp [liftedPlaneRoots, planeRoots]
  rw [planeCoordinate]
  linear_combination h0 + h1 + h2 - (liftedPlaneRoots α).root 1 p ^ 2 * Complex.I_sq

theorem root_zero_eq (p : (liftedPlaneRoots α).Cover) : (liftedPlaneRoots α).root 0 p =
    (planeCoordinate p + (planeCoordinate p)⁻¹) / 2 := by
  rw [inv_eq_of_mul_eq_one_right (planeCoordinate_mul p), planeCoordinate]
  ring

theorem root_one_eq (p : (liftedPlaneRoots α).Cover) : (liftedPlaneRoots α).root 1 p =
    (planeCoordinate p - (planeCoordinate p)⁻¹) / (2 * Complex.I) := by
  rw [inv_eq_of_mul_eq_one_right (planeCoordinate_mul p), planeCoordinate]
  field_simp
  ring

/-- The functions of the surface and the product. -/
theorem circleRoots_eq (i : Fin 2) (x : (pantsRoots α).Cover) :
    (circleRoots α).toFun i (pantsProj x).2 =
      ((pantsRoots α).root i x / (liftedPlaneRoots α).toFun i x) ^ 2 *
        (liftedPlaneRoots α).toFun i x := by
  have h0 := (liftedPlaneRoots α).ne_zero i x
  have h1 : (pantsRoots α).root i x ^ 2 = (liftedPlaneRoots α).toFun i x *
    (circleRoots α).toFun i (pantsProj x).2 := RootData.root_sq i x
  rw [div_pow, h1]
  field_simp

variable (α) in
/-- The coordinates of the covering. -/
def planeCoverMap (p : (liftedPlaneRoots α).Cover) : (circleRoots α).Cover × ℂ :=
  (RootData.coverMap circleRoots_eq p, planeCoordinate p)

theorem injective_planeCoverMap : Function.Injective (planeCoverMap α) := fun p q hpq => by
  have h0 : planeCoordinate p = planeCoordinate q := congrArg Prod.snd hpq
  have h1 : ∀ i, (liftedPlaneRoots α).root i p = (liftedPlaneRoots α).root i q := fun i => by
    fin_cases i
    · exact (root_zero_eq p).trans (h0 ▸ (root_zero_eq q).symm)
    · exact (root_one_eq p).trans (h0 ▸ (root_one_eq q).symm)
  have h2 : ∀ i, (liftedPlaneRoots α).toFun i (RootData.proj _ p) =
      (liftedPlaneRoots α).toFun i (RootData.proj _ q) := fun i => by
    rw [← RootData.root_sq, ← RootData.root_sq, h1]
  have h3 : RootData.coverMap circleRoots_eq p = RootData.coverMap circleRoots_eq q :=
    congrArg Prod.fst hpq
  refine RootData.Cover.ext (RootData.Cover.ext ?_ fun i => ?_) h1
  · exact Prod.ext (Subtype.ext (h2 0)) (congrArg (circleRoots α).proj h3)
  · have h4 := congrArg ((circleRoots α).root i) h3
    rw [RootData.root_coverMap, RootData.root_coverMap, h1, h2] at h4
    exact (div_left_inj' ((liftedPlaneRoots α).ne_zero i _)).1
      (mul_right_cancel₀ (RootData.root_ne_zero i q) h4)

variable [ChartedSpace ℂ R] [IsManifold 𝓘(ℝ, ℂ) ∞ R]

theorem contMDiff_liftedPlaneRoots (i : Fin 2) :
    ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ ((liftedPlaneRoots α).toFun i) := by
  have h : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ fun x : (pantsRoots α).Cover => ((pantsProj x).1 : ℂ) :=
    contMDiff_subtype_val.comp (contMDiff_fst.comp contMDiff_pantsProj)
  fin_cases i
  exacts [h, contMDiff_const.sub h]

theorem contMDiff_planeCoordinate :
    ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ (planeCoordinate : (liftedPlaneRoots α).Cover → ℂ) :=
  (RootData.contMDiff_root (contMDiff_liftedPlaneRoots 0)).add
    ((contDiff_const.mul contDiff_id : ContDiff ℝ ∞ fun z : ℂ => Complex.I * z).comp_contMDiff
      (RootData.contMDiff_root (contMDiff_liftedPlaneRoots 1)))

theorem contMDiff_snd_pantsProj :
    ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ fun x : (pantsRoots α).Cover => (pantsProj x).2 :=
  contMDiff_snd.comp contMDiff_pantsProj

omit [ChartedSpace ℂ R] [IsManifold 𝓘(ℝ, ℂ) ∞ R] in
theorem continuous_root_div (i : Fin 2) :
    Continuous fun x => (pantsRoots α).root i x / (liftedPlaneRoots α).toFun i x :=
  (RootData.continuous_root i).div ((liftedPlaneRoots α).continuous_toFun i)
    ((liftedPlaneRoots α).ne_zero i)

theorem contMDiff_planeCoverMap :
    ContMDiff (𝓡 4) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ (planeCoverMap α) :=
  (RootData.contMDiff_coverMap circleRoots_eq contMDiff_snd_pantsProj continuous_root_div).prodMk
    contMDiff_planeCoordinate

theorem isLocalDiffeomorph_pantsProj_proj : IsLocalDiffeomorph (𝓡 4) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞
    (pantsProj ∘ (liftedPlaneRoots α).proj) := fun p =>
  (RootData.isLocalDiffeomorph_proj (𝓡 4) ∞ p).comp _ _ (isLocalDiffeomorph_pantsProj _)

theorem injective_mfderiv_planeCoverMap (p : (liftedPlaneRoots α).Cover) : Function.Injective
    (mfderiv (𝓡 4) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (planeCoverMap α) p) := by
  let β : (circleRoots α).Cover × ℂ → ℂ × R := fun w =>
    (((w.2 + w.2⁻¹) / 2) ^ 2, (circleRoots α).proj w.1)
  have h1 : β ∘ planeCoverMap α =
      Prod.map Subtype.val id ∘ pantsProj ∘ (liftedPlaneRoots α).proj := funext fun q =>
    Prod.ext ((congrArg (· ^ 2) (root_zero_eq q)).symm.trans (RootData.root_sq 0 q)) rfl
  have h2 : MDifferentiableAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) β
      (planeCoverMap α p) := by
    have h3 : DifferentiableAt ℝ (fun t : ℂ => ((t + t⁻¹) / 2) ^ 2) (planeCoverMap α p).2 :=
      (((differentiableAt_id.add (differentiableAt_inv (left_ne_zero_of_mul_eq_one
        (planeCoordinate_mul p)))).div_const 2).pow 2 : DifferentiableAt ℂ _ _).restrictScalars ℝ
    exact (h3.mdifferentiableAt.comp _ mdifferentiableAt_snd).prodMk
      ((RootData.contMDiff_proj.mdifferentiableAt (n := ∞) (by simp)).comp _ mdifferentiableAt_fst)
  have h3 := mfderiv_comp p h2 ((contMDiff_planeCoverMap p).mdifferentiableAt (by simp))
  have h4 := isLocalDiffeomorph_pantsProj_proj (α := α) p
  have h5 : MDifferentiable (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
      (Prod.map Subtype.val id : pants × R → ℂ × R) :=
    (contMDiff_subtype_val.prodMap contMDiff_id).mdifferentiable (n := ∞) (by simp)
  rw [h1, mfderiv_comp p (h5 _) (h4.mdifferentiableAt (by simp)),
    mfderiv_prodMap (contMDiff_subtype_val.mdifferentiable (n := ∞) (by simp) _)
      mdifferentiableAt_id, mfderiv_opens_subtype_val, mfderiv_id] at h3
  have h6 : Function.Injective (mfderiv (𝓡 4) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
      (pantsProj ∘ (liftedPlaneRoots α).proj) p) :=
    (h4.mfderivToContinuousLinearEquiv (by simp)).injective
  exact .of_comp (f := mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) β (planeCoverMap α p))
    fun v w hvw => h6 ((DFunLike.congr_fun h3 v).trans (hvw.trans (DFunLike.congr_fun h3 w).symm))

theorem bijective_mfderiv_planeCoverMap (p : (liftedPlaneRoots α).Cover) : Function.Bijective
    (mfderiv (𝓡 4) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (planeCoverMap α) p) :=
  ⟨injective_mfderiv_planeCoverMap p, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (mfderiv (𝓡 4) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (planeCoverMap α) p).toLinearMap)
    (show Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = Module.finrank ℝ (ℂ × ℂ) by simp)).1
      (injective_mfderiv_planeCoverMap p)⟩

/-- The number of sheets of the covering. -/
theorem RootData.ncard_preimage_proj {ι W : Type*} [Fintype ι] [TopologicalSpace W]
    {a : RootData ι W} (w : W) : (a.proj ⁻¹' {w}).ncard = 2 ^ Fintype.card ι := by
  obtain ⟨p, rfl⟩ := surjective_proj (b := a) w
  have h1 : a.proj ⁻¹' {a.proj p} = range fun g : ι → ℤˣ => g • p :=
    Set.ext fun q => eq_comm.trans proj_eq_iff
  have h2 : Function.Injective fun g : ι → ℤˣ => g • p := fun g g' h =>
    inv_mul_eq_one.1 (eq_one_of_smul_eq ((mul_smul _ _ _).trans (inv_smul_eq_iff.2 h.symm)))
  rw [h1, ← Nat.card_coe_set_eq, Nat.card_range_of_injective h2, Nat.card_fun]
  simp

variable [CompactSpace R] [T2Space R] {n : Fin 3 → R → ℝ}
  {u : Fin 3 → (r : R) → TangentSpace 𝓘(ℝ, ℂ) r}

/-- **Closed two-forms of compact support have no pairing with themselves** on the covering of the
product of the plane without two points and a surface. -/
theorem IsClosedTwoForm.integral_eq_zero_pants [MeasurableSpace (pantsRoots α).Cover]
    [BorelSpace (pantsRoots α).Cover] {he : IsLocalFrameOn (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞
      ((pantsRoots α).liftFrame (pantsProductFrame n u)) univ}
    {F : Fin 4 → Fin 4 → (pantsRoots α).Cover → ℍ[ℝ]} (hF : IsClosedTwoForm he F)
    (hc : ∀ i j, HasCompactSupport (F i j)) :
    ∫ x, ∑ i : Fin 3, inner ℝ (F 0 i.succ x) (F (i + 1).succ (i + 2).succ x)
      ∂frameVolume ((pantsRoots α).liftFrame (pantsProductFrame n u)) = 0 := by
  borelize (liftedPlaneRoots α).Cover
  exact hF.integral_eq_zero_of_covering hc (RootData.isLocalFrameOn_liftFrame he)
    (RootData.isLocalDiffeomorph_proj (𝓡 4) ∞) (fun x i => RootData.mfderiv_proj_liftFrame i x)
    (k := 4) (by norm_num) (fun y => RootData.ncard_preimage_proj y)
    (fun K hK => RootData.isCompact_preimage_proj hK) contMDiff_planeCoverMap
    injective_planeCoverMap bijective_mfderiv_planeCoverMap

end FurtherProofs.PropertyP
