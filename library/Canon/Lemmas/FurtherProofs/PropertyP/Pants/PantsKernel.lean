/-
The kernel of the linearised equation on the product of the plane without two points and a surface.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.FactorCover
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.Kernel
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.ProductForm
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.CompactCover

/-!
# The kernel on the product of a pair of pants and a surface

Closed and coclosed twisted forms of class `L²_1` on the covering of the product of the plane
without two points and a closed surface vanish.  So the linearised equation at the trivial
connection, with a small slice term of the end whose function is not negative, is injective.

## Main results

* `FurtherProofs.PropertyP.IsSmoothJet.eq_zero_of_closed_of_coclosed`
* `FurtherProofs.PropertyP.Perturbation.IsEndTerm.injective_pants`
-/

open scoped Manifold ContDiff NNReal Quaternion
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

variable {R : Type} [TopologicalSpace R] [ChartedSpace ℂ R] [IsManifold 𝓘(ℝ, ℂ) ∞ R] [T2Space R]
  [CompactSpace R] {n : Fin 3 → R → ℝ} {u : Fin 3 → (r : R) → TangentSpace 𝓘(ℝ, ℂ) r}
  {α : Fin 2 → C(R, Circle)} [PreconnectedSpace (circleRoots α).Cover]
  [MeasurableSpace (pantsRoots α).Cover] [BorelSpace (pantsRoots α).Cover]
  {he : IsLocalFrameOn (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞
    ((pantsRoots α).liftFrame (pantsProductFrame n u)) univ}

/-- **Closed and coclosed twisted forms vanish.** -/
theorem IsSmoothJet.eq_zero_of_closed_of_coclosed (hn : IsStableFrame 𝓘(ℝ, ℂ) n u)
    {K : TwistedJets (twistForm pairTwist) imaginaryForms he}
    {w : (pantsRoots α).Cover → FormSpace} (hw : IsSmoothJet K w) {C : ℝ}
    (hC : ∀ x i j k, |structureFunction he i j k x| ≤ C)
    (hd : ∀ i k x, extDeriv he (components w) i k x = 0)
    (hδ : ∀ x, covDivergence he 0 (components w) x = 0) : w = 0 := by
  obtain ⟨m, ψ, hψ, -, hψ'⟩ := exists_embedding_euclidean_of_compact (I := 𝓘(ℝ, ℂ)) (M := R)
  have h1 := mfderiv_eq_zero_of_closed_of_coclosed isLocalFrameOn_pantsFrame hn
    (φ := (Subtype.val : pants → ℂ)) contMDiff_subtype_val (fun z => by
      rw [mfderiv_opens_subtype_val]
      exact Function.injective_id) hψ hψ' he contMDiff_pantsProj mfderiv_pantsProj
    (isExhaustion_pantsTime hn) hC (fun k => (hw.isConnection k).1)
    (fun k => (hw.memLp_components k).1) (fun k l => (hw.memLp_components k).2 l) hd hδ
  have h2 : ∀ c : Fin 4 → R → ℝ, (∀ k, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ (c k)) →
      ContMDiff (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun x => ∑ k, c k (pantsProj x).2 • components w k x) ∧
      (∀ g x, ∑ k, c k (pantsProj (g • x)).2 • components w k (g • x) =
        pairTwist g * (∑ k, c k (pantsProj x).2 • components w k x) * (pairTwist g)⁻¹) ∧
      ∀ x, (∑ k, c k (pantsProj x).2 • components w k x).re = 0 := fun c hc => by
    refine ⟨ContMDiff.sum fun k _ => ((hc k).comp (contMDiff_snd.comp contMDiff_pantsProj)).smul
      (hw.isConnection k).1, fun g x => ?_, fun x => ?_⟩
    · rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [(hw.isConnection k).2.2 g x, mul_smul_comm, smul_mul_assoc]
      rfl
    · simp [Fin.sum_univ_four, (hw.isConnection _).2.1]
  have h3 : ∀ a, (fun x => ∑ k, firstCoeff n a k (pantsProj x).2 • components w k x) = 0 :=
    fun a => by
      obtain ⟨e1, e2, e3⟩ := h2 (firstCoeff n a) fun k => contMDiff_firstCoeff hn a k
      exact eq_zero_of_mfderiv_eq_zero_of_fst e1 e2 e3 fun x v hv => (h1 x v).1 hv a
  have h4 : ∀ i, (fun x => ∑ k, secondCoeff n i k (pantsProj x).2 • components w k x) = 0 :=
    fun i => by
      obtain ⟨e1, e2, e3⟩ := h2 (secondCoeff n i) fun k => contMDiff_secondCoeff hn i k
      exact eq_zero_of_mfderiv_eq_zero_of_snd e1 e2 e3 fun x v hv => (h1 x v).2 hv i
  funext x
  ext l : 1
  have h5 : components w l x = ∑ k, (if k = l then (1 : ℝ) else 0) • components w k x := by simp
  refine h5.trans ?_
  have h6 : ∀ (c : Fin 4 → R → ℝ), (fun x => ∑ k, c k (pantsProj x).2 • components w k x) = 0 →
      ∑ k, (c k (pantsProj x).2 * c l (pantsProj x).2) • components w k x = 0 := fun c hc => by
    refine Eq.trans ?_ ((congrArg (c l (pantsProj x).2 • ·) (congrFun hc x)).trans (smul_zero _))
    refine (Finset.sum_congr rfl fun k _ => ?_).trans (Finset.smul_sum).symm
    rw [smul_smul, mul_comm]
  simp only [← sum_firstCoeff_mul_add hn _ l (pantsProj x).2, add_smul, Finset.sum_smul,
    Finset.sum_add_distrib]
  rw [Finset.sum_comm, Finset.sum_eq_zero fun a _ => h6 _ (h3 a), Finset.sum_comm,
    Finset.sum_eq_zero fun i _ => h6 _ (h4 i), add_zero]
  rfl

variable [MeasurableSpace (endRoots α).Cover] [BorelSpace (endRoots α).Cover]
  {hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
    ((endRoots α).liftFrame (endSlicesFrame n u)) univ} {S : SliceTerm hf pairTwist}
  {P : Perturbation (I := 𝓡 4) ((pantsRoots α).liftFrame (pantsProductFrame n u)) pairTwist}
  {ρ : ℝ → ℝ} {C : ℝ} {Q : (endRoots α).Cover → Matrix (Fin 4) (Fin 4) ℝ}
  {j : OpenPartialHomeomorph (ℝ × (endRoots α).Cover) (pantsRoots α).Cover}
  {T : TwistedJets (twistForm pairTwist) imaginaryForms he →L[ℝ] TwistedLp (twistForm pairTwist)
    imaginaryForms 2 (frameVolume ((pantsRoots α).liftFrame (pantsProductFrame n u)))}

/-- **The linearised equation is injective** at the trivial connection, for a small slice term of
the end whose function is not negative. -/
theorem Perturbation.IsEndTerm.injective_pants (hn : IsStableFrame 𝓘(ℝ, ℂ) n u)
    (hP : P.IsEndTerm S (fun x => pantsTime (pantsProj x).1) Q j ρ)
    (h : IsProductEnd (Fin 2 → ℤˣ) ((endRoots α).liftFrame (endSlicesFrame n u))
      ((pantsRoots α).liftFrame (pantsProductFrame n u)) (fun x => pantsTime (pantsProj x).1) Q j)
    (hP0 : P.support ⊆ {x | 0 < pantsTime (pantsProj x).1}) (hρ : ContDiff ℝ 1 ρ)
    (hρm : Monotone ρ) {t₁ : ℝ} (ht₁ : 0 < t₁) (hρ0 : ∀ t < t₁, ρ t = 0)
    (hρ1 : ∀ t, 1 ≤ t → ρ t = 1) (hS : S.HasGradientBound C) (hC : 0 ≤ C) {c : ℝ≥0}
    (hc : S.HasVariationBound he (fun x => pantsTime (pantsProj x).1) Q j c)
    (hCc : c * (128 + 32 * C) ≤ 1) (hT : IsLinearization he P 0 T) : Function.Injective T := by
  refine (injective_iff_map_eq_zero T).2 fun K hK => ?_
  have hτ := isExhaustion_pantsTime (α := α) hn
  obtain ⟨w, hw, hd, hδ⟩ := hP.exists_isSmoothJet_of_isLinearization h hτ hP0 hρ hρm ht₁ hρ0 hρ1
    ((pantsRoots α).isTwist _) ((endRoots α).isTwist _) hS hC hc hCc hT hK
  obtain ⟨B, hB⟩ := h.hasTranslations.exists_structureFunction_le he (hτ.isCompact_le 1)
  obtain rfl := hw.eq_zero_of_closed_of_coclosed hn hB hd hδ
  exact hw.jet_eq (.zero _ _ he)

end FurtherProofs.PropertyP
