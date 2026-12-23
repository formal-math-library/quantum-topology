/-
The signs of glued operators over a cylinder whose kernels are oriented.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.CutSections
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.GluedUnknown
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.KernelSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LineOrder
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.LateCut
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LineMoved

/-!
# Glued operators whose kernels are oriented

Let an operator with one further equation be glued to an operator with one further unknown.  If the
kernel of the second operator is oriented, then the same vectors orient the glued operator, and its
sign is known.  For this the glued operator has to be read in the coordinates of the second piece.

## Main results

* `FurtherProofs.InstantonKnot.HasKernelSign.eventually_glued`: **the sign** of the glued
  operator.
* `FurtherProofs.InstantonKnot.MetricFrame.End.tendsto_snd_cut`: the coordinates of the second
  piece of a cylinder.
-/

open scoped ContDiff Topology
open Filter MeasureTheory Set

noncomputable section

namespace FurtherProofs.InstantonKnot

section Pieces

variable {ι : Type*} {l : Filter ι} {E F E₁ F₁ : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]

omit [CompleteSpace E] [CompleteSpace F] in
/-- Isometries which keep the signs of a class keep those of operators which they carry into it. -/
private theorem KeepsSigns.sign_carried {a : E ≃ₗᵢ[ℝ] E} {b : F ≃ₗᵢ[ℝ] F} {𝒟 : Set (E →L[ℝ] F)}
    {σ : BorderFunction E F} (h : KeepsSigns a b 𝒟 σ) {T : E →L[ℝ] F} (hT : T ∈ 𝒟) {p q : ℕ}
    {R : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)}
    (hR : corner R = (b.symm : F →L[ℝ] F) ∘L T ∘L (a : E →L[ℝ] E)) (hi : R.IsInvertible) :
    σ (carried a.toContinuousLinearEquiv b.toContinuousLinearEquiv R) = σ R := by
  have h1 : corner (carried a.toContinuousLinearEquiv b.toContinuousLinearEquiv R) = T := by
    rw [corner_carried, hR]
    refine ContinuousLinearMap.ext fun x => ?_
    show b (b.symm (T (a (a.symm x)))) = T x
    rw [b.apply_symm_apply, a.apply_symm_apply]
  refine (h.sign_eq (h1.symm ▸ hT) (isInvertible_carried hi)).symm.trans
    (congrArg (fun S => σ S) (ContinuousLinearMap.ext fun x => ?_))
  show (b.symm (b (R (a.symm (a x.1), x.2)).1), (R (a.symm (a x.1), x.2)).2) = R x
  rw [b.symm_apply_apply, a.symm_apply_apply]

/-- **The sign of a glued operator** for the vectors which orient the second one, if the further
unknown of the second operator is positive where the further equation of the first one is. -/
theorem HasKernelSign.eventually_glued {P : ι → Pieces E F (E₁ × E) (F₁ × F)}
    {𝒟 : Set (E →L[ℝ] F)} {σ : BorderFunction E F} {𝒟₁ : Set (E₁ →L[ℝ] F₁)}
    {σ₁ : BorderFunction E₁ F₁} {𝒟₂ : Set (E →L[ℝ] F)} {σ₂ : BorderFunction E F}
    {L₂ : E →L[ℝ] F} {ψ : F} {k : ℕ} {w : Fin k → E} {s : ℤ}
    (h : HasKernelSign σ₂ L₂ ![ψ] w s) (hm : Multiplies l P 1 𝒟 σ 𝒟₁ σ₁ 𝒟₂ σ₂)
    (hP : IsExhausting l P) (hσ : Orients 𝒟 σ) {L₁ : E₁ →L[ℝ] F₁} {ℓ : E₁ →L[ℝ] Fin 1 → ℝ}
    (hL₁ : L₁ ∈ 𝒟₁) (hℓ : (withForms L₁ ℓ).IsInvertible) (hL₂ : L₂ ∈ 𝒟₂) {T : ι → E →L[ℝ] F}
    (hT : ∀ i, T i ∈ 𝒟) {a : ι → E ≃ₗᵢ[ℝ] E} {b : ι → F ≃ₗᵢ[ℝ] F}
    (hab : ∀ i, KeepsSigns (a i) (b i) 𝒟 σ)
    (ha : ∀ x, Tendsto (fun i => ((P i).cut ((a i).symm x)).2) l (𝓝 x))
    (hs : IsSplitting l P (fun i => ((b i).symm : F →L[ℝ] F) ∘L T i ∘L (a i : E →L[ℝ] E))
      (L₁.prodMap L₂))
    (hpos : ∀ ε > 0, ∀ᶠ i in l, ∀ x, ∀ p ≤ (0 : ℝ),
      (b i).symm (T i (a i x)) + p • (P i).glueF (0, ψ) = 0 → ℓ ((P i).cut x).1 0 ≤ ε * ‖x‖) :
    ∀ᶠ i in l, HasKernelSign σ (T i) ![] w ((-1) ^ k * (σ₁ (withForms L₁ ℓ) * s)) := by
  obtain ⟨R, hR, hR1, hR2, rfl⟩ := h
  obtain rfl : corner R = L₂ := ContinuousLinearMap.ext fun x => (hR1 x 0).trans (by simp)
  obtain rfl : (R (0, 1)).1 = ψ := (hR1 0 1).trans (by
    rw [map_zero, zero_add]
    simp)
  have h1 := hm.eventually_withForms_eq hP hσ hL₁ hℓ hL₂ hR (fun i => (hab i).mem (hT i)) hs hpos
    (ℓ' := fun i => .snd ℝ F _ ∘L R ∘L .inl ℝ E _ ∘L .snd ℝ E₁ E ∘L (P i).cut) fun _ _ => rfl
  have h2 : Tendsto (fun i => (Matrix.of fun p q =>
      (R (((P i).cut ((a i).symm (w q))).2, 0)).2 p).det) l
        (𝓝 (Matrix.of fun p q => (R (w q, 0)).2 p).det) := by
    refine (continuous_id.matrix_det.tendsto _).comp
      (tendsto_pi_nhds.2 fun p => tendsto_pi_nhds.2 fun q => ?_)
    have h3 : Continuous fun x : E => (R (x, 0)).2 p := by fun_prop
    exact (h3.tendsto _).comp (ha (w q))
  filter_upwards [h1, h2.eventually_const_lt hR2] with i ⟨h1, h3⟩ h2
  have h4 := (HasKernelSign.of_withForms (σ := σ) (w := fun j => (a i).symm (w j)) h1 h2).carried
    (σ' := σ) (L' := T i) (a := (a i).toContinuousLinearEquiv) (b := (b i).toContinuousLinearEquiv)
    (fun x => ((b i).apply_symm_apply _).symm) fun R hc hi => (hab i).sign_carried (hT i) hc hi
  rw [h3] at h4
  convert h4 using 1
  exact funext fun j => ((a i).apply_symm_apply _).symm

end Pieces

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {T : MetricFrame I M (n + 1)} {Ψ : T.End J}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {F : MetricBundle Ψ.frame.cylinder V}
  (hF : ∀ c, F.IsIdentification F (translate Ψ.Slice c)) (a : ℝ)

/-- **The second half** of a section over the cylinder, which is moved in time, tends to it. -/
theorem MetricFrame.End.tendsto_snd_cut (G : F.jets) :
    Tendsto (fun r : Ioi (0 : ℝ) => ((laterPieces W hF a r).cut
      ((moveJets hF (Ψ.sign * (2 * r - 2 * a))).symm G)).2) atTop (𝓝 G) := by
  refine (LongNeck.tendsto_cutJets_self (fun r : Ioi (0 : ℝ) => (Ψ.laterNeck a r.2).swap)
    (map_val_Ioi_atTop 0).le G).congr fun r => ?_
  obtain ⟨K, rfl⟩ := (moveJets hF (Ψ.sign * (2 * r - 2 * a))).surjective G
  rw [LinearIsometryEquiv.symm_apply_apply]
  have h1 := (hF (Ψ.sign * (2 * r - 2 * a))).jetValue_jetEquiv rfl rfl K
  refine F.injective_jetValue (((Ψ.laterNeck a r.2).swap.isSharedCutoff_self.jetValue_cutJets
    F.isIdentification_refl _).trans (Eq.trans (Lp.ext ?_)
      ((Ψ.laterNeck a r.2).swap.isSharedCutoff.jetValue_cutJets
        ((hF _).restrOpen (isOpen_lt (by fun_prop) continuous_const)) K).symm))
  filter_upwards [(Ψ.laterNeck a r.2).swap.isSharedCutoff_self.coeFn_cutLp
      (F.jetValue (moveJets hF (Ψ.sign * (2 * r - 2 * a)) K)),
    (Ψ.laterNeck a r.2).swap.isSharedCutoff.coeFn_cutLp (F.jetValue K),
    (Ψ.frame.isIdentification_translate (Ψ.sign * (2 * r - 2 * a))).coeFn_lpEquiv rfl rfl
      (F.jetValue K)] with p h2 h3 h4
  rw [h2, h3]
  exact congrArg (_ • ·) ((congrArg (fun f : Lp V 2 Ψ.frame.cylinder.volume => f p) h1).trans h4)

end FurtherProofs.InstantonKnot
