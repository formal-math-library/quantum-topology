/-
The flow of a contact field multiplies the contact form by positive functions.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.SmoothFlow
import Canon.Lemmas.FurtherProofs.ContactClass.ContactField

/-!
# The flow of a contact field

On a closed three-manifold the flow of a contact field consists of diffeomorphisms that multiply the
contact form by positive functions; they carry overtwisted discs to overtwisted discs.

## Main results

* `ContactClass.IsContactField.exists_flow`: the flow.
* `ContactClass.isDisc_comp`: overtwisted discs are moved.
-/

open Set Filter Module GaugeAnalysis.ContactExistence Manifold3 Bundle
open scoped Manifold ContDiff Topology

noncomputable section

namespace ContactClass

section Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N]

omit [IsManifold I ∞ N] in
/-- A one-form pulled back to the plane along `σ`, in components. -/
theorem pullback_surface_apply (α : (x : N) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) (σ : ℝ × ℝ → N)
    (p u : ℝ × ℝ) : Manifold.pullback 𝓘(ℝ, ℝ × ℝ) I σ α p ![u] =
      α (σ p) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I σ p u] :=
  (Manifold.pullback_apply σ α p ![u]).trans
    (congrArg (α (σ p)) (funext fun i => by fin_cases i; rfl))

/-- The components of a smooth one-form on a smooth surface are smooth. -/
theorem contDiff_surface_apply {α : (x : N) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ}
    (hα : Manifold.IsSmoothForm I α) {σ : ℝ × ℝ → N} (hσ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ σ)
    (u : ℝ × ℝ) : ContDiff ℝ ∞ fun q => α (σ q) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I σ q u] := by
  have ha : ContDiff ℝ ∞ (Manifold.pullback 𝓘(ℝ, ℝ × ℝ) I σ α : ℝ × ℝ → (ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ) :=
    (Manifold.isSmoothForm_self_iff _).1 (hα.pullback hσ)
  have h1 : (fun q => α (σ q) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I σ q u]) = fun q =>
      GrayTrick.toLinear (E := ℝ × ℝ) (Manifold.pullback 𝓘(ℝ, ℝ × ℝ) I σ α q) u := funext fun q =>
    ((GrayTrick.toLinear_apply (E := ℝ × ℝ) _ u).trans (pullback_surface_apply α σ q u)).symm
  rw [h1]
  exact ((GrayTrick.toLinear (E := ℝ × ℝ)).contDiff.comp ha).clm_apply contDiff_const

/-- The exterior derivative of a one-form on a surface `σ (s, t)`, as the difference of the mixed
derivatives. -/
theorem extDeriv_surface_apply {α : (x : N) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ}
    (hα : Manifold.IsSmoothForm I α) {σ : ℝ × ℝ → N} (hσ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ σ)
    (p u v : ℝ × ℝ) :
    Manifold.extDeriv I α (σ p) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I σ p u, mfderiv 𝓘(ℝ, ℝ × ℝ) I σ p v] =
      fderiv ℝ (fun q => α (σ q) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I σ q v]) p u -
        fderiv ℝ (fun q => α (σ q) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I σ q u]) p v := by
  let a : ℝ × ℝ → (ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ := Manifold.pullback 𝓘(ℝ, ℝ × ℝ) I σ α
  have ha : ContDiff ℝ ∞ a := (Manifold.isSmoothForm_self_iff a).1 (hα.pullback hσ)
  have h2 : _root_.extDeriv a p ![u, v] = Manifold.extDeriv I α (σ p)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I σ p u, mfderiv 𝓘(ℝ, ℝ × ℝ) I σ p v] := by
    refine (congrArg (fun ζ : (ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℝ => ζ ![u, v]) (congrFun
      ((Manifold.extDeriv_self a).symm.trans (Manifold.extDeriv_pullback hα hσ)) p)).trans ?_
    exact (Manifold.pullback_apply σ (Manifold.extDeriv I α) p ![u, v]).trans
      (congrArg (Manifold.extDeriv I α (σ p)) (funext fun i => by fin_cases i <;> rfl))
  have h1 : ∀ q w, a q ![w] = α (σ q) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I σ q w] :=
    pullback_surface_apply α σ
  simp only [← h1, ← h2]
  rw [_root_.extDeriv_apply (ha.differentiable (by simp) p), Fin.sum_univ_two]
  have e0 : (0 : Fin 2).removeNth ![u, v] = ![v] := by
    funext i
    fin_cases i
    rfl
  have e1 : (1 : Fin 2).removeNth ![u, v] = ![u] := by
    funext i
    fin_cases i
    rfl
  rw [e0, e1]
  simp [sub_eq_add_neg]

omit [IsManifold I ∞ N] in
/-- The derivative of a surface in the second direction. -/
theorem mfderiv_surface_snd {σ : ℝ × ℝ → N} (hσ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ σ) (s t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) I σ (s, t) ((0, 1) : ℝ × ℝ) =
      mfderiv 𝓘(ℝ, ℝ) I (fun r => σ (s, r)) t (1 : ℝ) := by
  have h1 : HasFDerivAt (fun r : ℝ => (s, r)) (ContinuousLinearMap.inr ℝ ℝ ℝ) t :=
    hasFDerivAt_prodMk_right s t
  exact (congrArg (fun L : ℝ →L[ℝ] E => L 1) (HasMFDerivAt.comp t
    ((hσ (s, t)).mdifferentiableAt (by simp)).hasMFDerivAt h1.hasMFDerivAt).mfderiv).symm

omit [IsManifold I ∞ N] in
/-- The derivative of a surface in the first direction. -/
theorem mfderiv_surface_fst {σ : ℝ × ℝ → N} (hσ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ σ) (s t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) I σ (s, t) ((1, 0) : ℝ × ℝ) =
      mfderiv 𝓘(ℝ, ℝ) I (fun r => σ (r, t)) s (1 : ℝ) := by
  have h1 : HasFDerivAt (fun r : ℝ => (r, t)) (ContinuousLinearMap.inl ℝ ℝ ℝ) s :=
    hasFDerivAt_prodMk_left s t
  exact (congrArg (fun L : ℝ →L[ℝ] E => L 1) (HasMFDerivAt.comp s
    ((hσ (s, t)).mdifferentiableAt (by simp)).hasMFDerivAt h1.hasMFDerivAt).mfderiv).symm

end Surface

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M]
  [T2Space M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {h m : M → ℝ} {e : (x : M) → TangentSpace (𝓡 3) x}

omit [T2Space M] [CompactSpace M] in
/-- The function of a contact field is smooth. -/
theorem IsContactField.contMDiff (he : IsContactField α h m e)
    (hα : Manifold.IsSmoothForm (𝓡 3) α) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h :=
  (hα.contMDiff_apply_vectorField he.contMDiff_field).congr fun x => (he.apply_eq x).symm

/-- **Transport of a contact form**: when the velocity of a family of maps is a contact field at the
time `t`, the value of the form on a moved vector satisfies a linear equation at this time. -/
theorem IsContactField.hasDerivAt_apply_flow (he : IsContactField α h m e)
    (hα : Manifold.IsSmoothForm (𝓡 3) α) {Θ : ℝ → M → M}
    (hΘ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × M => Θ p.1 p.2)) {t : ℝ}
    (hc : ∀ x, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (fun s => Θ s x) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (e (Θ t x)))) (x : M) (v : TangentSpace (𝓡 3) x) :
    HasDerivAt (fun s => α (Θ s x) ![mfderiv (𝓡 3) (𝓡 3) (Θ s) x v])
      (m (Θ t x) * α (Θ t x) ![mfderiv (𝓡 3) (𝓡 3) (Θ t) x v]) t := by
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_vectorField_eq (𝓡 3) v
  obtain ⟨Ξ, hΞ, hΞ0, hΞc, -⟩ := Manifold.exists_contMDiff_flow hY isCompact_univ
    (fun _ _ => BoundarylessManifold.isInteriorPoint) fun x hx => absurd (mem_univ x) hx
  let σ : ℝ × ℝ → M := fun p => Θ p.2 (Ξ p.1 x)
  have hσ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ σ :=
    hΘ.comp (contDiff_snd.contMDiff.prodMk
      (hΞ.comp (contDiff_fst.contMDiff.prodMk contMDiff_const)))
  have h1 : ∀ s, mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) σ (s, t) ((0, 1) : ℝ × ℝ) = e (σ (s, t)) :=
    fun s => (mfderiv_surface_snd hσ s t).trans
      ((congrArg (fun L : ℝ →L[ℝ] Space3 => L 1) (hc (Ξ s x)).mfderiv).trans (one_smul ℝ _))
  have h2 : ∀ t, mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) σ (0, t) ((1, 0) : ℝ × ℝ) =
      mfderiv (𝓡 3) (𝓡 3) (Θ t) (Ξ 0 x) (Y (Ξ 0 x)) := fun t => by
    have hΘt : ContMDiff (𝓡 3) (𝓡 3) ∞ (Θ t) := hΘ.comp (contMDiff_const.prodMk contMDiff_id)
    refine (mfderiv_surface_fst hσ 0 t).trans ?_
    refine (congrArg (fun L : ℝ →L[ℝ] Space3 => L 1) (HasMFDerivAt.comp (0 : ℝ)
      ((hΘt _).mdifferentiableAt (by simp)).hasMFDerivAt (hΞc x 0)).mfderiv).trans ?_
    exact congrArg (mfderiv (𝓡 3) (𝓡 3) (Θ t) (Ξ 0 x)) (one_smul ℝ _)
  let F : ℝ × ℝ → ℝ := fun q => α (σ q) ![mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) σ q ((1, 0) : ℝ × ℝ)]
  have hF : ContDiff ℝ ∞ F := contDiff_surface_apply hα hσ _
  have h3 : ∀ t, F (0, t) = α (Θ t x) ![mfderiv (𝓡 3) (𝓡 3) (Θ t) x (Y x)] := fun t =>
    (congrArg (fun w => α (σ (0, t)) ![w]) (h2 t)).trans
      (congrArg (fun y => α (Θ t y) ![mfderiv (𝓡 3) (𝓡 3) (Θ t) y (Y y)]) (hΞ0 x))
  have h4 : HasDerivAt (fun t => F (0, t)) (fderiv ℝ F (0, t) (0, 1)) t :=
    (hF.differentiable (by simp) (0, t)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t 0).prodMk (hasDerivAt_id t))
  have hline : ∀ {B : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ B →
      HasDerivAt (fun s => B (s, t)) (fderiv ℝ B (0, t) (1, 0)) 0 := fun hB =>
    (hB.differentiable (by simp) (0, t)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_id 0).prodMk (hasDerivAt_const 0 t))
  have hhσ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (h ∘ σ) := (he.contMDiff hα).comp hσ
  have h5 := (hline (contDiff_surface_apply hα hσ (0, 1))).unique
    ((hline hhσ.contDiff).congr_of_eventuallyEq (Eventually.of_forall fun s =>
      (congrArg (fun w => α (σ (s, t)) ![w]) (h1 s)).trans (he.apply_eq (σ (s, t)))))
  have h6 := extDeriv_surface_apply hα hσ (0, t) (0, 1) (1, 0)
  have h7 : fderiv ℝ (h ∘ σ) (0, t) (1, 0) = mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (σ (0, t))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) σ (0, t) ((1, 0) : ℝ × ℝ)) := by
    have := mfderiv_comp (0, t) ((he.contMDiff hα (σ (0, t))).mdifferentiableAt (by simp))
      ((hσ (0, t)).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at this
    exact congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (1, 0)) this
  have h8 := he.extDeriv_add (σ (0, t)) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) σ (0, t) ((1, 0) : ℝ × ℝ))
  rw [h5, h7] at h6
  have h9 : fderiv ℝ F (0, t) (0, 1) = m (σ (0, t)) * F (0, t) := by
    have h10 := (congrArg (fun w => Manifold.extDeriv (𝓡 3) α (σ (0, t))
      ![w, mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) σ (0, t) ((1, 0) : ℝ × ℝ)]) (h1 0)).symm.trans h6
    have key : ∀ {A b c d : ℝ}, A = c - b → A + b = d → c = d := fun h h' => by linarith
    exact key h10 h8
  have hσt : σ (0, t) = Θ t x := congrArg (Θ t) (hΞ0 x)
  rw [h9, h3 t, hσt] at h4
  exact h4.congr_of_eventuallyEq (Eventually.of_forall fun t => (h3 t).symm)

/-- **The flow of a contact field** is a one-parameter group of diffeomorphisms that multiply the
contact form by positive numbers. -/
theorem IsContactField.exists_flow (he : IsContactField α h m e)
    (hα : Manifold.IsSmoothForm (𝓡 3) α) : ∃ Θ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × M => Θ p.1 p.2) ∧
      (∀ x, Θ 0 x = x) ∧ (∀ x, IsMIntegralCurve (fun t => Θ t x) e) ∧
      (∀ s t x, Θ (s + t) x = Θ s (Θ t x)) ∧
      ∀ t x, ∃ r : ℝ, 0 < r ∧ ∀ v : TangentSpace (𝓡 3) x,
        α (Θ t x) ![mfderiv (𝓡 3) (𝓡 3) (Θ t) x v] = r * α x ![v] := by
  obtain ⟨Θ, hΘ, hΘ0, hΘc, hΘadd, -⟩ := Manifold.exists_contMDiff_flow he.contMDiff_field
    isCompact_univ (fun _ _ => BoundarylessManifold.isInteriorPoint)
    fun x hx => absurd (mem_univ x) hx
  have hs : ∀ t, ContMDiff (𝓡 3) (𝓡 3) ∞ (Θ t) := fun t =>
    hΘ.comp (contMDiff_const.prodMk contMDiff_id)
  have hinv : ∀ s t x, s + t = 0 → Θ s (Θ t x) = x := fun s t x h => by
    rw [← hΘadd, h, hΘ0]
  refine ⟨fun t => ⟨⟨Θ t, Θ (-t), fun x => hinv _ _ x (by ring), fun x => hinv _ _ x (by ring)⟩,
    hs t, hs (-t)⟩, hΘ, hΘ0, hΘc, hΘadd, fun t x => ?_⟩
  have hm : Continuous fun s => m (Θ s x) := he.contMDiff_multiplier.continuous.comp
    (hΘ.continuous.comp (continuous_id.prodMk continuous_const))
  refine ⟨Real.exp (∫ s in (0 : ℝ)..t, m (Θ s x)), Real.exp_pos _, fun v => ?_⟩
  let P : ℝ → ℝ := fun t => α (Θ t x) ![mfderiv (𝓡 3) (𝓡 3) (Θ t) x v]
  let G : ℝ → ℝ := fun t => P t * Real.exp (-∫ s in (0 : ℝ)..t, m (Θ s x))
  have hG : ∀ t, HasDerivAt G 0 t := fun t =>
    ((he.hasDerivAt_apply_flow hα hΘ (fun x => hΘc x t) x v).mul
      (hm.integral_hasStrictDerivAt 0 t).hasDerivAt.neg.exp).congr_deriv (by ring)
  have h0 : G t = G 0 := is_const_of_deriv_eq_zero (fun t => (hG t).differentiableAt)
    (fun t => (hG t).deriv) t 0
  have hP0 : P 0 = α x ![v] := by
    have key : ∀ φ : M → M, φ = id →
        α (φ x) ![mfderiv (𝓡 3) (𝓡 3) φ x v] = α x ![v] := by
      rintro _ rfl
      rw [mfderiv_id]
      rfl
    exact key _ (funext hΘ0)
  simp only [G, intervalIntegral.integral_same, neg_zero, Real.exp_zero, mul_one, hP0] at h0
  rw [← h0, mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  rfl

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] in
/-- A diffeomorphism that pulls a one-form back to a multiple of `α` by non-zero numbers carries
overtwisted discs to overtwisted discs. -/
theorem isDisc_comp {β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} (φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M)
    (hφ : ∀ x, ∃ r : ℝ, r ≠ 0 ∧
      ∀ v : TangentSpace (𝓡 3) x, β (φ x) ![mfderiv (𝓡 3) (𝓡 3) φ x v] = r * α x ![v])
    {F : ℂ → M} (hF : IsOvertwisted.IsDisc α F) : IsOvertwisted.IsDisc β (φ ∘ F) := by
  obtain ⟨hF, hinj, himm, hbd⟩ := hF
  have hD : ∀ z, mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (φ ∘ F) z =
      (mfderiv (𝓡 3) (𝓡 3) φ (F z)).comp (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) F z) := fun z =>
    mfderiv_comp z (φ.contMDiff.mdifferentiableAt (by simp)) (hF.mdifferentiableAt (by simp))
  let e := fun y => φ.mfderivToContinuousLinearEquiv (by simp) y
  refine ⟨φ.contMDiff.comp hF, φ.injective.comp_injOn hinj, fun z hz => ?_, fun z hz v => ?_⟩
  · rw [hD]
    exact (e (F z)).injective.comp (himm z hz)
  · obtain ⟨w, rfl⟩ := (e (F z)).surjective v
    obtain ⟨r, hr, hrv⟩ := hφ (F z)
    have h1 : ∀ (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (y : M)
        (u : TangentSpace (𝓡 3) y), α y (fun _ => u) = α y ![u] := fun α y u =>
      congrArg (α y) (funext fun i => by fin_cases i; rfl)
    have h2 : β (φ (F z)) (fun _ => e (F z) w) = r * α (F z) (fun _ => w) := by
      rw [h1 α _ w, ← hrv]
      exact h1 β _ _
    show β (φ (F z)) (fun _ => e (F z) w) = 0 ↔
      ∃ a : ℂ, mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (φ ∘ F) z a = e (F z) w
    rw [h2, mul_eq_zero, or_iff_right hr, hbd z hz w, hD]
    exact exists_congr fun a => ⟨fun ha => congrArg (e (F z)) ha, fun ha => (e (F z)).injective ha⟩

end ContactClass
