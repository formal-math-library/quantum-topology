/-
The exterior derivative of a one-form that is pulled back along a smooth map to a vector space.
-/
import Canon.Lemmas.Manifold.FrameCommutator
import Mathlib.Geometry.Manifold.BumpFunction

/-!
# One-forms pulled back from a vector space

Let `θ` be a one-form on a manifold that near a point is the pullback of a one-form `b` on a vector
space `V` along a smooth map `Λ` to `V`.  Then `X (θ Y) - Y (θ X) - θ [X, Y]` is at this point the
exterior derivative of `b` on the images of `X` and `Y`.

## Main results

* `FurtherTheory.Faithful.exists_contMDiff_surface`: a smooth surface with given velocities.
* `FurtherTheory.Faithful.exteriorDerivative_eq_of_lift`: the derivative of a pulled back form.
* `FurtherTheory.Faithful.fderiv_sub_fderiv_of_surface`: the same for a surface in `V`.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace FurtherTheory.Faithful

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A map to a vector space that is smooth near a point agrees there with a smooth map. -/
theorem exists_contMDiff_eventuallyEq [T2Space Q] {Λ : Q → V} {q : Q}
    (hΛ : ∀ᶠ p in 𝓝 q, ContMDiffAt I 𝓘(ℝ, V) ∞ Λ p) :
    ∃ Λ' : Q → V, ContMDiff I 𝓘(ℝ, V) ∞ Λ' ∧ Λ' =ᶠ[𝓝 q] Λ := by
  obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) q).mem_iff.1 hΛ
  refine ⟨fun p => f p • Λ p, contMDiff_of_tsupport fun p hp => ?_, ?_⟩
  · exact f.contMDiffAt.smul (hf (tsupport_smul_subset_left _ _ hp))
  · filter_upwards [f.eventuallyEq_one] with p hp
    rw [hp, Pi.one_apply, one_smul]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ Q] in
/-- The derivative of a function along a curve. -/
theorem hasDerivAt_comp_curve {f : Q → V} {c : ℝ → Q} {t : ℝ}
    (hf : MDifferentiableAt I 𝓘(ℝ, V) f (c t)) (hc : MDifferentiableAt 𝓘(ℝ) I c t) :
    HasDerivAt (fun s => f (c s)) (mfderiv I 𝓘(ℝ, V) f (c t) (mfderiv 𝓘(ℝ) I c t (1 : ℝ)) : V)
      t := by
  obtain ⟨A, hA⟩ : ∃ A : E →L[ℝ] V, A = mfderiv I 𝓘(ℝ, V) f (c t) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ →L[ℝ] E, B = mfderiv 𝓘(ℝ) I c t := ⟨_, rfl⟩
  have h : HasFDerivAt (fun s => f (c s)) (A.comp B) t := by
    subst hA hB
    exact hasMFDerivAt_iff_hasFDerivAt.1 (hf.hasMFDerivAt.comp t hc.hasMFDerivAt)
  have h' := h.hasDerivAt
  subst hA hB
  exact h'

omit [FiniteDimensional ℝ E] [IsManifold I ∞ Q] in
/-- The derivative of a linear map applied to a vector, both depending on a point. -/
theorem hasMFDerivAt_clm_apply {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V']
    {B : Q → V →L[ℝ] V'} {W : Q → V} {q : Q} {B' : E →L[ℝ] V →L[ℝ] V'}
    {W' : E →L[ℝ] V} (hB : HasMFDerivAt I 𝓘(ℝ, V →L[ℝ] V') B q B')
    (hW : HasMFDerivAt I 𝓘(ℝ, V) W q W') :
    HasMFDerivAt I 𝓘(ℝ, V') (fun p => B p (W p)) q
      (show E →L[ℝ] V' from (B q).comp W' + B'.flip (W q)) := by
  refine ⟨hB.1.clm_apply hW.1, ?_⟩
  have h := hB.2.clm_apply hW.2
  simpa using! h

/-- The exterior derivative of a one-form that near a point is the pullback of a one-form on a
vector space. -/
theorem exteriorDerivative_eq_of_lift [BoundarylessManifold I Q] [T2Space Q]
    {θ : Π p : Q, TangentSpace I p →L[ℝ] ℝ} {Λ : Q → V} {b : V → V →L[ℝ] ℝ} {q : Q}
    (hΛ : ∀ᶠ p in 𝓝 q, ContMDiffAt I 𝓘(ℝ, V) ∞ Λ p) (hb : DifferentiableAt ℝ b (Λ q))
    (hθ : ∀ᶠ p in 𝓝 q, ∀ v : TangentSpace I p, θ p v = b (Λ p) (mfderiv I 𝓘(ℝ, V) Λ p v))
    {X Y : Π p : Q, TangentSpace I p}
    (hX : ContMDiff I I.tangent ∞ fun p => (⟨p, X p⟩ : TangentBundle I Q))
    (hY : ContMDiff I I.tangent ∞ fun p => (⟨p, Y p⟩ : TangentBundle I Q)) :
    (id (mfderiv I 𝓘(ℝ) (fun p => θ p (Y p)) q (X q)) : ℝ) -
        (id (mfderiv I 𝓘(ℝ) (fun p => θ p (X p)) q (Y q)) : ℝ) -
        θ q (VectorField.mlieBracket I X Y q) =
      fderiv ℝ b (Λ q) (mfderiv I 𝓘(ℝ, V) Λ q (X q)) (mfderiv I 𝓘(ℝ, V) Λ q (Y q)) -
        fderiv ℝ b (Λ q) (mfderiv I 𝓘(ℝ, V) Λ q (Y q)) (mfderiv I 𝓘(ℝ, V) Λ q (X q)) := by
  obtain ⟨Λ', hΛ', hΛΛ'⟩ := exists_contMDiff_eventuallyEq hΛ
  set Z : Bool → Π p : Q, TangentSpace I p := fun i => cond i X Y with hZdef
  have hZ : ∀ i, ContMDiff I I.tangent ∞ fun p => (⟨p, Z i p⟩ : TangentBundle I Q) := by
    rintro (_ | _)
    exacts [hY, hX]
  have hq : Λ' q = Λ q := hΛΛ'.eq_of_nhds
  have hdq : mfderiv I 𝓘(ℝ, V) Λ' q = mfderiv I 𝓘(ℝ, V) Λ q := hΛΛ'.mfderiv_eq
  have hW : ∀ i, ContMDiff I 𝓘(ℝ, V) ∞ (frameDeriv Z i Λ') := fun i =>
    contMDiff_frameDeriv (hZ i) hΛ'
  have key : ∀ i j, (id (mfderiv I 𝓘(ℝ) (fun p => θ p (Z i p)) q (Z j q)) : ℝ) =
      fderiv ℝ b (Λ q) (frameDeriv Z j Λ' q) (frameDeriv Z i Λ' q) +
        b (Λ q) (frameDeriv Z j (frameDeriv Z i Λ') q) := by
    intro i j
    have h₁ : (fun p => θ p (Z i p)) =ᶠ[𝓝 q] fun p => b (Λ' p) (frameDeriv Z i Λ' p) := by
      filter_upwards [hθ, hΛΛ'.eventuallyEq_nhds] with p hp hp'
      rw [hp, hp'.eq_of_nhds, frameDeriv, hp'.mfderiv_eq]
      rfl
    obtain ⟨L, hL⟩ : ∃ L : E →L[ℝ] V, L = mfderiv I 𝓘(ℝ, V) Λ' q := ⟨_, rfl⟩
    obtain ⟨W', hW'⟩ : ∃ L : E →L[ℝ] V, L = mfderiv I 𝓘(ℝ, V) (frameDeriv Z i Λ') q := ⟨_, rfl⟩
    have h₂ : HasMFDerivAt I 𝓘(ℝ, V) Λ' q L := by
      rw [hL]; exact ((hΛ' q).mdifferentiableAt (by simp)).hasMFDerivAt
    have h₃ : HasMFDerivAt I 𝓘(ℝ, V) (frameDeriv Z i Λ') q W' := by
      rw [hW']; exact ((hW i q).mdifferentiableAt (by simp)).hasMFDerivAt
    have h₄ : HasMFDerivAt 𝓘(ℝ, V) 𝓘(ℝ, V →L[ℝ] ℝ) b (Λ' q) (fderiv ℝ b (Λ q)) := by
      rw [hasMFDerivAt_iff_hasFDerivAt, hq]
      exact hb.hasFDerivAt
    have h₅ := (hasMFDerivAt_clm_apply (HasMFDerivAt.comp q h₄ h₂) h₃).congr_of_eventuallyEq h₁
    refine (congrArg (fun A : E →L[ℝ] ℝ => A (Z j q)) h₅.mfderiv).trans ?_
    have h₆ : ∀ (A : V →L[ℝ] ℝ) (C : V →L[ℝ] V →L[ℝ] ℝ),
        (A.comp W' + (C.comp L).flip (frameDeriv Z i Λ' q)) (Z j q) =
          C (L (Z j q)) (frameDeriv Z i Λ' q) + A (W' (Z j q)) := fun A C => add_comm _ _
    refine (h₆ _ _).trans ?_
    rw [Function.comp_apply, hq, hL, hW']
    rfl
  have hbr := mfderiv_mlieBracket_apply hZ true false hΛ' q
  have h₁ := key false true
  have h₂ := key true false
  have h₃ : θ q (VectorField.mlieBracket I X Y q) =
      b (Λ q) (frameDeriv Z true (frameDeriv Z false Λ') q) -
        b (Λ q) (frameDeriv Z false (frameDeriv Z true Λ') q) := by
    rw [hθ.self_of_nhds, ← map_sub, ← hbr, hdq]
    rfl
  have ring_eq : ∀ a b c d : ℝ, a + c - (b + d) - (c - d) = a - b := fun a b c d => by ring
  refine (congr (congrArg HSub.hSub (congr (congrArg HSub.hSub h₁) h₂)) h₃).trans
    ((ring_eq _ _ _ _).trans ?_)
  simp only [frameDeriv, hdq, hZdef, cond_true, cond_false]
  rfl

omit [FiniteDimensional ℝ E] in
/-- Through a point passes a smooth surface, in any neighbourhood of the point, whose velocities
are two given vectors. -/
theorem exists_contMDiff_surface [BoundarylessManifold I Q] {q : Q} {U : Set Q} (hU : U ∈ 𝓝 q)
    (X Y : E) :
    ∃ c : ℝ × ℝ → Q, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ c ∧ c 0 = q ∧ (∀ z, c z ∈ U) ∧
      ∀ z : ℝ × ℝ, (mfderiv 𝓘(ℝ, ℝ × ℝ) I c 0 z : E) = z.1 • X + z.2 • Y := by
  set ψ := extChartAt I q with hψ
  have hT : ψ.target ∩ ψ.symm ⁻¹' U ∈ 𝓝 (ψ q) := by
    refine Filter.inter_mem ((isOpen_extChartAt_target_of_boundaryless q).mem_nhds
      (mem_extChartAt_target q)) ?_
    exact (continuousAt_extChartAt_symm q).preimage_mem_nhds (by rwa [extChartAt_to_inv])
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hT
  set ε : ℝ := r / (‖X‖ + ‖Y‖ + 1) with hε
  have hε0 : 0 < ε := by positivity
  set line : ℝ × ℝ → E := fun z => ψ q + ((ε * Real.sin (z.1 / ε)) • X +
    (ε * Real.sin (z.2 / ε)) • Y) with hline
  have hsmall : ∀ z, line z ∈ ψ.target ∩ ψ.symm ⁻¹' U := fun z => hball (by
    have h : ∀ (u : ℝ) (Z : E), ‖(ε * Real.sin (u / ε)) • Z‖ ≤ ε * ‖Z‖ := fun u Z => by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hε0]
      calc ε * |Real.sin (u / ε)| * ‖Z‖ ≤ ε * 1 * ‖Z‖ := by
            gcongr
            exact Real.abs_sin_le_one _
        _ = ε * ‖Z‖ := by rw [mul_one]
    rw [Metric.mem_ball, dist_eq_norm, hline, add_sub_cancel_left]
    calc _ ≤ ε * ‖X‖ + ε * ‖Y‖ := (norm_add_le _ _).trans (add_le_add (h _ _) (h _ _))
      _ = r * ((‖X‖ + ‖Y‖) / (‖X‖ + ‖Y‖ + 1)) := by rw [hε]; ring
      _ < r * 1 := by
          gcongr
          rw [div_lt_one (by positivity)]
          linarith
      _ = r := mul_one r)
  have hls : ContDiff ℝ ∞ line :=
    contDiff_const.add (((contDiff_const.mul (Real.contDiff_sin.comp
      (contDiff_fst.div_const ε))).smul contDiff_const).add
      ((contDiff_const.mul (Real.contDiff_sin.comp
      (contDiff_snd.div_const ε))).smul contDiff_const))
  have hγ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun u => ψ.symm (line u) :=
    (contMDiffOn_extChartAt_symm q).comp_contMDiff hls.contMDiff fun z => (hsmall z).1
  have ha : (fun u => ψ.symm (line u)) 0 = q := by simp [hline, hψ]
  refine ⟨_, hγ, ha, fun z => (hsmall z).2, fun z => ?_⟩
  have hd : HasFDerivAt line ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight X +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight Y) 0 := by
    have h1 : HasDerivAt (fun u : ℝ => ε * Real.sin (u / ε)) 1 0 := by
      have := ((Real.hasDerivAt_sin _).comp (0 : ℝ)
        ((hasDerivAt_id (0 : ℝ)).div_const ε)).const_mul ε
      simpa [Function.comp_def, hε0.ne'] using this
    have h2 : HasFDerivAt (fun z : ℝ × ℝ => ε * Real.sin (z.1 / ε))
        (ContinuousLinearMap.fst ℝ ℝ ℝ) 0 := by
      have h := HasDerivAt.comp_hasFDerivAt (𝕜 := ℝ) (0 : ℝ × ℝ) (f := Prod.fst) h1
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
      rwa [one_smul] at h
    have h3 : HasFDerivAt (fun z : ℝ × ℝ => ε * Real.sin (z.2 / ε))
        (ContinuousLinearMap.snd ℝ ℝ ℝ) 0 := by
      have h := HasDerivAt.comp_hasFDerivAt (𝕜 := ℝ) (0 : ℝ × ℝ) (f := Prod.snd) h1
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
      rwa [one_smul] at h
    exact ((h2.smul_const X).add (h3.smul_const Y)).const_add (ψ q)
  have hcomp := mfderiv_comp_apply_of_eq (g := ψ) (f := fun u => ψ.symm (line u)) (y := q)
    (0 : ℝ × ℝ) (mdifferentiableAt_extChartAt (mem_chart_source H q))
    (hγ.mdifferentiableAt (by simp)) ha z
  rw [show (ψ ∘ fun u => ψ.symm (line u)) = line from funext fun u => ψ.right_inv (hsmall u).1,
    mfderiv_extChartAt_self, mfderiv_eq_fderiv, hd.fderiv] at hcomp
  exact hcomp.symm

/-- The derivative of a one-form on a surface in a vector space. -/
theorem fderiv_sub_fderiv_of_surface {G : ℝ × ℝ → V} {b : V → V →L[ℝ] ℝ}
    (hG : ContDiffAt ℝ 2 G 0) (hb : DifferentiableAt ℝ b (G 0)) :
    fderiv ℝ (fun z => b (G z) (fderiv ℝ G z (0, 1))) 0 (1, 0) -
        fderiv ℝ (fun z => b (G z) (fderiv ℝ G z (1, 0))) 0 (0, 1) =
      fderiv ℝ b (G 0) (fderiv ℝ G 0 (1, 0)) (fderiv ℝ G 0 (0, 1)) -
        fderiv ℝ b (G 0) (fderiv ℝ G 0 (0, 1)) (fderiv ℝ G 0 (1, 0)) := by
  have hG' : DifferentiableAt ℝ (fderiv ℝ G) 0 :=
    (hG.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have h₁ : HasFDerivAt (fun z => b (G z)) ((fderiv ℝ b (G 0)).comp (fderiv ℝ G 0)) 0 :=
    hb.hasFDerivAt.comp 0 (hG.differentiableAt (by simp)).hasFDerivAt
  have h₂ : ∀ w : ℝ × ℝ, HasFDerivAt (fun z => fderiv ℝ G z w)
      ((fderiv ℝ (fderiv ℝ G) 0).flip w) 0 := fun w =>
    hG'.hasFDerivAt.clm_apply (hasFDerivAt_const w 0) |>.congr_fderiv (by ext <;> simp)
  have hsymm := hG.isSymmSndFDerivAt (by simp) (1, 0) (0, 1)
  rw [(h₁.clm_apply (h₂ _)).fderiv, (h₁.clm_apply (h₂ _)).fderiv]
  simp [hsymm]

end FurtherTheory.Faithful
