/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.FrameSection
import Canon.Lemmas.FurtherProofs.PushForward.Twisting.ConnectionTwisting

/-!
# Sections of frames near the unit

A twisting of a compact, simply connected group of unitary matrices acting on itself by conjugation
has, after multiplication with a twisting of a point, frames over a ball of the Lie algebra which
are equivariant up to one representation.

## Main results

* `FurtherProofs.PushForward.exists_stableFrameSection`
-/

noncomputable section

open Topology Set KTheory KTheory.ConjugationTwisting AngleCocycle
open scoped Matrix.Norms.L2Operator

namespace FurtherProofs.PushForward

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction
  SemigroupAction.toSMul MulAction.toSemigroupAction

variable {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}

variable (G) in
/-- The exponential on the ball, as a map from the product with a point. -/
def pointExp [CompactSpace G] (r : ℝ) :
    EquivariantMap G (WithTrivialAction G PUnit.{1} × LieBall G r) (Conjugation G) :=
  ⟨(LieBall.exp G r).1.comp ⟨Prod.snd, continuous_snd⟩, fun u y => (LieBall.exp G r).2 u y.2⟩

/-- **The twisting over a ball is constant** after multiplication with a twisting of a point. -/
theorem exists_ballPairing [CompactSpace G] [SimplyConnectedSpace G] [LocallyPathConnectedSpace G]
    {K P : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
    [TopologicalSpace P] [MulAction G P] (hK : ¬ FiniteDimensional ℂ K)
    (τ : CompactOperatorBundle G (Conjugation G) K P) {r : ℝ} (hr : 0 < r) :
    ∃ (Q₀ : Type) (_ : TopologicalSpace Q₀) (_ : MulAction G Q₀)
      (σ₀ : CompactOperatorBundle G (WithTrivialAction G PUnit.{1}) K Q₀)
      (Q : Type) (_ : TopologicalSpace Q) (_ : MulAction G Q)
      (τ' : CompactOperatorBundle G (Conjugation G) K Q)
      (_ : CompactOperatorBundle.Pairing τ σ₀ τ' EquivariantMap.fst)
      (Q₁ : Type) (_ : TopologicalSpace Q₁) (_ : MulAction G Q₁)
      (σ : CompactOperatorBundle G (WithTrivialAction G PUnit.{1}) K Q₁),
      Nonempty (CompactOperatorBundle.Pairing σ (trivialTwisting G (LieBall G r) ℂ)
        (τ'.pullback (pointExp G r))
        (⟨ContinuousMap.id _, fun _ _ => rfl⟩ : EquivariantMap G
          (WithTrivialAction G PUnit.{1} × LieBall G r)
          (WithTrivialAction G PUnit.{1} × LieBall G r))) := by
  have : CompactSpace (Conjugation G) := inferInstanceAs (CompactSpace G)
  have : SecondCountableTopology (Conjugation G) := inferInstanceAs (SecondCountableTopology G)
  have hB : HasTrivialLineBundles (LieBall G r) :=
    hasTrivialLineBundles_of_convex (convex_closedBall _ _) (isCompact_closedBall _ _)
  have : ContractibleSpace (LieBall G r) :=
    (convex_closedBall (0 : lieSubmodule G) r).contractibleSpace
      ⟨0, Metric.mem_closedBall_self hr.le⟩
  obtain ⟨ι, _, U, sc, D₀, hU, hUcov, hsc, hscp, hmove⟩ := exists_frameOperators τ
  let E₀ : EquivariantMap G (LieBall G r) (Conjugation G) :=
    ⟨.const _ (Conjugation.mk 1), fun u _ => (Conjugation.smul_one_mk u).symm⟩
  let e₀ : EquivariantMap G (WithTrivialAction G PUnit.{1}) (Conjugation G) :=
    ⟨.const _ (Conjugation.mk 1), fun u _ => (Conjugation.smul_one_mk u).symm⟩
  have hE : ContinuousMap.Homotopic E₀.1 (LieBall.exp G r).1 := LieBall.homotopic_exp.symm
  obtain ⟨κ, _, A, π, hA, hAcov, hAU, hβ⟩ := isNullFamily_of_homotopic hU hUcov D₀.isCocycle₂ hE
  have hA₀ : ∀ k, ∀ y ∈ A k, Conjugation.mk 1 ∈ U (π k 0) := fun k y hy => hAU k hy 0
  have hA₁ : ∀ k, ∀ y ∈ A k, (LieBall.exp G r).1 y ∈ U (π k 1) := fun k y hy => hAU k hy 1
  choose s hs hsc' hs' using fun i => exists_pullbackSection τ e₀ (hsc i) (hscp i)
  let D₁ := D₀.family (J := Unit) (Pi.evalMonoidHom _ ()) (fun e u => by simp) (fun u s h => h ())
    (fun _ => E₀) (fun k _ => π k 0) fun k y hy _ => hA₀ k y hy
  let D₂ := D₀.family (J := Unit) (Pi.evalMonoidHom _ ()) (fun e u => by simp) (fun u s h => h ())
    (fun _ => LieBall.exp G r) (fun k _ => π k 1) fun k y hy _ => hA₁ k y hy
  obtain ⟨T', 𝒟, R, Ω, hT', hd', h𝒟, hR, hΩ, hcov⟩ := exists_covariantOperators hK
    (hasTrivialLineBundles_group.prod hB) (x₀ := LieBall.centre hr.le) (LieBall.smul_centre hr.le)
    hA hAcov D₁ D₂ (by
      convert hβ using 5 with i j k y
      simp [D₁, D₂, FrameOperators.family, familyCocycle, Fin.sum_univ_two, ← sub_eq_add_neg])
  have hp : ∀ e (M : unitary (K →L[ℂ] K)) γ, 𝒟.hom (phase e * M, R γ) =
      phase e * 𝒟.hom (M, R γ) := fun e M γ => by
    have h := 𝒟.map_phase e 0 M (R γ)
    rwa [phase_zero, one_mul, add_zero] at h
  obtain ⟨Q₀, i₁, i₂, σ₀, Q, i₃, i₄, τ', ν, Q₁, i₅, i₆, σ, -, h⟩ := exists_tubePairing
    (τ.pullback e₀) τ (pointExp G r) hT' hd' 𝒟 h𝒟 R hR
    (A := fun k => Prod.snd ⁻¹' A k) (fun k => (hA k).preimage continuous_snd)
    (fun y => hAcov y.2) (s := fun k y => s (π k 0) y.1)
    (fun k => (hsc' (π k 0)).comp continuous_fst.continuousOn fun y hy => hA₀ k _ hy)
    (fun k y _ => hs _ _) (t := fun k y => sc (π k 1) ((LieBall.exp G r).1 y.2))
    (fun k => (hsc _).comp ((LieBall.exp G r).1.continuous.comp continuous_snd).continuousOn
      fun y hy => hA₁ k _ hy)
    (fun k y hy => hscp _ _ (hA₁ k _ hy)) (Ω := fun k y => Ω k y.2)
    (fun k => (hΩ k).comp continuous_snd.continuousOn fun y hy => hy)
    fun i j γ y hi hj u v hu hv => by
      obtain ⟨e, he⟩ := hcov i j γ y.2 hi hj
      obtain ⟨e₁, h₁⟩ : ∃ e₁, u = phase e₁ * D₁.move i j γ y.2 := by
        have h := hmove (π i 0) (π j 0) γ _ (hA₀ i _ hi) (by
          rw [Conjugation.smul_one_mk]
          exact hA₀ j _ hj)
        have h' := congrArg (fun z => z.1.2) hu
        change τ.act (s (π j 0) (γ • y).1).1.2 u = γ • (s (π i 0) y.1).1.2 at h'
        rw [hs' _ _ (hA₀ j _ hj), hs' _ _ (hA₀ i _ hi)] at h'
        rw [Conjugation.smul_one_mk] at h
        exact τ.exists_phase_of_act_eq (h'.trans h.symm)
      obtain ⟨e₂, h₂⟩ : ∃ e₂, v = phase e₂ * D₂.move i j γ y.2 := by
        have h := hmove (π i 1) (π j 1) γ _ (hA₁ i _ hi) (by
          rw [← (LieBall.exp G r).2 γ y.2]
          exact hA₁ j _ hj)
        rw [← (LieBall.exp G r).2 γ y.2] at h
        exact τ.exists_phase_of_act_eq (hv.trans h.symm)
      refine ⟨e₁ + e - e₂, ?_⟩
      change Ω j (γ • y.2) * 𝒟.hom (u, R γ) = phase _ * (𝒟.hom (v, R γ) * Ω i y.2)
      rw [h₁, h₂, hp, hp, mul_phase_mul, he, ← mul_assoc, ← phase_add, mul_assoc (phase e₂),
        ← mul_assoc (phase (e₁ + e - e₂)), ← phase_add, sub_add_cancel]
  exact ⟨Q₀, i₁, i₂, σ₀, Q, i₃, i₄, τ', ν, Q₁, i₅, i₆, σ, h⟩

/-- **Sections of frames near the unit exist in a multiple** of every twisting. -/
theorem exists_stableFrameSection [CompactSpace G] [SimplyConnectedSpace G] {K P : Type}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
    [TopologicalSpace P] [MulAction G P] (hK : ¬ FiniteDimensional ℂ K)
    (τ : CompactOperatorBundle G (Conjugation G) K P) (r : ℝ) (hr : 0 < r) :
    ∃ (Q₀ : Type) (_ : TopologicalSpace Q₀) (_ : MulAction G Q₀)
      (σ₀ : CompactOperatorBundle G (WithTrivialAction G PUnit.{1}) K Q₀)
      (c₀ : equivariantK0 σ₀.action) (Q : Type) (_ : TopologicalSpace Q) (_ : MulAction G Q)
      (τ' : CompactOperatorBundle G (Conjugation G) K Q)
      (_ : CompactOperatorBundle.Pairing τ σ₀ τ' EquivariantMap.fst)
      (p : Q) (π : G →* unitary (K →L[ℂ] K)) (s : lieSubmodule G → Q),
      σ₀.IsSplitRepresentationClass (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) c₀ ∧
      (∀ v, Continuous fun g => (π g : K →L[ℂ] K) v) ∧ IsFrameSection τ' r p π s := by
  have : LocallyPathConnectedSpace G := locallyPathConnectedSpace_group
  obtain ⟨Q₀, i₁, i₂, σ₀, Q, i₃, i₄, τ', ν, Q₁, i₅, i₆, σ, ⟨μ⟩⟩ := exists_ballPairing hK τ hr
  obtain ⟨c₀, hc₀, -⟩ := σ₀.existsUnique_isSplitRepresentationClass
    (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) continuous_const
  obtain ⟨q, -⟩ := σ.surjective_proj (WithTrivialAction.mk PUnit.unit)
  obtain ⟨π₀, hπ₀, hq⟩ := σ.exists_splitting q fun _ => Subsingleton.elim _ _
  obtain ⟨θ, hθ, -, hθs⟩ := exists_tensorUnitary μ.inner_tensor μ.dense_tensor
  let o : LieBall G r → (trivialProjectiveRep G ℂ).Frames (LieBall G r) := fun X => (X, Frame.one)
  have ho : ∀ (g : G) X, g • o X = o (g • X) := fun g X =>
    Prod.ext rfl ((Frame.one_conj 1).trans (Frame.act_one _))
  let F : LieBall G r → Q := fun X => (μ.frame q (o X)).1.2
  have hF : Continuous F := continuous_snd.comp (continuous_subtype_val.comp
    (μ.continuous_frame.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))))
  have hFp : ∀ X, τ'.proj (F X) = (LieBall.exp G r).1 X := fun X =>
    (μ.frame q (o X)).2.symm.trans (congrArg (pointExp G r).1 (μ.proj_frame q _))
  have hFg : ∀ (g : G) X, g • F X = τ'.act (F (g • X)) (θ (π₀ g, 1)) := fun g X => by
    obtain ⟨w, hw, h⟩ := μ.frame_act_left q (o (g • X)) (π₀ g)
    rw [← hq, ← ho, μ.frame_smul, ho] at h
    rw [show θ (π₀ g, 1) = w from Subtype.ext (μ.ext_of_tensor fun x y => by
      rw [hθ, hw, μ.left_tensor]; rfl)]
    exact congrArg (fun z => z.1.2) h
  let s : lieSubmodule G → Q := fun X =>
    if h : ‖X‖ ≤ r then F ⟨X, mem_closedBall_zero_iff.2 h⟩ else F (LieBall.centre hr.le)
  have hs : ∀ X (h : ‖X‖ ≤ r), s X = F ⟨X, mem_closedBall_zero_iff.2 h⟩ := fun X h => dif_pos h
  have hs₀ : s 0 = F (LieBall.centre hr.le) := hs 0 (norm_zero.trans_le hr.le)
  refine ⟨Q₀, i₁, i₂, σ₀, c₀, Q, i₃, i₄, τ', ν, s 0, θ.comp (π₀.prod 1), s, hc₀, fun v => ?_,
    ⟨?_, fun X hX => ?_, rfl, fun g => ?_, fun g X hX => ?_⟩⟩
  · exact continuousOn_univ.1 (hθs π₀ (fun _ => 1) univ (fun v => (hπ₀ v).continuousOn)
      (fun v => continuousOn_const) v)
  · refine continuousOn_iff_continuous_domRestrict.2 ((hF.comp (continuous_subtype_val.subtype_mk
      fun X => Metric.ball_subset_closedBall X.2)).congr fun X => (hs _ ?_).symm)
    exact (mem_ball_zero_iff.1 X.2).le
  · exact (congrArg τ'.proj (hs X hX.le)).trans (hFp _)
  · rw [hs₀, hFg, LieBall.smul_centre]
    rfl
  · exact (congrArg (g • ·) (hs X hX.le)).trans ((hFg g _).trans (congrArg (τ'.act · _)
      (hs _ ((norm_liePoint_smul g (adjointPoint X)).trans_le hX.le)).symm))

end FurtherProofs.PushForward
