/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushForward.PairingFrames
import Canon.Lemmas.FurtherProofs.PushForward.Twisting.ConnectionTwisting

/-!
# Products of frames of a twisting

The twistings at the two ends of a sphere with two incoming circles are isomorphic up to a twisting
of a point.  So frames of a twisting over two elements of the group have a product over the product
of these elements, a frame at the outgoing circles.

## Main results

* `FurtherProofs.PushForward.exists_frameProduct`: the product.
-/

noncomputable section

open Set Topology
open scoped Matrix.Norms.L2Operator

namespace FurtherProofs.PushForward

open KTheory KTheory.ConjugationTwisting CompactOperatorBundle

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction
  SemigroupAction.toSMul MulAction.toSemigroupAction

attribute [local instance 10000] baseGroup baseMonoid conjugationAction powerMonoid circlesAction
  connectionAction sourceAction targetAction

variable {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace G] [SimplyConnectedSpace G] [LocallyPathConnectedSpace G] {K P : Type}
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
  [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G (Conjugation G) K P} {d m : ℕ}
  {Q₀ Q' : Type} [TopologicalSpace Q₀] [MulAction (Fin (m + 1) → G) Q₀]
  [TopologicalSpace Q'] [MulAction (Fin (m + 1) → G) Q']
  {σ₀ : CompactOperatorBundle (Fin (m + 1) → G)
    (WithTrivialAction (Fin (m + 1) → G) PUnit.{1}) K Q₀}
  {τ' : CompactOperatorBundle (Fin (m + 1) → G) (CirclePower G d (m + 1)) K Q'}

/-- **A product of frames of a twisting** with values in the frames over the outgoing circles of a
surface, where all holonomies after the first are one. -/
theorem exists_frameProduct (hK : ¬ FiniteDimensional ℂ K) (T : PowerSystem τ d)
    (ν : CompactOperatorBundle.Pairing (T.twisting (m + 1)) σ₀ τ' EquivariantMap.fst) :
    ∃ (M : P → P → Q') (D : UnitaryProduct K K K), Continuous (fun q : P × P => M q.1 q.2) ∧
      (∀ p q, τ'.proj (M p q) = fun i => ((Fin.cons (Conjugation.mk ((τ.proj p).out *
        (τ.proj q).out)) fun _ => Conjugation.mk 1 : Fin (m + 1) → Conjugation G) i,
          WithTrivialAction.mk 0)) ∧
      ∀ p q u v, M (τ.act p u) (τ.act q v) = τ'.act (M p q) (D.hom (u, v)) := by
  obtain ⟨S₀, _, _, ρ₀, S', _, _, τ'', ν', Q, _, _, σ, μ, π, j, hj, hs, ⟨I⟩⟩ :=
    exists_connectionTwisting hK T 0 2 m
  obtain ⟨W, Φ, hΦ, hΦp, hΦa⟩ := ν'.exists_frameMap ν
  obtain ⟨θ, R, hR, hRp, -, hRa, hθp, hθs⟩ := T.exists_baseFrame 2
  obtain ⟨s₀, -⟩ := ρ₀.surjective_proj (WithTrivialAction.mk PUnit.unit)
  obtain ⟨t₀, ht₀⟩ :=
    (trivialTwisting (Fin (m + 1) → G) (SourceNormal G 0 2 m d) ℂ).surjective_proj 0
  let x : (Fin 2 → P) → SuspendedConnection G 0 2 m d := fun p =>
    ((Sum.elim (fun _ => 1) (Sum.elim (fun i => (τ.proj (p i)).out) fun _ => 1), 1),
      WithTrivialAction.mk 0)
  let r : (Fin 2 → P) → ((T.twisting 2).along (powerHom G fun _ : Fin 2 =>
      (0 : Fin (m + 1)))).PullbackFrames (tubeInMap (G := G) (g := 0)) := fun p =>
    ⟨(x p, Along.mk _ (R p)), (hRp p).symm⟩
  have hx : Continuous x := by
    refine ((continuous_pi fun i => ?_).prodMk continuous_const).prodMk continuous_const
    obtain i | i | i := i
    · exact continuous_const
    · exact τ.continuous_proj.comp (continuous_apply i)
    · exact continuous_const
  have hr : Continuous r := (hx.prodMk hR).subtype_mk _
  obtain ⟨D₁, -, -, hD₁⟩ := μ.exists_unitaryProduct
  obtain ⟨D₂, -, -, hD₂⟩ := I.exists_unitaryProduct
  let w : unitary (K →L[ℂ] K) × unitary (K →L[ℂ] K) →* (Fin 2 → unitary (K →L[ℂ] K)) :=
    MonoidHom.mk' (fun u => ![u.2, u.1]) fun u v => funext fun i => by fin_cases i <;> rfl
  let E : UnitaryProduct K K K :=
    { hom := (MulAut.conj W).toMonoidHom.comp
        (D₂.hom.comp ((D₁.hom.comp ((θ.comp w).prod 1)).prod 1))
      map_phase := fun a b u v => by
        have h : w (phase a * u, phase b * v) = fun i => phase (![b, a] i) * w (u, v) i :=
          funext fun i => by fin_cases i <;> rfl
        change W * D₂.hom (D₁.hom (θ (w _), 1), 1) * W⁻¹ = _
        rw [h, hθp, Fin.sum_univ_two, D₁.hom_phase_mul, D₂.hom_phase_mul, add_comm a,
          mul_phase_mul, mul_assoc (phase _)]
        rfl
      map_strong := fun u v s hu hv => ((isStrongOn_const W s).mul (D₂.map_strong _ _ s
        (D₁.map_strong _ _ s (hθs (fun i y => w (u y, v y) i) s fun i => by
          fin_cases i
          · exact hv
          · exact hu) (isStrongOn_const 1 s)) (isStrongOn_const 1 s))).mul
            (isStrongOn_const W⁻¹ s) }
  obtain ⟨-, -, f, f₀, -, -, -, h⟩ := hs
  have hhead : ∀ p, (x p).1.headHolonomy = (τ.proj (p 1)).out * (τ.proj (p 0)).out := fun p => by
    have h1 : (List.ofFn fun k : Fin m => (x p).1.transport (.inr (.inr k)) *
        (x p).1.tailHolonomy k * ((x p).1.transport (.inr (.inr k)))⁻¹).prod = 1 :=
      List.prod_eq_one fun y hy => by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy
        change 1 * 1 * 1⁻¹ = (1 : G)
        rw [inv_one, mul_one, mul_one]
    rw [SurfaceConnection.headHolonomy, h1, List.ofFn_zero, List.prod_nil, inv_one, mul_one,
      one_mul]
    change ([(τ.proj (p 0)).out⁻¹, (τ.proj (p 1)).out⁻¹].prod)⁻¹ = _
    rw [List.prod_cons, List.prod_singleton, mul_inv_rev, inv_inv, inv_inv]
  have hproj : ∀ p, τ''.proj (I.frame (μ.frame (r p) s₀) t₀).1.2 = (j.1 (x p, 0)).1 := fun p => by
    refine (I.frame (μ.frame (r p) s₀) t₀).2.symm.trans ?_
    refine congrArg (fun z => (j.1 z).1) ((I.proj_frame _ _).trans (Prod.ext ?_ ht₀))
    exact μ.proj_frame _ _
  refine ⟨fun p q => Φ (I.frame (μ.frame (r ![q, p]) s₀) t₀).1.2, E, ?_, fun p q => ?_,
    fun p q u v => ?_⟩
  · have hv : Continuous fun q : P × P => ![q.2, q.1] := continuous_pi fun i => by
      fin_cases i
      · exact continuous_snd
      · exact continuous_fst
    exact hΦ.comp ((continuous_snd.comp continuous_subtype_val).comp (I.continuous_frame.comp
      ((μ.continuous_frame.comp ((hr.comp hv).prodMk continuous_const)).prodMk continuous_const)))
  · rw [hΦp, hproj]
    have hy := h (x ![q, p], 0)
    refine funext fun i => Prod.ext ?_ (hy.2.2.1 i)
    induction i using Fin.cases with
    | zero =>
      refine congrArg Conjugation.mk (injective_toMatrix (hy.1.trans ?_))
      rw [hhead]
      change toMatrix G ((τ.proj p).out * (τ.proj q).out) * NormedSpace.exp
        (f₀ 0 • (0 : Matrix n n ℂ)) = _
      rw [smul_zero, NormedSpace.exp_zero, mul_one]
      rfl
    | succ k => exact congrArg Conjugation.mk (hy.2.1 k)
  · have hru : r ![τ.act q v, τ.act p u] = (inSystem T).act (r ![q, p]) (θ (w (u, v))) := by
      have hv : ![τ.act q v, τ.act p u] = fun i => τ.act (![q, p] i) (w (u, v) i) :=
        funext fun i => by fin_cases i <;> rfl
      rw [hv]
      refine Subtype.ext (Prod.ext ?_ (congrArg (Along.mk _) (hRa _ _)))
      change x _ = x _
      simp only [x, τ.proj_act]
    refine (congrArg (fun z => Φ (I.frame (μ.frame z s₀) t₀).1.2) hru).trans ?_
    refine (congrArg (fun z => Φ (I.frame z t₀).1.2) (hD₁ _ _ _)).trans ?_
    exact (congrArg (fun z => Φ z.1.2) (hD₂ _ _ _)).trans (hΦa _ _)

end FurtherProofs.PushForward
