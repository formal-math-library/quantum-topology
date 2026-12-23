/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushForward.TorusPush.LineClassMap
import Canon.Lemmas.FurtherProofs.PushForward.TorusPush.Maps
import Canon.Lemmas.FurtherProofs.PushForward.TorusPush.ThetaLine

/-!
# The push-forward of a pulled-back class

The push-forward along frames over a product of tori times a representation `W` of a class that is
pulled back from `W` is that of the line of theta functions times the class.

## Main results

* `KTheory.CompactOperatorBundle.TorusFrames.push_scalarPull_eq`: the comparison.
* `KTheory.CompactOperatorBundle.TorusFrames.linePush_eq_zero`: the classes of the tori that are
  constant along a circle go to zero.
-/

noncomputable section

open Topology InnerProductSpace
open scoped ZeroAtInfty OnePoint

namespace KTheory.CompactOperatorBundle.TorusFrames

variable {K B H P κ W V : Type} [TopologicalSpace B] [T2Space B] [Group K] [TopologicalSpace K]
  [IsTopologicalGroup K] [CompactSpace K] [MulAction K B] [ContinuousSMul K B]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction K P] {τ : CompactOperatorBundle K B H P} [Fintype κ]
  [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [ContinuousSMul ℝ W] [T2Space W]
  [LocallyCompactSpace W] [DistribMulAction K W] [ContinuousSMul K W] [AddCommGroup V] [Module ℝ V]
  [TopologicalSpace V] [T2Space V] [MulAction K V] [ContinuousSMul K V] (D : τ.TorusFrames κ W V)
  {v₀ : H} {ν : K → ℂ} (hv₀ : ‖v₀‖ = 1) (hν : ∀ k, (D.π k : H →L[ℂ] H) v₀ = ν k • v₀)

omit [T2Space B] [IsTopologicalGroup K] [CompactSpace K] [Module ℝ W] [ContinuousSMul ℝ W]
  [T2Space W] [LocallyCompactSpace W] [ContinuousSMul K W] [T2Space V] [ContinuousSMul K V] in
/-- The first theta function keeps the lines. -/
theorem exists_theta_zero_eq (v : H) : ∃ c : ℂ, (D.θ 0 0 : H →L[ℂ] H) v = c • v := by
  obtain ⟨z, hz⟩ := (τ.act_eq_act_iff (D.F (torusPoint K κ 0 0, 0)) (D.θ 0 0) 1).1
    ((D.frame_eq 0 0).symm.trans (τ.act_one _).symm)
  exact ⟨z, DFunLike.congr_fun hz v⟩

variable {φ : (trivialTwisting K (TorusPair K κ × W) ℂ).sectionAlgebra →ₙₐ[ℂ]
    (τ.prodSpace V).sectionAlgebra}
  (hφ : (τ.prodSpace V).IsLineMap D.J.1 (fun q => (D.F q, (D.J.1 q).2)) v₀ φ)

/-- **The push-forward of a pulled-back class** is that of the line of theta functions. -/
theorem push_scalarPull_eq (hlin : ∀ (k : K) (c : ℝ) (w : W), k • c • w = c • k • w)
    {ℓ : SpaceK K (Circle × Circle)} (hℓ : SpaceK.IsTorusLine ℓ) {n : ℕ} (ε : Fin n ≃ κ)
    (x : (trivialTwisting K W ℂ).sectionsAction.k0)
    {b : equivariantK0 (onePointAction W (1 : K →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id)}
    (hb : equivariantK0.map (evalHom (∞ : OnePoint W))
      (evalInfty_onePointAction (1 : K →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id) b = 0)
    (hxb : equivariantK0.map (scalarValues K W) scalarValues_action x.1 = b) :
    hφ.push (scalarPull (ψ := MonoidHom.id K) continuous_id (v := Prod.snd)
        isProperMap_snd_of_compactSpace (fun _ _ => rfl) x.1) =
      (linePush D.isOpenEmbedding_embedding D.continuous_baseFrame D.proj_baseFrame
        (fun _ _ => rfl) D.embedding_smul D.smul_baseFrame hv₀ hν hb
          (SpaceK.pull (torusCoordinates K ε) (SpaceK.thetaClass ℓ (D.M.submatrix ε ε)))).1 := by
  obtain rfl : b = AlgAction.scalarPointClass (AlgAction.k0Map _ isEquivariant_lineFunctions x) :=
    hxb.symm.trans (map_scalarValues_eq x)
  obtain ⟨L, hL, h⟩ := D.exists_lineField hv₀ hν
  obtain ⟨hLu, hLw, hLk, -, hLθ⟩ := h
  have hi : ∀ q, L q * L q = L q := fun q => by
    obtain ⟨w, hw, h⟩ := hLw q
    rw [h]
    exact (isIdempotentElem_rankOne_self hw).eq
  have hb' : ∀ q, ‖L q‖ ≤ 1 := fun q => by
    obtain ⟨w, hw, h⟩ := hLw q
    rw [h, norm_rankOne, hw, one_mul]
  have hc : ∀ q, IsCompactOperator (L q) := fun q => by
    obtain ⟨w, hw, h⟩ := hLw q
    rw [h]
    exact isCompactOperator_rankOne_apply w w
  have hL₀ : ∀ x k, (D.π k : H →L[ℂ] H) * L (0, x) = L (0, x) * D.π k := fun x k => by
    have h : L (0, x) = (D.π k : H →L[ℂ] H) * L (0, x) * star (D.π k : H →L[ℂ] H) :=
      (congrArg L (show ((0 : W), x) = k • (0, x) from Prod.ext (smul_zero k).symm rfl)).trans
        (hLk k (0, x))
    conv_rhs => rw [h, mul_assoc, Unitary.star_mul_self_of_mem (D.π k).2, mul_one]
  let p : CommutingFields (TorusPair K κ) D.π :=
    CommutingFields.mk (hL.comp (Continuous.prodMk_right (0 : W))) fun x => ⟨hc _, hL₀ x⟩
  have hpp : p * p = p := CommutingFields.ext fun x => hi (0, x)
  refine (D.push_scalarPull hφ hL hi hb' hc hLk hLu x).trans (congrArg Subtype.val ?_)
  refine (k0Map_projectionPush_eq_fieldPush D.isOpenEmbedding_embedding D.continuous_baseFrame
    D.proj_baseFrame (fun _ _ => rfl) D.embedding_smul D.smul_baseFrame hlin hL hi hb' hc hLk hpp
      (fun _ => rfl) _).trans ?_
  refine congrArg (AlgAction.k0Map _ _) (congrArg (AlgAction.thomHom _ hb) ?_)
  exact (ofUnital_thetaClass ε hℓ hv₀ hν (D.continuous_theta v₀) D.theta_add
    (D.exists_theta_zero_eq v₀) hpp hLθ).symm

omit [Module ℝ W] [ContinuousSMul ℝ W] in
/-- **The classes that are constant along a circle** of translations of the first torus go to
zero. -/
theorem linePush_eq_zero [IsMulCommutative K] [ConnectedSpace K] {V : Type} [AddCommGroup V]
    [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V]
    [FiniteDimensional ℝ V] [DistribMulAction K V] [SMulCommClass K ℝ V] [ContinuousSMul K V]
    (D : τ.TorusFrames κ W V) {v₀ : H} {ν : K → ℂ} (hv₀ : ‖v₀‖ = 1)
    (hν : ∀ k, (D.π k : H →L[ℂ] H) v₀ = ν k • v₀)
    {b : equivariantK0 (onePointAction W (1 : K →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id)}
    (hb : equivariantK0.map (evalHom (∞ : OnePoint W))
      (evalInfty_onePointAction (1 : K →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id) b = 0)
    (σ : Circle →* (κ → Circle)) (hσ : Continuous σ) (hσ₁ : ∃ s, σ s ≠ 1) {Y : Type}
    [TopologicalSpace Y] [CompactSpace Y] (f : C(TorusPair K κ, Y))
    (hf : ∀ s x, f (WithTrivialAction.mk (σ s * x.out.1, x.out.2)) = f x) (u : SpaceK K Y) :
    linePush D.isOpenEmbedding_embedding D.continuous_baseFrame D.proj_baseFrame (fun _ _ => rfl)
      D.embedding_smul D.smul_baseFrame hv₀ hν hb (SpaceK.pull f u) = 0 := by
  obtain ⟨s₀, hs₀⟩ := hσ₁
  exact linePush_pull_eq_zero _ _ _ _ _ _ hv₀ hν hb (D.ρ.comp σ)
    (D.continuous_rho.comp ((hσ.comp continuous_fst).prodMk continuous_snd))
    (fun s k v => D.rho_smul (σ s) k v) (fun s x => WithTrivialAction.mk (σ s * x.out.1, x.out.2))
    (fun s w x => D.baseFrame_mul (σ s) w x)
    (fun x => ⟨s₀, fun h => hs₀ (mul_eq_right.1 (congrArg (fun y : TorusPair K κ => y.out.1) h))⟩)
    f hf u

end KTheory.CompactOperatorBundle.TorusFrames

end
