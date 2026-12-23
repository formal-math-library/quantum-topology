/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.Trivialisation.Square
import Canon.Lemmas.KTheory.StrongFamily

/-!
# Absorbing a cocycle

If the representation at the identity is the regular one on `L²(Q, K)`, then so is its tensor
product with itself in the second factor of a multiplication, and a cocycle `U` of operators in
the first factor becomes, by Fell's absorption, a strongly continuous family of intertwiners.

## Main results

* `KTheory.MultiplicationIso.exists_tensorEquiv`: `L²(Q, K)` in the coordinates of the tensor
  product.
* `KTheory.MultiplicationIso.exists_intertwiner`: the intertwiners of a cocycle.
-/

open MeasureTheory Set Topology
open KTheory.L2Group

noncomputable section

namespace KTheory.MultiplicationIso

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {K P : Type*}
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
  [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G (Conjugation G) K P}
  (μ : MultiplicationIso τ) (p : P)
  {Q : Type*} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q]
  [SecondCountableTopology Q] [MeasurableSpace Q] [BorelSpace Q] {ν : Measure Q}
  [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]

/-- **`L²(Q, K)` in the coordinates of the tensor product**, carrying the translations to the
second factor and the constant operators to the first. -/
theorem exists_tensorEquiv {π : Q → unitary (K →L[ℂ] K)} (Φ : Lp K 2 ν ≃ₗᵢ[ℂ] K)
    (hΦ : ∀ g ξ, Φ (translate ν g ξ) = (π g : K →L[ℂ] K) (Φ ξ)) :
    ∃ Ψ : Lp K 2 ν ≃ₗᵢ[ℂ] K,
      (∀ u ξ, Ψ (pointwise ν (fun _ => leftUnitary μ p u) (fun _ => continuous_const) ξ) =
        (leftUnitary μ p u : K →L[ℂ] K) (Ψ ξ)) ∧
      ∀ g ξ, Ψ (translate ν g ξ) = (rightUnitary μ p (π g) : K →L[ℂ] K) (Ψ ξ) := by
  let a : C(Q, ℂ) × (K × K) → Lp K 2 ν := fun q =>
    ofContinuous ν (smulConst q.1 (μ.tensor q.2.1 q.2.2))
  let b : C(Q, ℂ) × (K × K) → K := fun q =>
    μ.tensor q.2.1 (Φ (ofContinuous ν (smulConst q.1 q.2.2)))
  have ha : (Submodule.span ℂ (range a)).topologicalClosure = ⊤ := by
    have h := span_ofContinuous_smul (Q := Q) ν (v := fun q : K × K => μ.tensor q.1 q.2)
      μ.dense_tensor
    exact h
  obtain ⟨J, hJ⟩ := exists_linearIsometry_of_inner_eq a b ha fun i j => by
    simp only [a, b, μ.inner_tensor, LinearIsometryEquiv.inner_map_map,
      inner_ofContinuous_smulConst]
    ring
  have hsurj : Function.Surjective J := by
    refine LinearIsometry.surjective_of_dense J _ μ.dense_tensor fun q => ?_
    let M : Submodule ℂ (Lp K 2 ν) := (LinearMap.range J.toLinearMap).comap
      ((tensorL μ q.1).comp (Φ.toContinuousLinearEquiv : Lp K 2 ν →L[ℂ] K)).toLinearMap
    have hM : IsClosed (M : Set (Lp K 2 ν)) :=
      J.isometry.isClosedEmbedding.isClosed_range.preimage
        ((tensorL μ q.1).continuous.comp Φ.continuous)
    have hv : (Submodule.span ℂ (range fun x : K => x)).topologicalClosure = ⊤ := by
      exact Submodule.dense_iff_topologicalClosure_eq_top.1
        (dense_univ.mono fun x _ => Submodule.subset_span ⟨x, rfl⟩)
    have hle : ∀ r : C(Q, ℂ) × K, ofContinuous ν (smulConst r.1 r.2) ∈ M := fun r =>
      ⟨a (r.1, q.1, r.2), hJ _⟩
    have hall : Φ.symm q.2 ∈ M := Submodule.topologicalClosure_minimal _
      (Submodule.span_le.2 (range_subset_iff.2 hle)) hM
        ((span_ofContinuous_smul ν hv).symm ▸ (trivial : Φ.symm q.2 ∈ (⊤ : Submodule ℂ _)))
    obtain ⟨ξ, hξ⟩ := hall
    exact ⟨ξ, hξ.trans (congrArg (μ.tensor q.1) (Φ.apply_symm_apply q.2))⟩
  refine ⟨LinearIsometryEquiv.ofSurjective J hsurj, fun u ξ => ?_, fun g ξ => ?_⟩
  · let c : Lp K 2 ν →L[ℂ] K := J.toContinuousLinearMap.comp
      (pointwise ν (fun _ => leftUnitary μ p u)
        (fun _ => continuous_const)).toLinearIsometry.toContinuousLinearMap
    refine DFunLike.congr_fun (ContinuousLinearMap.ext_on (f := c)
      (g := (leftUnitary μ p u : K →L[ℂ] K).comp J.toContinuousLinearMap)
      (Submodule.dense_iff_topologicalClosure_eq_top.2 ha) (forall_mem_range.2 fun q => ?_)) ξ
    show J (pointwise ν _ _ (ofContinuous ν _)) = _
    rw [pointwise_ofContinuous]
    show _ = (leftUnitary μ p u : K →L[ℂ] K) (J (a q))
    rw [hJ q, show applyMap (fun _ => leftUnitary μ p u) (fun _ => continuous_const)
      (smulConst q.1 (μ.tensor q.2.1 q.2.2)) =
        smulConst q.1 (μ.tensor ((u : K →L[ℂ] K) q.2.1) q.2.2) from ContinuousMap.ext fun k =>
      (map_smul _ _ _).trans (congrArg (q.1 k • ·) (leftUnitary_tensor μ p u _ _))]
    exact (hJ (q.1, (u : K →L[ℂ] K) q.2.1, q.2.2)).trans (leftUnitary_tensor μ p u _ _).symm
  · refine DFunLike.congr_fun (ContinuousLinearMap.ext_on
      (f := J.toContinuousLinearMap.comp (translate ν g).toContinuousLinearMap)
      (g := (rightUnitary μ p (π g) : K →L[ℂ] K).comp J.toContinuousLinearMap)
      (Submodule.dense_iff_topologicalClosure_eq_top.2 ha) (forall_mem_range.2 fun q => ?_)) ξ
    show J (translate ν g (ofContinuous ν _)) = (rightUnitary μ p (π g) : K →L[ℂ] K) (J (a q))
    rw [translate_ofContinuous, hJ q]
    refine (hJ (⟨fun k => q.1 (g⁻¹ * k), q.1.continuous.comp (continuous_const_mul g⁻¹)⟩,
      q.2)).trans ?_
    show μ.tensor q.2.1 _ = (rightUnitary μ p (π g) : K →L[ℂ] K) (μ.tensor _ _)
    rw [rightUnitary_tensor, ← hΦ, translate_ofContinuous]
    rfl

/-- **Fell's absorption for a cocycle.**  Let `U` be a cocycle on an invariant set on which the
kernel of a map `f` of the group onto `Q` acts trivially, with trivial values there.  If `π` on
`Q` is the regular representation then a strongly continuous family `V` intertwines the cocycle in
the first factor times `π` in the second with `π`. -/
theorem exists_intertwiner {f : G →* Q} (hf : IsOpenQuotientMap f) {B : Type*}
    [TopologicalSpace B] [MulAction G B] [ContinuousSMul G B] {S : Set B}
    (hS : ∀ g : G, ∀ b ∈ S, g • b ∈ S) {U : G → B → unitary (K →L[ℂ] K)}
    (hU : ∀ v, ContinuousOn (fun z : G × B => (U z.1 z.2 : K →L[ℂ] K) v) (univ ×ˢ S))
    (hcoc : ∀ g h, ∀ b ∈ S, U (g * h) b = U g (h • b) * U h b)
    (hker : ∀ n ∈ f.ker, ∀ b ∈ S, n • b = b ∧ U n b = 1)
    {π : Q → unitary (K →L[ℂ] K)} (Φ : Lp K 2 ν ≃ₗᵢ[ℂ] K)
    (hΦ : ∀ g ξ, Φ (translate ν g ξ) = (π g : K →L[ℂ] K) (Φ ξ)) :
    ∃ V : B → unitary (K →L[ℂ] K), IsStrongOn V S ∧ ∀ g, ∀ b ∈ S,
      leftUnitary μ p (U g b) * rightUnitary μ p (π (f g)) * V b = V (g • b) * π (f g) := by
  classical
  obtain ⟨Ψ, hleft, hright⟩ := exists_tensorEquiv μ p Φ hΦ
  -- the cocycle on the classes
  let r : Q → G := Function.surjInv hf.surjective
  let F : S → Q → unitary (K →L[ℂ] K) := fun b q =>
    leftUnitary μ p (U (r q) ((r q)⁻¹ • (b : B)))
  have hF : ∀ (b : S) k, F b (f k) = leftUnitary μ p (U k (k⁻¹ • (b : B))) := fun b k => by
    have hn : (r (f k))⁻¹ * k ∈ f.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, Function.surjInv_eq hf.surjective, inv_mul_cancel]
    obtain ⟨hfix, hone⟩ := hker _ hn _ (hS k⁻¹ _ b.2)
    have hk : (r (f k))⁻¹ • (b : B) = k⁻¹ • (b : B) := by
      rwa [smul_smul, mul_assoc, mul_inv_cancel, mul_one] at hfix
    show leftUnitary μ p (U (r (f k)) ((r (f k))⁻¹ • (b : B))) = _
    congr 1
    have h := hcoc (r (f k)) ((r (f k))⁻¹ * k) _ (hS k⁻¹ _ b.2)
    rw [mul_inv_cancel_left, hfix, hone, mul_one] at h
    rw [hk]
    exact h.symm
  have hFc : ∀ v, Continuous fun z : S × Q => (F z.1 z.2 : K →L[ℂ] K) v := fun v => by
    refine ((IsOpenQuotientMap.id.prodMap hf).continuous_comp_iff).1 ?_
    refine (continuous_leftUnitary μ p (U := fun z : S × G => U z.2 (z.2⁻¹ • (z.1 : B)))
      (fun x => (hU x).comp_continuous (f := fun z : S × G => (z.2, z.2⁻¹ • (z.1 : B)))
        (by fun_prop) fun z => ⟨mem_univ _, hS _ _ z.1.2⟩) v).congr fun z => ?_
    exact congrArg (fun u : unitary (K →L[ℂ] K) => (u : K →L[ℂ] K) v) (hF z.1 z.2).symm
  have hFb : ∀ (b : S) v, Continuous fun q => (F b q : K →L[ℂ] K) v := fun b v =>
    (hFc v).comp (continuous_const.prodMk continuous_id)
  let W : S → (K ≃ₗᵢ[ℂ] K) := fun b => Φ.symm.trans ((pointwise ν (F b) (hFb b)).trans Ψ)
  let V : B → unitary (K →L[ℂ] K) := fun b =>
    if h : b ∈ S then Unitary.linearIsometryEquiv.symm (W ⟨b, h⟩) else 1
  have hV : ∀ (b : S) x, (V b : K →L[ℂ] K) x = Ψ (pointwise ν (F b) (hFb b) (Φ.symm x)) :=
    fun b x => by simp only [V, dif_pos b.2]; rfl
  refine ⟨V, fun x => ?_, fun g b hb => Subtype.ext (ContinuousLinearMap.ext fun x => ?_)⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (Ψ.continuous.comp (continuous_pointwise ν F hFc (Φ.symm x))).congr fun b => (hV b x).symm
  · have hx : Φ.symm ((π (f g) : K →L[ℂ] K) x) = translate ν (f g) (Φ.symm x) :=
      Φ.injective (by rw [hΦ, Φ.apply_symm_apply, Φ.apply_symm_apply])
    show (leftUnitary μ p (U g b) : K →L[ℂ] K)
      ((rightUnitary μ p (π (f g)) : K →L[ℂ] K) ((V b : K →L[ℂ] K) x)) =
        (V (g • b) : K →L[ℂ] K) ((π (f g) : K →L[ℂ] K) x)
    rw [hV ⟨b, hb⟩, hV ⟨g • b, hS g b hb⟩, hx, ← hright, ← hleft]
    refine congrArg Ψ (translate_pointwise ν (f g) _ _ _ _ _ (fun k => ?_) _)
    obtain ⟨k, rfl⟩ := hf.surjective k
    rw [show (f g)⁻¹ * f k = f (g⁻¹ * k) by rw [map_mul, map_inv], hF, hF, ← map_mul]
    congr 1
    have h := hcoc g (g⁻¹ * k) _ (hS k⁻¹ _ (hS g b hb))
    rw [mul_inv_cancel_left, show (g⁻¹ * k) • k⁻¹ • g • b = b by
      simp [smul_smul, mul_assoc]] at h
    rw [h, show (g⁻¹ * k)⁻¹ • b = k⁻¹ • g • b by simp [smul_smul]]

end KTheory.MultiplicationIso
