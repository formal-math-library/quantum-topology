/-
Values of the orientation transport.
-/
import Canon.Lemmas.FurtherNotions.OrientationTransport.SpectralFlow
import Canon.Lemmas.SeibergWitten.FlowAsymptotics.FlowBound
import Canon.Lemmas.SpectralFlow.AffineFamily
import Canon.Lemmas.SpectralFlow.CompactResolvent.Excision
import Canon.Lemmas.SpectralFlow.Conjugation
import Mathlib.Analysis.Normed.Operator.Prod

/-!
# Values of the orientation transport

For self-adjoint operators with compact resolvent, the orientation transport is multiplicative under
direct sums.  Along the path `T + t`, `α ≤ t ≤ β`, it is `-1` to the power of the number of
eigenvalues of `T` in `[-β, -α)`.  On a space of finite dimension it compares the signs of the
determinants at the two ends.

## Main results

* `FurtherNotions.OrientationTransport.IsOrientationTransport.pairOp`: direct sums.
* `FurtherNotions.OrientationTransport.isOrientationTransport_add_smul_iff`: shifts.
* `FurtherNotions.OrientationTransport.isOrientationTransport_crossing_iff`: a crossing.
* `FurtherNotions.OrientationTransport.isOrientationTransport_iff_det`: spaces of finite dimension.
-/

open Module Set Filter Topology
open SpectralFlow SpectralFlow.CompactResolvent

noncomputable section

namespace FurtherNotions.OrientationTransport

variable {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗] {j T : X →L[ℝ] 𝓗}
  {F : ℝ → X →L[ℝ] 𝓗} {α β γ : ℝ} {ε ε' : ℤ}

/-- A path of self-adjoint operators has a spectral flow. -/
private theorem exists_flow (hαβ : α ≤ β) (hF : ContinuousOn F (Icc α β))
    (hreg : ∀ t ∈ Icc α β, CompactResolvent j (F t)) :
    ∃ m, IsSpectralFlow (fun t => toPMap j (F t)) α β m :=
  exists_isSpectralFlow hαβ hF hreg LinearMap.id Function.injective_id
    fun _ _ _ => (Submodule.map_id _).symm

/-- The orientation transport is multiplicative under direct sums. -/
theorem IsOrientationTransport.pairOp {X' 𝓗' : Type*} [NormedAddCommGroup X'] [NormedSpace ℝ X']
    [CompleteSpace X'] [NormedAddCommGroup 𝓗'] [InnerProductSpace ℝ 𝓗'] [CompleteSpace 𝓗']
    {j' : X' →L[ℝ] 𝓗'} {F' : ℝ → X' →L[ℝ] 𝓗'} {hαβ : α ≤ β}
    (hreg : ∀ t ∈ Icc α β, CompactResolvent j (F t))
    (hreg' : ∀ t ∈ Icc α β, CompactResolvent j' (F' t)) (h : IsOrientationTransport j F hαβ ε)
    (h' : IsOrientationTransport j' F' hαβ ε') :
    IsOrientationTransport (pairOp j j') (fun t => pairOp (F t) (F' t)) hαβ (ε * ε') := by
  have hF := h.1
  have hF' := h'.1
  obtain ⟨m, hm⟩ := exists_flow hαβ hF hreg
  obtain ⟨k, hk⟩ := exists_flow hαβ hF' hreg'
  rw [isOrientationTransport_iff hαβ hF hreg hm] at h
  rw [isOrientationTransport_iff hαβ hF' hreg' hk] at h'
  have hc : ContinuousOn (fun t => CompactResolvent.pairOp (F t) (F' t)) (Icc α β) :=
    continuousOn_const.clm_comp (hF.prod_mapL ℝ hF')
  have hj := (hreg α (left_mem_Icc.2 hαβ)).injective
  have hj' := (hreg' α (left_mem_Icc.2 hαβ)).injective
  have hp := (compactResolvent_pairOp (hreg α (left_mem_Icc.2 hαβ))
    (hreg' α (left_mem_Icc.2 hαβ))).injective
  have hmk : IsSpectralFlow (fun t => toPMap (CompactResolvent.pairOp j j')
      (CompactResolvent.pairOp (F t) (F' t))) α β (m + k) := by
    refine (hm.directSum hk).of_eigenspace_eq_map (WithLp.linearEquiv 2 ℝ (𝓗 × 𝓗')).symm
      fun t μ => ?_
    rw [eigenspace_toPMap hp, eigenspace_directSum, eigenspace_toPMap hj, eigenspace_toPMap hj']
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      have ha' := WithLp.toLp_injective 2 (sub_eq_zero.1 ha)
      exact ⟨_, ⟨⟨a.1, sub_eq_zero.2 (congrArg Prod.fst ha'), rfl⟩,
        ⟨a.2, sub_eq_zero.2 (congrArg Prod.snd ha'), rfl⟩⟩, rfl⟩
    · rintro ⟨⟨x, y⟩, ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, rfl⟩
      exact ⟨(a, b), sub_eq_zero.2 (congrArg (WithLp.toLp 2)
        (Prod.ext (sub_eq_zero.1 ha) (sub_eq_zero.1 hb))), rfl⟩
  rw [isOrientationTransport_iff hαβ hc
    (fun t ht => compactResolvent_pairOp (hreg t ht) (hreg' t ht)) hmk, h, h', Int.negOnePow_add]
  simp

/-- **The orientation transport of a shift** is the parity of the number of eigenvalues that
pass zero. -/
theorem isOrientationTransport_add_smul_iff (hαβ : α ≤ β) (h : CompactResolvent j T) :
    IsOrientationTransport j (fun t => T + t • j) hαβ ε ↔
      ε = (-1) ^ eigenCount (toPMap j T) (Ico (-β) (-α)) := by
  have hc : Continuous fun t : ℝ => T + t • j := by fun_prop
  have hreg : ∀ t ∈ Icc α β, CompactResolvent j (T + t • j) := fun t _ =>
    Checks.CrossingSum.add_smul h t
  have hm : IsSpectralFlow (fun t => toPMap j (T + t • j)) α β
      (eigenCount (toPMap j T) (Ico (-β) (-α))) := by
    rcases hαβ.eq_or_lt with rfl | hlt
    · rw [Ico_self, eigenCount, spectralSubspace, iSup₂_eq_bot.2 fun _ h2 => h2.elim,
        _root_.finrank_bot, Nat.cast_zero]
      exact IsSpectralFlow.refl _ α
    have hm0 := sub_pos.2 hlt
    have h1 := SeibergWitten.FlowAsymptotics.isSpectralFlow_add_smul
      (Checks.CrossingSum.add_smul h α) hm0.le
    rw [SeibergWitten.FlowAsymptotics.eigenCount_add_smul h.injective, preimage_add_const_Ico,
      zero_sub, neg_sub, sub_sub_cancel_left] at h1
    have h2 := IsSpectralFlow.comp_mul (α := 0) (β := β - α) (inv_pos.2 hm0)
      (by rwa [mul_zero, inv_mul_cancel₀ hm0.ne'])
    have h3 := IsSpectralFlow.shift (D := fun t => toPMap j (T + t • j)) α
      (α := 0) (β := β - α) (n := eigenCount (toPMap j T) (Ico (-β) (-α))) (by
        refine h2.congr_family fun t _ => ?_
        rw [mul_assoc, mul_comm, mul_assoc, mul_inv_cancel₀ hm0.ne', mul_one, add_assoc, ← add_smul,
          add_comm α])
    rwa [zero_add, sub_add_cancel] at h3
  rw [isOrientationTransport_iff hαβ hc.continuousOn hreg hm, Int.negOnePow_def]
  simp

/-- The orientation transport of a shift which makes the operator invertible at once is one. -/
theorem isOrientationTransport_add_smul_iff_one (h : CompactResolvent j T) (hβ : 0 ≤ β)
    (hinj : ∀ t ∈ Ioc 0 β, Function.Injective (T + t • j)) :
    IsOrientationTransport j (fun t => T + t • j) hβ ε ↔ ε = 1 := by
  have h0 : spectralSubspace (toPMap j T) (Ico (-β) (-0)) = ⊥ := by
    refine iSup₂_eq_bot.2 fun μ hμ => (eigenspace_toPMap_eq_bot_iff h.injective).2 ?_
    rw [neg_zero] at hμ
    have h1 := hinj (-μ) ⟨neg_pos.2 hμ.2, neg_le.2 hμ.1⟩
    rwa [neg_smul, ← sub_eq_add_neg] at h1
  rw [isOrientationTransport_add_smul_iff hβ h, eigenCount, h0, _root_.finrank_bot, pow_zero]

/-- **The orientation transport of a crossing**: when the only operator `T + t`, `-β ≤ t ≤ β`, with
a kernel is `T` itself, it is the parity of the dimension of this kernel. -/
theorem isOrientationTransport_crossing_iff (h : CompactResolvent j T) (hβ : 0 < β)
    (hinj : ∀ t ∈ Icc (-β) β, t ≠ 0 → Function.Injective (T + t • j)) :
    IsOrientationTransport j (fun t => T + t • j) (neg_le_self hβ.le) ε ↔
      ε = (-1) ^ finrank ℝ (LinearMap.ker (T : X →ₗ[ℝ] 𝓗)) := by
  have h0 : eigenCount (toPMap j T) (Ico (-β) (- -β)) =
      finrank ℝ (LinearMap.ker (T : X →ₗ[ℝ] 𝓗)) := by
    have h1 := eigenCount_singleton (T := T) h.injective 0
    rw [neg_zero, zero_smul, add_zero] at h1
    rw [← h1, neg_neg]
    refine congrArg (fun W : Submodule ℝ 𝓗 => finrank ℝ W) (spectralSubspace_eq_of_subset _
      (singleton_subset_iff.2 ⟨(neg_neg_of_pos hβ).le, hβ⟩) fun μ hμ hμ0 => ?_)
    have h2 := hinj (-μ) ⟨neg_le_neg hμ.2.le, neg_le.2 hμ.1⟩ (neg_ne_zero.2 hμ0)
    rw [neg_smul, ← sub_eq_add_neg] at h2
    exact (eigenspace_toPMap_eq_bot_iff h.injective).2 h2
  rw [isOrientationTransport_add_smul_iff _ h, h0]

/-- A symmetric operator on a space of finite dimension. -/
theorem compactResolvent_id {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {S : E →L[ℝ] E} (h : (S : E →ₗ[ℝ] E).IsSymmetric) :
    CompactResolvent (.id ℝ E) S := by
  have := FiniteDimensional.proper ℝ E
  refine ⟨isCompactOperator_id, Function.injective_id, h, ‖S‖ + 1, ?_⟩
  · have hinj : Function.Injective (S - (‖S‖ + 1) • ContinuousLinearMap.id ℝ E) := by
      refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
      have h1 : S x = (‖S‖ + 1) • x := sub_eq_zero.1 hx
      have h2 := S.le_opNorm x
      rw [h1, norm_smul, Real.norm_of_nonneg (by positivity)] at h2
      exact norm_le_zero_iff.1 (by linarith)
    exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩

/-- **On a space of finite dimension** the orientation transport of a path with invertible ends
compares the signs of the determinants at the ends. -/
theorem isOrientationTransport_iff_det {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {F : ℝ → E →L[ℝ] E} (hαβ : α ≤ β) (hF : ContinuousOn F (Icc α β))
    (hsymm : ∀ t ∈ Icc α β, (F t : E →ₗ[ℝ] E).IsSymmetric)
    (hα : LinearMap.det (F α : E →ₗ[ℝ] E) ≠ 0) (hβ : LinearMap.det (F β : E →ₗ[ℝ] E) ≠ 0) :
    IsOrientationTransport (.id ℝ E) F hαβ ε ↔
      ε = SignType.sign (LinearMap.det (F β : E →ₗ[ℝ] E) / LinearMap.det (F α : E →ₗ[ℝ] E)) := by
  have hreg : ∀ t ∈ Icc α β, IsSelfAdjointFredholm (.id ℝ E) (F t) := fun t ht =>
    (compactResolvent_id (hsymm t ht)).isSelfAdjointFredholm
  suffices key : IsOrientationTransport (.id ℝ E) F hαβ
      (SignType.sign (LinearMap.det (F β : E →ₗ[ℝ] E) / LinearMap.det (F α : E →ₗ[ℝ] E))) from
    ⟨fun h => h.unique key, fun h => h ▸ key⟩
  -- the stabiliser is the whole space
  set x := finBasis ℝ E
  set v : Basis (Fin (finrank ℝ E)) ℝ (⊤ : Submodule ℝ E) := x.map Submodule.topEquiv.symm
  have hV : ∀ t, Function.Surjective (stabilised (F t) ⊤) := fun t y =>
    ⟨(0, ⟨y, trivial⟩), by simp [stabilised]⟩
  let N : ∀ t, E ≃ₗ[ℝ] stabilisedKer (F t) (⊤ : Submodule ℝ E) := fun t =>
    { toFun := fun a => ⟨(a, ⟨-F t a, trivial⟩), mem_stabilisedKer.2 (add_neg_cancel _)⟩
      invFun := fun b => (b : E × (⊤ : Submodule ℝ E)).1
      map_add' := fun a b => Subtype.ext (Prod.ext rfl (Subtype.ext (by simp [add_comm])))
      map_smul' := fun c a => Subtype.ext (Prod.ext rfl (Subtype.ext (by simp)))
      left_inv := fun a => rfl
      right_inv := fun b => Subtype.ext (Prod.ext rfl (Subtype.ext
        (neg_eq_of_add_eq_zero_right (mem_stabilisedKer.1 b.2)))) }
  have hG : ∀ t, IsFrame (F t) ⊤ fun i => (x.map (N t) i : E × (⊤ : Submodule ℝ E)) := fun t =>
    ⟨x.map (N t), fun i => rfl⟩
  have hGc : ContinuousOn (fun t i => (x.map (N t) i : E × (⊤ : Submodule ℝ E))) (Icc α β) :=
    continuousOn_pi.2 fun i => continuousOn_const.prodMk
      ((continuous_neg.subtype_mk fun _ => trivial).comp_continuousOn
        (hF.clm_apply continuousOn_const))
  set σ : ℝ := (-1) ^ (finrank ℝ E * (finrank ℝ E + 1) / 2)
  have hval : ∀ t ∈ Icc α β, LinearMap.det (F t : E →ₗ[ℝ] E) ≠ 0 → ∃ r, HasFrameValue (.id ℝ E)
      (F t) v (fun i => (x.map (N t) i : E × (⊤ : Submodule ℝ E))) r ∧
        σ * r = (-1) ^ finrank ℝ E * LinearMap.det (F t : E →ₗ[ℝ] E) := fun t ht h0 => by
    obtain ⟨r, -, hr⟩ := (hG t).exists_hasFrameValue (hreg t ht) (hV t) v
    refine ⟨r, hr, ?_⟩
    rw [hr.eq_frameDet (hV t) (LinearMap.ker_eq_bot.1 ((LinearMap.isUnit_iff_ker_eq_bot _).1
      ((LinearMap.isUnit_iff_isUnit_det _).2 h0.isUnit))), frameDet, Basis.det_map,
      ← LinearMap.det_smul, neg_one_smul]
    exact (x.det_comp (-(F t : E →ₗ[ℝ] E)) x).trans (by rw [x.det_self, mul_one])
  obtain ⟨r₀, h₀, e₀⟩ := hval α (left_mem_Icc.2 hαβ) hα
  obtain ⟨r₁, h₁, e₁⟩ := hval β (right_mem_Icc.2 hαβ) hβ
  rw [← mul_div_mul_left (LinearMap.det (F β : E →ₗ[ℝ] E)) _ (c := (-1 : ℝ) ^ finrank ℝ E)
    (by simp), ← e₀, ← e₁, mul_div_mul_left _ _ (by simp [σ])]
  exact h₀.isOrientationTransport hαβ hF hreg (fun t _ => hV t) hGc (fun t _ => hG t) h₁

end FurtherNotions.OrientationTransport
