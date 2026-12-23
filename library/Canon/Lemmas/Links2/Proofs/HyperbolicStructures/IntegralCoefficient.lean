/-
Ends of deformed hyperbolic structures with primitive Dehn surgery coefficients.
-/
import Canon.Bridge.Proofs.Hyperbolic.DeformedEnds
import Canon.Lemmas.Links2.Proofs.HyperbolicStructures.ModelCoefficient
import Canon.Published2.DehnFilling.GeneralizedCoefficient

/-!
# Ends with primitive Dehn surgery coefficients

In the proofs an end of a deformed hyperbolic structure develops by the model
`Canon.DeformedEnd.endModel`, and `Canon.DeformedEnd.IsIntegralCoefficient` says by the parameters
of the model that the end is a cusp or can be filled in the ordinary sense.  Officially this means
that the generalized Dehn surgery coefficient of the end is a primitive one.

## Main results

* `Published2.Links.HyperbolicStructures.isIntegralCoefficient_iff`
* `Published2.Links.HyperbolicStructures.exists_endModel`
-/

open Set
open Hyperbolic Hyperbolic.UpperHalfSpace Published2.DehnFilling
open Canon.DeformedEnd (endModel IsIntegralCoefficient)
open scoped MatrixGroups

namespace Published2.Links.HyperbolicStructures

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
  {P : DevelopingPair S.homeomorph} {m l : S.Γ} {g k : SL(2, ℂ)} {τ c T : ℂ} {H : ℝ}

/-- A complex number off the real line generates a lattice with `1`. -/
theorem linearIndependent_one (hT : T.im ≠ 0) : LinearIndependent ℝ ![1, T] :=
  LinearIndependent.pair_iff.2 fun x y hxy => by
    obtain rfl : y = 0 := by simpa [hT] using congrArg Complex.im hxy
    exact ⟨by simpa using hxy, rfl⟩

/-- An end that develops by the end model develops, after a change of coordinates, by the model
deformation of a cusp. -/
theorem isModelEnd_of_endModel (hg : IsCuspFrame m l g 1 τ) (hτ : τ.im ≠ 0) (hT : T.im ≠ 0)
    (hdev : ∀ p, H < p.height →
      (toOther S P).developingMap (g • p) = k • endModel τ T c p) :
    IsModelEnd P m l g k c (max H 1) 1 T fun q => g • (straighten hτ hT c).symm q := by
  have hs : ∀ (x y : ℤ) q, (straighten hτ hT c).symm (shift (x + y * T) q) =
      shift (x + y * τ) ((straighten hτ hT c).symm q) := fun x y q => by
    rw [Homeomorph.symm_apply_eq, straighten_shift, Homeomorph.apply_symm_apply]
  have ht : ∀ q, ((straighten hτ hT c).symm q).t = q.t := fun q => by
    rw [← straighten_t hτ hT c, Homeomorph.apply_symm_apply]
  have hmem : ∀ q, max H 1 < q.t → g • (straighten hτ hT c).symm q ∈ horoball g := fun q hq =>
    mem_image_of_mem _ (((le_max_right H 1).trans_lt hq).trans_eq (ht q).symm)
  refine
    { pos := lt_max_of_lt_right one_pos
      continuousOn :=
        ((continuous_const_smul g).comp (straighten hτ hT c).symm.continuous).continuousOn
      dev_apply := fun q hq => ?_
      apply_fst := fun q _ => ?_
      apply_snd := fun q _ => ?_
      linearIndependent := linearIndependent_one hT
      eq_shift := fun p q hp hq γ hγ => ?_
      exists_apply := fun t _ => ⟨t, fun p hp => ⟨1, straighten hτ hT c p, hp, ?_⟩⟩ }
  · have h1 := hdev (UpperHalfSpace.toOther ((straighten hτ hT c).symm q))
      (((le_max_left H 1).trans_lt hq).trans_eq (ht q).symm)
    rw [← toOther_cuspDev_straighten hτ hT c, Homeomorph.apply_symm_apply, ← toOther_smul,
      ← toOther_smul] at h1
    have h2 := UpperHalfSpace.toOther.injective h1
    rwa [IsometryEquiv.symm_apply_apply] at h2
  · have h1 := hs 1 0 q
    rw [Int.cast_one, Int.cast_zero, zero_mul, zero_mul, add_zero] at h1
    rw [h1, hg.apply_fst]
  · have h1 := hs 0 1 q
    rw [Int.cast_one, Int.cast_zero, one_mul, one_mul, zero_add, zero_add] at h1
    rw [h1, hg.apply_snd]
  · obtain ⟨x, y, rfl⟩ := hg.exists_eq_zpow (hmem q hq) (hγ ▸ hmem p hp)
    refine ⟨x, y, (straighten hτ hT c).symm.injective (smul_left_cancel g ?_)⟩
    rw [hγ, mul_one, hs]
    refine (zpow_mul_zpow_apply_smul hg.apply_fst hg.apply_snd x y _).trans ?_
    rw [mul_one]
  · rw [Homeomorph.symm_apply_apply]
    rfl

/-- **Ends with primitive Dehn surgery coefficients.** Let `P` be a hyperbolic structure that
develops by the end model with the parameters `c` and `T` near a cusp whose generators `m` and `l`
are the translations by `1` and `τ` in the coordinate `g`.  The parameters satisfy the integrality
condition of the proofs if and only if the generalized Dehn surgery coefficient of the end is one of
the primitive coefficients: a pair of coprime integers or `∞`. -/
theorem isIntegralCoefficient_iff (hg : IsCuspFrame m l g 1 τ) (hT : T.im ≠ 0)
    (hdev : ∀ p, H < p.height →
      (toOther S P).developingMap (g • p) = k • endModel τ T c p) :
    IsIntegralCoefficient c T ↔
      ∃ d : primitiveCoefficients, P.HasDehnSurgeryCoefficient m l (toGeneralized d) := by
  have hτ : τ.im ≠ 0 := fun h0 => by
    have h1 := LinearIndependent.pair_iff.1 hg.linearIndependent τ.re (-1) (by
      refine Complex.ext ?_ ?_ <;> simp [h0])
    exact one_ne_zero (neg_eq_zero.1 h1.2)
  have h := isModelEnd_of_endModel hg hτ hT hdev
  have hgen : S.IsCuspGenerators m l := isCuspGenerators_iff.2 ⟨g, 1, τ, hg⟩
  rcases eq_or_ne c 0 with rfl | hc
  · exact ⟨fun _ => ⟨⟨_, .inl rfl⟩, hgen, .inl ⟨rfl, (h.isCuspEnd hg rfl).isCompleteNear hgen⟩⟩,
      fun _ => .inl rfl⟩
  constructor
  · rintro (h0 | ⟨x, y, hxy, hc'⟩)
    · exact absurd h0 hc
    · exact ⟨⟨_, .inr ⟨x, y, hxy, rfl⟩⟩, hgen, .inr ⟨x, y, _, _, rfl, h.hol_ne_one hg hc,
        h.isTubeEnd hg hc, by push_cast; linear_combination hc'⟩⟩
  · rintro ⟨⟨d, hd⟩, -, ⟨-, hP⟩ | ⟨x, y, L₁, L₂, hxy, -, hP, hL⟩⟩
    · exact absurd hP ((h.isTubeEnd hg hc).not_isCompleteNear hgen)
    · rcases hd with rfl | ⟨α, β, hαβ, rfl⟩
      · exact absurd hxy.symm (OnePoint.coe_ne_infty _)
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (OnePoint.coe_injective hxy)
        right
        rcases h.eq_or_eq_neg_of_isTubeEnd hg hc hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨α, β, hαβ, by push_cast at hL; linear_combination hL⟩
        · exact ⟨-α, -β, hαβ.neg_neg, by push_cast at hL ⊢; linear_combination hL⟩

/-- **All parameters occur**: for `T` off the real line and every `c` there is a hyperbolic
structure on the orbit space of the translations by `1` and `T` that develops by the end model with
the parameters `c` and `T`. -/
theorem exists_endModel (hT : T.im ≠ 0) (c : ℂ) :
    ∃ (S : CompleteStructure (MulAction.orbitRel.Quotient
        (Subgroup.closure {translation 1, translation T}) Hyperbolic.UpperHalfSpace))
      (P : DevelopingPair S.homeomorph) (m l : S.Γ), IsCuspFrame m l 1 1 T ∧
        (toOther S P).developingMap = endModel T T c := by
  have h := linearIndependent_one hT
  have hS : ∀ γ ∈ (cuspModel 1 T h).Γ, ∃ x y : ℤ, ∀ p, γ p = shift (x + y * T) p := fun γ hγ => by
    obtain ⟨x, y, hxy⟩ := mem_closure_pair_translation_iff.1 hγ
    exact ⟨x, y, fun p => by rw [hxy, mul_one]; rfl⟩
  have hΓ : ∀ γ ∈ (cuspModel 1 T h).Γ, ∃ x : ℂ, ∀ p : Hyperbolic.UpperHalfSpace,
      γ p = Hyperbolic.UpperHalfSpace.mk (p.z + x) p.t p.t_pos := fun γ hγ =>
    let ⟨_, _, hxy⟩ := hS γ hγ
    ⟨_, hxy⟩
  have := (cuspModel 1 T h).t2Space_and_secondCountableTopology.1
  have := (cuspModel 1 T h).t2Space_and_secondCountableTopology.2
  refine ⟨cuspModel 1 T h, DevelopingPair.ofDev _ (cuspModel 1 T h).isQuotientCoveringMap_quotientMk
    inferInstance (cuspDev c ∘ straighten hT hT c) (cuspHol hΓ c)
    ((isLocalHomeomorph_cuspDev c).comp (straighten hT hT c).isLocalHomeomorph) (fun γ p => ?_),
    ⟨translation 1, Subgroup.subset_closure (mem_insert _ _)⟩,
    ⟨translation T, Subgroup.subset_closure (mem_insert_of_mem _ rfl)⟩,
    ⟨h, fun p => ?_, fun p => ?_, fun γ hγ _ => hγ⟩, funext fun q => ?_⟩
  · obtain ⟨x, y, hxy⟩ := hS γ γ.2
    have h1 : straighten hT hT c (γ • p) = γ • straighten hT hT c p :=
      (congrArg _ (hxy p)).trans ((straighten_shift hT hT c x y p).trans (hxy _).symm)
    exact (congrArg (cuspDev c) h1).trans (cuspDev_apply hΓ c γ _)
  · rw [one_smul, one_smul]
    exact translation_apply 1 p
  · rw [one_smul, one_smul]
    exact translation_apply T p
  · exact (toOther_cuspDev_straighten hT hT c _).trans
      (congrArg _ (IsometryEquiv.apply_symm_apply _ q))

end Published2.Links.HyperbolicStructures
