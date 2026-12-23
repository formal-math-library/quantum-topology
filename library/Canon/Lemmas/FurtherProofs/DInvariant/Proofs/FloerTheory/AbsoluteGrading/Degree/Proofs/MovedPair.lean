import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.CyclePairing
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Classes

/-!
# Moved pairs

A diffeomorphism `s` that fixes the disc acts on classes by an isometry of the intersection form,
which is the action of its reading on integral vectors.  It carries the standard system and the
system moved by `u` to those moved by `s` and by `s` after `u`; the winding vectors are carried up
to the crossed vector of the reading of `s`, so the centred value of a point with the carried class
and the shifted number, plus the value of the two frames, is unchanged.

## Main definitions

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.pushClass`: the action on
  classes.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.pairValue_map`: isometries keep centred
  values.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.pushClass_classMap`: the action
  on integral vectors.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.pairValue_moved`: the value of
  a moved pair. -/

open Set Function Module Bruschlinsky HeegaardFloer FloerAnalysis FiniteTypeFoundations.MoritaCore
  FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore Matrix

open FurtherProofs.DInvariant.Surface.Johnson (wordStabilizer)

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

section Algebra

variable {K H H' : Type*} [Field K] [AddCommGroup H] [Module K H] [AddCommGroup H'] [Module K H']
  {La Lb : Submodule K H} {ka kb l : H}

/-- A linear map carries classes that reach the centre. -/
theorem IsCentred.map (h : IsCentred La Lb ka kb l) (T : H →ₗ[K] H') :
    IsCentred (La.map T) (Lb.map T) (T ka) (T kb) (T l) := by
  obtain ⟨A, hA, B, hB, e⟩ := h
  refine ⟨T A, Submodule.mem_map_of_mem hA, T B, Submodule.mem_map_of_mem hB, ?_⟩
  rw [← map_add, ← map_sub, e, centre, centre, map_smul, map_sub]

/-- The centres are kept by a common change of the winding vectors. -/
theorem IsCentred.add_winding (h : IsCentred La Lb ka kb l) (k : H) :
    IsCentred La Lb (ka + k) (kb + k) l := by
  obtain ⟨A, hA, B, hB, e⟩ := h
  exact ⟨A, hA, B, hB, e.trans (by rw [centre, centre, add_sub_add_right_eq_sub])⟩

variable [CharZero K] {w : LinearMap.BilinForm K H} {w' : LinearMap.BilinForm K H'}

/-- **Isometries keep centred values.** -/
theorem pairValue_map {T : H →ₗ[K] H'} (hT : ∀ u v, w' (T u) (T v) = w u v) (hw : w.IsAlt)
    (hw' : w'.IsAlt) (hLa : ∀ a ∈ La, ∀ a' ∈ La, w a a' = 0)
    (hLb : ∀ b ∈ Lb, ∀ b' ∈ Lb, w b b' = 0) (h : IsCentred La Lb ka kb l) (g : K) :
    pairValue w' (La.map T) (Lb.map T) (T ka) (T kb) (T l) g = pairValue w La Lb ka kb l g := by
  obtain ⟨A, hA, B, hB, e⟩ := h
  have hmap : ∀ {L : Submodule K H}, (∀ a ∈ L, ∀ a' ∈ L, w a a' = 0) →
      ∀ a ∈ L.map T, ∀ a' ∈ L.map T, w' a a' = 0 := fun hL => by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨a', ha', rfl⟩
    rw [hT]
    exact hL a ha a' ha'
  rw [pairValue_eq hw hLa hLb hA hB e, pairValue_eq hw' (hmap hLa) (hmap hLb)
    (Submodule.mem_map_of_mem hA) (Submodule.mem_map_of_mem hB)
    (by rw [← map_add, ← map_sub, e, centre, centre, map_smul, map_sub])]
  simp only [chainShift, ← map_sub T, ← map_add T, hT]

end Algebra

namespace GradingModel

variable {n : ℕ} (M : GradingModel n)

/-- The action of a map on classes. -/
def pushClass (s : M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M.Surface) :
    (H1 M.Surface →ₗ[ℤ] ℚ) →ₗ[ℚ] (H1 M.Surface →ₗ[ℤ] ℚ) :=
  LinearMap.lcomp ℚ ℚ (pullback (⟨s, s.continuous⟩ : C(M.Surface, M.Surface)))

variable {M} {s u : M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M.Surface}

/-- The class of a moved curve. -/
theorem pushClass_circleClass (γ : C(Circle, M.Surface)) :
    M.pushClass s (circleClass ℚ γ) =
      circleClass ℚ ((⟨s, s.continuous⟩ : C(M.Surface, M.Surface)).comp γ) :=
  LinearMap.ext fun a => congrArg (Int.cast : ℤ → ℚ) (degree_pullback _ γ a)

/-- The classes of the generators are carried as their vectors. -/
theorem pushClass_classMap (hs : s ∈ M.fixedGroup) (v : Vec n) :
    M.pushClass s (M.classMap ℚ v) = M.classMap ℚ (classMatrix (M.reading s : Aut n) *ᵥ v) := by
  have hgen : ∀ j, M.pushClass s (circleClass ℚ (M.generatorMap j)) =
      M.classMap ℚ (classMatrix (M.reading s : Aut n) *ᵥ Pi.single j 1) := fun j =>
    (pushClass_circleClass _).trans (M.circleClass_comp hs j)
  conv_lhs => rw [classMap, map_sum]
  simp only [map_smul, hgen, classMap, Finset.smul_sum, smul_smul, mulVec, dotProduct,
    Int.cast_sum, Int.cast_mul, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    simp [Pi.single_apply, mul_comm]

/-- Linear maps that agree on the generators are equal. -/
theorem linearMap_ext_generators {V : Type*} [AddCommGroup V] [Module ℚ V]
    {L L' : (H1 M.Surface →ₗ[ℤ] ℚ) →ₗ[ℚ] V}
    (h : ∀ j, L (circleClass ℚ (M.generatorMap j)) = L' (circleClass ℚ (M.generatorMap j))) :
    L = L' := by
  obtain ⟨-, -, -, -, hfin, hdim⟩ := exists_intersectionForm ℚ M.isOfType M.isDualPair
    M.circle_attaching M.dual_attaching
  refine linearMap_ext_of_isDualPair hdim M.isDualPair M.circle_attaching M.dual_attaching
    fun e he hmem => ?_
  rcases hmem with ⟨i, rfl⟩ | ⟨i, rfl⟩
  exacts [h (.inl i), h (.inr i)]

/-- **The action is an isometry.** -/
theorem form_pushClass (hs : s ∈ M.fixedGroup) (a b : H1 M.Surface →ₗ[ℤ] ℚ) :
    M.form (M.pushClass s a) (M.pushClass s b) = M.form a b := by
  refine LinearMap.congr_fun (LinearMap.congr_fun (?_ : M.form.compl₁₂ (M.pushClass s)
    (M.pushClass s) = M.form) a) b
  refine linearMap_ext_generators fun j => linearMap_ext_generators fun k => ?_
  simp only [LinearMap.compl₁₂_apply, ← M.classMap_single, pushClass_classMap hs, M.form_classMap,
    omega_mulVec]

/-- The action of a composite. -/
theorem pushClass_trans (a : H1 M.Surface →ₗ[ℤ] ℚ) :
    M.pushClass (u.trans s) a = M.pushClass s (M.pushClass u a) := by
  refine LinearMap.congr_fun (linearMap_ext_generators (L := M.pushClass (u.trans s))
    (L' := (M.pushClass s).comp (M.pushClass u)) fun j => ?_) a
  simp only [LinearMap.comp_apply, pushClass_circleClass]
  rfl

/-- The moved circles are the carried standard ones. -/
theorem map_standardSpan : (M.standardSpan ℚ).map (M.pushClass s) = M.movedSpan s ℚ := by
  rw [standardSpan, Submodule.map_span, ← range_comp, movedSpan]
  exact congrArg _ (congrArg range (funext fun i => pushClass_circleClass _))

/-- The circles moved twice are the carried moved ones. -/
theorem map_movedSpan : (M.movedSpan u ℚ).map (M.pushClass s) = M.movedSpan (u.trans s) ℚ := by
  rw [← map_standardSpan, ← map_standardSpan, ← Submodule.map_comp,
    show (M.pushClass s).comp (M.pushClass u) = M.pushClass (u.trans s) from
      LinearMap.ext fun a => (pushClass_trans a).symm]

/-- The winding vector of a frame moved by `s`. -/
theorem classMap_frameWinding_mul (hs : s ∈ M.fixedGroup) (φ : wordStabilizer n) :
    M.classMap ℚ (frameWinding (M.reading s * φ)) =
      M.pushClass s (M.classMap ℚ (frameWinding φ)) +
        M.classMap ℚ (-windingCrossed (M.reading s)) := by
  rw [pushClass_classMap hs, ← M.classMap_add, frameWinding_mul, sub_eq_add_neg]

/-- **A moved class reaches the centre** of the moved pair. -/
theorem isCentred_moved (hs : s ∈ M.fixedGroup) (hu : u ∈ M.fixedGroup)
    {l : H1 M.Surface →ₗ[ℤ] ℚ}
    (hl : IsCentred (M.standardSpan ℚ) (M.movedSpan u ℚ) (M.classMap ℚ (frameWinding 1))
      (M.classMap ℚ (frameWinding (M.reading u))) l) :
    IsCentred (M.movedSpan s ℚ) (M.movedSpan (u.trans s) ℚ)
      (M.classMap ℚ (frameWinding (M.reading s)))
      (M.classMap ℚ (frameWinding (M.reading (u.trans s)))) (M.pushClass s l) := by
  have h := (hl.map (M.pushClass s)).add_winding (M.classMap ℚ (-windingCrossed (M.reading s)))
  rwa [← classMap_frameWinding_mul hs, ← classMap_frameWinding_mul hs, mul_one,
    ← M.reading_trans s hs u hu, map_standardSpan, map_movedSpan] at h

/-- **The value of a moved pair.**  Moving the pair and shifting the number by the crossed vector
keeps the centred value with the value of the frames. -/
theorem pairValue_moved (hs : s ∈ M.fixedGroup) (hu : u ∈ M.fixedGroup)
    {l : H1 M.Surface →ₗ[ℤ] ℚ}
    (hl : IsCentred (M.standardSpan ℚ) (M.movedSpan u ℚ) (M.classMap ℚ (frameWinding 1))
      (M.classMap ℚ (frameWinding (M.reading u))) l) (q : ℚ) :
    pairValue M.form (M.movedSpan s ℚ) (M.movedSpan (u.trans s) ℚ)
        (M.classMap ℚ (frameWinding (M.reading s)))
        (M.classMap ℚ (frameWinding (M.reading (u.trans s)))) (M.pushClass s l)
        (q - M.form (M.classMap ℚ (windingCrossed (M.reading s))) (M.pushClass s l)) +
        framePair (coreFun n) (M.reading s) (M.reading (u.trans s)) =
      pairValue M.form (M.standardSpan ℚ) (M.movedSpan u ℚ) (M.classMap ℚ (frameWinding 1))
          (M.classMap ℚ (frameWinding (M.reading u))) l q +
        framePair (coreFun n) 1 (M.reading u) := by
  have halt := M.form_spec.2.1
  have hLu := M.movedSpan_isotropic hu
  have hLs := M.movedSpan_isotropic hs
  have hLt := M.movedSpan_isotropic (s := u.trans s)
    ⟨fun p _ => det_mfderiv_trans_pos (fun q => hs.1 q (mem_univ q))
      (fun q => hu.1 q (mem_univ q)) p, fun p hp => by
      show s (u p) = p
      rw [show u p = p from hu.2 hp, show s p = p from hs.2 hp]⟩
  set k := M.classMap ℚ (windingCrossed (M.reading s))
  have hk : M.classMap ℚ (-windingCrossed (M.reading s)) = -k := M.classMap_neg _ _
  have hl' := hl.map (M.pushClass s)
  rw [map_standardSpan, map_movedSpan] at hl'
  have e := pairValue_add_winding (g := q) halt hLs hLt hl' (-k)
  have e0 := pairValue_map (form_pushClass hs) halt halt M.standardSpan_isotropic hLu hl q
  rw [map_standardSpan, map_movedSpan] at e0
  have ef := framePair_mul_left (isCoreFun_coreFun n) (M.reading s) 1 (M.reading u)
  rw [mul_one, ← M.reading_trans s hs u hu] at ef
  rw [e0] at e
  have hwin : (omega (windingCrossed (M.reading s)) (classMatrix (M.reading s : Aut n) *ᵥ
      (frameWinding 1 - frameWinding (M.reading u))) : ℚ) =
      M.form k (M.pushClass s (M.classMap ℚ (frameWinding 1))) -
        M.form k (M.pushClass s (M.classMap ℚ (frameWinding (M.reading u)))) := by
    rw [pushClass_classMap hs, pushClass_classMap hs, M.form_classMap, M.form_classMap,
      mulVec_sub, map_sub, Int.cast_sub]
  have eka : M.pushClass s (M.classMap ℚ (frameWinding 1)) + -k =
      M.classMap ℚ (frameWinding (M.reading s)) := by
    rw [← hk, ← classMap_frameWinding_mul hs, mul_one]
  have ekb : M.pushClass s (M.classMap ℚ (frameWinding (M.reading u))) + -k =
      M.classMap ℚ (frameWinding (M.reading (u.trans s))) := by
    rw [← hk, ← classMap_frameWinding_mul hs, M.reading_trans s hs u hu]
  rw [eka, ekb] at e
  simp only [map_neg, LinearMap.neg_apply, ← sub_eq_add_neg] at e
  rw [e, ef, hwin]
  ring

end GradingModel

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
