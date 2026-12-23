import Canon.Lemmas.FloerTheory.AbsoluteGrading.Index.MovedValue
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Dual.Data
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.ExistsPairData
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Uniqueness

/-!
# The value for an inverse

The image of a generator under the inverse `t` of `s` is a generator of the standard system and the
one moved by `t`, in the other order.  Its class is the moved class with the sign changed, and its
number is the number with the sign changed, less the form of the crossed vector of `t` and the
class.  So where the class reaches the centre its value is the value with the sign changed.

## Main definitions

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.IsCentredAt`: the classes of
  the generator reach the centre.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.meanNumber_symm`: the number.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.degreeOf_symm`: the centred
  value.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.HasValue.symm`: **the value.**
  -/

open Set Function Bruschlinsky HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerAnalysis.IND FloerAnalysis.Increment FloerAnalysis.TransverseField
  FiniteTypeFoundations.MoritaCore FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore
  Matrix

open FurtherProofs.DInvariant.Surface.Johnson (wordStabilizer)

open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

namespace GradingModel

variable {n : ℕ} {M : GradingModel n} {s : M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M.Surface}

/-- The correction of a composite at the basepoint. -/
theorem compFactor_base {u : M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M.Surface} (hs : s ∈ M.fixedGroup)
    (hu : u ∈ M.fixedGroup) : compFactor s u M.base = 1 := by
  have e : u M.base = M.base := hu.2 (mem_of_mem_nhds M.disc_mem)
  rw [compFactor, e, holFactor_eq_one (eventuallyEq_base (trans_mem_fixedGroup hs hu)),
    holFactor_eq_one (eventuallyEq_base hs), holFactor_eq_one (eventuallyEq_base hu)]
  norm_num

/-- The turns of a composite along the standard tether. -/
theorem shiftedTurns_standard_trans {u : M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M.Surface}
    (hs : s ∈ M.fixedGroup) (hu : u ∈ M.fixedGroup) :
    shiftedTurns (u.trans s) M.sect M.circle (M.tether fun _ => true) =
      shiftedTurns s M.sect (M.movedCircle u) (M.movedTether u fun _ => true) +
        shiftedTurns u M.sect M.circle (M.tether fun _ => true) := by
  classical
  have h := shiftedTurns_comp (φ := s) (ψ := u) (τ := M.tether fun _ => true) (g := M.circle)
    (z := M.base) (fun p => hs.1 p (mem_univ p)) (fun p => hu.1 p (mem_univ p)) M.sect_continuous
    (M.isFixedNearZeros hs) (M.isFixedNearZeros hu) (compFactor_base hs hu)
    (fun k => (M.circle_attaching.1 k).contMDiff)
    M.circle_attaching.isCurveFamily.velocity_ne_zero
    (fun γ hγ => by
      obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hγ)
      rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hk)]
      exact M.stem_continuous k)
    (fun f => by
      rw [← Symmetry.tether_one, Symmetry.chainBoundary_tether]
      rfl)
  rw [h]
  congr 2
  simp only [Tether.map, GradingModel.tether, movedTether, Finsupp.mapDomain_finsetSum,
    Finsupp.mapDomain_single]

/-- The identity has no turns. -/
theorem tetherTurns_refl : M.tetherTurns (Diffeomorph.refl 𝓘(ℝ, ℂ) M.Surface ∞) = 0 := by
  have h := shiftedTurns_standard_trans (M := M) refl_mem_fixedGroup refl_mem_fixedGroup
  rw [show M.movedCircle (Diffeomorph.refl 𝓘(ℝ, ℂ) M.Surface ∞) = M.circle from rfl,
    show M.movedTether (Diffeomorph.refl 𝓘(ℝ, ℂ) M.Surface ∞) (fun _ => true) =
      M.tether fun _ => true from rfl,
    show (Diffeomorph.refl 𝓘(ℝ, ℂ) M.Surface ∞).trans (Diffeomorph.refl _ _ _) =
      Diffeomorph.refl _ _ _ from Diffeomorph.ext fun _ => rfl,
    ← tetherTurns_mul_two_pi refl_mem_fixedGroup] at h
  refine Int.cast_injective (α := ℂ) (mul_right_cancel₀ Complex.two_pi_I_ne_zero ?_)
  rw [Int.cast_zero, zero_mul]
  linear_combination -h

/-- The turns along an oriented system do not depend on the orientations. -/
theorem shiftedTurns_orient (ht : s ∈ M.fixedGroup) {g : Fin n → Circle → M.Surface} (hg : IsCurveFamily g)
    (hsm : ∀ k, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (g k)) (h0 : ∀ k t, M.sect (g k t) ≠ 0)
    (ε : Fin n → Bool) (b : Fin n → ℝ) (P : Chain M.Surface) :
    shiftedTurns s M.sect (orient ε g) ⟨signAngle ε b, P⟩ = shiftedTurns s M.sect g ⟨b, P⟩ := by
  rw [shiftedTurns, shiftedTurns, (isReparametrised_orient_self ε g).baseShift_eq s M.sect hg
    (isCurveFamily_orient hg ε) (isCurveFamily_comp s hg hsm)
    (isCurveFamily_comp s (isCurveFamily_orient hg ε) (contMDiff_orient hsm ε)) h0
    (fun k t => (M.isFixedNearZeros ht).apply_ne_zero (h0 k t)), reparamAngles_signAngle]
  rfl

/-- The turns along the standard oriented system. -/
theorem shiftedTurns_standard (hs : s ∈ M.fixedGroup) (ε : Fin n → Bool) :
    shiftedTurns s M.sect (orient ε M.circle) (M.tether ε) =
      (M.tetherTurns s : ℂ) * (2 * π * Complex.I) := by
  rw [tetherTurns_mul_two_pi hs]
  exact (shiftedTurns_orient hs M.circle_attaching.isCurveFamily
    (fun k => (M.circle_attaching.1 k).contMDiff) M.sect_circle_ne_zero ε M.baseAngle _).trans rfl

/-- The turns of the inverse along the moved oriented system. -/
theorem shiftedTurns_moved (hs : s ∈ M.fixedGroup) (ε : Fin n → Bool) :
    shiftedTurns s.symm M.sect (orient ε (M.movedCircle s)) (M.movedTether s ε) =
      -(M.tetherTurns s : ℂ) * (2 * π * Complex.I) := by
  have ht := symm_mem_fixedGroup hs
  have h := shiftedTurns_standard_trans (s := s.symm) (u := s) ht hs
  rw [s.self_trans_symm, ← tetherTurns_mul_two_pi refl_mem_fixedGroup, tetherTurns_refl,
    Int.cast_zero, zero_mul, ← tetherTurns_mul_two_pi hs] at h
  rw [neg_mul]
  refine Eq.trans ?_ (eq_neg_of_add_eq_zero_left h.symm)
  exact (shiftedTurns_orient ht (M.isCurveFamily_movedCircle s)
    (fun k => s.contMDiff.comp (M.circle_attaching.1 k).contMDiff)
    (fun k t => (M.isFixedNearZeros hs).apply_ne_zero (M.sect_circle_ne_zero k t)) ε M.baseAngle
    _).trans rfl

variable {θ θ' : Fin n → ℝ} {p : Fin n → M.Surface}

/-- The generator read in the oriented systems of the inverse. -/
theorem mk_symm_left
    (hx' : SymmetricProductSpace.mk (fun k => M.movedCircle s k (Circle.exp (θ' k))) =
      SymmetricProductSpace.mk p) :
    SymmetricProductSpace.mk (fun k => M.circle k (Circle.exp (θ' k))) =
      SymmetricProductSpace.mk (s.symm ∘ p) := by
  obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 hx'
  exact (SymmetricProductSpace.mk_eq_mk_iff _ _).2
    ⟨σ, funext fun k => (congrArg s.symm (congrFun hσ k)).trans (by simp [movedCircle])⟩

/-- The generator read in the moved system of the inverse. -/
theorem mk_symm_right
    (hx : SymmetricProductSpace.mk (fun k => M.circle k (Circle.exp (θ k))) =
      SymmetricProductSpace.mk p) :
    SymmetricProductSpace.mk (fun k => M.movedCircle s.symm k (Circle.exp (θ k))) =
      SymmetricProductSpace.mk (s.symm ∘ p) := by
  obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 hx
  exact (SymmetricProductSpace.mk_eq_mk_iff _ _).2
    ⟨σ, funext fun k => (congrArg s.symm (congrFun hσ k)).trans (by simp [movedCircle])⟩

/-- The difference of the positions does not depend on the orientations. -/
theorem position_sub_orient (ε ε' : Fin n → Bool) :
    position (M.tether ε) (orient ε M.circle) (signAngle ε θ) -
        position (M.movedTether s ε') (orient ε' (M.movedCircle s)) (signAngle ε' θ') =
      position (M.tether fun _ => true) M.circle θ -
        position (M.movedTether s fun _ => true) (M.movedCircle s) θ' := by
  have e : signAngle (fun _ => true) M.baseAngle = M.baseAngle := funext fun k => rfl
  simp only [tether, movedTether, position_orient, e]

variable {ε ε' : Fin n → Bool} {I : IndexData M.Surface}

/-- The cycle of a generator. -/
theorem IsPairData.isCycle (h : M.IsPairData s (SymmetricProductSpace.mk p) ε ε' I)
    (hx : SymmetricProductSpace.mk (fun k => M.circle k (Circle.exp (θ k))) =
      SymmetricProductSpace.mk p)
    (hx' : SymmetricProductSpace.mk (fun k => M.movedCircle s k (Circle.exp (θ' k))) =
      SymmetricProductSpace.mk p) :
    IsCycle (position (M.tether fun _ => true) M.circle θ -
      position (M.movedTether s fun _ => true) (M.movedCircle s) θ') := by
  rw [← position_sub_orient ε ε']
  exact isCycle_position_sub h.standard.family.continuous h.moved.family.continuous
    (fun γ hγ => (h.tether.pushable γ hγ).continuous)
    (fun γ hγ => (h.moved_tether.pushable γ hγ).continuous) h.tether.boundary
    h.moved_tether.boundary (mk_orient hx hx')

/-- The moved difference of the positions is that of the inverse with the sign changed. -/
theorem mapDomain_position_sub :
    Finsupp.mapDomain (s.symm ∘ ·) (position (M.tether fun _ => true) M.circle θ -
        position (M.movedTether s fun _ => true) (M.movedCircle s) θ') =
      -(position (M.tether fun _ => true) M.circle θ' -
        position (M.movedTether s.symm fun _ => true) (M.movedCircle s.symm) θ) := by
  simp only [position, Finsupp.mapDomain_sub, Finsupp.mapDomain_add, mapDomain_arcs, neg_sub,
    symm_comp_movedCircle]
  rw [show Finsupp.mapDomain (s.symm ∘ ·) (M.movedTether s fun _ => true).chain =
      ((M.movedTether s fun _ => true).map s.symm).chain from rfl, map_symm_movedTether,
    show Finsupp.mapDomain (s.symm ∘ ·) (M.tether fun _ => true).chain =
      ((M.tether fun _ => true).map s.symm).chain from rfl, map_symm_tether]
  rfl

/-- **The class for the inverse.** -/
theorem positionClass_symm (h : M.IsPairData s (SymmetricProductSpace.mk p) ε ε' I)
    (hx : SymmetricProductSpace.mk (fun k => M.circle k (Circle.exp (θ k))) =
      SymmetricProductSpace.mk p)
    (hx' : SymmetricProductSpace.mk (fun k => M.movedCircle s k (Circle.exp (θ' k))) =
      SymmetricProductSpace.mk p) :
    M.positionClass s.symm θ' θ = -M.pushClass s.symm (M.positionClass s θ θ') := by
  obtain ⟨hc, e⟩ := chainClass_moved (s := s.symm) (h.isCycle hx hx')
  rw [positionClass, positionClass, ← e, ← neg_one_smul ℚ (FloerTheory.AbsoluteGrading.chainClass _),
    ← chainClass_smul hc, mapDomain_position_sub]
  simp

/-- **A crossing value for the inverse.** -/
theorem crossingValue_symm (hs : M.IsGeneral s)
    (h : M.IsPairData s (SymmetricProductSpace.mk p) ε ε' I)
    (hx : SymmetricProductSpace.mk (fun k => M.circle k (Circle.exp (θ k))) =
      SymmetricProductSpace.mk p)
    (hx' : SymmetricProductSpace.mk (fun k => M.movedCircle s k (Circle.exp (θ' k))) =
      SymmetricProductSpace.mk p) :
    crossingValue (I.conjugate s.symm) (M.tether ε') (M.movedTether s.symm ε)
        (orient ε' M.circle) (orient ε (M.movedCircle s.symm)) (signAngle ε' θ') (signAngle ε θ) =
      -crossingValue I (M.tether ε) (M.movedTether s ε') (orient ε M.circle)
          (orient ε' (M.movedCircle s)) (signAngle ε θ) (signAngle ε' θ') -
        M.form (M.classMap ℚ (windingCrossed (M.reading s.symm)))
          (M.positionClass s.symm θ' θ) -
        ((M.tetherTurns s.symm : ℚ) + M.tetherTurns s) / 4 := by
  have ht := symm_mem_fixedGroup hs.mem
  have hJ := h.symm hs.mem
  have hW := orient_mem_cornerSet (s := s) hx ε
  have hW' := orient_mem_cornerSet (s := s) hx' ε'
  have hy := mk_symm_left hx'
  have hy' := mk_symm_right (s := s) hx
  have hmoved : (fun k => s.symm ∘ orient ε M.circle k) = orient ε (M.movedCircle s.symm) := rfl
  have hS := hJ.standard
  have hT := hJ.moved
  have hsmooth := fun k => (M.circle_attaching.1 k).contMDiff
  have e := crossingValue_moved (φ := s.symm) (I' := I.conjugate s.symm)
    (W' := M.cornerSet s.symm (SymmetricProductSpace.mk (s.symm ∘ p))) (z' := M.base)
    (fun q => ht.1 q (mem_univ q)) h.index hJ.index rfl (h.sect_eq ▸ M.isFixedNearZeros ht) rfl
    (fun u _ q => by
      show s.symm (I.push u (s.symm.symm (s.symm q))) = _
      rw [s.symm.symm_apply_apply])
    (I.conjugate_field s.symm) h.standard h.moved hT
    (show IsSystemData _ _ _ fun k => s.symm ∘ orient ε' (M.movedCircle s) k from
      (symm_comp_orient_movedCircle ε').symm ▸ hS)
    (contMDiff_orient hsmooth ε)
    (contMDiff_orient (fun k => s.contMDiff.comp (hsmooth k)) ε') h.tether h.moved_tether hW hW'
    (mk_orient hx hx')
  rw [symm_comp_orient_movedCircle, hmoved, map_symm_movedTether, map_symm_tether] at e
  have hswap := crossingValue_swap hJ.index hT hS
    ((crosses_orient (M.isCurveFamily_movedCircle s.symm) M.circle_attaching.isCurveFamily
      (MOV.crosses_symm (SmallTranslate.crosses_of_isTransversePair hs.symm.transverse)) ε ε'))
    hJ.moved_tether hJ.tether (orient_mem_cornerSet (s := s.symm) hy' ε)
    (orient_mem_cornerSet (s := s.symm) hy ε') (mk_orient hy hy').symm
  obtain ⟨hc, hcl⟩ := chainClass_moved (s := s.symm) (h.isCycle hx hx')
  have hinc : chainIncrement (shiftRatio s.symm I.sect) (Finsupp.mapDomain (s.symm ∘ ·)
      (position (M.movedTether s ε') (orient ε' (M.movedCircle s)) (signAngle ε' θ') -
        position (M.tether ε) (orient ε M.circle) (signAngle ε θ))) =
      ((4 * M.form (M.classMap ℚ (windingCrossed (M.reading s.symm)))
        (M.positionClass s.symm θ' θ) : ℚ) : ℂ) * (2 * π * Complex.I) := by
    rw [positionClass_symm h hx hx', h.sect_eq, ← neg_sub (position (M.tether ε) _ _),
      position_sub_orient, ← zero_sub (position _ _ _ - position _ _ _), Finsupp.mapDomain_sub,
      Finsupp.mapDomain_zero, zero_sub, map_neg, chainIncrement_shift ht hc, hcl]
    simp only [positionClass, map_neg]
    push_cast
    ring
  rw [hinc, h.sect_eq, shiftedTurns_standard ht, shiftedTurns_moved hs.mem] at e
  rw [hswap]
  refine Rat.cast_injective (α := ℂ) (mul_right_cancel₀ Complex.two_pi_I_ne_zero ?_)
  push_cast at e ⊢
  linear_combination -e

/-- **The number for the inverse.** -/
theorem meanNumber_symm (hs : M.IsGeneral s)
    {I : (Fin n → Bool) → (Fin n → Bool) → IndexData M.Surface}
    (h : ∀ ε ε', M.IsPairData s (SymmetricProductSpace.mk p) ε ε' (I ε ε'))
    (hx : SymmetricProductSpace.mk (fun k => M.circle k (Circle.exp (θ k))) =
      SymmetricProductSpace.mk p)
    (hx' : SymmetricProductSpace.mk (fun k => M.movedCircle s k (Circle.exp (θ' k))) =
      SymmetricProductSpace.mk p) :
    M.meanNumber s.symm (fun ε' ε => (I ε ε').conjugate s.symm) θ' θ =
      -M.meanNumber s I θ θ' -
        M.form (M.classMap ℚ (windingCrossed (M.reading s.symm)))
          (M.positionClass s.symm θ' θ) := by
  simp only [meanNumber]
  rw [Finset.sum_comm]
  simp only [crossingValue_symm hs (h _ _) hx hx', Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hN : (Fintype.card (Fin n → Bool) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  field_simp
  ring

/-- The moved circles of a map and its inverse in turn are the standard ones. -/
theorem movedSpan_self_trans_symm : M.movedSpan (s.trans s.symm) ℚ = M.standardSpan ℚ := by
  rw [s.self_trans_symm]
  rfl

/-- **The moved class of the inverse reaches the centre**, read before the shift of the windings. -/
theorem isCentred_swap_moved {l : H1 M.Surface →ₗ[ℤ] ℚ}
    (hl : IsCentred (M.standardSpan ℚ) (M.movedSpan s ℚ) (M.classMap ℚ (frameWinding 1))
      (M.classMap ℚ (frameWinding (M.reading s))) l) :
    IsCentred (M.standardSpan ℚ) (M.movedSpan s.symm ℚ)
      (M.pushClass s.symm (M.classMap ℚ (frameWinding (M.reading s))))
      (M.pushClass s.symm (M.classMap ℚ (frameWinding 1))) (-M.pushClass s.symm l) := by
  have h₁ := hl.map (M.pushClass s.symm)
  rw [map_standardSpan, map_movedSpan, movedSpan_self_trans_symm] at h₁
  obtain ⟨A, hA, B, hB, e⟩ := h₁
  exact ⟨B, hB, A, hA, by rw [centre_swap, ← e]; abel⟩

/-- **The class of the inverse reaches the centre.** -/
theorem isCentred_symm (hs : s ∈ M.fixedGroup) {l : H1 M.Surface →ₗ[ℤ] ℚ}
    (hl : IsCentred (M.standardSpan ℚ) (M.movedSpan s ℚ) (M.classMap ℚ (frameWinding 1))
      (M.classMap ℚ (frameWinding (M.reading s))) l) :
    IsCentred (M.standardSpan ℚ) (M.movedSpan s.symm ℚ) (M.classMap ℚ (frameWinding 1))
      (M.classMap ℚ (frameWinding (M.reading s.symm))) (-M.pushClass s.symm l) := by
  have ht := symm_mem_fixedGroup hs
  have hinv : M.reading s.symm * M.reading s = 1 := by rw [reading_symm hs, inv_mul_cancel]
  have h := (isCentred_swap_moved hl).add_winding
    (M.classMap ℚ (-windingCrossed (M.reading s.symm)))
  rwa [← classMap_frameWinding_mul ht, ← classMap_frameWinding_mul ht, hinv, mul_one] at h

/-- **The centred value for the inverse.** -/
theorem degreeOf_symm (hs : s ∈ M.fixedGroup) {l : H1 M.Surface →ₗ[ℤ] ℚ}
    (hl : IsCentred (M.standardSpan ℚ) (M.movedSpan s ℚ) (M.classMap ℚ (frameWinding 1))
      (M.classMap ℚ (frameWinding (M.reading s))) l) (q : ℚ) :
    M.degreeOf s.symm (-M.pushClass s.symm l)
        (-q - M.form (M.classMap ℚ (windingCrossed (M.reading s.symm)))
          (-M.pushClass s.symm l)) = -M.degreeOf s l q := by
  have ht := symm_mem_fixedGroup hs
  set t := s.symm with hts
  set C := M.classMap ℚ (windingCrossed (M.reading t)) with hC
  have halt := M.form_spec.2.1
  have hspan : M.movedSpan (s.trans t) ℚ = M.standardSpan ℚ := movedSpan_self_trans_symm
  have e₀ := pairValue_map (form_pushClass ht) halt halt M.standardSpan_isotropic
    (M.movedSpan_isotropic hs) hl q
  have h₁ := hl.map (M.pushClass t)
  rw [map_standardSpan, map_movedSpan, hspan] at e₀ h₁
  have e₁ := pairValue_swap (g := q) halt (M.movedSpan_isotropic ht) M.standardSpan_isotropic h₁
  have h₂ := isCentred_swap_moved hl
  rw [← hts] at h₂
  have e₂ := pairValue_add_winding (g := -q) halt M.standardSpan_isotropic
    (M.movedSpan_isotropic ht) h₂ (-C)
  have hinv : M.reading t * M.reading s = 1 := by
    rw [hts, reading_symm hs, inv_mul_cancel]
  have ka : M.pushClass t (M.classMap ℚ (frameWinding (M.reading s))) + -C =
      M.classMap ℚ (frameWinding 1) := by
    rw [hC, ← M.classMap_neg, ← classMap_frameWinding_mul ht, hinv]
  have kb : M.pushClass t (M.classMap ℚ (frameWinding 1)) + -C =
      M.classMap ℚ (frameWinding (M.reading t)) := by
    rw [hC, ← M.classMap_neg, ← classMap_frameWinding_mul ht, mul_one]
  rw [ka, kb, e₁, e₀] at e₂
  have ef := framePair_mul_left (isCoreFun_coreFun n) (M.reading t) 1 (M.reading s)
  rw [mul_one, hinv, framePair_symm] at ef
  have hwin : (omega (windingCrossed (M.reading t)) (classMatrix (M.reading t : Aut n) *ᵥ
      (frameWinding 1 - frameWinding (M.reading s))) : ℚ) =
      M.form C (M.pushClass t (M.classMap ℚ (frameWinding 1))) -
        M.form C (M.pushClass t (M.classMap ℚ (frameWinding (M.reading s)))) := by
    rw [hC, pushClass_classMap ht, pushClass_classMap ht, M.form_classMap, M.form_classMap,
      mulVec_sub, map_sub, Int.cast_sub]
  rw [degreeOf, degreeOf, show -q - M.form C (-M.pushClass t l) =
    -q + M.form (-C) (-M.pushClass t l) by simp only [map_neg, LinearMap.neg_apply]; ring, e₂]
  simp only [map_neg, LinearMap.neg_apply]
  linear_combination -ef - (1 / 4 : ℚ) * hwin

/-- The classes of the generator reach the centre. -/
def IsCentredAt (M : GradingModel n) (s : M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M.Surface)
    (x : SymmetricProductSpace M.Surface n) : Prop :=
  ∀ θ θ' : Fin n → ℝ, SymmetricProductSpace.mk (fun k => M.circle k (Circle.exp (θ k))) = x →
    SymmetricProductSpace.mk (fun k => M.movedCircle s k (Circle.exp (θ' k))) = x →
      IsCentred (M.standardSpan ℚ) (M.movedSpan s ℚ) (M.classMap ℚ (frameWinding 1))
        (M.classMap ℚ (frameWinding (M.reading s))) (M.positionClass s θ θ')

/-- **The value for the inverse.** -/
theorem HasValue.symm (hs : M.IsGeneral s) {q : ℚ}
    (h : M.HasValue s (SymmetricProductSpace.mk p) q)
    (hc : M.IsCentredAt s (SymmetricProductSpace.mk p)) :
    M.HasValue s.symm (SymmetricProductSpace.mk (s.symm ∘ p)) (-q) := by
  obtain ⟨θ, θ', I, hx, hx', hI, rfl⟩ := h
  refine ⟨θ', θ, fun ε' ε => (I ε ε').conjugate s.symm, mk_symm_left hx', mk_symm_right hx,
    fun ε' ε => (hI ε ε').symm hs.mem, ?_⟩
  rw [meanNumber_symm hs hI hx hx', positionClass_symm (hI (fun _ => true) fun _ => true) hx hx']
  exact (degreeOf_symm hs.mem (hc θ θ' hx hx') _).symm

end GradingModel

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
