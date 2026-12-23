import Canon.Lemmas.FloerTheory.AbsoluteGrading.Index.EndCrossing
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Apart
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.CircleTurns

/-!
# The winding forms of the two systems

Stems that arrive from the left pair with a combination of their circles to minus one half of the
sum of the coefficients.  So the forms of the standard and of the moved system at combinations of
their circles are the intersection products of these with the winding vectors of the two frames.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.ArrivesSide.image`: a diffeomorphism keeps
  the side.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.circleForm_standard`: the
  standard system.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.circleForm_moved`: the moved
  system. -/

open Set Function Filter Bruschlinsky HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerAnalysis.IND FloerAnalysis.Increment FloerAnalysis.TransverseField
  FiniteTypeFoundations.MoritaCore FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore
  Matrix

open FurtherProofs.DInvariant.Surface.Johnson (wordStabilizer)

open scoped Manifold ContDiff Topology Real ComplexConjugate

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

section Stems

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]

omit [RiemannSurface S] [Nonempty S] in
/-- **A diffeomorphism keeps the side** of an arrival. -/
theorem ArrivesSide.image {σ : ℝ} {γ : ℝ → S} {c : Circle → S} {b : ℝ}
    (h : ArrivesSide σ γ c b) {s : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S}
    (hs : IsOrientationPreservingOn s univ) : ArrivesSide σ (s ∘ γ) (s ∘ c) b := by
  obtain ⟨O, ψ, hO, hb, hinj, hψ, hop, haxis, hpos, hside⟩ := h
  refine ⟨s.symm ⁻¹' O, ψ ∘ s.symm, hO.preimage s.symm.continuous, by simpa using hb,
    fun p hp q hq e => s.symm.injective (hinj hp hq e),
    hψ.comp (s.symm.contMDiff.of_le (by simp)).contMDiffOn fun p hp => hp, fun p hp => ?_, ?_,
    ?_, ?_⟩
  · have hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ (s.symm p) :=
      (hψ.contMDiffAt (hO.mem_nhds hp)).mdifferentiableAt one_ne_zero
    have hm : ∀ L L' : ℂ →L[ℝ] ℂ, (L.comp L').det = L.det * L'.det := fun L L' =>
      LinearMap.det_comp _ _
    refine lt_of_lt_of_eq (mul_pos (hop _ hp) (MOV.isOrientationPreservingOn_symm hs p trivial)) ?_
    rw [show mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (ψ ∘ s.symm) p =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ (s.symm p)).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) s.symm p) from
        mfderiv_comp p hd (s.symm.mdifferentiable (by simp) p)]
    exact (hm _ _).symm
  all_goals simpa only [Function.comp_apply, Diffeomorph.symm_apply_apply]

variable {d : ℕ} {g : Fin d → Circle → S} {I : IndexData S} {W : Set S} {z : S}
  {ε : Fin d → Bool} {b : Fin d → ℝ} {γ : Fin d → ℝ → S}

/-- **Stems and circles**: stems arriving from the left pair with a combination of the circles to
minus one half of the sum of its coefficients. -/
theorem pairing_stems_circleChain (hI : IsIndexData I W z) (hg : IsCurveFamily g)
    (hsys : IsSystemData I W z (orient ε g))
    (hτ : IsTether I.push I.time W (orient ε g) z
      ⟨signAngle ε b, ∑ k, Finsupp.single (γ k) 1⟩)
    (hend : ∀ k t, 1 ≤ t → γ k t = g k (Circle.exp (b k)))
    (hoff : ∀ k t, t < 1 → γ k t ∉ ⋃ j, range (g j))
    (harr : ∀ k, ArrivesSide 1 (γ k) (g k) (b k)) (m : Fin d → ℤ) :
    2 * FloerTheory.AbsoluteGrading.pairing I.push I.time (∑ k, Finsupp.single (γ k) (1 : ℚ))
        (circleChain ⟨signAngle ε b, ∑ k, Finsupp.single (γ k) 1⟩ (orient ε g) m) =
      -(∑ k, signOf (ε k) * m k : ℤ) := by
  classical
  have hinj : Injective γ := fun i j h => by
    by_contra hij
    have e := congrFun h 1
    rw [hend i 1 le_rfl, hend j 1 le_rfl] at e
    exact disjoint_left.1 (hg.disjoint hij) (mem_range_self (Circle.exp (b i))) ⟨_, e.symm⟩
  have hγ : ∀ k, IsPushablePath I.push I.time W (γ k) := fun k => hτ.pushable _ (by
    rw [Finsupp.mem_support_iff, Finsupp.finsetSum_apply, Finset.sum_eq_single k
      (fun j _ hj => Finsupp.single_eq_of_ne (hinj.ne hj).symm)
      (fun h => absurd (Finset.mem_univ k) h), Finsupp.single_eq_same]
    exact one_ne_zero)
  have hpk : ∀ k, PushApart I.push W (range (orient ε g k)) I.time :=
    fun k t t' ht ht' hts h0 p hp q hq =>
      hsys.points t t' ht ht' hts h0 p hp q (mem_iUnion.2 ⟨k, hq⟩)
  have hb : ∀ k, orient ε g k (Circle.exp (signAngle ε b k)) ∈ W := hτ.base_mem
  have hA : ∀ k, IsPushablePath I.push I.time W
      (arc (orient ε g k) (signAngle ε b k) (signAngle ε b k + 2 * π)) := fun k =>
    isPushablePath_arc (hsys.family.continuous k) (hpk k) (hb k)
      (by rw [Circle.exp_add, Circle.exp_two_pi, mul_one]; exact hb k)
  have hval : ∀ j k, FloerTheory.AbsoluteGrading.pairing I.push I.time (Finsupp.single (γ j) (1 : ℚ))
      (Finsupp.single (arc (orient ε g k) (signAngle ε b k) (signAngle ε b k + 2 * π)) 1) =
        if j = k then -(signOf (ε k) : ℚ) / 2 else 0 := fun j k => by
    split_ifs with hjk
    · subst hjk
      have harr' : ArrivesSide (signOf (ε j) : ℝ) (γ j) (orient ε g j) (signAngle ε b j) := by
        cases h : ε j
        · simpa [signOf, signAngle, h, show orient ε g j = fun u => g j u⁻¹ from
            funext fun u => by simp [orient, h]] using (harr j).reverse
        · simpa [signOf, signAngle, h, show orient ε g j = g j from
            funext fun u => by simp [orient, h]] using harr j
      have e := pairing_single_circle hsys.family hI.push hI.ne_zero (hγ j) (hpk j) (hb j)
        (by rw [orient_exp_signAngle]; exact hend j 1 le_rfl)
        (fun t ht h => hoff j t ht (mem_iUnion.2 ⟨j, by rwa [range_orient] at h⟩))
        (by cases ε j <;> simp [signOf]) harr' (hsys.im_ne_zero j _)
      rw [← Rat.cast_inj (α := ℝ), e]
      simp
    · refine pairing_eq_zero_of_disjoint hI.push hI.ne_zero (hγ j) (hA k)
        (disjoint_left.2 fun p ⟨t, ht⟩ hp => ?_)
      have hp' : p ∈ range (g k) := range_orient ε g k ▸ range_arc_subset _ _ _ hp
      rcases lt_or_ge t 1 with h | h
      · exact hoff j t h (mem_iUnion.2 ⟨k, ht.symm ▸ hp'⟩)
      · exact disjoint_left.1 (hg.disjoint hjk) (mem_range_self _)
          (hend j t h ▸ ht.symm ▸ hp')
  simp only [circleChain, map_sum, LinearMap.coe_sum, Finset.sum_apply]
  rw [Finset.mul_sum, Int.cast_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finsupp.smul_single_one _ (m k : ℚ)]
  simp only [map_smul, smul_eq_mul, hval, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  push_cast
  ring

end Stems

namespace GradingModel

variable {n : ℕ} {M : GradingModel n} {s : M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M.Surface}
  {x : SymmetricProductSpace M.Surface n} {ε ε' : Fin n → Bool} {I : IndexData M.Surface}

/-- The shift of the field pairs with every first generator to one. -/
theorem omega_single_fieldShift (k : Fin n) :
    omega (Pi.single (.inl k) 1) (fieldShift n) = 1 := by
  simp [omega_apply, fieldShift, Pi.single_apply]

/-- The form of a sum of classes against a class. -/
theorem form_sum_classMap (c : Fin n → ℤ) (v : Fin n → Vec n) (w : Vec n) :
    M.form (∑ k, (c k : ℚ) • M.classMap ℚ (v k)) (M.classMap ℚ w) =
      (∑ k, c k * omega (v k) w : ℤ) := by
  simp [LinearMap.sum_apply, M.form_classMap]

/-- **The form of the standard system.** -/
theorem circleForm_standard (hI : M.IsPairData s x ε ε' I) (m : Fin n → ℤ) :
    circleForm I (M.tether ε) (orient ε M.circle) m =
      M.form (∑ k, ((signOf (ε k) * m k : ℤ) : ℚ) • circleClass ℚ (M.generatorMap (.inl k)))
        (M.classMap ℚ (frameWinding 1)) := by
  have hg := M.circle_attaching.isCurveFamily
  have e := pairing_stems_circleChain hI.index hg hI.standard hI.tether
    (fun k t ht => M.stem_of_one_le k t ht) (fun k t ht => M.stem_off k t ht) M.stem_left m
  have h0 : ∀ k, circleTurns I (M.tether ε) (orient ε M.circle) k = 0 := fun k => by
    rw [circleTurns_eq_circleTurning hI.index hI.standard, hI.sect_eq,
      circleTurning_orient hg M.sect_continuous M.sect_circle_ne_zero, M.turning_circle, mul_zero]
  simp only [← M.classMap_single, form_sum_classMap, circleForm, h0, mul_zero,
    Finset.sum_const_zero, Int.cast_zero, zero_div, add_zero, frameWinding_one, map_neg,
    omega_single_fieldShift, mul_neg, mul_one]
  rw [show (M.tether ε).chain = ∑ k, Finsupp.single (M.stem k) 1 from rfl]
  unfold tether
  rw [e, Finset.sum_neg_distrib]
  push_cast
  rfl

/-- **The form of the moved system.** -/
theorem circleForm_moved (hs : s ∈ M.fixedGroup) (hI : M.IsPairData s x ε ε' I) (m : Fin n → ℤ) :
    circleForm I (M.movedTether s ε') (orient ε' (M.movedCircle s)) m =
      M.form (∑ k, ((signOf (ε' k) * m k : ℤ) : ℚ) • circleClass ℚ
          ((⟨s, s.continuous⟩ : C(M.Surface, M.Surface)).comp (M.generatorMap (.inl k))))
        (M.classMap ℚ (frameWinding (M.reading s))) := by
  have hg' := M.isCurveFamily_movedCircle s
  have hsc : ∀ k t, M.sect (M.movedCircle s k t) ≠ 0 := fun k t =>
    (M.isFixedNearZeros hs).apply_ne_zero (M.sect_circle_ne_zero k t)
  have hoff : ∀ k t, t < 1 → (s ∘ M.stem k) t ∉ ⋃ j, range (M.movedCircle s j) := by
    intro k t ht h
    obtain ⟨j, u, hu⟩ := mem_iUnion.1 h
    exact M.stem_off k t ht (mem_iUnion.2 ⟨j, u, s.injective hu⟩)
  have e := pairing_stems_circleChain hI.index hg' hI.moved hI.moved_tether
    (fun k t ht => congrArg s (M.stem_of_one_le k t ht)) hoff
    (fun k => (M.stem_left k).image hs.1) m
  have h0 : ∀ k, circleTurns I (M.movedTether s ε') (orient ε' (M.movedCircle s)) k =
      signOf (ε' k) * (4 * omega (windingCrossed (M.reading s))
        (classMatrix (M.reading s : Aut n) *ᵥ Pi.single (.inl k) 1)) := fun k => by
    rw [circleTurns_eq_circleTurning hI.index hI.moved, hI.sect_eq,
      circleTurning_orient hg' M.sect_continuous hsc, M.circleTurning_movedCircle hs]
  have h1 : ∀ k, omega (classMatrix (M.reading s : Aut n) *ᵥ Pi.single (.inl k) 1)
      (frameWinding (M.reading s)) = -1 + omega (windingCrossed (M.reading s))
        (classMatrix (M.reading s : Aut n) *ᵥ Pi.single (.inl k) 1) := fun k => by
    rw [frameWinding, map_neg, map_add, omega_mulVec, omega_single_fieldShift,
      omega_swap (windingCrossed (M.reading s))]
    ring
  simp only [M.circleClass_movedCircle hs, form_sum_classMap, circleForm, h0, h1]
  rw [show (M.movedTether s ε').chain = ∑ k, Finsupp.single (s ∘ M.stem k) 1 from rfl]
  unfold movedTether
  rw [e]
  simp only [mul_add, mul_neg, mul_one, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  push_cast
  rw [Finset.sum_div]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

end GradingModel

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
