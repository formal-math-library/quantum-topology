/-
The velocities of a map along motions of its domain that are affine near the punctures.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.MotionFields
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.SignedDisc

/-!
# Motions that are affine near the punctures

Near its punctures a map moves along cylinders, so the velocities of dilations are multiples of
those of the scalings of covectors there.  The velocity of the map along a field of the domain that
is affine near the punctures is therefore a combination of the variations at the punctures, up to an
admitted section.

## Main result

* `KnotContact.IsDisc.motionField_sub_sum_mem`
-/

open Set Filter Topology
open scoped ContDiff
open Bornology (cobounded)

noncomputable section

namespace KnotContact.IsDisc

open FramedTarget (cutoffRadius field_mem_sections endVariation_eq four_mul_cutoffRadius_lt
  cutoffRadius_pos isExpDecaying_field_top_of_eq_zero)
open Gluing (bump eventually_bump_eq eventually_bump_eq_zero contDiff_bump)

variable {k : ℕ} {x : Fin k → ℝ} {T : FramedTarget} {u : ℂ → Phase} {r : Vec} {L : Set Phase}
  {top : ℂ → Phase} {ends : Fin k → ℂ → Phase} {κ c : Fin k → ℝ} {χ : ℂ → ℝ}

/-- **Motions that are affine near the punctures** are combinations of the variations there, up to
admitted sections. -/
theorem motionField_sub_sum_mem (hu : IsDisc L T.acs x u top ends) (hT : T.IsComplex)
    (hκ : ∀ i, IsExpDecaying (-1) fun w =>
      T.field x u (fun z => fderivWithin ℝ u upperHalf z (z - x i)) (x i + Complex.exp w) -
        κ i • T.radialField x u (x i + Complex.exp w))
    (hd : ∀ s : ℝ, (∀ i, s ≠ x i) → fderivWithin ℝ u upperHalf s 1 ∈ range (T.boundary (u s)))
    (hr : ∀ s : ℝ, (∀ i, s ≠ x i) → ((0 : Space), (u s).2) ∈ range (T.boundary (u s)))
    (hχ : ContDiff ℝ ∞ χ) (h1 : ∀ i, ∀ᶠ z in 𝓝 (x i : ℂ), χ z = c i) (h2 : χ =ᶠ[cobounded ℂ] 0)
    (α β : ℝ) :
    T.motionField x u (fun z => χ z • (α * z + β)) -
      ∑ i, c i • ((α * κ i) • T.endVariation x u (finProdFinEquiv (i, 0)) +
        (α * x i + β) • T.endVariation x u (finProdFinEquiv (i, 1))) ∈
          (T.problem x u r).sections := by
  have hρ := cutoffRadius_pos hu.strictMono.injective
  have hx := four_mul_cutoffRadius_lt hu.strictMono.injective
  have hdu := contDiffOn_fderivWithin hu.contDiffOn
  set V : ℂ → Phase := fun z => fderivWithin ℝ u upperHalf z (χ z • (α * z + β)) -
    ∑ i, c i • bump (x i) (cutoffRadius x) z • ((α * κ i) • ((0 : Space), (u z).2) +
      (α * x i + β) • fderivWithin ℝ u upperHalf z 1) with hV
  have h3 : T.motionField x u (fun z => χ z • (α * z + β)) -
      ∑ i, c i • ((α * κ i) • T.endVariation x u (finProdFinEquiv (i, 0)) +
        (α * x i + β) • T.endVariation x u (finProdFinEquiv (i, 1))) = T.field x u V := by
    ext1 z
    simp only [endVariation_eq, FramedTarget.motionField, Pi.sub_apply, Finset.sum_apply,
      Pi.smul_apply, Pi.add_apply, FramedTarget.field, hV, if_true, one_ne_zero, if_false]
    split_ifs
    · simp only [map_sub, map_sum, map_smul, map_add]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      module
    · simp
  have hχ' : ContDiff ℝ ∞ fun z : ℂ => χ z • (α * z + β : ℂ) := hχ.smul (by fun_prop)
  rw [h3]
  refine field_mem_sections hu hT ?_ (fun s hs => ?_) (fun j => ?_)
    (isExpDecaying_field_top_of_eq_zero ?_)
  · refine (hdu.clm_apply hχ'.contDiffOn).sub (ContDiffOn.sum fun i _ => ContDiffOn.const_smul _
      ((contDiff_bump hρ).contDiffOn.smul (((contDiffOn_const.prodMk hu.contDiffOn.snd).const_smul
        _).add ((hdu.clm_apply contDiffOn_const).const_smul _))))
  · have h4 : fderivWithin ℝ u upperHalf s (χ s • (α * s + β)) =
        (χ s * (α * s + β)) • fderivWithin ℝ u upperHalf s 1 := by
      rw [← map_smul]
      congr 1
      simp [mul_add]
    refine Submodule.sub_mem (T.boundary (u s)).range (h4 ▸ Submodule.smul_mem _ _ (hd s hs))
      (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.smul_mem _ _
        (Submodule.add_mem _ (Submodule.smul_mem _ _ (hr s hs)) (Submodule.smul_mem _ _
          (hd s hs)))))
  · obtain ⟨M, hM⟩ := exists_forall_exp ((h1 j).and (eventually_all.2 fun i =>
      eventually_bump_eq hρ hx i j))
    obtain ⟨R, hR⟩ := exists_contDiffOn_end ((hu.contDiffOn_field_fderivWithin hT
      (contDiff_id.sub (contDiff_const (c := (x j : ℂ))))).sub
        ((hu.contDiffOn_radialField hT).const_smul (κ j))) j
    refine ((hκ j).const_smul (hR.mono fun w hw => hw) (c j * α)).congr (R := M) fun w _ hw => ?_
    obtain ⟨h4, h5⟩ := hM w hw
    set z : ℂ := x j + Complex.exp w
    have h6 : fderivWithin ℝ u upperHalf z (χ z • (α * z + β)) =
        (c j * α) • fderivWithin ℝ u upperHalf z (z - x j) +
          (c j * (α * x j + β)) • fderivWithin ℝ u upperHalf z 1 := by
      rw [← map_smul, ← map_smul, ← map_add, h4]
      congr 1
      simp only [Complex.real_smul]
      push_cast
      ring
    have h7 : V z = (c j * α) • (fderivWithin ℝ u upperHalf z (z - x j) -
        κ j • ((0 : Space), (u z).2)) := by
      simp only [hV, h5, ite_smul, one_smul, zero_smul, smul_ite, smul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, h6]
      module
    change _ = (c j * α) • (T.field x u (fun z => fderivWithin ℝ u upperHalf z (z - x j)) z -
      κ j • T.radialField x u z)
    simp only [FramedTarget.radialField, FramedTarget.field, h7]
    split_ifs
    · simp only [map_smul, map_sub]
    · simp only [smul_zero, sub_zero]
  · filter_upwards [h2, eventually_all.2 fun i => eventually_bump_eq_zero hρ (x i)] with z h4 h5
    simp [hV, h4, h5]

end KnotContact.IsDisc

end
