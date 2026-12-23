/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.EuclideanPeriodicity
import Canon.Lemmas.KTheory.Banach.ScalarK0
import Canon.Lemmas.KTheory.ProjectiveSections
import Canon.Lemmas.KTheory.Sections.LineClass
import Canon.Lemmas.KTheory.Sections.MapsAlong

/-!
# The untwisted classes of the cells

For the trivial group the untwisted groups of a point are infinite cyclic in even degree, so two
bijective shifts from a point to a cell, such as the boundaries and periodicity, differ by a sign.
For a group that acts trivially on the base these classes come from the trivial group, by a map
that commutes with the boundaries, and a field of lines of one weight carries them to the classes
of that weight.

## Main results

* `KTheory.CompactOperatorBundle.bijective_pointValue`: the sections over a point are the numbers.
* `KTheory.CompactOperatorBundle.nonempty_partK_addEquiv_int`: the groups of a point.
* `KTheory.CompactOperatorBundle.isBundleMapAlong_trivialTwisting`: the change of group.
-/

open Topology

noncomputable section

namespace KTheory.CompactOperatorBundle

section Point

variable {G X Q : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [TopologicalSpace Q] [MulAction G Q]
  (σ : CompactOperatorBundle G X ℂ Q)

/-- The number of a section of a twisting with Hilbert space `ℂ` at a point, as a map of
algebras. -/
def pointValue (x : X) : σ.Sections →ₙₐ[ℂ] ℂ where
  toFun s := σ.lineValue s x
  map_smul' c s := by simp [lineValue]
  map_zero' := by simp [lineValue]
  map_add' s t := by simp [lineValue]
  map_mul' s t := σ.lineValue_mul s t x

@[simp]
theorem pointValue_apply (x : X) (s : σ.Sections) : σ.pointValue x s = σ.lineValue s x := rfl

/-- **Over one point the sections are the numbers.** -/
theorem bijective_pointValue [Subsingleton X] (x : X) : Function.Bijective (σ.pointValue x) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun s hs => Sections.ext fun q => ?_, fun c => ?_⟩
  · rw [Sections.zero_apply]
    refine ContinuousLinearMap.ext_ring ?_
    rw [← σ.lineValue_proj, Subsingleton.elim (σ.proj q) x]
    exact hs
  · refine ⟨Sections.mk (fun _ => c • (1 : ℂ →L[ℂ] ℂ)) ⟨continuous_const,
      fun _ => (isCompactOperator_id (E := ℂ)).smul c, fun _ u => ?_,
      fun ε _ => ⟨Set.univ, Set.subsingleton_univ.finite.isCompact, fun q hq =>
        absurd (Set.mem_univ _) hq⟩⟩, ?_⟩
    · rw [mul_smul_comm, mul_one, smul_mul_assoc, Unitary.star_mul_self_of_mem u.2]
    · show (c • (1 : ℂ →L[ℂ] ℂ)) 1 = c
      simp

variable [IsTopologicalGroup G] [CompactSpace G] [Subsingleton G]

/-- **For the trivial group the untwisted groups of a point in even degree are infinite cyclic.** -/
theorem nonempty_partK_addEquiv_int (S : SubMulAction G X) {x : X} (hS : (S : Set X) = {x})
    {j m : ℕ} (hj : j = 2 * m) : Nonempty (σ.PartK S j ≃+ ℤ) := by
  subst hj
  have : Subsingleton S := ⟨fun a b => Subtype.ext <|
    (Set.mem_singleton_iff.1 (hS.le a.2)).trans (Set.mem_singleton_iff.1 (hS.le b.2)).symm⟩
  obtain ⟨e⟩ := (σ.restrict S).sectionsAction.nonempty_k0_addEquiv_int
    ((σ.restrict S).pointValue ⟨x, hS.ge rfl⟩) ((σ.restrict S).bijective_pointValue _)
  exact ⟨((σ.restrict S).sectionsAction.k0EquivEuclideanEven m).symm.trans e⟩

end Point

section Trivial

variable (K G Y : Type*) [Group K] [TopologicalSpace K] [Group G] [TopologicalSpace G]
  [TopologicalSpace Y]

/-- **No twisting of a space with trivial action comes from any other group.** -/
theorem isBundleMapAlong_trivialTwisting :
    IsBundleMapAlong (1 : K →* G) (trivialTwisting K (WithTrivialAction K Y) ℂ)
      (trivialTwisting G (WithTrivialAction G Y) ℂ)
      (fun y => WithTrivialAction.mk y.out)
      fun p => (WithTrivialAction.mk p.1.out, p.2) where
  continuous_map := (continuous_fst).prodMk continuous_snd
  proj_map _ := rfl
  map_act _ _ := rfl
  map_smul k p := by
    rw [smul_trivialTwisting, MonoidHom.one_apply]
    exact (one_smul G (_ : (trivialProjectiveRep G ℂ).Frames (WithTrivialAction G Y))).symm

end Trivial

end KTheory.CompactOperatorBundle
