/-
The cusp systems of the proofs and the official systems of horoballs at the cusps.
-/
import Canon.Hyperbolic.CompactCore
import Canon.Lemmas.Hyperbolic.ClosedHoroballs
import Canon.Manifold3.GromovNorm.Proofs.CuspNeighbourhood

/-!
# Systems of horoballs at the cusps

Straightening in a cusped hyperbolic manifold uses `Manifold3.Straighten.CuspSystem`: one horoball
for each cusp with two generators of the group of the cusp, such that the translates of the open
horoballs are equal or disjoint. The official
`Hyperbolic.CompleteStructure.CuspBasis.IsHoroballSystem` asks this of the closed horoballs. So a
cusp system is an official system of horoballs exactly when no two of its horoballs touch, and every
official system comes from a cusp system. Horoballs are those of a cusp system exactly when all
slightly smaller ones are an official system.

## Main definitions

* `Published2.Links.CuspSystem.toCuspBasis`: the official basis of the cusps of a cusp system.

## Main results

* `Published2.Links.CuspSystem.exists_toCuspBasis_eq`: all bases of the cusps arise.
* `Published2.Links.CuspSystem.isHoroballSystem_iff`: the cusp systems that are official systems.
* `Published2.Links.CuspSystem.exists_of_isHoroballSystem`: all official systems arise.
* `Published2.Links.CuspSystem.exists_iff_forall_isHoroballSystem`: cusp systems as limits of
  official systems.
* `Published2.Links.CuspSystem.exists_not_isHoroballSystem`: a cusp system with touching horoballs.
-/

open Hyperbolic Hyperbolic.CompleteStructure Set
open Manifold3.Straighten (CuspSystem)

namespace Published2.Links.CuspSystem

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ}

/-- The official basis of the cusps of a cusp system: the two generators for each cusp. -/
def toCuspBasis (C : CuspSystem S k) : S.CuspBasis k where
  meridian := C.m
  longitude := C.l
  isCuspBasis := ⟨C.g, C.a, C.b, C.linearIndependent, C.apply_m, C.apply_l, C.eq_of_meet, C.cover⟩

/-- Every official basis of the cusps comes from a cusp system. -/
theorem exists_toCuspBasis_eq (B : S.CuspBasis k) : ∃ C : CuspSystem S k, toCuspBasis C = B := by
  obtain ⟨g, a, b, hab, hm, hl, hmeet, hcov⟩ := B.isCuspBasis
  exact ⟨⟨g, a, b, B.meridian, B.longitude, hab, hm, hl, hmeet, hcov⟩, rfl⟩

/-- The open horoball lies in the closed one. -/
theorem horoball_subset_closedHoroball (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    horoball g ⊆ closedHoroball g :=
  image_mono fun p (h : 1 < p.t) => h.le

/-- **A cusp system of the proofs is an official system of horoballs exactly when no two of its
horoballs touch**: translates of closed horoballs that meet do so in their interiors. -/
theorem isHoroballSystem_iff (C : CuspSystem S k) :
    (toCuspBasis C).IsHoroballSystem C.g ↔ ∀ i j, ∀ γ ∈ S.Γ,
      (γ '' closedHoroball (C.g i) ∩ closedHoroball (C.g j)).Nonempty →
        (γ '' horoball (C.g i) ∩ horoball (C.g j)).Nonempty := by
  constructor
  · intro h i j γ hγ hne
    obtain ⟨rfl, hcl⟩ := h.2.1 i j γ hγ hne
    have himg : γ '' horoball (C.g i) = horoball (C.g i) :=
      image_smul_setOf_t_mem_of_mem_closure (C.apply_m i) (C.apply_l i) hcl (Ioi 1)
    rw [himg, inter_self]
    exact horoball_nonempty _
  · exact fun h => ⟨fun i => ⟨C.a i, C.b i, C.linearIndependent i, C.apply_m i, C.apply_l i⟩,
      fun i j γ hγ hne => C.eq_of_meet i j γ hγ (h i j γ hγ hne), C.cover⟩

/-- **Every official system of horoballs is a cusp system** with the same horoballs and the same
generators. -/
theorem exists_of_isHoroballSystem {B : S.CuspBasis k}
    {g : Fin k → Matrix.SpecialLinearGroup (Fin 2) ℂ} (hg : B.IsHoroballSystem g) :
    ∃ C : CuspSystem S k, C.g = g ∧ toCuspBasis C = B := by
  obtain ⟨h1, h2, h3⟩ := hg
  choose a b hab hm hl using h1
  exact ⟨⟨g, a, b, B.meridian, B.longitude, hab, hm, hl, fun i j γ hγ hne => h2 i j γ hγ
    (hne.mono (inter_subset_inter (image_mono (horoball_subset_closedHoroball _))
      (horoball_subset_closedHoroball _))), h3⟩, rfl, rfl⟩

/-- An isometry that is the translation by `w` in the coordinate of the points of height `c` is the
translation by `c w` in the original coordinate. -/
theorem apply_smul_of_mul_dilationMatrix {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    {g : Matrix.SpecialLinearGroup (Fin 2) ℂ} {c : ℝ} {hc : 0 < c} {w : ℂ}
    (h : ∀ p, γ ((g * dilationMatrix c hc) • p) =
      (g * dilationMatrix c hc) • UpperHalfSpace.shift w p) (p : UpperHalfSpace) :
    γ (g • p) = g • UpperHalfSpace.shift (w / (c⁻¹ : ℝ)) p := by
  obtain ⟨q, rfl⟩ : ∃ q, dilationMatrix c hc • q = p := ⟨(dilationMatrix c hc)⁻¹ • p, by simp⟩
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have e : w / (c⁻¹ : ℝ) / c = w := by
    push_cast
    field_simp
  rw [← mul_smul, h, mul_smul]
  refine congrArg (fun q => g • q) (Eq.trans ?_
    (translation_dilationMatrix_smul c hc (w / (c⁻¹ : ℝ)) q).symm)
  rw [e]
  rfl

/-- **Cusp systems are limits of official systems**: horoballs with coordinates `g` are those of a
cusp system with the basis `B` exactly when, for every `c > 1`, the horoballs of height `c` in the
same coordinates are an official system for `B`. -/
theorem exists_iff_forall_isHoroballSystem (B : S.CuspBasis k)
    (g : Fin k → Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    (∃ C : CuspSystem S k, C.g = g ∧ toCuspBasis C = B) ↔ ∀ (c : ℝ) (hc : 1 < c),
      B.IsHoroballSystem fun i => g i * dilationMatrix c (one_pos.trans hc) := by
  constructor
  · rintro ⟨C, rfl, rfl⟩ c hc
    obtain ⟨K, hK, hcov⟩ := C.cover
    exact S.closed_cusps_mul_dilationMatrix C.linearIndependent C.apply_m C.apply_l C.eq_of_meet
      hK hcov (fun _ => c) fun _ => hc
  · intro h
    obtain ⟨h1, -, K, hK, hcov⟩ := h 2 one_lt_two
    choose a b hab hm hl using h1
    refine ⟨⟨g, fun i => a i / ((2 : ℝ)⁻¹ : ℝ), fun i => b i / ((2 : ℝ)⁻¹ : ℝ), B.meridian,
      B.longitude, fun i => linearIndependent_pair_div (hab i) (by norm_num),
      fun i => apply_smul_of_mul_dilationMatrix (hm i),
      fun i => apply_smul_of_mul_dilationMatrix (hl i), fun i j γ hγ hne => ?_, K, hK,
      fun p => ?_⟩, rfl, rfl⟩
    · -- the two points are above some height greater than one
      obtain ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, q, hq, hqp⟩ := hne
      have hc : 1 < min p.t q.t := lt_min hp hq
      refine (h _ hc).2.1 i j γ hγ ⟨γ (g i • p), ⟨_, ?_, rfl⟩, ?_⟩
      · rw [closedHoroball_mul_dilationMatrix]
        exact ⟨p, (min_le_left _ _ : min p.t q.t ≤ p.t), rfl⟩
      · rw [closedHoroball_mul_dilationMatrix]
        exact ⟨q, (min_le_right _ _ : min p.t q.t ≤ q.t), hqp⟩
    · obtain ⟨γ, hγ, hp⟩ := hcov p
      exact ⟨γ, hγ, hp.imp_right fun hp => iUnion_mono (fun i => (horoball_subset_closedHoroball
        _).trans (closedHoroball_mul_dilationMatrix_subset (g i) one_lt_two)) hp⟩

/-- **A cusp system with touching horoballs**: the horoballs of height one at the six cusps of a
congruence subgroup of the Picard group are a cusp system of the proofs, but no official system of
horoballs, as those at infinity and at `0` touch. -/
theorem exists_not_isHoroballSystem :
    ∃ C : CuspSystem picardModel 6, ¬ (toCuspBasis C).IsHoroballSystem C.g := by
  obtain ⟨K, hK, hcov⟩ := Picard.exists_isCompact_forall_exists_mem_isomGamma
  refine ⟨⟨Picard.cuspCoord, fun _ => 2 + Complex.I, fun _ => -1 + 2 * Complex.I,
    Picard.isomMeridian, Picard.isomLongitude, fun _ => Picard.linearIndependent_cusp,
    Picard.isomMeridian_apply, Picard.isomLongitude_apply,
    fun _ _ _ hγ h => Picard.eq_and_mem_closure_of_image_inter hγ h, K, hK, hcov⟩, fun h => ?_⟩
  have h01 := h.2.1 0 1 1 (one_mem _) ⟨UpperHalfSpace.mk 0 1 one_pos,
    ⟨_, Picard.mk_zero_one_mem_closedHoroball_zero, rfl⟩, Picard.mk_zero_one_mem_closedHoroball_one⟩
  exact absurd h01.1 (by decide)

end Published2.Links.CuspSystem
