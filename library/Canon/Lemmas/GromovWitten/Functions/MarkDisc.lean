/-
The discs around the marks of a model curve.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Charts.FamilyLimit.Holomorphic
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Normalised.Member

/-!
# The discs around the marks

The discs around the marks of a stable curve `C` lie in its core, so they are discs of every model
curve `D(w)`; there the mark `i` has the coordinate `w.2.2 i`.

## Main definitions

* `GromovWitten.discPoint`, `GromovWitten.markCoord`: the point of a coordinate, the coordinate of
  a point.

## Main results

* `GromovWitten.mdifferentiableAt_discPoint`, `GromovWitten.mdifferentiableAt_markCoord`.
-/

open Set Metric Filter Topology Function
open scoped Manifold ContDiff
open StableMappingClass.Moduli StableMappingClass.Moduli.CoverDiscs

noncomputable section

namespace GromovWitten

variable {g n : ℕ} {C : StableNodalCurve g n} (F : CoverDiscs C) (w : Param F.crit C.nodes n)
  (hw : ‖w‖ < 1 / 8) (i : Fin n)

/-- The point of a model curve with coordinate `ζ` in the disc of the mark `i`. -/
def discPoint (ζ : ℂ) : F.Carrier w hw :=
  F.corePoint w hw ((F.coord (.inr i)).symm ζ)

/-- The coordinate of a point of a model curve in the disc of the mark `i`. -/
def markCoord : F.Carrier w hw → ℂ :=
  Function.extend (F.ofCore w hw) (fun x => F.coord (.inr i) x) 0

variable {F} {i} {ζ : ℂ}

/-- The disc of a mark lies in the core. -/
theorem symm_mem_core (hζ : ‖ζ‖ ≤ 2) : (F.coord (.inr i)).symm ζ ∈ F.core :=
  (F.symm_mem_core_iff hζ).2 fun h => by simp at h

variable {w}

/-- The points of the disc are points of the core. -/
theorem discPoint_eq (hζ : ‖ζ‖ ≤ 2) :
    discPoint F w hw i ζ = F.ofCore w hw ⟨(F.coord (.inr i)).symm ζ, symm_mem_core hζ⟩ :=
  F.corePoint_eq hw _

/-- The place of a mark in its disc. -/
theorem discPoint_mark : discPoint F w hw i (w.2.2 i) = F.markPoint w hw i :=
  discPoint_eq hw ((Param.norm_mark_lt hw i).le.trans (by norm_num))

/-- The coordinate of a point of the core. -/
theorem markCoord_ofCore (x : F.core) : markCoord F w hw i (F.ofCore w hw x) = F.coord (.inr i) x :=
  (F.model w hw).inl_injective.extend_apply _ _ x

/-- The coordinate of the point of a coordinate. -/
theorem markCoord_discPoint (hζ : ‖ζ‖ ≤ 2) : markCoord F w hw i (discPoint F w hw i ζ) = ζ := by
  rw [discPoint_eq hw hζ, markCoord_ofCore, (F.coord_symm hζ).2]

/-- A point of the disc determines its coordinate and the mark. -/
theorem discPoint_injective {j : Fin n} {ζ' : ℂ} (hζ : ‖ζ‖ ≤ 2) (hζ' : ‖ζ'‖ ≤ 2)
    (h : discPoint F w hw i ζ = discPoint F w hw j ζ') : i = j ∧ ζ = ζ' := by
  rw [discPoint_eq hw hζ, discPoint_eq hw hζ'] at h
  obtain ⟨h₁, h₂⟩ := F.eq_of_symm_eq hζ hζ' (congrArg Subtype.val ((F.model w hw).inl_injective h))
  exact ⟨Sum.inr_injective h₁, h₂⟩

/-- The coordinate is holomorphic on the disc. -/
theorem mdifferentiableAt_markCoord (hζ : ‖ζ‖ ≤ 2) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (markCoord F w hw i) (discPoint F w hw i ζ) := by
  rw [discPoint_eq hw hζ]
  have h := contMDiffAt_of_mem_maximalAtlas (n := ω) (F.coord_mem (.inr i)) (F.coord_symm hζ).1
  exact mdifferentiableAt_ofCore (gf := F.coord (.inr i)) (h.mdifferentiableAt (by simp))
    (Eventually.of_forall fun y => markCoord_ofCore hw y)

/-- The point depends holomorphically on the coordinate. -/
theorem mdifferentiableAt_discPoint (hζ : ‖ζ‖ < 2) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (discPoint F w hw i) ζ := by
  classical
  set ψ : ℂ → F.core := fun v => if h : (F.coord (.inr i)).symm v ∈ F.core then ⟨_, h⟩
    else ⟨(F.coord (.inr i)).symm ζ, symm_mem_core hζ.le⟩
  have hmem : ∀ᶠ v : ℂ in 𝓝 ζ, ‖v‖ < 2 :=
    continuous_norm.continuousAt.eventually_lt continuousAt_const hζ
  have hψ : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω ψ ζ := by
    rw [ContMDiffAt, ContMDiffWithinAt, ← ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff]
    refine ((F.contMDiffOn_coord_symm (.inr i)).contMDiffAt ((F.coord _).open_target.mem_nhds
      (F.closedBall_subset _ (mem_closedBall_zero_iff.2 hζ.le)))).congr_of_eventuallyEq ?_
    filter_upwards [hmem] with v hv
    simp only [ψ, comp_apply, dif_pos (symm_mem_core hv.le)]
  refine ((((F.isLocalDiffeomorph_ofCore_ofPiece w hw).1 (ψ ζ)).contMDiffAt).comp ζ
    hψ).mdifferentiableAt (by simp) |>.congr_of_eventuallyEq ?_
  filter_upwards [hmem] with v hv
  simp only [ψ, comp_apply, dif_pos (symm_mem_core hv.le)]
  exact discPoint_eq hw hv.le

/-- The points near a point of the disc are points of nearby coordinates. -/
theorem eventually_discPoint (hζ : ‖ζ‖ < 2) {S : Set ℂ} (hS : S ∈ 𝓝 ζ) :
    ∀ᶠ P in 𝓝 (discPoint F w hw i ζ), ∃ v ∈ S, discPoint F w hw i v = P := by
  obtain ⟨T, hTS, hT, hζT⟩ := _root_.mem_nhds_iff.1 (inter_mem hS (isOpen_ball.mem_nhds
    (mem_ball_zero_iff.2 hζ)))
  have hT2 : ∀ v ∈ T, ‖v‖ ≤ 2 := fun v hv => (mem_ball_zero_iff.1 (hTS hv).2).le
  have ho : IsOpen (F.ofCore w hw '' (Subtype.val ⁻¹' ((F.coord (.inr i)).symm '' T))) :=
    (F.isLocalDiffeomorph_ofCore_ofPiece w hw).1.isLocalHomeomorph.isOpenMap _
      ((F.isOpen_image_symm _ hT fun v hv => mem_closedBall_zero_iff.2 (hT2 v hv)).preimage
        continuous_subtype_val)
  filter_upwards [ho.mem_nhds ⟨⟨_, symm_mem_core hζ.le⟩, ⟨ζ, hζT, rfl⟩,
    (discPoint_eq hw hζ.le).symm⟩] with P hP
  obtain ⟨x, ⟨v, hv, hx⟩, rfl⟩ := hP
  exact ⟨v, (hTS hv).1, (discPoint_eq hw (hT2 v hv)).trans (congrArg _ (Subtype.ext hx))⟩

end GromovWitten
