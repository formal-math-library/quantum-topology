/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Sections.Maps
import Canon.Lemmas.KTheory.UnitaryLimit

/-!
# The extension of a frame over a fixed point

Let `p` be a frame of a twisting over a point that the group `G` fixes.  The pairs of a group
element `g` and a unitary operator `u` with `g p = p u` form a group, an extension of `G` by the
scalars of absolute value one with a representation on the Hilbert space.  With the strong
topology of the operators it is a compact group when `G` is one and the representation is
strongly continuous: this is the projective representation of `G` on the fibre.

## Main results

* `KTheory.CompactOperatorBundle.FrameExtension`: the extension.
* `KTheory.CompactOperatorBundle.frameHom`, `KTheory.CompactOperatorBundle.frameRep`: the map to
  `G` and the representation.
* `KTheory.CompactOperatorBundle.compactSpace_frameExtension`: it is compact.
-/

open Filter
open scoped Topology

noncomputable section

namespace KTheory.CompactOperatorBundle

variable {G X H P : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G X H P) (p : P)

/-- The pairs of a group element and a unitary operator that move a frame alike. -/
def frameSubgroup : Subgroup (G × unitary (H →L[ℂ] H)) where
  carrier := {z | z.1 • p = τ.act p z.2}
  one_mem' := by simp [τ.act_one]
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Prod.fst_mul, Prod.snd_mul] at *
    rw [mul_smul, hb, τ.smul_act, ha, τ.act_mul]
  inv_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq, Prod.fst_inv, Prod.snd_inv] at *
    have h := congrArg (fun q => τ.act (a.1⁻¹ • q) a.2⁻¹) ha
    simp only [inv_smul_smul, τ.smul_act, τ.act_mul, mul_inv_cancel, τ.act_one] at h
    exact h.symm

/-- The extension of the group defined by a frame, to carry the strong topology of the
operators. -/
def FrameExtension : Type _ :=
  τ.frameSubgroup p

instance : Group (τ.FrameExtension p) :=
  inferInstanceAs (Group (τ.frameSubgroup p))

/-- The map of the extension to the group. -/
def frameHom : τ.FrameExtension p →* G :=
  (MonoidHom.fst G (unitary (H →L[ℂ] H))).comp (τ.frameSubgroup p).subtype

/-- The unitary operator of an element of the extension. -/
def frameUnitary : τ.FrameExtension p →* unitary (H →L[ℂ] H) :=
  (MonoidHom.snd G (unitary (H →L[ℂ] H))).comp (τ.frameSubgroup p).subtype

/-- The representation of the extension on the Hilbert space. -/
def frameRep : τ.FrameExtension p →* (H →L[ℂ] H) :=
  (Submonoid.subtype (unitary (H →L[ℂ] H))).comp (τ.frameUnitary p)

/-- The representation is given by the unitary operators. -/
theorem frameRep_apply (e : τ.FrameExtension p) :
    τ.frameRep p e = (τ.frameUnitary p e : H →L[ℂ] H) := rfl

/-- An element of the extension moves the frame as its operator does. -/
theorem frameHom_smul (e : τ.FrameExtension p) :
    τ.frameHom p e • p = τ.act p (τ.frameUnitary p e) :=
  Subtype.prop (p := fun z => z ∈ τ.frameSubgroup p) e

/-- An element of the extension is determined by its two components. -/
theorem frameExtension_ext {e e' : τ.FrameExtension p}
    (h₁ : τ.frameHom p e = τ.frameHom p e') (h₂ : τ.frameRep p e = τ.frameRep p e') : e = e' :=
  Subtype.ext (Prod.ext h₁ (Subtype.ext h₂))

/-- The representation is isometric. -/
theorem norm_frameRep_apply (e : τ.FrameExtension p) (x : H) : ‖τ.frameRep p e x‖ = ‖x‖ :=
  Unitary.norm_map (τ.frameUnitary p e) x

/-- The representation at an inverse is the adjoint. -/
theorem frameRep_inv (e : τ.FrameExtension p) :
    τ.frameRep p e⁻¹ = star (τ.frameRep p e) := by
  rw [frameRep_apply, frameRep_apply, map_inv, ← Unitary.star_eq_inv, Unitary.coe_star]

/-- Each element of the group that fixes the point of the frame lifts to the extension. -/
theorem exists_frameHom_eq {g : G} (hg : g • τ.proj p = τ.proj p) :
    ∃ e, τ.frameHom p e = g := by
  obtain ⟨u, hu⟩ := τ.exists_act_eq p (g • p) (by rw [τ.proj_smul, hg])
  exact ⟨(⟨(g, u), hu.symm⟩ : τ.frameSubgroup p), rfl⟩

/-- The map of the extension is surjective when the point of the frame is fixed. -/
theorem surjective_frameHom (hfix : ∀ g : G, g • τ.proj p = τ.proj p) :
    Function.Surjective (τ.frameHom p) := fun g =>
  τ.exists_frameHom_eq p (hfix g)

/-- **The kernel of the extension acts by scalars.** -/
theorem exists_frameRep_eq_smul_one {e : τ.FrameExtension p} (he : τ.frameHom p e = 1) :
    ∃ z : ℂ, τ.frameRep p e = z • (1 : H →L[ℂ] H) := by
  refine (τ.act_eq_self_iff p (τ.frameUnitary p e)).1 ?_
  rw [← τ.frameHom_smul, he, one_smul]

instance : TopologicalSpace (τ.FrameExtension p) :=
  TopologicalSpace.induced (fun e => (τ.frameHom p e, (τ.frameRep p e : H → H))) inferInstance

/-- The map of the extension is continuous. -/
theorem continuous_frameHom : Continuous (τ.frameHom p) :=
  Continuous.fst (f := fun e => (τ.frameHom p e, (τ.frameRep p e : H → H))) continuous_induced_dom

/-- **The representation is strongly continuous.** -/
theorem continuous_frameRep_apply (x : H) : Continuous fun e => τ.frameRep p e x :=
  (continuous_apply x).comp (continuous_snd.comp (continuous_induced_dom
    (f := fun e : τ.FrameExtension p => (τ.frameHom p e, (τ.frameRep p e : H → H)))))

/-- A family in the extension converges when both components do. -/
theorem tendsto_frameExtension_iff {ι : Type*} {l : Filter ι} {f : ι → τ.FrameExtension p}
    {e : τ.FrameExtension p} :
    Tendsto f l (𝓝 e) ↔ Tendsto (fun i => τ.frameHom p (f i)) l (𝓝 (τ.frameHom p e)) ∧
      ∀ x, Tendsto (fun i => τ.frameRep p (f i) x) l (𝓝 (τ.frameRep p e x)) := by
  rw [nhds_induced, tendsto_comap_iff, nhds_prod_eq, tendsto_prod_iff', tendsto_pi_nhds]
  rfl

instance [T2Space G] : T2Space (τ.FrameExtension p) :=
  T2Space.of_injective_continuous
    (f := fun e : τ.FrameExtension p => (τ.frameHom p e, (τ.frameRep p e : H → H)))
    (fun _ _ h => τ.frameExtension_ext p (Prod.mk.inj h).1
      (DFunLike.coe_injective (Prod.mk.inj h).2)) continuous_induced_dom

instance [IsTopologicalGroup G] : IsTopologicalGroup (τ.FrameExtension p) where
  continuous_mul := by
    refine continuous_iff_continuousAt.2 fun q => (τ.tendsto_frameExtension_iff p).2
      ⟨?_, fun x => ?_⟩
    · simp only [map_mul]
      exact (((τ.continuous_frameHom p).comp continuous_fst).mul
        ((τ.continuous_frameHom p).comp continuous_snd)).tendsto q
    · simp only [map_mul, mul_apply_eq_comp]
      set y := τ.frameRep p q.2 x
      refine tendsto_iff_norm_sub_tendsto_zero.2
        (squeeze_zero (fun _ => norm_nonneg _) (fun z => ?_) ((
          (((τ.continuous_frameRep_apply p x).comp continuous_snd).sub
            (continuous_const (y := y))).norm.add
          (((τ.continuous_frameRep_apply p y).comp continuous_fst).sub
            (continuous_const (y := τ.frameRep p q.1 y))).norm).tendsto' q 0 (by simp [y])))
      rw [← sub_add_sub_cancel (τ.frameRep p z.1 (τ.frameRep p z.2 x)) (τ.frameRep p z.1 y)]
      refine (norm_add_le _ _).trans_eq ?_
      rw [← map_sub, norm_frameRep_apply]
      rfl
  continuous_inv := by
    refine continuous_iff_continuousAt.2 fun q => (τ.tendsto_frameExtension_iff p).2
      ⟨?_, fun x => ?_⟩
    · simp only [map_inv]
      exact (τ.continuous_frameHom p).inv.tendsto q
    · simp only [frameRep_inv]
      exact tendsto_star_apply (u := τ.frameUnitary p) (v := τ.frameUnitary p q)
        (fun y => (τ.continuous_frameRep_apply p y).tendsto q) x

/-- **The extension of a compact group is compact.** -/
theorem compactSpace_frameExtension [CompactSpace G]
    (hfix : ∀ g : G, g • τ.proj p = τ.proj p) : CompactSpace (τ.FrameExtension p) := by
  obtain ⟨φ, hφ⟩ := τ.exists_homeomorph_fibre (τ.proj p)
  have hm : ∀ g : G, g • p ∈ τ.proj ⁻¹' {τ.proj p} := fun g => by
    simp [τ.proj_smul, hfix]
  set ψ : G → Frame H := fun g => φ ⟨g • p, hm g⟩ with hψ
  have hψc : Continuous ψ := φ.continuous.comp
    ((τ.continuous_smul.comp (continuous_id.prodMk continuous_const)).subtype_mk _)
  have hψe : ∀ e, ψ (τ.frameHom p e) = (φ ⟨p, rfl⟩).act (τ.frameUnitary p e) := fun e => by
    rw [← hφ ⟨p, rfl⟩]
    exact congrArg φ (Subtype.ext (τ.frameHom_smul p e))
  refine ⟨isCompact_iff_ultrafilter_le_nhds.2 fun l _ => ?_⟩
  obtain ⟨g₀, -, hg₀⟩ := isCompact_univ.ultrafilter_le_nhds (l.map (τ.frameHom p)) (by simp)
  obtain ⟨e₀, rfl⟩ := τ.exists_frameHom_eq p (hfix g₀)
  obtain ⟨v, ⟨a, ha⟩, hv⟩ := exists_tendsto_apply l (u := τ.frameUnitary p)
    (u₀ := τ.frameUnitary p e₀) fun T hT => by
      have hS := (φ ⟨p, rfl⟩).isCompactOperator_inverse hT
      rw [← (φ ⟨p, rfl⟩).apply_inverse T]
      have hc := ((Frame.continuous_apply hS).comp hψc).tendsto (τ.frameHom p e₀) |>.comp hg₀
      simp only [Function.comp_def, hψe, Frame.act_apply] at hc
      exact hc
  have hmem : τ.frameHom p e₀ • p = τ.act p v :=
    (τ.frameHom_smul p e₀).trans ((τ.act_eq_act_iff p v (τ.frameUnitary p e₀)).2 ⟨a, ha⟩).symm
  refine ⟨(⟨(τ.frameHom p e₀, v), hmem⟩ : τ.frameSubgroup p), Set.mem_univ _, ?_⟩
  exact (τ.tendsto_frameExtension_iff p).2 ⟨hg₀, hv⟩

end KTheory.CompactOperatorBundle
