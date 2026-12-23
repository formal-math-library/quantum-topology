/-
Directions in the coordinates about a point of the sphere.
-/
import Canon.Lemmas.Jacobi.Compactification.Blowup
import Canon.Lemmas.Jacobi.Compactification.Gauge

/-!
# Directions read in local coordinates

The directions of the subsets of vertices near one point, read in local coordinates, are smooth in
the blow-up coordinates; at the configurations they are those of the coordinates, at the limits
relative directions.

## Main definitions

* `Jacobi.Compactification.LocalCoord.pullBack`, `Jacobi.Compactification.LocalCoord.pushOut`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter
open scoped Topology ContDiff Classical

noncomputable section

namespace Jacobi.Compactification

open Convergence (Space)

variable {t s : ℕ} {γ : ℝ → Space} {B : Finset (Option (Fin t ⊕ Fin s))} {q : Ambient}

/-- A vertex of a set. -/
def pick (C : Finset (Option (Fin t ⊕ Fin s))) : Option (Fin t ⊕ Fin s) :=
  if h : C.Nonempty then h.choose else none

theorem pick_mem {C : Finset (Option (Fin t ⊕ Fin s))} (h : 2 ≤ C.card) : pick C ∈ C := by
  have hC : C.Nonempty := Finset.card_pos.1 (by omega)
  rw [pick, dif_pos hC]
  exact hC.choose_spec

namespace LocalCoord

variable (L : LocalCoord γ B q)

/-- The differences to the picked vertex of a set, in the coordinates. -/
def pullDiff (z : BlowupSpace t s) (C : Finset (Option (Fin t ⊕ Fin s)))
    (i : Option (Fin t ⊕ Fin s)) : Space :=
  L.dψ (z.1 i, z.1 (pick C)) (z.2 C i - z.2 C (pick C))

/-- The directions of the subsets, in the coordinates. -/
def pullBack (z : BlowupSpace t s) :
    Finset (Option (Fin t ⊕ Fin s)) → Option (Fin t ⊕ Fin s) → Space := fun C =>
  if C ⊆ B ∧ 2 ≤ C.card then direction C (L.pullDiff z C) else 0

/-- Where the directions can be read. -/
def readable : Set (BlowupSpace t s) :=
  {z | (∀ v ∈ B, z.1 v ∈ L.W) ∧
    ∀ C, C ⊆ B → 2 ≤ C.card → ∃ i ∈ C, L.pullDiff z C i ≠ 0}

theorem contDiff_pullDiff (C : Finset (Option (Fin t ⊕ Fin s))) (i : Option (Fin t ⊕ Fin s)) :
    ContDiff ℝ ∞ fun z : BlowupSpace t s => L.pullDiff z C i := by
  have hp : ∀ j, ContDiff ℝ ∞ fun z : BlowupSpace t s => z.1 j := fun j =>
    (contDiff_apply ℝ Ambient j).comp contDiff_fst
  have hd : ∀ j, ContDiff ℝ ∞ fun z : BlowupSpace t s => z.2 C j := fun j =>
    ((contDiff_apply ℝ Ambient j).comp
      (contDiff_apply ℝ (Option (Fin t ⊕ Fin s) → Ambient) C)).comp contDiff_snd
  exact (L.contDiff_dψ.comp ((hp i).prodMk (hp (pick C)))).clm_apply ((hd i).sub (hd (pick C)))

theorem isOpen_readable : IsOpen L.readable := by
  simp only [readable, ofPred_and, ofPred_forall]
  refine IsOpen.inter ?_ ?_
  · exact isOpen_iInter_of_finite fun v => isOpen_iInter_of_finite fun _ =>
      L.isOpen_W.preimage ((continuous_apply v).comp continuous_fst)
  · refine isOpen_iInter_of_finite fun C => isOpen_iInter_of_finite fun _ =>
      isOpen_iInter_of_finite fun _ => ?_
    simp only [ofPred_exists, ofPred_and]
    exact isOpen_iUnion fun i => isOpen_const.inter
      (isOpen_ne_fun (L.contDiff_pullDiff C i).continuous continuous_const)

theorem pullDiff_pick (z : BlowupSpace t s) (C : Finset (Option (Fin t ⊕ Fin s))) :
    L.pullDiff z C (pick C) = 0 := by
  simp [pullDiff]

theorem contDiffOn_pullBack : ContDiffOn ℝ ∞ L.pullBack L.readable := by
  refine contDiffOn_pi.2 fun C => ?_
  by_cases hC : C ⊆ B ∧ 2 ≤ C.card
  · simp only [pullBack, if_pos hC]
    intro z hz
    obtain ⟨i, hi, hne⟩ := hz.2 C hC.1 hC.2
    exact (contDiffAt_direction ⟨i, hi, pick C, pick_mem hC.2,
      by rwa [pullDiff_pick]⟩).comp_contDiffWithinAt z
        (contDiff_pi.2 fun j => L.contDiff_pullDiff C j).contDiffWithinAt
  · simp only [pullBack, if_neg hC]
    exact contDiffOn_const

/-- At a configuration the increments of the coordinates are read. -/
theorem pullDiff_of_blowupPoint {z : BlowupSpace t s} (hz : IsBlowupPoint γ z)
    {C : Finset (Option (Fin t ⊕ Fin s))} (h2 : 2 ≤ C.card) {i : Option (Fin t ⊕ Fin s)}
    (hi : i ∈ C) :
    L.pullDiff z C i = (spread C z.1)⁻¹ • (L.ψ (z.1 i) - L.ψ (z.1 (pick C))) := by
  rw [pullDiff, hz.2.2, direction_sub hi (pick_mem h2), map_smul, L.dψ_sub]

/-- At a configuration the read directions are those of the coordinates. -/
theorem pullBack_of_blowupPoint {z : BlowupSpace t s} (hz : IsBlowupPoint γ z)
    {C : Finset (Option (Fin t ⊕ Fin s))} (hC : C ⊆ B) (h2 : 2 ≤ C.card) :
    L.pullBack z C = direction C fun i => L.ψ (z.1 i) := by
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 h2
  rw [pullBack, if_pos ⟨hC, h2⟩]
  refine direction_eq_of_sub (inv_pos.2 (spread_pos ⟨i, hi, j, hj, hz.2.1.ne hij⟩))
    fun a ha b hb => ?_
  rw [L.pullDiff_of_blowupPoint hz h2 ha, L.pullDiff_of_blowupPoint hz h2 hb, ← smul_sub,
    sub_sub_sub_cancel_right]

/-- The configurations near the point give relative directions. -/
theorem pullBack_mem_relativeDirections {z : BlowupSpace t s} (hz : IsBlowupPoint γ z)
    (hW : ∀ v ∈ B, z.1 v ∈ L.W) {r : Option (Fin t ⊕ Fin s)} (hr : r ∈ B)
    (hmin : ∀ i ∈ B, axes r ⊆ axes i) :
    L.pullBack z ∈ relativeDirections axes B r := by
  refine ⟨fun i => L.ψ (z.1 i) - L.ψ (z.1 r), ⟨sub_self _, fun i hi j hj h => hz.2.1 ?_,
    fun i hi k hk => ?_⟩, fun C hC h2 => ?_⟩
  · rw [← (L.ψ_mem i hi _ (hW i hi) (hz.1 i)).2.1, ← (L.ψ_mem j hj _ (hW j hj) (hz.1 j)).2.1,
      sub_left_inj.1 h]
  · rw [PiLp.sub_apply, (L.ψ_mem i hi _ (hW i hi) (hz.1 i)).2.2 k hk,
      (L.ψ_mem r hr _ (hW r hr) (hz.1 r)).2.2 k fun h => hk (hmin i hi h), sub_zero]
  · rw [L.pullBack_of_blowupPoint hz hC h2]
    exact (direction_eq_of_sub one_pos fun a _ b _ => by simp).symm

/-- A limit near the point can be read. -/
theorem mem_readable (hγ : ContDiff ℝ ∞ γ) (hper : Function.Periodic γ (2 * Real.pi))
    {z₀ : BlowupSpace t s} (hz₀ : z₀ ∈ knotCompactification t s γ)
    (hq : ∀ v ∈ B, z₀.1 v = q) : z₀ ∈ L.readable := by
  refine ⟨fun v hv => by rw [hq v hv]; exact L.mem_W, fun C hC h2 => ?_⟩
  obtain ⟨-, -, hnorm, -⟩ := closure_facts hγ hper hz₀
  obtain ⟨i, hi, j, hj, hij⟩ := (hnorm C h2).exists_ne
  obtain ⟨a, ha, hne⟩ : ∃ a ∈ C, z₀.2 C a ≠ z₀.2 C (pick C) := by
    by_contra! h
    exact hij ((h i hi).trans (h j hj).symm)
  refine ⟨a, ha, fun h0 => hne (sub_eq_zero.1 ?_)⟩
  set S : Set (BlowupSpace t s) :=
    {z | IsBlowupPoint γ z} ∩ {z | ∀ v ∈ B, z.1 v ∈ L.W}
  have hopen : IsOpen {z : BlowupSpace t s | ∀ v ∈ B, z.1 v ∈ L.W} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun v => isOpen_iInter_of_finite fun _ =>
      L.isOpen_W.preimage ((continuous_apply v).comp continuous_fst)
  have hcl : z₀ ∈ closure S := by
    have hmem : z₀ ∈ {z : BlowupSpace t s | ∀ v ∈ B, z.1 v ∈ L.W} :=
      fun v hv => by rw [hq v hv]; exact L.mem_W
    have h := hopen.inter_closure ⟨hmem,
      closure_mono (fun w hw => (mem_blowup_image_iff hper).1 hw) hz₀⟩
    exact closure_mono (t := S) (fun w hw => ⟨hw.2, hw.1⟩) h
  have hfix : ∀ z ∈ S, L.dφ (L.ψ (z.1 a), L.ψ (z.1 (pick C))) (L.pullDiff z C a) =
      z.2 C a - z.2 C (pick C) := fun z hz => by
    rw [L.pullDiff_of_blowupPoint hz.1 h2 ha, map_smul, L.dφ_sub,
      (L.ψ_mem a (hC ha) _ (hz.2 a (hC ha)) (hz.1.1 a)).2.1,
      (L.ψ_mem _ (hC (pick_mem h2)) _ (hz.2 _ (hC (pick_mem h2))) (hz.1.1 _)).2.1, hz.1.2.2,
      direction_sub ha (pick_mem h2)]
  have hp : ∀ j, Continuous fun z : BlowupSpace t s => L.ψ (z.1 j) := fun j =>
    L.contDiff_ψ.continuous.comp ((continuous_apply j).comp continuous_fst)
  have hd : ∀ j, Continuous fun z : BlowupSpace t s => z.2 C j := fun j =>
    (continuous_apply j).comp ((continuous_apply C).comp continuous_snd)
  have hlim := closure_minimal (t := {z : BlowupSpace t s |
      L.dφ (L.ψ (z.1 a), L.ψ (z.1 (pick C))) (L.pullDiff z C a) = z.2 C a - z.2 C (pick C)})
    hfix (isClosed_eq ((L.contDiff_dφ.continuous.comp ((hp a).prodMk (hp (pick C)))).clm_apply
      (L.contDiff_pullDiff C a).continuous) ((hd a).sub (hd (pick C)))) hcl
  rw [mem_ofPred_eq, h0, map_zero] at hlim
  exact hlim.symm

/-- At a limit the read directions are limits of relative directions. -/
theorem pullBack_mem_closure (hγ : ContDiff ℝ ∞ γ) (hper : Function.Periodic γ (2 * Real.pi))
    {z₀ : BlowupSpace t s} (hz₀ : z₀ ∈ knotCompactification t s γ)
    (hq : ∀ v ∈ B, z₀.1 v = q) {r : Option (Fin t ⊕ Fin s)} (hr : r ∈ B)
    (hmin : ∀ i ∈ B, axes r ⊆ axes i) :
    L.pullBack z₀ ∈ closure (relativeDirections axes B r) := by
  have hmem := L.mem_readable hγ hper hz₀ hq
  have h := L.isOpen_readable.inter_closure
    ⟨hmem, closure_mono (fun w hw => (mem_blowup_image_iff hper).1 hw) hz₀⟩
  refine ((L.contDiffOn_pullBack.continuousOn z₀ hmem).mono inter_subset_left).mem_closure h ?_
  exact fun z hz => L.pullBack_mem_relativeDirections hz.2 hz.1.1 hr hmin

/-- The differences to the picked vertex of given coordinates and directions, in space. -/
def pushDiff (x : Option (Fin t ⊕ Fin s) → Space) (d : Option (Fin t ⊕ Fin s) → Space)
    (C : Finset (Option (Fin t ⊕ Fin s))) (i : Option (Fin t ⊕ Fin s)) : Ambient :=
  L.dφ (x i, x (pick C)) (d i - d (pick C))

theorem pushDiff_pick (x d : Option (Fin t ⊕ Fin s) → Space)
    (C : Finset (Option (Fin t ⊕ Fin s))) : L.pushDiff x d C (pick C) = 0 := by
  simp [pushDiff]

/-- The directions in space of given coordinates and directions. -/
def pushOut (x : Option (Fin t ⊕ Fin s) → Space) (d : Option (Fin t ⊕ Fin s) → Space)
    (C : Finset (Option (Fin t ⊕ Fin s))) : Option (Fin t ⊕ Fin s) → Ambient :=
  direction C (L.pushDiff x d C)

/-- At coordinates proportional to the directions they are those of the points. -/
theorem pushOut_of_sub {x v : Option (Fin t ⊕ Fin s) → Space}
    {C : Finset (Option (Fin t ⊕ Fin s))} (h2 : 2 ≤ C.card) {ρ : ℝ} (hρ : 0 < ρ)
    (hv : ∃ i ∈ C, ∃ j ∈ C, v i ≠ v j)
    (hx : ∀ i ∈ C, ∀ j ∈ C, x i - x j = ρ • (v i - v j)) :
    L.pushOut x (direction C v) C = direction C fun i => L.φ (x i) := by
  have key : ∀ i ∈ C, L.pushDiff x (direction C v) C i =
      ((spread C v)⁻¹ * ρ⁻¹) • (L.φ (x i) - L.φ (x (pick C))) := fun i hi => by
    rw [pushDiff, direction_sub hi (pick_mem h2), map_smul, ← L.dφ_sub (x i),
      hx i hi _ (pick_mem h2), map_smul, smul_smul, mul_assoc, inv_mul_cancel₀ hρ.ne', mul_one]
  refine direction_eq_of_sub (mul_pos (inv_pos.2 (spread_pos hv)) (inv_pos.2 hρ))
    fun a ha b hb => ?_
  rw [key a ha, key b hb, ← smul_sub, sub_sub_sub_cancel_right]

end LocalCoord

end Jacobi.Compactification
