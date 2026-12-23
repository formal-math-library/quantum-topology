/-
The numbers `Vₛ` against the invariant τ.
-/
import Canon.Lemmas.KnotFloer.HatCone.NuNonpositive
import Canon.Lemmas.KnotFloer.PlusCone.TowerLift

/-!
# `V₀` and the sign of τ

If `Vₛ = 0` then `v̂ₛ` is non-zero, so that `τ ≤ ν ≤ s`.  If the part `j ≤ m` of the column
reaches it for some `m < 0`, then `A⁺₀` has a cycle that `v₀` sends to the class of the sphere and
`h₀` to zero.

## Main results

* `KnotFloer.PlusCone.reachesColumn_hook_of_vee_eq_zero`.
* `KnotFloer.PlusCone.exists_cycle_of_reachesColumn_neg`.
-/

noncomputable section

open Finsupp

namespace KnotFloer.PlusCone

open SurgeryFormula HatCone

variable {G : Type*} {C : KnotComplex G}

/-- **`Vₛ = 0` makes `v̂ₛ` non-zero.** -/
theorem reachesColumn_hook_of_vee_eq_zero (hcol : HasSphereColumn C) {s : ℤ}
    (h : vee C s = 0) : ReachesColumn C (FloerAnalysis.hookRegion s) := by
  obtain ⟨c, hc⟩ := hcol
  obtain ⟨b, hb, -⟩ := hc.exists_sphereSeq
  obtain ⟨t, ht⟩ := exists_towerLift hb s
  obtain ⟨u, hu⟩ : t (-1) ∈ LinearMap.range (aTower C s).d := by
    by_contra hne
    have := (ht.isLeast_vee hb).2 hne
    omega
  refine reachesColumn_hook_of_killed (a := t 0) (b := u) (ht.d_eq 0) ?_ ?_
  · exact ((ht.U_eq (-1)).trans hu.symm : (aTower C s).U (t (-1 + 1)) = _)
  · rw [ht.map_v]
    exact hb.notMem_range 0 le_rfl

/-- The inclusion of the column in `B⁺` is injective. -/
theorem projection_id_injective_of_subset {P Q : Set (G × ℤ)} (h : P ⊆ Q) :
    Function.Injective (projection LinearMap.id P Q) := by
  intro v w hvw
  refine Finsupp.ext fun p => ?_
  have e := Finsupp.ext_iff.1 hvw ⟨p.1, h p.2⟩
  change mapDomain Subtype.val v p.1 = mapDomain Subtype.val w p.1 at e
  rwa [mapDomain_apply Subtype.val_injective, mapDomain_apply Subtype.val_injective] at e

/-- **A negative τ gives a cycle of `A⁺₀` that `v₀` sends to the class of the sphere and `h₀` to a
boundary.** -/
theorem exists_cycle_of_reachesColumn_neg {b : ℤ → (bComplex C).Chain}
    (hcol : HasSphereColumn C) (hb : (columnTower C).IsSphereSeq b) (hC : HasFlipEquivalence C)
    {m : ℤ} (hm : m < 0) (h : ReachesColumn C (columnPart m)) :
    ∃ z, (aTower C 0).d z = 0 ∧
      (verticalMap C 0).1 z - b 0 ∈ LinearMap.range (columnTower C).d ∧
      (horizontalMap C 0 hC).1 z ∈ LinearMap.range (columnTower C).d := by
  obtain ⟨c, hc⟩ := hcol
  obtain ⟨ζ, hζ, hnb⟩ := h
  let P := regionBasis C.alexander (columnPart m)
  let Q := regionBasis C.alexander HatCone.column
  have hPA : P ⊆ regionBasis C.alexander (aRegion 0) := fun p hp =>
    le_max_of_le_left (le_of_eq (hp.1 : p.2 = 0).symm)
  have hQB : Q ⊆ regionBasis C.alexander bRegion := fun p hp => le_of_eq (hp : p.2 = 0).symm
  let z : (aComplex C 0).Chain := projection LinearMap.id P _ ζ
  have hcPA := LinearMap.congr_fun (projection_id_comm (C := C) (S := columnPart m)
    (T := aRegion 0) fun p hp r hr hle => by
      simp only [columnPart, aRegion, Set.mem_ofPred_eq, le_max_iff] at hp hr ⊢
      have := Prod.le_def.1 hle
      omega) ζ
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hζ, map_zero] at hcPA
  have hzc : (aTower C 0).d z = 0 := hcPA.symm
  set w : (bComplex C).Chain := (verticalMap C 0).1 z with hw
  have hwcol : w = projection LinearMap.id Q (regionBasis C.alexander bRegion)
      (projection LinearMap.id P Q ζ) := by
    have h1 : (verticalMap C 0).1 ∘ₗ projection LinearMap.id P (aComplex C 0).basis =
        projection LinearMap.id _ _ :=
      (projection_comp _ _ _ _ _ fun p hp q hq r _ =>
        Or.inl (single_eq_of_ne fun e : q = p => hq (e ▸ hPA hp))).trans (by rw [LinearMap.id_comp])
    have h2 : projection LinearMap.id Q (regionBasis C.alexander bRegion) ∘ₗ
        projection LinearMap.id P Q = projection LinearMap.id _ _ :=
      (projection_comp _ _ _ _ _ fun p hp q hq r _ =>
        Or.inl (single_eq_of_ne fun e : q = p => hq (e ▸ hp.1))).trans (by rw [LinearMap.id_comp])
    exact (LinearMap.congr_fun h1 ζ).trans (LinearMap.congr_fun h2 ζ).symm
  have hwd : (columnTower C).d w = 0 := by
    rw [hw, ← isChainMap_vertical.map_d, hzc, map_zero]
  have hwU : (columnTower C).U w = 0 := by
    rw [hwcol]
    generalize projection LinearMap.id P Q ζ = v
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv => rw [map_add, map_add, hu, hv, add_zero]
    | single p a =>
      rw [← smul_single_one p a, map_smul, map_smul, ← infinityShift_zero,
        projection_shift_single 0 Q _ p (by rw [sub_zero]; exact hQB p.2)]
      refine smul_eq_zero_of_right _ (projection_shift_single_eq_zero 1 _ _ _ fun h' => ?_)
      have h0 : p.1.2 = 0 := p.2
      have : (0 : ℤ) ≤ p.1.2 - 0 - 1 := h'
      omega
  obtain ⟨a, u, huU, hu⟩ := hc.span w hwU hwd
  have ha : a = 1 := by
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) a with rfl | rfl
    swap
    · rfl
    refine absurd ⟨projection LinearMap.id _ Q u, ?_⟩ hnb
    rw [zero_smul, zero_add] at hu
    have hu' : projection LinearMap.id Q _
        (projection LinearMap.id (regionBasis C.alexander bRegion) Q u) = u := by
      refine projection_id_projection_id u fun p hp => ?_
      by_contra hne
      have hp0 : (0 : ℤ) ≤ p.1.2 := p.2
      have hp1 : p.1.2 ≠ 0 := hne
      refine hp ?_
      have hQ : (p.1.1, p.1.2 - 1) ∈ regionBasis C.alexander bRegion :=
        show (0 : ℤ) ≤ p.1.2 - 1 by omega
      rw [← PlusCone.projection_shift_apply 1 _ _ u p hQ,
        show projection (infinityShift G 1) _ (regionBasis C.alexander bRegion) u = 0 from huU]
      rfl
    refine projection_id_injective_of_subset hQB ?_
    have hcm := LinearMap.congr_fun (projection_id_comm (C := C) (S := HatCone.column)
      (T := bRegion) fun p hp r hr hle => by
        simp only [HatCone.column, bRegion, Set.mem_ofPred_eq] at hp hr ⊢
        have := Prod.le_def.1 hle
        omega) (projection LinearMap.id (regionBasis C.alexander bRegion) Q u)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hu'] at hcm
    exact hcm.trans (hu.symm.trans hwcol)
  subst ha
  rw [one_smul] at hu
  refine ⟨z, hzc, ?_, ?_⟩
  · rcases hb.span 0 c (by simpa using hc.mem_deg) hc.d_eq with h | ⟨k, hk, h⟩
    · obtain ⟨v, hv⟩ := h
      exact absurd hv (hc.ne_boundary v)
    · obtain rfl : k = 0 := by omega
      rw [← hw, hu, add_sub_right_comm]
      exact add_mem h (LinearMap.mem_range_self _ u)
  · have h0 : projection (infinityShift G 0) (aComplex C 0).basis (bComplex' C).basis z = 0 := by
      refine (LinearMap.congr_fun (g := (0 : (P →₀ ZMod 2) →ₗ[ZMod 2] _))
        (f := projection (infinityShift G 0) _ (bComplex' C).basis ∘ₗ
          projection LinearMap.id P (aComplex C 0).basis) (Finsupp.lhom_ext fun p a => ?_) ζ)
      rw [← smul_single_one p a, LinearMap.comp_apply, map_smul, map_smul, ← infinityShift_zero,
        projection_shift_single 0 P _ p (by rw [sub_zero]; exact hPA p.2),
        projection_shift_single_eq_zero]
      · simp
      · intro h'
        have h1 : p.1.2 + C.alexander p.1.1 ≤ m := p.2.2
        have h2 : (0 : ℤ) ≤ p.1.2 - 0 - 0 + C.alexander p.1.1 := h'
        omega
    have : (horizontalMap C 0 hC).1 z = 0 :=
      (congrArg (flipEquivalence C hC).1 h0).trans (map_zero (flipEquivalence C hC).1)
    rw [this]
    exact zero_mem _

end KnotFloer.PlusCone
