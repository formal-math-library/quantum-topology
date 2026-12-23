/-
The symbol of the deformation operator along the slices of an end.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.Core
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.TwistedTest

/-!
# The symbol on the slices

On a product of a half line with a three-manifold the symbol of the deformation operator is the
identity in the direction of time, and a Clifford system in the directions of the slices, which
commutes with the group of a twist.

## Main definitions

* `FurtherProofs.PropertyP.sliceSymbol`: the symbol in the directions of the slices.

## Main results

* `FurtherProofs.PropertyP.isCliffordSystem_sliceSymbol`: it is a Clifford system.
* `FurtherProofs.PropertyP.isTwistedSymbol_sliceSymbol`: it is compatible with the group.
-/

open scoped Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace FurtherProofs.PropertyP

open FarTopology.InstantonClosed

/-- The symbol in the direction of time is the identity. -/
theorem deformationSymbol_zero (a : FormSpace) : deformationSymbol 0 a = a := by
  ext i : 1
  refine Fin.cases rfl (fun i => ?_) i
  simp [deformationSymbol_apply_succ, selfDual, (Fin.succ_ne_zero _).symm]

/-- The symbol of the deformation operator along the slices of a product. -/
def sliceSymbol (k : Fin 3) : FormSpace →L[ℝ] FormSpace := deformationSymbol k.succ

theorem isCliffordSystem_sliceSymbol : IsCliffordSystem sliceSymbol := by
  have h := isDiracSymbol_deformationSymbol.inner_add_inner
  have hs : ∀ i p q, ⟪sliceSymbol i p, q⟫ = -⟪p, sliceSymbol i q⟫ := fun i p q => by
    have h1 := h 0 i.succ p q
    rw [if_neg (Fin.succ_ne_zero i).symm, deformationSymbol_zero, deformationSymbol_zero] at h1
    exact eq_neg_of_add_eq_zero_right h1
  refine ⟨hs, fun i j p => ext_inner_right ℝ fun q => ?_⟩
  have h1 : ⟪sliceSymbol i p, sliceSymbol j q⟫ + ⟪sliceSymbol j p, sliceSymbol i q⟫ =
    if i.succ = j.succ then 2 * ⟪p, q⟫ else 0 := h i.succ j.succ p q
  rw [inner_add_left, hs i (sliceSymbol j p), hs j (sliceSymbol i p), real_inner_smul_left]
  simp only [Fin.succ_inj] at h1
  split_ifs at h1 ⊢ <;> linarith

/-- The symbol in coordinates. -/
theorem sliceSymbol_eq (k : Fin 3) (a : FormSpace) : sliceSymbol k a = WithLp.toLp 2
    ((![![a 1, -a 0, -a 3, a 2], ![a 2, a 3, -a 0, -a 1], ![a 3, -a 2, a 1, -a 0]] :
      Fin 3 → Fin 4 → ℍ[ℝ]) k) := by
  have h : sliceSymbol k a = WithLp.toLp 2 ![a k.succ,
      (if k.succ = 0 then a 1 else 0) - (if k.succ = 1 then a 0 else 0) +
        ((if k.succ = 2 then a 3 else 0) - if k.succ = 3 then a 2 else 0),
      (if k.succ = 0 then a 2 else 0) - (if k.succ = 2 then a 0 else 0) +
        ((if k.succ = 3 then a 1 else 0) - if k.succ = 1 then a 3 else 0),
      (if k.succ = 0 then a 3 else 0) - (if k.succ = 3 then a 0 else 0) +
        ((if k.succ = 1 then a 2 else 0) - if k.succ = 2 then a 1 else 0)] := by
    ext i : 1
    fin_cases i <;> rfl
  rw [h]
  ext i : 1
  fin_cases k <;> fin_cases i <;> simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] {ι : Type*}
  {e : ι → (x : N) → TangentSpace I x} {G : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]}

/-- The symbol on the slices is compatible with the group. -/
theorem isTwistedSymbol_sliceSymbol (ht : IsTwist e q) :
    IsTwistedSymbol sliceSymbol (twistForm q) imaginaryForms (twistForm q) imaginaryForms := by
  have hr : IsIsometricAction (twistForm q) imaginaryForms :=
    { map_mul := fun g h a => by
        ext i : 1
        exact ht.conj_mul g h (a i)
      norm_map := fun g a => by
        rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
        simp [ht.norm_eq_one g]
      map_mem := fun g a ha i => mem_orthogonal_one.1
        (ht.isIsometricAction_twistValue.map_mem g (a i) (mem_orthogonal_one.2 (ha i))) }
  have h := isDiracSymbol_deformationSymbol
  refine ⟨⟨fun i j v w => ?_, fun i => h.surjective i.succ⟩, hr, hr,
    fun k g v => deformationSymbol_mapForm _ k.succ v, fun k v =>
      ⟨fun hv => ?_, deformationSymbol_mem_imaginaryForms k.succ⟩⟩
  · have h1 := h.inner_add_inner i.succ j.succ v w
    simp only [Fin.succ_inj] at h1
    exact h1
  · set R : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := ContinuousLinearMap.id ℝ ℍ[ℝ] - imaginaryPart
    have hR : ∀ a : FormSpace, a ∈ imaginaryForms ↔ mapForm R a = 0 := fun a => by
      have h1 : ∀ i, mapForm R a i = (a i).re := fun i => Quaternion.sub_im_self (a i)
      rw [mem_imaginaryForms, PiLp.ext_iff]
      refine forall_congr' fun i => ?_
      rw [h1, PiLp.zero_apply]
      exact Quaternion.coe_inj.symm
    rw [hR, sliceSymbol, ← deformationSymbol_mapForm] at hv
    rw [hR, ← norm_eq_zero, ← h.norm_map k.succ, hv, norm_zero]

end FurtherProofs.PropertyP
