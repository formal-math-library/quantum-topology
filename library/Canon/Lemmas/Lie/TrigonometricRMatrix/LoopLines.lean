import Canon.Lemmas.Lie.ClassicalRMatrix.Transport
import Canon.Lemmas.Lie.TrigonometricRMatrix.LoopCartan

/-!
# Root lines of a framed family

A subspace stable under a Cartan subalgebra is the sum of its intersections with the weight
spaces, so for a framed family each degree splits into root lines. A line of `upper` lies in
`one`: otherwise the coroot would be a sum of a vector of `one` and of a bracket in the solvable
subalgebra of the middle values, and such a sum is isotropic. So for each root line exactly one of
it and its opposite lies in `one`.

## Main results

* `LieAlgebra.mem_iSup_inf_rootSpace`: the weight components of a stable subspace.
* `LieAlgebra.BelavinDrinfeld.IsFramedBy.rootSpace_le_one_or_zero`: the dichotomy of a line.
-/

noncomputable section

open Module Module.End LieModule
open LieAlgebra.IsKilling

namespace LieAlgebra

variable {K g : Type*} [Field K] [CharZero K] [IsAlgClosed K] [LieRing g] [LieAlgebra K g]
  [FiniteDimensional K g] [IsKilling K g] {H : LieSubalgebra K g} [H.IsCartanSubalgebra]

omit [CharZero K] [IsKilling K g] in
/-- The weight components of a vector in a stable subspace lie in it. -/
theorem mem_iSup_inf_rootSpace {W : Submodule K g} (hW : ∀ k ∈ H, ∀ x ∈ W, ⁅k, x⁆ ∈ W) {x : g}
    (hx : x ∈ W) : x ∈ ⨆ χ : H → K, W ⊓ (rootSpace H χ).toSubmodule := by
  let W' : LieSubmodule K H g := { toSubmodule := W, lie_mem := fun {k y} hy ↦ hW k k.2 y hy }
  have hx' : (⟨x, hx⟩ : W') ∈ ⨆ χ : Weight K H W', (genWeightSpace W' χ).toSubmodule := by
    rw [← LieSubmodule.iSup_toSubmodule, iSup_genWeightSpace_eq_top']; trivial
  have key : ∀ y : W', y ∈ ⨆ χ : Weight K H W', (genWeightSpace W' χ).toSubmodule →
      (y : g) ∈ ⨆ χ : H → K, W ⊓ (rootSpace H χ).toSubmodule := by
    intro y hy
    induction hy using Submodule.iSup_induction' with
    | zero => exact zero_mem _
    | add u v _ _ hu hv => exact add_mem hu hv
    | mem χ u hu =>
      exact Submodule.mem_iSup_of_mem (χ : H → K)
        ⟨u.2, map_genWeightSpace_le W'.incl ⟨u, hu, rfl⟩⟩
  exact key _ hx'

omit [IsAlgClosed K] in
/-- A nonzero vector of a root space that lies in a subspace puts the root space there. -/
theorem rootSpace_le_of_mem_submodule [IsTriangularizable K H g] {W : Submodule K g} {β : H.root}
    {x : g} (hx : x ∈ rootSpace H β.1) (hx0 : x ≠ 0) (hxW : x ∈ W) :
    (rootSpace H β.1).toSubmodule ≤ W := fun y hy ↦ by
  obtain ⟨c, rfl⟩ := exists_smul_eq_of_mem_rootSpace (H.isNonZero_coe_root β) hx hx0 hy
  exact W.smul_mem c hxW

/-- A stable subspace that is not orthogonal to a root space contains the opposite one. -/
theorem rootSpace_le_of_killingForm_ne_zero {W : Submodule K g}
    (hW : ∀ k ∈ H, ∀ x ∈ W, ⁅k, x⁆ ∈ W) {x y : g} (hx : x ∈ W) {β γ : H.root}
    (hγ : (rootSystem H).root γ = -(rootSystem H).root β) (hy : y ∈ rootSpace H β.1)
    (hne : killingForm K g x y ≠ 0) : (rootSpace H γ.1).toSubmodule ≤ W := by
  obtain ⟨χ, u, ⟨huW, hu⟩, hne'⟩ : ∃ χ : H → K, ∃ u ∈ W ⊓ (rootSpace H χ).toSubmodule,
      killingForm K g u y ≠ 0 := by
    by_contra! h
    refine hne ?_
    have hsup := mem_iSup_inf_rootSpace hW hx
    clear hne hx
    induction hsup using Submodule.iSup_induction' with
    | zero => simp
    | add a b _ _ ha hb => rw [map_add, LinearMap.add_apply, ha, hb, add_zero]
    | mem χ u hu => exact h χ u hu
  have hu0 : u ≠ 0 := fun h ↦ hne' (by simp [h])
  have hχ : χ = γ.1 := by
    have h0 := by_contra fun hne'' : χ + (β.1 : H → K) ≠ 0 ↦
      hne' (killingForm_apply_eq_zero_of_mem_rootSpace_of_add_ne_zero K g H hu hy hne'')
    funext h
    have h1 : γ.1 h = -β.1 h := LinearMap.congr_fun hγ h
    rw [h1]
    exact eq_neg_of_add_eq_zero_left (congrFun h0 h)
  exact rootSpace_le_of_mem_submodule (hχ ▸ hu) hu0 huW

namespace BelavinDrinfeld

variable {N : ℕ} {V : ℤ → Submodule K g} {F : ℤ → Module.End K g}

namespace IsFramedBy

omit [CharZero K] [IsAlgClosed K] [FiniteDimensional K g] [IsKilling K g]
  [H.IsCartanSubalgebra] in
theorem dual (hH : IsFramedBy H V F) :
    IsFramedBy H (fun n ↦ V (-n)) fun n ↦ 1 - F (-n) where
  le_zero := by simpa using hH.le_zero
  lie_upper := hH.lie_upper_dual
  lie_one := hH.lie_one_dual
  lie_upper_dual := by simpa using hH.lie_upper
  lie_one_dual := by simpa using hH.lie_one

/-- A root line of `upper` lies in `one`. -/
theorem rootSpace_le_one_of_le_upper (hH : IsFramedBy H V F)
    (hF : IsLoopCayley (killingForm K g) N V F) {β : H.root} {n : ℤ}
    (h : (rootSpace H β.1).toSubmodule ≤ loopUpper V F n) :
    (rootSpace H β.1).toSubmodule ≤ loopOne V F n := by
  let := (rootSystem H).indexNeg
  have hnd := killingForm_nondegenerate K g
  obtain ⟨e, he, he0⟩ := β.1.exists_ne_zero
  by_contra hno
  obtain ⟨u, hu, hne⟩ : ∃ u ∈ loopUpper V F (-n), killingForm K g e u ≠ 0 := by
    by_contra! h0
    exact hno (rootSpace_le_of_mem_submodule he he0
      (hF.mem_one_of_orthogonal hnd (IsLoopCayley.upper_le n (h he)) h0))
  have hneg := rootSpace_le_of_killingForm_ne_zero (γ := -β) (hH.lie_upper · · (-n)) hu
    (BelavinDrinfeldTriple.root_neg β) he (by rwa [LieModule.traceForm_comm])
  obtain ⟨f, hf, hef⟩ := exists_mem_rootSpace_neg_killingForm_eq_one he he0
  have hf' : f ∈ loopUpper V F (-n) := by
    refine hneg ?_
    change f ∈ rootSpace H (-β).1
    rw [show ((-β).1 : H → K) = -(β.1 : H → K) from
      congrArg DFunLike.coe (BelavinDrinfeldTriple.root_neg β)]
    exact hf
  have he' := h he
  rw [IsLoopCayley.upper_eq_one_sup_middle] at he' hf'
  obtain ⟨o, ho, m, hm, hom⟩ := Submodule.mem_sup.mp he'
  obtain ⟨o', ho', m', hm', hom'⟩ := Submodule.mem_sup.mp hf'
  obtain ⟨M, hM, hle⟩ := hF.exists_isSolvable_middle
  have ho1 : ⁅o, o'⁆ + ⁅o, m'⁆ + ⁅m, o'⁆ ∈ loopOne V F 0 := by
    have h1 := hF.lie_mem_one (IsLoopCayley.one_le_upper n ho) ho'
    have h2 := hF.lie_mem_one (IsLoopCayley.middle_le_upper (-n) hm') ho
    have h3 := hF.lie_mem_one (IsLoopCayley.middle_le_upper n hm) ho'
    rw [add_neg_cancel] at h1 h3
    rw [neg_add_cancel, ← lie_skew, neg_mem_iff] at h2
    exact add_mem (add_mem h1 h2) h3
  set c := ⁅o, o'⁆ + ⁅o, m'⁆ + ⁅m, o'⁆
  have hd : ⁅m, m'⁆ ∈ loopUpper V F 0 := by
    simpa using hF.lie_mem_upper (IsLoopCayley.middle_le_upper n hm)
      (IsLoopCayley.middle_le_upper (-n) hm')
  set t := (cartanEquivDual H).symm ((rootSystem H).root β)
  have ht : (t : g) = c + ⁅m, m'⁆ := by
    have := lie_root_root_neg he hf
    rw [hef, one_smul] at this
    rw [← this, ← hom, ← hom']
    simp only [add_lie, lie_add, c]
    abel
  have hzero : killingForm K g (t : g) t = 0 := by
    have h1 : killingForm K g c c = 0 :=
      hF.form_one_upper ho1 (by simpa using IsLoopCayley.one_le_upper 0 ho1)
    have h2 : killingForm K g c ⁅m, m'⁆ = 0 := hF.form_one_upper ho1 (by simpa using hd)
    have h3 : killingForm K g ⁅m, m'⁆ ⁅m, m'⁆ = 0 := by
      let a : M := ⟨m, hle n hm⟩
      let b : M := ⟨m', hle (-n) hm'⟩
      have hn := (isNilpotent_toEnd_lie_and_mul (K := K) (L := M) (M := g) a b).1
      have := (isNilpotent_toEnd_lie_and_mul (K := K) (L := M) (M := g) ⁅a, b⁆ ⁅a, b⁆).2 hn
      exact (LinearMap.isNilpotent_trace_of_isNilpotent this).eq_zero
    rw [ht]
    simp only [map_add, LinearMap.add_apply, h1, h2, h3, add_zero, zero_add]
    rw [LieModule.traceForm_comm]
    exact h2
  refine root_apply_cartanEquivDual_symm_ne_zero (H.isNonZero_coe_root β) ?_
  rw [← hzero]
  exact (LinearMap.congr_fun ((cartanEquivDual H).apply_symm_apply ((rootSystem H).root β)) t).symm

/-- A root line of a degree lies in `one` or in the eigenspace of `0`. -/
theorem rootSpace_le_one_or_zero (hH : IsFramedBy H V F)
    (hF : IsLoopCayley (killingForm K g) N V F) {β : H.root} {n : ℤ}
    (h : (rootSpace H β.1).toSubmodule ≤ V n) :
    (rootSpace H β.1).toSubmodule ≤ loopOne V F n ∨
      (rootSpace H β.1).toSubmodule ≤ loopEigen V F 0 n := by
  let := (rootSystem H).indexNeg
  have hnd := killingForm_nondegenerate K g
  obtain ⟨e, he, he0⟩ := β.1.exists_ne_zero
  by_cases h1 : ∀ u ∈ loopUpper V F (-n), killingForm K g e u = 0
  · exact Or.inl (rootSpace_le_of_mem_submodule he he0 (hF.mem_one_of_orthogonal hnd (h he) h1))
  right
  push Not at h1
  obtain ⟨u, hu, hne⟩ := h1
  have hneg := hH.rootSpace_le_one_of_le_upper hF (rootSpace_le_of_killingForm_ne_zero (γ := -β)
    (hH.lie_upper · · (-n)) hu (BelavinDrinfeldTriple.root_neg β) he
    (by rwa [LieModule.traceForm_comm]))
  by_contra hno
  obtain ⟨v, hv, hne'⟩ : ∃ v ∈ loopUpper (fun n ↦ V (-n)) (fun n ↦ 1 - F (-n)) (- -n),
      killingForm K g e v ≠ 0 := by
    by_contra! h0
    have := hF.dual.mem_one_of_orthogonal (n := -n) hnd (by rw [neg_neg]; exact h he) h0
    rw [loopOne, IsLoopCayley.eigen_dual, neg_neg, sub_self] at this
    exact hno (rootSpace_le_of_mem_submodule he he0 this)
  rw [neg_neg] at hv
  have hneg' := hH.dual.rootSpace_le_one_of_le_upper hF.dual
    (rootSpace_le_of_killingForm_ne_zero (γ := -β) (hH.lie_upper_dual · · n) hv
      (BelavinDrinfeldTriple.root_neg β) he (by rwa [LieModule.traceForm_comm]))
  rw [loopOne, IsLoopCayley.eigen_dual, sub_self] at hneg'
  obtain ⟨f, hf, hf0⟩ := (-β).1.exists_ne_zero
  exact hf0 (IsLoopCayley.one_inf_zero (-n) (hneg hf) (hneg' hf))

end IsFramedBy

end BelavinDrinfeld

end LieAlgebra

end
