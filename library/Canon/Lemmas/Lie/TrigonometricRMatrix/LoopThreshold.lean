import Canon.Lemmas.Lie.TrigonometricRMatrix.LoopPairs

/-!
# The pairs of root vectors of the least levels

In a framed family the partner of a root vector above its least level is zero, as such a vector
is a bracket with an element of the Cartan subalgebra in positive degree. A nonzero partner is a
root vector of its least level, by the same statement for the reversed family, and the partner of a
bracket at least levels is the bracket of the partners.

## Main results

* `LieAlgebra.BelavinDrinfeld.IsLevelFrame.pair_zero_of_lt`: above the least level.
* `LieAlgebra.BelavinDrinfeld.IsLevelFrame.exists_reverse`: the opposite pair.
* `LieAlgebra.BelavinDrinfeld.IsLevelFrame.exists_split`: the pair of a sum.
-/

noncomputable section

open Module Module.End LieModule
open LieAlgebra.IsKilling

namespace LieAlgebra.BelavinDrinfeld

variable {K g : Type*} [Field K] [CharZero K] [IsAlgClosed K] [LieRing g] [LieAlgebra K g]
  [FiniteDimensional K g] [IsKilling K g] {H : LieSubalgebra K g} [H.IsCartanSubalgebra]
  {N : ℕ} {V : ℤ → Submodule K g} {F : ℤ → Module.End K g} {deg q : H.root → ℤ}

namespace IsLevelFrame

variable (hL : IsLevelFrame H N V F deg q) (hF : IsLoopCayley (killingForm K g) N V F)
include hL hF

omit hF in
theorem rootSpace_le_one {β : H.root} {j : ℤ} (hj : q β ≤ j) {x : g}
    (hx : x ∈ rootSpace H β.1) : x ∈ loopOne V F (deg β + N * j) :=
  (hL.one_iff β j).mpr hj hx

omit hF in
theorem deg_add {α β γ : H.root}
    (h : (rootSystem H).root γ = (rootSystem H).root α + (rootSystem H).root β) :
    deg γ = deg α + deg β := by
  obtain ⟨a, ha⟩ := hL.exists_eq
  exact Int.cast_injective (α := K)
    (by push_cast; rw [ha, ha, ha]; exact LinearMap.congr_fun h a)

omit hF in
theorem deg_neg {α β : H.root} (h : (rootSystem H).root β = -(rootSystem H).root α) :
    deg β = -deg α := by
  obtain ⟨a, ha⟩ := hL.exists_eq
  exact Int.cast_injective (α := K) (by push_cast; rw [ha, ha]; exact LinearMap.congr_fun h a)

/-- Above the least level the partner of a root vector is zero. -/
theorem pair_zero_of_lt {α : H.root} {j : ℤ} (hj : q α < j) {u : g}
    (hu : u ∈ rootSpace H α.1) : IsLoopPair V F (deg α + N * j) u 0 := by
  have hN : (0 : ℤ) < N := by have := hF.grading.ne_zero; omega
  set s : H := (2 : K)⁻¹ • coroot α.1
  have hs : α.1 s = 1 := by
    simp [s, root_apply_coroot (H.isNonZero_coe_root α)]
  have hp : IsLoopPair V F (N : ℤ) (s : g) 0 := by
    refine ⟨?_, ?_⟩
    · rw [sub_zero, hF.grading.eq_of_dvd (n := 0) (by simp)]
      exact hL.framed.le_zero s.2
    · rw [sub_zero]
      exact hL.map_cartan_of_pos hF (dvd_refl _) hN s
  obtain ⟨v, -, hv⟩ := IsLoopPair.exists_mem_one hF
    (hL.rootSpace_le_one (j := j - 1) (by omega) hu)
  have h := hp.lie hF hv
  rw [zero_lie, show ⁅(s : g), u⁆ = α.1 s • u from lie_eq_smul_of_mem_rootSpace hu s, hs, one_smul,
    show (N : ℤ) + (deg α + N * (j - 1)) = deg α + N * j by ring] at h
  exact h

/-- A nonzero partner in `one` has the least level. -/
theorem eq_level_of_pair {α : H.root} {j : ℤ} (hj : q α ≤ j) {u v : g}
    (hu : u ∈ rootSpace H α.1) (hv : v ∈ loopOne V F (deg α + N * j))
    (h : IsLoopPair V F (deg α + N * j) u v) (hv0 : v ≠ 0) : j = q α := by
  by_contra hne
  exact hv0 (IsLoopPair.unique hv (zero_mem _) h (hL.pair_zero_of_lt hF (by omega) hu))

/-- The opposite vectors of a pair form a pair of the reversed family. -/
theorem exists_reverse {α β α' β' : H.root}
    (hα : (rootSystem H).root α' = -(rootSystem H).root α)
    (hβ : (rootSystem H).root β' = -(rootSystem H).root β) {n : ℤ} {u v w : g}
    (hu : u ∈ rootSpace H α.1) (hv : v ∈ rootSpace H β.1) (hv1 : v ∈ loopOne V F n)
    (h : IsLoopPair V F n u v) (hw : w ∈ rootSpace H β'.1) (hvw : killingForm K g v w ≠ 0) :
    ∃ z ∈ rootSpace H α'.1, z ∈ loopEigen V F 0 (-n) ∧ w ∈ loopEigen V F 0 (-n) ∧
      IsLoopPair V F (-n) z w ∧ killingForm K g u z = killingForm K g v w := by
  have hv0 : v ≠ 0 := fun e ↦ hvw (by simp [e])
  have hw0 : w ≠ 0 := fun e ↦ hvw (by simp [e])
  have hwV : (rootSpace H β'.1).toSubmodule ≤ V (-n) := by
    obtain ⟨j, hj⟩ := hL.exists_eq_of_mem hF hv hv0 hv1.1
    rw [show -n = deg β' + N * -j by rw [hj, hL.deg_neg hβ]; ring]
    exact hL.mem_add hF β' _
  have hwzero : w ∈ loopEigen V F 0 (-n) :=
    (hL.framed.rootSpace_le_one_or_zero hF hwV).resolve_left
      (exists_mem_one_neg hF hβ (rootSpace_le_of_mem_submodule hv hv0 hv1)) hw
  have hwone : w ∈ loopOne (fun n ↦ V (-n)) (fun n ↦ 1 - F (-n)) n := by
    rwa [loopOne, IsLoopCayley.eigen_dual, sub_self]
  obtain ⟨z, hz, hp⟩ := IsLoopPair.exists_mem_one hF.dual hwone
  have hzw : IsLoopPair V F (-n) z w := by
    have := IsLoopPair.dual_iff.mpr hp
    simpa using this
  have hform : killingForm K g u z = killingForm K g v w := h.form hF hzw
  have hz0 : z ≠ 0 := fun e ↦ hvw (by rw [← hform, e, map_zero])
  obtain ⟨γ, hγ, -⟩ := (hL.dual hF).exists_root hF.dual hw hz hp hz0
  rw [loopOne, IsLoopCayley.eigen_dual, sub_self] at hz
  refine ⟨z, ?_, hz, hwzero, hzw, hform⟩
  have hsum : (α.1 : H → K) + γ.1 = 0 := by
    by_contra hne
    exact hvw (hform ▸ killingForm_apply_eq_zero_of_mem_rootSpace_of_add_ne_zero K g H hu hγ hne)
  have hγα : (γ.1 : H → K) = α'.1 := by
    funext k
    rw [show α'.1 k = -α.1 k from LinearMap.congr_fun hα k]
    exact eq_neg_of_add_eq_zero_right (congrFun hsum k)
  rwa [← hγα]

/-- The partner of a root vector of `one` is zero or a root vector of least level, and then the
root vector has least level too. -/
theorem exists_partner {α : H.root} {j : ℤ} (hj : q α ≤ j) {u : g} (hu : u ∈ rootSpace H α.1) :
    ∃ v, IsLoopPair V F (deg α + N * j) u v ∧ v ∈ loopOne V F (deg α + N * j) ∧
      (v = 0 ∨ j = q α ∧ ∃ β : H.root, v ∈ rootSpace H β.1 ∧
        deg α + N * j = deg β + N * q β ∧
        IsLoopPair V F 0 ((cartanEquivDual H).symm ((rootSystem H).root α) : g)
          ((cartanEquivDual H).symm ((rootSystem H).root β) : g)) := by
  let := (rootSystem H).indexNeg
  obtain ⟨v, hv, hp⟩ := IsLoopPair.exists_mem_one hF (hL.rootSpace_le_one hj hu)
  refine ⟨v, hp, hv, or_iff_not_imp_left.mpr fun hv0 ↦ ⟨hL.eq_level_of_pair hF hj hu hv hp hv0, ?_⟩⟩
  obtain ⟨β, hvβ, hH⟩ := hL.exists_root hF hu hv hp hv0
  refine ⟨β, hvβ, ?_, hH⟩
  obtain ⟨i, hi⟩ := hL.exists_eq_of_mem hF hvβ hv0 hv.1
  suffices i = q β by rw [← this]; exact hi
  have hqi : q β ≤ i := (hL.one_iff β i).mp (hi ▸ rootSpace_le_of_mem_submodule hvβ hv0 hv)
  obtain ⟨w, hw, hvw⟩ := exists_mem_rootSpace_neg_killingForm_eq_one hvβ hv0
  have hw' : w ∈ rootSpace H (-β).1 := by
    rwa [show ((-β).1 : H → K) = -(β.1 : H → K) from
      congrArg DFunLike.coe (BelavinDrinfeldTriple.root_neg β)]
  obtain ⟨z, hz, hz1, -, hzw, hform⟩ := hL.exists_reverse hF (α' := -α) (β' := -β)
    (BelavinDrinfeldTriple.root_neg α) (BelavinDrinfeldTriple.root_neg β) hu hvβ hv hp hw'
    (by rw [hvw]; exact one_ne_zero)
  have hz0 : z ≠ 0 := fun e ↦ one_ne_zero (α := K) (by rw [← hvw, ← hform, e, map_zero])
  set n := deg α + N * j
  have hn : n = -deg (-β) + N * i := by
    rw [hL.deg_neg (BelavinDrinfeldTriple.root_neg β), neg_neg]; exact hi
  have hp' : IsLoopPair (fun n ↦ V (-n)) (fun n ↦ 1 - F (-n)) n w z := by
    simpa using IsLoopPair.dual_iff.mpr hzw
  have hz1' : z ∈ loopOne (fun n ↦ V (-n)) (fun n ↦ 1 - F (-n)) n := by
    rwa [loopOne, IsLoopCayley.eigen_dual, sub_self]
  rw [hn] at hp' hz1'
  have hq := hL.level.neg (BelavinDrinfeldTriple.root_neg β)
  have := (hL.dual hF).eq_level_of_pair hF.dual (by omega) hw' hz1' hp' hz0
  omega

/-- The pair of a sum of least levels is the bracket of the pairs. -/
theorem exists_split {α β γ : H.root}
    (h : (rootSystem H).root γ = (rootSystem H).root α + (rootSystem H).root β)
    (hq : q γ = q α + q β) {δ : H.root} {u v : g} (hu : u ∈ rootSpace H γ.1)
    (hv : v ∈ rootSpace H δ.1) (hv1 : v ∈ loopOne V F (deg γ + N * q γ))
    (hp : IsLoopPair V F (deg γ + N * q γ) u v) (hv0 : v ≠ 0) :
    ∃ α' β' : H.root, (rootSystem H).root δ = (rootSystem H).root α' + (rootSystem H).root β' ∧
      deg α + N * q α = deg α' + N * q α' ∧ deg β + N * q β = deg β' + N * q β' := by
  have hγ : (γ.1 : H → K) = α.1 + β.1 := funext fun k ↦ LinearMap.congr_fun h k
  obtain ⟨a, ha, b, hb, hab⟩ := exists_lie_ne_zero_of_add (H.isNonZero_coe_root α) (β := β.1) hγ
  have hmem : ⁅a, b⁆ ∈ rootSpace H γ.1 := by
    rw [hγ]; exact lie_mem_genWeightSpace_of_mem_genWeightSpace ha hb
  obtain ⟨c, rfl⟩ := exists_smul_eq_of_mem_rootSpace (H.isNonZero_coe_root γ) hmem hab hu
  obtain ⟨x, hx, hx1, hx'⟩ := hL.exists_partner hF le_rfl ha
  obtain ⟨y, hy, hy1, hy'⟩ := hL.exists_partner hF le_rfl hb
  have hdeg : deg α + N * q α + (deg β + N * q β) = deg γ + N * q γ := by
    rw [hL.deg_add h, hq]; ring
  have hxy := (hx.lie hF hy).smul c
  have hxy1 : c • ⁅x, y⁆ ∈ loopOne V F (deg γ + N * q γ) := by
    rw [← hdeg]
    exact Submodule.smul_mem _ c (hF.lie_mem_one (IsLoopCayley.one_le_upper _ hx1) hy1)
  rw [hdeg] at hxy
  have heq : v = c • ⁅x, y⁆ := IsLoopPair.unique hv1 hxy1 hp hxy
  rcases hx' with hx0 | ⟨-, α', hxα, hα, -⟩
  · exact absurd (by rw [heq, hx0, zero_lie, smul_zero]) hv0
  rcases hy' with hy0 | ⟨-, β', hyβ, hβ, -⟩
  · exact absurd (by rw [heq, hy0, lie_zero, smul_zero]) hv0
  refine ⟨α', β', LinearMap.ext fun k ↦ ?_, hα, hβ⟩
  by_contra hne
  have hne' : (δ.1 : H → K) ≠ α'.1 + β'.1 := fun e ↦ hne (congrFun e k)
  refine hv0 ?_
  have hdisj := LieModule.disjoint_genWeightSpace K H g hne'
  have hmem' : v ∈ rootSpace H δ.1 ⊓ rootSpace H ((α'.1 : H → K) + β'.1) :=
    ⟨hv, heq ▸ Submodule.smul_mem _ c (lie_mem_genWeightSpace_of_mem_genWeightSpace hxα hyβ)⟩
  rw [disjoint_iff.mp hdisj] at hmem'
  exact hmem'

end IsLevelFrame

end LieAlgebra.BelavinDrinfeld

end
