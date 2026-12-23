import Canon.Lemmas.Lie.TrigonometricRMatrix.AffineRoots
import Canon.Lemmas.Lie.TrigonometricRMatrix.LoopLines
import Canon.Lemmas.Lie.TrigonometricRMatrix.Series.Projection

/-!
# The levels of the root lines of a framed family

In a framed family each root `β` has a degree `deg β`, additive in `β`, and a level `q β`: the
line of `β` in the degree `deg β + j N` lies in `one` for `q β ≤ j` and in the eigenspace of `0`
otherwise. The levels form a positive system of affine roots, so an automorphism carries the
family to one in which they are those of the standard system.

## Main definitions

* `LieAlgebra.BelavinDrinfeld.IsLevelFrame`: degrees and levels of a framed family.

## Main results

* `LieAlgebra.BelavinDrinfeld.IsFramedBy.exists_isLevelFrame`: existence.
* `LieAlgebra.BelavinDrinfeld.IsLevelFrame.exists_standard`: the standard levels.
-/

noncomputable section

open Module Module.End LieModule
open LieAlgebra.IsKilling

namespace LieAlgebra.BelavinDrinfeld

variable {K g : Type*} [Field K] [CharZero K] [IsAlgClosed K] [LieRing g] [LieAlgebra K g]
  [FiniteDimensional K g] [IsKilling K g] {H : LieSubalgebra K g} [H.IsCartanSubalgebra]
  {N : ℕ} {V : ℤ → Submodule K g} {F : ℤ → Module.End K g}

variable (H N V F) in
/-- Degrees and levels of the root lines of a framed family. -/
structure IsLevelFrame (deg q : H.root → ℤ) : Prop where
  framed : IsFramedBy H V F
  exists_eq : ∃ a : H, ∀ β : H.root, (deg β : K) = β.1 a
  mem : ∀ β : H.root, (rootSpace H β.1).toSubmodule ≤ V (deg β)
  one_iff : ∀ (β : H.root) (j : ℤ),
    (rootSpace H β.1).toSubmodule ≤ loopOne V F (deg β + N * j) ↔ q β ≤ j
  level : IsLevelFunction q

namespace IsFramedBy

omit [CharZero K] in
/-- A root space lies in one degree. -/
theorem exists_mem_degree (hH : IsFramedBy H V F) (hF : IsLoopCayley (killingForm K g) N V F)
    [CharZero K] (β : H.root) : ∃ r : ℤ, (rootSpace H β.1).toSubmodule ≤ V r := by
  have hnd := killingForm_nondegenerate K g
  obtain ⟨x, hx, hx0⟩ := β.1.exists_ne_zero
  obtain ⟨j, -, hj⟩ : ∃ j ∈ Finset.range N, gradingProj N V (j : ℕ) x ≠ 0 := by
    by_contra! h
    refine hx0 ?_
    have := LinearMap.congr_fun (hF.grading.sum_gradingProj hnd) x
    rw [LinearMap.sum_apply, Finset.sum_eq_zero h] at this
    exact this.symm
  refine ⟨(j : ℕ), rootSpace_le_of_mem_submodule (x := gradingProj N V (j : ℕ) x)
    (weightSpace_le_genWeightSpace g _ ?_) hj (gradingProj_mem N V _ x)⟩
  rw [mem_weightSpace]
  intro h
  have := hF.grading.gradingProj_lie hnd (i := (j : ℕ)) (hH.le_zero h.2) x
  rw [sub_zero] at this
  change ⁅(h : g), gradingProj N V (j : ℕ) x⁆ = _
  rw [← this, show ⁅(h : g), x⁆ = β.1 h • x from lie_eq_smul_of_mem_rootSpace hx h, map_smul]

/-- The degrees can be chosen additively. -/
theorem exists_degree (hH : IsFramedBy H V F) (hF : IsLoopCayley (killingForm K g) N V F)
    (base : (rootSystem H).Base) :
    ∃ deg : H.root → ℤ, (∃ a : H, ∀ β : H.root, (deg β : K) = β.1 a) ∧
      ∀ β : H.root, (rootSpace H β.1).toSubmodule ≤ V (deg β) := by
  classical
  choose r hr using hH.exists_mem_degree hF
  set a : H := (Module.evalEquiv K H).symm
    (base.toWeightBasis.constr K fun i : base.support ↦ (r i.1 : K))
  have ha : ∀ i : base.support, i.1.1 a = (r i.1 : K) := fun i ↦ by
    have h1 := Module.apply_evalEquiv_symm_apply K H (i.1.1 : Dual K H)
      (base.toWeightBasis.constr K fun i : base.support ↦ (r i.1 : K))
    rw [show (base.toWeightBasis.constr K fun i : base.support ↦ (r i.1 : K))
      (i.1.1 : Dual K H) = (r i.1 : K) by
        rw [show (i.1.1 : Dual K H) = base.toWeightBasis i by
          rw [RootPairing.Base.toWeightBasis_apply]; rfl, Basis.constr_basis]] at h1
    exact h1
  suffices ∀ β : H.root, ∃ n : ℤ, (n : K) = β.1 a ∧ (rootSpace H β.1).toSubmodule ≤ V n by
    choose deg h1 h2 using this
    exact ⟨deg, ⟨a, h1⟩, h2⟩
  intro β
  induction β using base.induction_add with
  | h₀ i ih =>
    obtain ⟨n, hn, hle⟩ := ih
    let := (rootSystem H).indexNeg
    rw [← RootPairing.indexNeg_neg]
    have hcoe : ((-i).1 : H → K) = -(i.1 : H → K) :=
      congrArg DFunLike.coe (BelavinDrinfeldTriple.root_neg i)
    refine ⟨-n, by rw [Int.cast_neg, hn, congrFun hcoe a]; rfl, ?_⟩
    obtain ⟨x, hx, hx0⟩ := i.1.exists_ne_zero
    obtain ⟨y, hy, hxy⟩ := exists_mem_rootSpace_neg_killingForm_eq_one hx hx0
    rw [← hcoe] at hy
    refine (hr (-i)).trans_eq (hF.grading.eq_of_dvd ?_)
    rw [sub_neg_eq_add, add_comm]
    by_contra hd
    have := hF.grading.form_eq_zero hd (hle hx) (hr (-i) hy)
    rw [hxy] at this
    exact one_ne_zero this
  | h₁ i hi => exact ⟨r i, (ha ⟨i, hi⟩).symm, hr i⟩
  | h₂ i j k hk ih hj =>
    obtain ⟨n, hn, hle⟩ := ih
    have hk' : (k.1 : H → K) = i.1 + j.1 := funext fun h ↦ by
      simpa using LinearMap.congr_fun hk h
    refine ⟨n + r j, ?_, ?_⟩
    · rw [Int.cast_add, hn, congrFun hk' a, Pi.add_apply, ha ⟨j, hj⟩]
    · obtain ⟨u, hu, v, hv, huv⟩ :=
        exists_lie_ne_zero_of_add (H.isNonZero_coe_root i) (β := j.1) hk'
      refine rootSpace_le_of_mem_submodule ?_ huv (hF.grading.lie_mem (hle hu) (hr j hv))
      rw [hk']
      exact lie_mem_genWeightSpace_of_mem_genWeightSpace hu hv

/-- An element of the Cartan subalgebra in `upper` of negative degree is zero. -/
theorem eq_zero_of_mem_upper (hH : IsFramedBy H V F) (hF : IsLoopCayley (killingForm K g) N V F)
    {n : ℤ} (hn : n < 0) {t : H} (ht : (t : g) ∈ loopUpper V F n) : t = 0 := by
  obtain ⟨D, hD⟩ := hF.upper_eq_zero_of_lt
  obtain ⟨D', hD'⟩ := hF.eventually_mem
  suffices h : ∀ χ : Weight K H g, χ t = 0 by
    have : t ∈ ⨅ χ : Weight K H g, χ.ker := (Submodule.mem_iInf _).mpr fun χ ↦ h χ
    rwa [iInf_ker_weight_eq_bot, Submodule.mem_bot] at this
  intro χ
  by_cases hχ : χ.IsZero
  · exact congrFun hχ t
  let β : H.root := ⟨χ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hχ⟩⟩
  obtain ⟨r, hr⟩ := hH.exists_mem_degree hF β
  obtain ⟨e, he, he0⟩ := β.1.exists_ne_zero
  set d := r + N * ((D' : ℤ) + |r| + 1)
  have hN : (0 : ℤ) < N := by have := hF.grading.ne_zero; omega
  have hd : (D' : ℤ) < d := by
    have : (1 : ℤ) * ((D' : ℤ) + |r| + 1) ≤ N * ((D' : ℤ) + |r| + 1) :=
      mul_le_mul_of_nonneg_right (by omega) (by positivity)
    have := neg_abs_le r
    omega
  have hed : e ∈ loopUpper V F d := by
    refine IsLoopCayley.one_le_upper d ((hD' d e ?_).1 hd)
    rw [hF.grading.eq_of_dvd (n := r) (by simp [d])]
    exact hr he
  have hk : ∀ k : ℕ, (χ t) ^ k • e ∈ loopUpper V F (d + n * k) := by
    intro k
    induction k with
    | zero => simpa using hed
    | succ k ih =>
      have h1 := hF.lie_mem_upper ht ih
      rw [show ⁅(t : g), (χ t) ^ k • e⁆ = (χ t) ^ (k + 1) • e by
        rw [lie_smul, show ⁅(t : g), e⁆ = χ t • e from lie_eq_smul_of_mem_rootSpace he t,
          smul_smul, pow_succ]] at h1
      push_cast
      rwa [show d + n * ((k : ℤ) + 1) = n + (d + n * k) by ring]
  set k : ℕ := D + d.natAbs + 1
  have hz := hD _ _ (show d + n * k < -(D : ℤ) by
    have h1 : n * k ≤ -1 * (k : ℤ) := mul_le_mul_of_nonneg_right (by omega) (by positivity)
    omega) (hk k)
  exact pow_eq_zero_iff (by omega) |>.mp ((smul_eq_zero.mp hz).resolve_right he0)

/-- The Cartan subalgebra lies in `one` in positive degrees divisible by the period. -/
theorem mem_one_of_pos (hH : IsFramedBy H V F) (hF : IsLoopCayley (killingForm K g) N V F)
    {n : ℤ} (hd : (N : ℤ) ∣ n) (hn : 0 < n) (t : H) : (t : g) ∈ loopOne V F n := by
  refine hF.mem_one_of_orthogonal (killingForm_nondegenerate K g)
    (by rw [hF.grading.eq_of_dvd (n := 0) (by simpa using hd)]; exact hH.le_zero t.2) fun u hu ↦ ?_
  have hsup := mem_iSup_inf_rootSpace (hH.lie_upper · · (-n)) hu
  clear hu
  induction hsup using Submodule.iSup_induction' with
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
  | mem χ v hv =>
    by_contra hne
    have ht : (t : g) ∈ rootSpace H (0 : H → K) := by rw [rootSpace_zero_eq]; exact t.2
    obtain rfl : χ = 0 := by
      by_contra hχ
      exact hne (killingForm_apply_eq_zero_of_mem_rootSpace_of_add_ne_zero K g H ht hv.2
        (by simpa using hχ))
    have hvH : v ∈ H.toLieSubmodule := by simpa [rootSpace_zero_eq] using hv.2
    have := hH.eq_zero_of_mem_upper hF (n := -n) (by omega) (t := ⟨v, hvH⟩) hv.1
    exact hne (by rw [show v = 0 from congrArg Subtype.val this, map_zero])

/-- Existence of the degrees and levels. -/
theorem exists_isLevelFrame (hH : IsFramedBy H V F) (hF : IsLoopCayley (killingForm K g) N V F)
    (base : (rootSystem H).Base) : ∃ deg q : H.root → ℤ, IsLevelFrame H N V F deg q := by
  classical
  obtain ⟨deg, ⟨a, ha⟩, hmem⟩ := hH.exists_degree hF base
  have hN : (0 : ℤ) < N := by have := hF.grading.ne_zero; omega
  have hmemj : ∀ β j, (rootSpace H β.1).toSubmodule ≤ V (deg β + N * j) := fun β j ↦ by
    rw [hF.grading.add_mul_period]; exact hmem β
  have hor := fun β j ↦ hH.rootSpace_le_one_or_zero hF (hmemj β j)
  have hnot : ∀ (β : H.root) n, (rootSpace H β.1).toSubmodule ≤ loopOne V F n →
      ¬(rootSpace H β.1).toSubmodule ≤ loopEigen V F 0 n := fun β n h h' ↦ by
    obtain ⟨x, hx, hx0⟩ := β.1.exists_ne_zero
    exact hx0 (IsLoopCayley.one_inf_zero n (h hx) (h' hx))
  have hmono : ∀ β j, (rootSpace H β.1).toSubmodule ≤ loopOne V F (deg β + N * j) →
      (rootSpace H β.1).toSubmodule ≤ loopOne V F (deg β + N * (j + 1)) := by
    intro β j h
    obtain ⟨x, hx, hx0⟩ := β.1.exists_ne_zero
    have h1 := hF.lie_mem_one (IsLoopCayley.one_le_upper _
      (hH.mem_one_of_pos hF (dvd_refl (N : ℤ)) hN (coroot β.1))) (h hx)
    rw [show ⁅(coroot β.1 : g), x⁆ = β.1 (coroot β.1) • x from
      lie_eq_smul_of_mem_rootSpace hx _, root_apply_coroot (H.isNonZero_coe_root β),
      show (N : ℤ) + (deg β + N * j) = deg β + N * (j + 1) by ring] at h1
    exact rootSpace_le_of_mem_submodule (Submodule.smul_mem _ _ hx)
      (by simpa using smul_ne_zero (two_ne_zero (α := K)) hx0) h1
  obtain ⟨D, hD⟩ := hF.eventually_mem
  have hq : ∀ β, ∃ q : ℤ, (rootSpace H β.1).toSubmodule ≤ loopOne V F (deg β + N * q) ∧
      ∀ j, (rootSpace H β.1).toSubmodule ≤ loopOne V F (deg β + N * j) → q ≤ j := by
    intro β
    obtain ⟨x, hx, hx0⟩ := β.1.exists_ne_zero
    refine Int.exists_least_of_bdd ⟨-((D : ℤ) + |deg β| + 1), fun j hj ↦ ?_⟩
      ⟨(D : ℤ) + |deg β| + 1, fun y hy ↦ (hD _ _ (hmemj β _ hy)).1 ?_⟩
    · by_contra hlt
      push Not at hlt
      refine hnot β _ hj fun y hy ↦ (hD _ _ (hmemj β j hy)).2 ?_
      have h1 : (N : ℤ) * j ≤ 1 * j := mul_le_mul_of_nonpos_right (by omega) (by
        have := abs_nonneg (deg β); omega)
      have := le_abs_self (deg β)
      omega
    · have h1 : (1 : ℤ) * ((D : ℤ) + |deg β| + 1) ≤ N * ((D : ℤ) + |deg β| + 1) :=
        mul_le_mul_of_nonneg_right (by omega) (by positivity)
      have := neg_abs_le (deg β)
      omega
  choose q hq1 hq2 using hq
  have hiff : ∀ β j, (rootSpace H β.1).toSubmodule ≤ loopOne V F (deg β + N * j) ↔ q β ≤ j := by
    refine fun β j ↦ ⟨hq2 β j, fun h ↦ ?_⟩
    induction j, h using Int.leInduction with
    | base => exact hq1 β
    | succ j _ ih => exact hmono β j ih
  refine ⟨deg, q, hH, ⟨a, ha⟩, hmem, hiff, ⟨fun {α β} h ↦ ?_, fun {α β γ} h ↦ ?_⟩⟩
  · have hβd : deg β = -deg α := Int.cast_injective (α := K) (by
      push_cast; rw [ha, ha]; exact LinearMap.congr_fun h a)
    have key : ∀ j, q β ≤ j ↔ ¬q α ≤ -j := by
      intro j
      rw [← hiff, ← hiff]
      have hdeg : deg α + N * -j = -(deg β + N * j) := by rw [hβd]; ring
      obtain ⟨x, hx, hx0⟩ := β.1.exists_ne_zero
      obtain ⟨y, hy, hxy⟩ := exists_mem_rootSpace_neg_killingForm_eq_one hx hx0
      have hy' : y ∈ rootSpace H α.1 := by
        rwa [show (α.1 : H → K) = -(β.1 : H → K) from funext fun k ↦ by
          have := LinearMap.congr_fun h k
          simp only [rootSystem_root_apply, LinearMap.neg_apply, Weight.toLinear_apply] at this
          simp [this]]
      constructor
      · intro h1 h2
        rw [hdeg] at h2
        have := hF.form_one_upper (h1 hx) (IsLoopCayley.one_le_upper _ (h2 hy'))
        exact one_ne_zero (hxy.symm.trans this)
      · intro h2
        refine ((hor β j).resolve_right fun h1 ↦ ?_)
        have h3 := (hor α (-j)).resolve_left h2
        rw [hdeg] at h3
        have := hF.form_eq_zero_of_add_ne_one (a := 0) (b := 0) (by simp) (h1 hx) (h3 hy')
        exact one_ne_zero (hxy.symm.trans this)
    have h1 := key (q β)
    have h2 := key (q β - 1)
    simp only [le_refl, true_iff] at h1
    omega
  · have hγd : deg γ = deg α + deg β := Int.cast_injective (α := K) (by
      push_cast; rw [ha, ha, ha]; exact LinearMap.congr_fun h a)
    refine hq2 γ _ ?_
    have hγ' : (γ.1 : H → K) = α.1 + β.1 := funext fun k ↦ by
      simpa using LinearMap.congr_fun h k
    obtain ⟨u, hu, v, hv, huv⟩ :=
      exists_lie_ne_zero_of_add (H.isNonZero_coe_root α) (β := β.1) hγ'
    refine rootSpace_le_of_mem_submodule ?_ huv ?_
    · rw [hγ']; exact lie_mem_genWeightSpace_of_mem_genWeightSpace hu hv
    · rw [show deg γ + N * (q α + q β) = deg α + N * q α + (deg β + N * q β) by
        rw [hγd]; ring]
      exact hF.lie_mem_one (IsLoopCayley.one_le_upper _ (hq1 α hu)) (hq1 β hv)

end IsFramedBy

namespace IsLevelFrame

variable {deg q : H.root → ℤ}

theorem mem_add (hL : IsLevelFrame H N V F deg q) (hF : IsLoopCayley (killingForm K g) N V F)
    (β : H.root) (j : ℤ) : (rootSpace H β.1).toSubmodule ≤ V (deg β + N * j) := by
  rw [hF.grading.add_mul_period]
  exact hL.mem β

theorem zero_iff (hL : IsLevelFrame H N V F deg q) (hF : IsLoopCayley (killingForm K g) N V F)
    (β : H.root) (j : ℤ) :
    (rootSpace H β.1).toSubmodule ≤ loopEigen V F 0 (deg β + N * j) ↔ j < q β := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra hle
    obtain ⟨x, hx, hx0⟩ := β.1.exists_ne_zero
    exact hx0 (IsLoopCayley.one_inf_zero _ ((hL.one_iff β j).mpr (by omega) hx) (h hx))
  · refine (hL.framed.rootSpace_le_one_or_zero hF (hL.mem_add hF β j)).resolve_left fun h1 ↦ ?_
    have := (hL.one_iff β j).mp h1
    omega

/-- The degrees of a line are those congruent to its degree. -/
theorem exists_eq_of_mem (hL : IsLevelFrame H N V F deg q)
    (hF : IsLoopCayley (killingForm K g) N V F) {β : H.root} {n : ℤ} {x : g}
    (hx : x ∈ rootSpace H β.1) (hx0 : x ≠ 0) (hn : x ∈ V n) : ∃ j, n = deg β + N * j := by
  have h := hF.grading.gradingProj_apply (killingForm_nondegenerate K g) (n := n) (hL.mem β hx)
  rw [hF.grading.gradingProj_apply_self (killingForm_nondegenerate K g) hn] at h
  obtain ⟨c, hc⟩ : (N : ℤ) ∣ deg β - n := by
    by_contra hd
    rw [if_neg hd] at h
    exact hx0 h
  exact ⟨-c, by linarith⟩

/-- The degrees and levels of the reversed family. -/
theorem dual (hL : IsLevelFrame H N V F deg q) (hF : IsLoopCayley (killingForm K g) N V F) :
    IsLevelFrame H N (fun n ↦ V (-n)) (fun n ↦ 1 - F (-n)) (fun β ↦ -deg β)
      (fun β ↦ 1 - q β) where
  framed := hL.framed.dual
  exists_eq := by
    obtain ⟨a, ha⟩ := hL.exists_eq
    exact ⟨-a, fun β ↦ by simp [ha]⟩
  mem β := by simpa using hL.mem β
  one_iff β j := by
    rw [loopOne, IsLoopCayley.eigen_dual, sub_self,
      show -(-deg β + N * j) = deg β + N * -j by ring, hL.zero_iff hF]
    omega
  level :=
    { neg := fun {α β} h ↦ by have := hL.level.neg h; omega
      add := fun {α β γ} h ↦ by
        let := (rootSystem H).indexNeg
        have h1 := hL.level.add (α := -α) (β := -β) (γ := -γ) (by
          rw [BelavinDrinfeldTriple.root_neg, BelavinDrinfeldTriple.root_neg,
            BelavinDrinfeldTriple.root_neg, h, neg_add])
        have h2 := hL.level.neg (BelavinDrinfeldTriple.root_neg α)
        have h3 := hL.level.neg (BelavinDrinfeldTriple.root_neg β)
        have h4 := hL.level.neg (BelavinDrinfeldTriple.root_neg γ)
        omega }

/-- An automorphism carries the levels to those of the standard system. -/
theorem exists_standard [IsSimple K g] (hL : IsLevelFrame H N V F deg q)
    (hF : IsLoopCayley (killingForm K g) N V F) {base : (rootSystem H).Base} {θ : H.root}
    (hθ : ∀ β : H.root, base.height β ≤ base.height θ) :
    ∃ (φ : g ≃ₗ⁅K⁆ g) (deg' : H.root → ℤ),
      IsLevelFrame H N (mapGrading φ V) (conjFamily φ F) deg' (startLevel base) := by
  classical
  obtain ⟨φ, e, t, hφ, hβ⟩ := exists_standard_level hθ hL.level
  obtain ⟨a, ha⟩ := hL.exists_eq
  choose σ hσ hqσ using hβ
  have hσinj : Function.Injective σ := fun α β h ↦ by
    refine Subtype.ext (DFunLike.coe_injective (funext fun x ↦ ?_))
    rw [← hσ α x, ← hσ β x, h]
  let σ' : H.root ≃ H.root := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσinj)
  let deg' : H.root → ℤ := fun β' ↦
    deg (σ'.symm β') + N * (q (σ'.symm β') - startLevel base β')
  have hdeg' : ∀ β, deg' (σ β) = deg β + N * (q β - startLevel base (σ β)) := fun β ↦ by
    simp only [deg']
    rw [show σ β = σ' β from rfl, Equiv.symm_apply_apply]
  have hφ' : ∀ k ∈ H, φ.symm k ∈ H := fun k hk ↦ by
    have : φ.symm k = (e.symm ⟨k, hk⟩ : g) := by
      refine φ.injective ?_
      change φ (φ.symm k) = φ (e.symm ⟨k, hk⟩ : g)
      rw [φ.apply_symm_apply, hφ, e.apply_symm_apply]
    rw [this]
    exact (e.symm ⟨k, hk⟩).2
  have hspace : ∀ β, ∀ x ∈ rootSpace H β.1, φ x ∈ rootSpace H (σ β).1 := fun β x hx ↦ by
    refine weightSpace_le_genWeightSpace g _ ?_
    rw [mem_weightSpace]
    intro k
    have hk : φ (e.symm k : g) = k := by rw [hφ, e.apply_symm_apply]
    change ⁅(k : g), φ x⁆ = (σ β).1 k • φ x
    conv_lhs => rw [← hk, ← LieEquiv.map_lie,
      show ⁅(e.symm k : g), x⁆ = β.1 (e.symm k) • x from lie_eq_smul_of_mem_rootSpace hx _,
      map_smul, ← hσ β, e.apply_symm_apply]
  have hline : ∀ β, ∀ y ∈ rootSpace H (σ β).1, φ.symm y ∈ rootSpace H β.1 := fun β y hy ↦ by
    obtain ⟨x, hx, hx0⟩ := β.1.exists_ne_zero
    obtain ⟨c, rfl⟩ := exists_smul_eq_of_mem_rootSpace (H.isNonZero_coe_root (σ β))
      (hspace β x hx) (by simpa using hx0) hy
    rw [map_smul, φ.symm_apply_apply]
    exact Submodule.smul_mem _ c hx
  have hlek : ∀ (β : H.root) (W : Submodule K g),
      (rootSpace H (σ β).1).toSubmodule ≤ W.map φ.toLinearEquiv.toLinearMap ↔
        (rootSpace H β.1).toSubmodule ≤ W := fun β W ↦ by
    constructor
    · intro h x hx
      obtain ⟨z, hz, hzx⟩ := h (hspace β x hx)
      rwa [show x = z from φ.injective hzx.symm]
    · intro h y hy
      exact ⟨φ.symm y, h (hline β y hy), φ.apply_symm_apply y⟩
  refine ⟨φ, deg', ?_, ⟨e (a + N • t), fun β' ↦ ?_⟩, fun β' ↦ ?_, fun β' j ↦ ?_, ?_⟩
  · have hf := hL.framed
    refine ⟨fun k hk ↦ mem_mapGrading.mpr (hf.le_zero (hφ' k hk)), fun k hk n y hy ↦ ?_,
      fun k hk n y hy ↦ ?_, fun k hk n y hy ↦ ?_, fun k hk n y hy ↦ ?_⟩
    · rw [mem_loopUpper_map, LieEquiv.map_lie] at *
      exact hf.lie_upper _ (hφ' k hk) n _ hy
    · rw [mem_loopOne_map, LieEquiv.map_lie] at *
      exact hf.lie_one _ (hφ' k hk) n _ hy
    all_goals rw [show (fun n ↦ 1 - conjFamily φ F (-n)) = conjFamily φ (fun n ↦ 1 - F (-n)) from
      funext fun n ↦ LinearMap.ext fun z ↦ by simp [conjFamily_apply]] at *
    · change ⁅k, y⁆ ∈ loopUpper (mapGrading φ fun n ↦ V (-n)) _ n
      change y ∈ loopUpper (mapGrading φ fun n ↦ V (-n)) _ n at hy
      rw [mem_loopUpper_map, LieEquiv.map_lie] at *
      exact hf.lie_upper_dual _ (hφ' k hk) n _ hy
    · change ⁅k, y⁆ ∈ loopOne (mapGrading φ fun n ↦ V (-n)) _ n
      change y ∈ loopOne (mapGrading φ fun n ↦ V (-n)) _ n at hy
      rw [mem_loopOne_map, LieEquiv.map_lie] at *
      exact hf.lie_one_dual _ (hφ' k hk) n _ hy
  · obtain ⟨β, rfl⟩ : ∃ β, σ β = β' := ⟨σ'.symm β', σ'.apply_symm_apply β'⟩
    rw [hdeg', hσ, map_add, ← Nat.cast_smul_eq_nsmul K, map_smul, ← ha, ← hqσ, smul_eq_mul]
    push_cast
    ring
  · obtain ⟨β, rfl⟩ : ∃ β, σ β = β' := ⟨σ'.symm β', σ'.apply_symm_apply β'⟩
    rw [mapGrading, hlek, hdeg']
    exact hL.mem_add hF β _
  · obtain ⟨β, rfl⟩ : ∃ β, σ β = β' := ⟨σ'.symm β', σ'.apply_symm_apply β'⟩
    rw [hdeg', show deg β + N * (q β - startLevel base (σ β)) + N * j =
      deg β + N * (q β - startLevel base (σ β) + j) by ring]
    have hmap : loopOne (mapGrading φ V) (conjFamily φ F)
        (deg β + N * (q β - startLevel base (σ β) + j)) =
        (loopOne V F (deg β + N * (q β - startLevel base (σ β) + j))).map
          φ.toLinearEquiv.toLinearMap := by
      ext y
      rw [mem_loopOne_map, Submodule.mem_map_equiv]
      rfl
    rw [hmap, hlek, hL.one_iff]
    omega
  · refine ⟨fun {α β} h ↦ startLevel_neg base h, fun {α β γ} h ↦ ?_⟩
    by_cases hα : base.IsPos α <;> by_cases hβ' : base.IsPos β <;>
      simp only [startLevel, hα, hβ', if_true, if_false]
    · simp [hα.add hβ' h]
    all_goals split <;> omega

end IsLevelFrame

end LieAlgebra.BelavinDrinfeld

end
