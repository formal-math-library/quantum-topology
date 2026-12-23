/-
The difference equation for continuous functions on the `ℓ`-adic integers.
-/
import Canon.FurtherNotions.GeometricCanonicalBasis.AdicSheaf
import Mathlib.NumberTheory.Padics.MahlerBasis

/-!
# The difference equation

Every continuous function `f` on the `ℓ`-adic integers is a difference `F (z + 1) - F z`, by
Mahler's theorem, and `F` is unique up to a constant.  So `F` depends continuously on `f`, and the
equation can be solved for families of functions over any space.

## Main results

* `ComparisonTheorems.GeometricCanonicalBasis.exists_sub_eq`: the difference equation for functions with
  values in an algebraic closure of `ℚ_ℓ`.
* `ComparisonTheorems.GeometricCanonicalBasis.eq_of_forall_add_one`: its solutions are unique up to a
  function of the parameter.
-/

open Topology Filter PadicInt
open scoped fwdDiff

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {ℓ : ℕ} [Fact ℓ.Prime]

/-- A continuous function on the `ℓ`-adic integers that is small at `0` and changes little from each
`z` to `z + 1` is small. -/
theorem norm_le_of_forall_norm_add_one_sub_le {E : Type*} [NormedAddCommGroup E]
    [IsUltrametricDist E] {G : ℤ_[ℓ] → E} (hG : Continuous G) {C : ℝ} (h₀ : ‖G 0‖ ≤ C)
    (h : ∀ z, ‖G (z + 1) - G z‖ ≤ C) (z : ℤ_[ℓ]) : ‖G z‖ ≤ C := by
  refine denseRange_natCast.induction_on (p := fun z => ‖G z‖ ≤ C) z
    (isClosed_le hG.norm continuous_const) fun n => ?_
  induction n with
  | zero => simpa using h₀
  | succ n ih =>
    rw [Nat.cast_succ, ← sub_add_cancel (G (n + 1)) (G n)]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h n) ih)

/-- A continuous function on the `ℓ`-adic integers with values in a complete space is a
difference. -/
theorem exists_add_one_sub_eq {E : Type*} [NormedAddCommGroup E] [IsUltrametricDist E]
    [CompleteSpace E] [Module ℤ_[ℓ] E] [IsBoundedSMul ℤ_[ℓ] E] (f : C(ℤ_[ℓ], E)) :
    ∃ F : C(ℤ_[ℓ], E), F 0 = 0 ∧ ∀ z, F (z + 1) - F z = f z := by
  let a : ℕ → E := fun n => n.casesOn 0 fun n => Δ_[1]^[n] f 0
  have ha : Tendsto a atTop (𝓝 0) := (tendsto_add_atTop_iff_nat 1).1 (fwdDiff_tendsto_zero f)
  let F : C(ℤ_[ℓ], E) := mahlerSeries a
  have hF : ∀ n, Δ_[1]^[n] F (0 : ℤ_[ℓ]) = a n := fwdDiff_mahlerSeries ha
  refine ⟨F, hF 0, fun z => ?_⟩
  let D : C(ℤ_[ℓ], E) := F.comp (.addRight 1) - F
  have hD : D = f := (mahlerEquiv E).injective (ZeroAtInftyContinuousMap.ext fun n => hF (n + 1))
  exact congrArg (fun g : C(ℤ_[ℓ], E) => g z) hD

/-- The difference equation for functions with values in a finite extension of `ℚ_ℓ`. -/
theorem exists_add_one_sub_eq_of_mem (E : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ))
    [FiniteDimensional ℚ_[ℓ] E] {f : C(ℤ_[ℓ], PadicAlgCl ℓ)} (hf : ∀ z, f z ∈ E) :
    ∃ F : C(ℤ_[ℓ], PadicAlgCl ℓ), F 0 = 0 ∧ (∀ z, F (z + 1) - F z = f z) ∧ ∀ z, F z ∈ E := by
  have : CompleteSpace E := FiniteDimensional.complete ℚ_[ℓ] E
  have : IsBoundedSMul ℤ_[ℓ] E := .of_norm_smul_le fun a x => by
    rw [← algebraMap_smul ℚ_[ℓ] a x]
    exact norm_smul_le _ _
  obtain ⟨F, h₀, hF⟩ := exists_add_one_sub_eq
    (⟨fun z => ⟨f z, hf z⟩, f.continuous.subtype_mk _⟩ : C(ℤ_[ℓ], E))
  exact ⟨⟨fun z => F z, continuous_subtype_val.comp F.continuous⟩, congrArg Subtype.val h₀,
    fun z => congrArg Subtype.val (hF z), fun z => (F z).2⟩

/-- **The difference equation.**  A continuous function of a parameter and of an `ℓ`-adic integer,
near every point with values in a finite extension of `ℚ_ℓ`, is the difference of such a function in
the second variable. -/
theorem exists_sub_eq {S : Type*} [TopologicalSpace S] {f : C(S × ℤ_[ℓ], PadicAlgCl ℓ)}
    (hf : f ∈ adicFunctions ℓ (S × ℤ_[ℓ])) :
    ∃ F ∈ adicFunctions ℓ (S × ℤ_[ℓ]), ∀ s z, F (s, z + 1) - F (s, z) = f (s, z) := by
  -- near a value of the parameter all values lie in one finite extension
  have hE : ∀ s, ∃ E : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ), FiniteDimensional ℚ_[ℓ] E ∧
      ∀ᶠ t in 𝓝 s, ∀ z, f (t, z) ∈ E := fun s => by
    choose E hE h using fun z => hf (s, z)
    simp only [nhds_prod_eq, eventually_prod_iff] at h
    choose U hU V hV h using h
    obtain ⟨c, -, hc⟩ := isCompact_univ.elim_nhds_subcover (fun z => {y | V z y}) fun z _ => hV z
    refine ⟨⨆ z ∈ c, E z, IntermediateField.finiteDimensional_iSup_of_finset,
      ((eventually_all_finset c).2 fun z _ => hU z).mono fun t ht y => ?_⟩
    obtain ⟨z, hz, hy⟩ := Set.mem_iUnion₂.1 (hc (Set.mem_univ y))
    exact le_iSup₂ (f := fun z (_ : z ∈ c) => E z) z hz (h z (ht z hz) hy)
  choose E hE hEf using hE
  choose F h₀ hF hFE using fun s => exists_add_one_sub_eq_of_mem (E s) (f := f.curry s)
    (hEf s).self_of_nhds
  -- the solutions depend continuously on the parameter
  have hdist : ∀ s t, dist (F s) (F t) ≤ dist (f.curry s) (f.curry t) := fun s t =>
    (ContinuousMap.dist_le dist_nonneg).2 fun z => by
      rw [dist_eq_norm]
      refine norm_le_of_forall_norm_add_one_sub_le (G := fun z => F s z - F t z) (by fun_prop)
        (by simp [h₀]) (fun z => ?_) z
      rw [sub_sub_sub_comm, hF, hF, ← dist_eq_norm]
      exact ContinuousMap.dist_apply_le_dist z
  have hcont : Continuous F := continuous_iff_continuousAt.2 fun s =>
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun t => hdist t s)
      (tendsto_iff_dist_tendsto_zero.1 (f.curry.continuous.tendsto s)))
  refine ⟨ContinuousMap.uncurry ⟨F, hcont⟩, fun p => ⟨E p.1, hE p.1, ?_⟩, hF⟩
  refine (continuous_fst.tendsto p).eventually (hEf p.1) |>.mono fun q hq => ?_
  obtain ⟨F', h₀', hF', hE'⟩ := exists_add_one_sub_eq_of_mem (E p.1) (f := f.curry q.1) hq
  have h : F q.1 q.2 - F' q.2 = 0 := norm_le_zero_iff.1 (norm_le_of_forall_norm_add_one_sub_le
    (G := fun z => F q.1 z - F' z) (by fun_prop) (by simp [h₀, h₀'])
    (fun z => by rw [sub_sub_sub_comm, hF, hF', sub_self, norm_zero]) q.2)
  exact (sub_eq_zero.1 h).symm ▸ hE' q.2

/-- A continuous function of a parameter and of an `ℓ`-adic integer that does not change from `z` to
`z + 1` depends on the parameter alone. -/
theorem eq_of_forall_add_one {S : Type*} [TopologicalSpace S] {F : C(S × ℤ_[ℓ], PadicAlgCl ℓ)}
    (h : ∀ s z, F (s, z + 1) = F (s, z)) (s : S) (z : ℤ_[ℓ]) : F (s, z) = F (s, 0) := by
  refine sub_eq_zero.1 (norm_le_zero_iff.1 (norm_le_of_forall_norm_add_one_sub_le
    (G := fun z => F (s, z) - F (s, 0)) (by fun_prop) (by simp) (fun z => ?_) z))
  simp [h]

end ComparisonTheorems.GeometricCanonicalBasis
