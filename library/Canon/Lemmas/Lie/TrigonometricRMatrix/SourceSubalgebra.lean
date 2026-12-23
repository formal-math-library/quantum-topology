import Canon.Lemmas.Lie.TrigonometricRMatrix.TripleIsomorphism

/-!
# The roots of the subalgebra of the first set of a triple

The root spaces of the labels in the first set `Γ₁` of a triple of Belavin and Drinfeld generate a
subalgebra. Its roots are those of `Δ₁`: the roots that are combinations of these labels with
natural coefficients.

## Main results

* `LieAlgebra.BelavinDrinfeld.isSourceRoot_iff_exists_mem`: the roots of the subalgebra.
-/

noncomputable section

open Module LieModule LieAlgebra.IsKilling

namespace LieAlgebra.BelavinDrinfeld

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {H : LieSubalgebra ℂ g}

/-- The weights of the subalgebra that weight spaces generate are combinations of their weights. -/
theorem exists_eq_sum_of_mem_lieSpan [LieRing.IsNilpotent H] {ι : Type*} [Fintype ι]
    (α : ι → Dual ℂ H) {x : Dual ℂ H} {v : g} (hv : v ∈ rootSpace H (x : H → ℂ)) (hv0 : v ≠ 0)
    (h : v ∈ LieSubalgebra.lieSpan ℂ g (⋃ i, (rootSpace H (α i : H → ℂ) : Set g))) :
    ∃ c : ι → ℕ, c ≠ 0 ∧ x = ∑ i, c i • α i := by
  classical
  let S : Set (H → ℂ) := {χ | ∃ c : ι → ℕ, c ≠ 0 ∧ χ = ∑ i, c i • (α i : H → ℂ)}
  have hadd : ∀ χ ∈ S, ∀ ψ ∈ S, χ + ψ ∈ S := by
    rintro _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩
    exact ⟨c + d, fun h ↦ hc (add_eq_zero.1 h).1, by
      simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]⟩
  have key : ∀ v ∈ LieSubalgebra.lieSpan ℂ g (⋃ i, (rootSpace H (α i : H → ℂ) : Set g)),
      v ∈ ⨆ χ : S, (rootSpace H (χ : H → ℂ)).toSubmodule := fun v h ↦ by
    induction h using LieSubalgebra.lieSpan_induction with
    | mem u hu =>
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hu
      exact Submodule.mem_iSup_of_mem ⟨α i, Pi.single i 1, by simp, by simp [Pi.single_apply]⟩ hi
    | zero => exact zero_mem _
    | add u w _ _ hu hw => exact add_mem hu hw
    | smul a u _ hu => exact Submodule.smul_mem _ a hu
    | lie u w hu' hw' hu hw =>
      clear hu' hw'
      induction hu using Submodule.iSup_induction' with
      | zero => rw [zero_lie]; exact zero_mem _
      | add a b _ _ ha hb => rw [add_lie]; exact add_mem ha hb
      | mem χ a ha =>
        induction hw using Submodule.iSup_induction' with
        | zero => rw [lie_zero]; exact zero_mem _
        | add b c _ _ hb hc => rw [lie_add]; exact add_mem hb hc
        | mem ψ b hb =>
          exact Submodule.mem_iSup_of_mem ⟨χ + ψ, hadd χ χ.2 ψ ψ.2⟩
            (lie_mem_genWeightSpace_of_mem_genWeightSpace ha hb)
  have hxS : (x : H → ℂ) ∈ S := by
    by_contra hx
    refine hv0 ((LieSubmodule.mem_bot v).1
      (((iSupIndep_genWeightSpace ℂ H g).disjoint_biSup hx).le_bot ⟨hv, ?_⟩))
    change v ∈ (⨆ χ ∈ S, rootSpace H χ).toSubmodule
    simpa only [LieSubmodule.iSup_toSubmodule, iSup_subtype] using key v h
  obtain ⟨c, hc, h⟩ := hxS
  exact ⟨c, hc, DFunLike.coe_injective (h.trans (by ext; simp))⟩

variable [FiniteDimensional ℂ g] [IsSimple ℂ g] [H.IsCartanSubalgebra]
  {b : (rootSystem H).Base} {θ : H.root}

/-- **The roots of the subalgebra of `Γ₁`.** A linear form on the Cartan subalgebra belongs to `Δ₁`
if and only if it is the weight of a nonzero vector of the subalgebra that the root spaces of the
labels in `Γ₁` generate. The set `Γ₁` of a triple does not contain every label. -/
theorem isSourceRoot_iff_exists_mem (hθ : ∀ β : H.root, b.height β ≤ b.height θ)
    {Γ : Finset (Option b.support)} (hΓ : ∃ o, o ∉ Γ) (x : Dual ℂ H) :
    IsSourceRoot hθ Γ x ↔ ∃ v ∈ rootSpace H (x : H → ℂ), v ≠ 0 ∧
      v ∈ LieSubalgebra.lieSpan ℂ g
        (⋃ γ : Γ, (rootSpace H (extendedSimpleRoot b θ hθ γ : H → ℂ) : Set g)) := by
  have hli := linearIndependent_extendedSimpleRoot hθ hΓ
  constructor
  · rintro ⟨⟨β, rfl⟩, c, hc⟩
    obtain ⟨v, hv, hv0⟩ := β.1.exists_ne_zero
    choose u hu hu0 using fun γ : Γ ↦ (labelIndex b θ γ).1.exists_ne_zero
    refine ⟨v, hv, hv0, (map_rootSpace_of_generators (LieEquiv.refl (R := ℂ)
      (L₁ := LieSubalgebra.lieSpan ℂ g
        (⋃ γ : Γ, (rootSpace H (extendedSimpleRoot b θ hθ γ : H → ℂ) : Set g))))
      (fun γ : Γ ↦ labelIndex b θ γ) (fun γ ↦ (rootSystem H).root (labelIndex b θ γ)) ?_ u hu hu0
      (fun γ ↦ ⟨LieSubalgebra.subset_lieSpan (Set.mem_iUnion_of_mem γ ?_), hu γ⟩) β c ?_ hv).1⟩
    · simpa only [root_labelIndex (hθ := hθ)] using hli
    · rw [← root_labelIndex (hθ := hθ)]
      exact hu γ
    · simpa only [root_labelIndex (hθ := hθ)] using hc
  · rintro ⟨v, hv, hv0, h⟩
    obtain ⟨c, hc, rfl⟩ := exists_eq_sum_of_mem_lieSpan _ hv hv0 h
    refine ⟨?_, c, rfl⟩
    set x : Dual ℂ H := ∑ γ, c γ • extendedSimpleRoot b θ hθ γ
    have hx : x ≠ 0 := fun e ↦ hc (funext fun γ ↦ Nat.cast_eq_zero.1
      (Fintype.linearIndependent_iff.1 hli (fun γ ↦ (c γ : ℂ))
        (by simpa only [Nat.cast_smul_eq_nsmul] using e) γ))
    let χ : Weight ℂ H g := ⟨x, fun h ↦ hv0 (by simpa [h] using hv)⟩
    have hχ : χ.IsNonZero := fun e ↦ hx (DFunLike.coe_injective e)
    exact ⟨⟨χ, by simpa [LieSubalgebra.root] using hχ⟩, rfl⟩

end LieAlgebra.BelavinDrinfeld
