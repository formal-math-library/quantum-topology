import Canon.Lemmas.Links2.Yangian.EvaluationSlTwo
import Canon.Lemmas.Links2.Yangian.ProperSubmodules
import Canon.Lemmas.Links2.Yangian.SlTwoWeights
import Canon.Lemmas.RootSystem.TypeAFinite

/-!
# The left ideal of a highest weight in the Yangian

The raising generators `x⁺_{i,r}` and the elements `ξ_{i,r} - c_{i,r}` generate a left ideal `J` of
the Yangian. Its quotient maps to every module with a vector of highest weight `c`.

## Main results

* `Published2.Links.Yangian.exists_map`: the maps out of the quotient.
* `Published2.Links.Yangian.isHighestWeightVector_mk_one`: the class of `1`.
* `Published2.Links.Yangian.exists_equiv`: in finite type, its irreducible quotient.
* `Published2.Links.Yangian.mk_one_notMem_slTwo` and `lower_mul_lower_notMem`: an example.
-/

namespace Published2.Links.Yangian

open QuantumGroup QuantumGroup.Yangian YangianEvalSlTwo

variable {ħ : ℂ}

section General

variable {I : Type*} {C : CartanDatum I} {c : I → ℕ → ℂ}
  {J : Submodule (Yangian C ħ) (Yangian C ħ)}
  (hJ : J = Submodule.span (Yangian C ħ) (Set.range (fun p : I × ℕ => x C ħ true p.1 p.2) ∪
    Set.range fun p : I × ℕ => xi C ħ p.1 p.2 - algebraMap ℂ _ (c p.1 p.2)))

include hJ

/-- The quotient by the left ideal maps to every module with a vector of highest weight `c`. -/
theorem exists_map {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (Yangian C ħ) V]
    [IsScalarTower ℂ (Yangian C ħ) V] {v : V} (hx : ∀ i r, x C ħ true i r • v = 0)
    (hxi : ∀ i r, xi C ħ i r • v = c i r • v) :
    ∃ f : (Yangian C ħ ⧸ J) →ₗ[Yangian C ħ] V, f (Submodule.Quotient.mk 1) = v := by
  refine ⟨Submodule.liftQ J (LinearMap.toSpanSingleton _ V v) ?_, one_smul _ v⟩
  rw [hJ, Submodule.span_le]
  rintro _ (⟨p, rfl⟩ | ⟨p, rfl⟩)
  · exact hx p.1 p.2
  · change (xi C ħ p.1 p.2 - algebraMap ℂ _ (c p.1 p.2)) • v = 0
    rw [sub_smul, hxi, algebraMap_smul, sub_self]

/-- The class of `1` in the quotient is killed by the raising generators. -/
theorem x_smul_mk_one (i : I) (r : ℕ) :
    x C ħ true i r • (Submodule.Quotient.mk 1 : Yangian C ħ ⧸ J) = 0 := by
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul, mul_one, hJ]
  exact Submodule.subset_span (Or.inl ⟨(i, r), rfl⟩)

/-- The class of `1` in the quotient has the eigenvalues `c`. -/
theorem xi_smul_mk_one (i : I) (r : ℕ) :
    xi C ħ i r • (Submodule.Quotient.mk 1 : Yangian C ħ ⧸ J) = c i r • Submodule.Quotient.mk 1 := by
  have h : (xi C ħ i r - algebraMap ℂ _ (c i r)) •
      (Submodule.Quotient.mk 1 : Yangian C ħ ⧸ J) = 0 := by
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul, mul_one, hJ]
    exact Submodule.subset_span (Or.inr ⟨(i, r), rfl⟩)
  rwa [sub_smul, algebraMap_smul, sub_eq_zero] at h

/-- The class of `1` in the quotient, if it is not zero, is a highest weight vector. -/
theorem isHighestWeightVector_mk_one (h : (Submodule.Quotient.mk 1 : Yangian C ħ ⧸ J) ≠ 0) :
    IsHighestWeightVector C ħ c (Submodule.Quotient.mk 1 : Yangian C ħ ⧸ J) := by
  refine ⟨h, x_smul_mk_one hJ, xi_smul_mk_one hJ, Submodule.eq_top_iff'.2 fun m => ?_⟩
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  exact Submodule.mem_span_singleton.2
    ⟨y, by rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]⟩

variable [Fintype I]

/-- In finite type the sum of all proper submodules of the quotient is the largest one. -/
theorem le_sSup_ne_top_iff (hC : C.IsFiniteType)
    (h : (Submodule.Quotient.mk 1 : Yangian C ħ ⧸ J) ≠ 0)
    (N : Submodule (Yangian C ħ) (Yangian C ħ ⧸ J)) :
    N ≤ sSup {N : Submodule (Yangian C ħ) (Yangian C ħ ⧸ J) | N ≠ ⊤} ↔ N ≠ ⊤ :=
  ⟨fun hN hN' => notMem_sSup_ne_top hC (isHighestWeightVector_mk_one hJ h)
    (hN (hN' ▸ Submodule.mem_top)), fun h => le_sSup h⟩

/-- In finite type an irreducible module with a vector of highest weight `c` is the quotient by the
sum `R` of all proper submodules. -/
theorem exists_equiv (hC : C.IsFiniteType) {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module (Yangian C ħ) V] [IsScalarTower ℂ (Yangian C ħ) V] [IsSimpleModule (Yangian C ħ) V]
    {v : V} (hv : IsHighestWeightVector C ħ c v)
    {R : Submodule (Yangian C ħ) (Yangian C ħ ⧸ J)} (hR : R = sSup {N | N ≠ ⊤}) :
    ∃ e : ((Yangian C ħ ⧸ J) ⧸ R) ≃ₗ[Yangian C ħ] V,
      e (Submodule.Quotient.mk (Submodule.Quotient.mk 1)) = v := by
  obtain ⟨f, hf⟩ := exists_map hJ hv.2.1 hv.2.2.1
  have h1 : (Submodule.Quotient.mk 1 : Yangian C ħ ⧸ J) ≠ 0 := fun h =>
    hv.1 (by rw [← hf, h, map_zero])
  have hsurj : Function.Surjective f := LinearMap.surjective_of_ne_zero fun h =>
    hv.1 (by rw [← hf, h, LinearMap.zero_apply])
  have hker : R = LinearMap.ker f := by
    have hco : IsCoatom (LinearMap.ker f) :=
      isSimpleModule_iff_isCoatom.1 (IsSimpleModule.congr (f.quotKerEquivOfSurjective hsurj))
    rw [hR]
    exact (hco.le_iff.1 ((le_sSup_ne_top_iff hJ hC h1 _).2 hco.1)).resolve_left
      ((le_sSup_ne_top_iff hJ hC h1 _).1 le_rfl)
  exact ⟨(Submodule.quotEquivOfEq _ _ hker).trans (f.quotKerEquivOfSurjective hsurj), hf⟩

end General

section SlTwo

variable {a : ℂ} {J : Submodule (Yangian CartanDatum.slTwo ħ) (Yangian CartanDatum.slTwo ħ)}
  (hJ : J = Submodule.span (Yangian CartanDatum.slTwo ħ)
    (Set.range (fun p : Fin 1 × ℕ => x CartanDatum.slTwo ħ true p.1 p.2) ∪
      Set.range fun p : Fin 1 × ℕ => xi CartanDatum.slTwo ħ p.1 p.2 - algebraMap ℂ _ (a ^ p.2)))

include hJ

/-- For `𝔰𝔩₂` and the eigenvalues `a ^ r` the class of `1` lies outside the sum of all proper
submodules of the quotient. -/
theorem mk_one_notMem_slTwo :
    (Submodule.Quotient.mk 1 : Yangian CartanDatum.slTwo ħ ⧸ J) ∉
      sSup {N : Submodule (Yangian CartanDatum.slTwo ħ) (Yangian CartanDatum.slTwo ħ ⧸ J) |
        N ≠ ⊤} := by
  have hv := isHighestWeightVector_topVector (ħ := ħ) (a := a)
  obtain ⟨f, hf⟩ := exists_map (c := fun _ r => a ^ r) hJ hv.2.1 hv.2.2.1
  have hfin : CartanDatum.slTwo.IsFiniteType := CartanDatum.isFiniteType_typeA 1
  exact notMem_sSup_ne_top hfin
    (isHighestWeightVector_mk_one (c := fun _ r => a ^ r) hJ fun h =>
      hv.1 (by rw [← hf, h, map_zero]))

/-- For `𝔰𝔩₂` and the eigenvalues `a ^ r` the left ideal does not contain the square of `x⁻_0`. -/
theorem lower_mul_lower_notMem :
    x CartanDatum.slTwo ħ false 0 0 * x CartanDatum.slTwo ħ false 0 0 ∉ J := by
  obtain ⟨ρ, hρ⟩ := exists_slTwo_algHom ħ a 1
  let : Module (Yangian CartanDatum.slTwo ħ) (ℤ →₀ ℂ) := Module.compHom _ ρ.toRingHom
  have hs : ∀ (y : Yangian CartanDatum.slTwo ħ) (v : ℤ →₀ ℂ), y • v = ρ y v := fun _ _ => rfl
  have : IsScalarTower ℂ (Yangian CartanDatum.slTwo ħ) (ℤ →₀ ℂ) :=
    ⟨fun t y v => by rw [hs, hs, map_smul, LinearMap.smul_apply]⟩
  obtain ⟨f, hf⟩ := exists_map (c := fun _ r => a ^ r) hJ
    (v := (Finsupp.single 0 1 : ℤ →₀ ℂ)) (fun i r => (hρ i r).2.1)
    fun i r => by rw [hs, (hρ i r).2.2, mul_one]
  intro h
  have h1 := congrArg f ((Submodule.Quotient.mk_eq_zero _).2 h)
  rw [← mul_one (_ * _), ← smul_eq_mul, Submodule.Quotient.mk_smul, map_smul, hf, map_zero, hs,
    map_mul, Module.End.mul_apply, (hρ 0 0).1, pow_zero, one_smul, (hρ 0 0).1, pow_zero,
    one_smul] at h1
  exact one_ne_zero (Finsupp.single_eq_zero.1 h1)

end SlTwo

end Published2.Links.Yangian
