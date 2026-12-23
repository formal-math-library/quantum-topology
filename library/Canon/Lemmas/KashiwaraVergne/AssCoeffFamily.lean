import Canon.Lemmas.KashiwaraVergne.AssExtend

/-!
# Series with prescribed coefficients

For finitely many letters, every family of scalars indexed by the words is the family of
coefficients of exactly one noncommutative formal series.
-/

namespace KV.Ass

variable {K : Type*} [Field K] {X : Type*}

/-- For finitely many letters, every family of coefficients on the words is the family of
coefficients of a noncommutative formal series. -/
theorem exists_coeff_eq [Fintype X] (c : List X → K) :
    ∃ f : Ass K X, ∀ w, coeff w f = c w := by
  classical
  refine ⟨⟨PowerSeries.mk fun e => ∑ v : Fin e → X,
      c (List.ofFn v) • FreeAlgebra.basisFreeMonoid K X (FreeMonoid.ofList (List.ofFn v)),
    fun e => ?_⟩, fun w => ?_⟩
  · rw [PowerSeries.coeff_mk]
    refine Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ _ ?_
    have h := FreeAlgebra.basisFreeMonoid_mem_gradedPart (K := K)
      (FreeMonoid.ofList (List.ofFn v))
    have hl : (FreeMonoid.ofList (List.ofFn v)).length = e := by
      simp [FreeMonoid.length]
    rwa [hl] at h
  · rw [coeff_apply]
    change (FreeAlgebra.basisFreeMonoid K X).repr
      (PowerSeries.coeff w.length (PowerSeries.mk fun e => ∑ v : Fin e → X,
        c (List.ofFn v) •
          FreeAlgebra.basisFreeMonoid K X (FreeMonoid.ofList (List.ofFn v))))
      (FreeMonoid.ofList w) = c w
    rw [PowerSeries.coeff_mk, map_sum, Finsupp.finsetSum_apply,
      Finset.sum_eq_single (fun i => w.get i)]
    · rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, List.ofFn_get,
        Finsupp.single_eq_same, smul_eq_mul, mul_one]
    · intro v _ hv
      rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply, if_neg,
        smul_zero]
      intro h
      have h' : List.ofFn v = w := h
      exact hv (List.ofFn_injective (h'.trans (List.ofFn_get w).symm))
    · intro h
      exact absurd (Finset.mem_univ _) h

/-- For finitely many letters, taking coefficients is a bijection from the noncommutative
formal series onto the families of scalars indexed by the words. -/
theorem bijective_coeff [Fintype X] :
    Function.Bijective fun (f : Ass K X) (w : List X) => coeff w f :=
  ⟨fun _ _ h => ext fun w => congrFun h w, fun c => by
    obtain ⟨f, hf⟩ := exists_coeff_eq c
    exact ⟨f, funext hf⟩⟩

end KV.Ass
