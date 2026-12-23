/-
Lie series as sums of homogeneous elements of the free Lie algebra.
-/
import Canon.Lemmas.Algebra.Lie.FreeGraded
import Canon.Lemmas.KashiwaraVergne.AssExtend
import Canon.Lemmas.KashiwaraVergne.FreeLie

/-!
# The completed free Lie algebra

The Lie series `KV.lie K X` lie in the noncommutative formal series.  They are the degree completion
of the free Lie algebra itself.

## Main results

* `KV.exists_lie_equiv_completion`: Lie series are the formal sums of homogeneous elements of the
  free Lie algebra.
-/

open Finset GradedCompletion

variable {K : Type*} [Field K] [CharZero K] {X : Type*}

namespace FreeLieAlgebra

/-- An element of the free Lie algebra is homogeneous of degree `d` if its polynomial is. -/
theorem mem_gradedPart_of_toFreeAlgebra {d : ℕ} {a : FreeLieAlgebra K X}
    (ha : toFreeAlgebra K X a ∈ FreeAlgebra.gradedPart K X d) : a ∈ gradedPart K X d := by
  have h : a ∈ ⨆ n, gradedPart K X n := by rw [iSup_gradedPart]; exact Submodule.mem_top
  obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp h
  refine Submodule.sum_mem _ fun e _ => ?_
  rcases eq_or_ne e d with rfl | hed
  · exact hf e
  suffices f e = 0 by rw [this]; exact Submodule.zero_mem _
  refine eq_zero_of_toFreeAlgebra_eq_zero (hf e) <|
    (FreeAlgebra.basisFreeMonoid K X).repr.injective ?_
  ext w
  rw [map_zero, Finsupp.zero_apply]
  by_cases hw : w.length = e
  · have h₁ := FreeAlgebra.repr_eq_zero_of_mem_gradedPart ha (w := w) (by rwa [hw])
    rw [Finsupp.sum, map_sum, map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single e] at h₁
    · exact h₁
    · exact fun n _ hn => FreeAlgebra.repr_eq_zero_of_mem_gradedPart
        (toFreeAlgebra_mem_gradedPart (hf n)) (by rw [hw]; exact hn.symm)
    · intro he
      rw [Finsupp.notMem_support_iff.mp he, map_zero, map_zero, Finsupp.zero_apply]
  · exact FreeAlgebra.repr_eq_zero_of_mem_gradedPart (toFreeAlgebra_mem_gradedPart (hf e)) hw

end FreeLieAlgebra

namespace KV

open FreeLieAlgebra

/-- **The completed free Lie algebra.**  The Lie series are the formal sums `a₁ + a₂ + ⋯` of
elements `a_d` of degree `d` of the free Lie algebra, and their bracket collects the brackets of
equal degree. -/
theorem exists_lie_equiv_completion :
    ∃ e : lie K X ≃ₗ[K] GradedCompletion.space (FreeLieAlgebra.gradedPart K X),
      (∀ f d, component (FreeAlgebra.gradedPart K X) d f.1 = toFreeAlgebra K X ((e f).1 d)) ∧
        ∀ f g d, (e ⁅f, g⁆).1 d = ∑ p ∈ antidiagonal d, ⁅(e f).1 p.1, (e g).1 p.2⁆ := by
  have hmem : ∀ v : GradedCompletion.space (FreeLieAlgebra.gradedPart K X),
      PowerSeries.mk (fun d => toFreeAlgebra K X (v.1 d)) ∈ Ass K X := fun v d => by
    rw [PowerSeries.coeff_mk]
    exact toFreeAlgebra_mem_gradedPart (v.2 d)
  have hc : ∀ v d, component (FreeAlgebra.gradedPart K X) d ⟨_, hmem v⟩ =
      toFreeAlgebra K X (v.1 d) := fun v d =>
    PowerSeries.coeff_mk d fun d => toFreeAlgebra K X (v.1 d)
  let φ : GradedCompletion.space (FreeLieAlgebra.gradedPart K X) →ₗ[K] lie K X :=
    { toFun := fun v => ⟨⟨_, hmem v⟩, by
        rw [mem_lie_iff]
        intro d
        rw [hc, ← range_lift_ι_eq_lieSpan]
        exact ⟨v.1 d, rfl⟩⟩
      map_add' := fun v w => Subtype.ext <| Ass.ext_component fun d => by simp
      map_smul' := fun r v => Subtype.ext <| Ass.ext_component fun d => by simp }
  have hφ : Function.Bijective φ := by
    refine ⟨fun v w h => Subtype.ext <| funext fun d => toFreeAlgebra_injective ?_, fun f => ?_⟩
    · rw [← hc, ← hc]
      exact congrArg (fun f : lie K X => component (FreeAlgebra.gradedPart K X) d f.1) h
    · have h := mem_lie_iff.1 f.2
      rw [← range_lift_ι_eq_lieSpan] at h
      choose v hv using h
      refine ⟨⟨v, fun d => mem_gradedPart_of_toFreeAlgebra ?_⟩,
        Subtype.ext <| Ass.ext_component fun d => (hc _ d).trans (hv d)⟩
      exact (hv d).symm ▸ f.1.2 d
  let e := (LinearEquiv.ofBijective φ hφ).symm
  have he : ∀ f d, component (FreeAlgebra.gradedPart K X) d f.1 = toFreeAlgebra K X ((e f).1 d) :=
    fun f d => by
      rw [← hc]
      exact congrArg (fun f : lie K X => component (FreeAlgebra.gradedPart K X) d f.1)
        ((LinearEquiv.ofBijective φ hφ).apply_symm_apply f).symm
  refine ⟨e, he, fun f g d => toFreeAlgebra_injective ?_⟩
  rw [← he, map_sum]
  refine (Ass.component_lie f.1 g.1 d).trans (sum_congr rfl fun p _ => ?_)
  rw [toFreeAlgebra_lie, ← he, ← he]
  rfl

end KV
