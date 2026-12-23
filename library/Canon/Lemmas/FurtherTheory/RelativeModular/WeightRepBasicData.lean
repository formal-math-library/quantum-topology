/-
Basic data of the weight modules of the semi-restricted quantum group of `sl(2)`.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.SphericalBasicData
import Canon.Lemmas.FurtherTheory.RelativeModular.UnrolledGeneric
import Canon.Lemmas.FurtherTheory.RelativeModular.WeightRepWeight

/-!
# Basic data of the weight modules

The simple weight modules of generic degree are the modules `V_α` with `α` in `(ℂ ∖ ℤ) / 2rℤ`, one
for each class. None of them is isomorphic to its dual `V_(-α)`, so they have basic data.

## Main results

* `FurtherTheory.WeightModules.isGenericSimple_typical_iff`: when `V_α` is generic simple.
* `FurtherTheory.WeightModules.existsUnique_iso_typical`: the modules `V_α` as representatives.
* `FurtherTheory.WeightModules.nonempty_basicData`: their basic data.
-/

open CategoryTheory MonoidalCategory QuantumGroup.SemiRestricted
open QuantumGroup.SemiRestricted.WeightRep

namespace FurtherTheory.WeightModules

variable {r : ℕ} [NeZero r]

/-- The module `V_α` is generic simple exactly when `α` is not an integer. -/
theorem isGenericSimple_typical_iff {α : ℂ} :
    RelativeModular.IsGenericSimple ℂ (hasDegree r)
      (Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) (typical r α) ↔
        ∀ n : ℤ, α ≠ n := by
  refine ⟨fun h n hn => notMem_of_isGenericSimple isGrading h (hasDegree_typical α)
    ⟨n + r - 1, ?_⟩, isGenericSimple_typical⟩
  rw [hn]
  push_cast
  rfl

omit [NeZero r] in
/-- Classes modulo `2r` of numbers `α` and `β` agree exactly when `β = α + 2rm` for an integer. -/
theorem mk_eq_mk_iff {α β : ℂ} :
    (α : ℂ ⧸ AddSubgroup.zmultiples (2 * r : ℂ)) = β ↔ ∃ m : ℤ, β = α + 2 * r * m := by
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  refine exists_congr fun m => ?_
  rw [zsmul_eq_mul]
  exact ⟨fun h => by linear_combination -h, fun h => by linear_combination -h⟩

/-- A generic simple module is isomorphic to `V_α` for exactly one class `α` modulo `2r`. -/
theorem existsUnique_iso_typical {W : WeightRep r}
    (hW : RelativeModular.IsGenericSimple ℂ (hasDegree r)
      (Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) W) :
    ∃! i : {x : ℂ ⧸ AddSubgroup.zmultiples (2 * r : ℂ) // ∀ n : ℤ, x ≠ ((n : ℂ) : ℂ ⧸ _)},
      Nonempty (W ≅ typical r i.1.out) := by
  obtain ⟨α, hα, ⟨e⟩⟩ := exists_iso_typical_of_isGenericSimple hW
  have hout (i : {x : ℂ ⧸ AddSubgroup.zmultiples (2 * r : ℂ) // ∀ n : ℤ, x ≠ ((n : ℂ) : ℂ ⧸ _)})
      (n : ℤ) : i.1.out ≠ n := fun h => i.2 n (by rw [← h]; exact (Quotient.out_eq' _).symm)
  have key (i : {x : ℂ ⧸ AddSubgroup.zmultiples (2 * r : ℂ) // ∀ n : ℤ, x ≠ ((n : ℂ) : ℂ ⧸ _)}) :
      Nonempty (W ≅ typical r i.1.out) ↔ (α : ℂ ⧸ AddSubgroup.zmultiples (2 * r : ℂ)) = i.1 := by
    have h : ((i.1.out : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 * r : ℂ)) = i.1 := Quotient.out_eq' _
    conv_rhs => rw [← h, mk_eq_mk_iff, ← nonempty_typical_iso_iff (NeZero.pos r) (hout i)]
    exact ⟨fun ⟨a⟩ => ⟨e.symm ≪≫ a⟩, fun ⟨a⟩ => ⟨e ≪≫ a⟩⟩
  refine ⟨⟨α, fun n hn => ?_⟩, (key _).2 rfl, fun i hi => Subtype.ext ((key i).1 hi).symm⟩
  obtain ⟨m, hm⟩ := mk_eq_mk_iff.1 hn
  exact hα (n - 2 * r * m) (by push_cast; linear_combination -hm)

/-- The simple modules `V_α` with `α` in `(ℂ ∖ ℤ) / 2rℤ` have basic data. -/
theorem nonempty_basicData :
    Nonempty (BasicData ℂ fun i : {x : ℂ ⧸ AddSubgroup.zmultiples (2 * r : ℂ) //
      ∀ n : ℤ, x ≠ ((n : ℂ) : ℂ ⧸ _)} => typical r i.1.out) := by
  obtain ⟨d, h, -⟩ := exists_isRelativeSpherical (r := r)
  refine h.nonempty_basicData (fun i => isGenericSimple_typical fun n hn => i.2 n ?_)
    (fun _ => existsUnique_iso_typical) fun i ⟨u⟩ => ?_
  · rw [← hn]
    exact (Quotient.out_eq' _).symm
  · obtain ⟨hs, g, hg, hV⟩ := isGenericSimple_typical (r := r) (α := i.1.out) fun n hn => i.2 n
      (by rw [← hn]; exact (Quotient.out_eq' _).symm)
    have h := isGrading.add_self_eq_zero hs hV u
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective g
    rw [← QuotientAddGroup.mk_add, QuotientAddGroup.eq_zero_iff,
      AddSubgroup.mem_zmultiples_iff] at h
    obtain ⟨m, hm⟩ := h
    rw [zsmul_eq_mul] at hm
    exact (hg ⟨m, congrArg _ (by linear_combination hm / 2)⟩).elim

end FurtherTheory.WeightModules
