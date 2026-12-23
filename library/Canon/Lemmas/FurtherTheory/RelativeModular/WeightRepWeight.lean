/-
The constant weight of the weight modules of the semi-restricted quantum group of `sl(2)`.
-/
import Canon.Lemmas.QuantumGroup.SemiRestricted.WeightRepFusion
import Canon.Lemmas.QuantumGroup.SemiRestricted.WeightRepSpherical
import Canon.Lemmas.RelativeModular.StateSum.Basic.Representatives

/-!
# Fusion of the simple weight modules of generic degree

In generic degrees every simple weight module is contained once in the tensor product of two simple
ones, and a set that has one simple module of each isomorphism class of a generic degree has `r`
elements. So the constant `r⁻²` is a weight for the state sum
(`FurtherTheory.WeightModules.isStateSumWeight`).
-/

open CategoryTheory MonoidalCategory QuantumGroup.SemiRestricted
open QuantumGroup.SemiRestricted.WeightRep

namespace FurtherTheory.WeightModules

variable {r : ℕ} [NeZero r]

omit [NeZero r] in
/-- The degree of `V_α` is not integral when `α` is not an integer. -/
theorem notMem_range_of_ne_intCast {α : ℂ} (hα : ∀ n : ℤ, α ≠ n) :
    ((α + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) ∉
      Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
  rintro ⟨n, hn⟩
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hn
  obtain ⟨m, hm⟩ := hn
  rw [zsmul_eq_mul] at hm
  refine hα (n + 2 * m - r + 1) ?_
  push_cast
  linear_combination -hm

/-- The module `V_α` is generic simple when `α` is not an integer. -/
theorem isGenericSimple_typical {α : ℂ} (hα : ∀ n : ℤ, α ≠ n) :
    RelativeModular.IsGenericSimple ℂ (hasDegree r)
      (Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) (typical r α) :=
  ⟨isSimple_typical (NeZero.pos r) hα, _, notMem_range_of_ne_intCast hα, hasDegree_typical α⟩

/-- A simple module of a generic degree is contained once in the tensor product of two simple
modules whose degrees are generic and have its degree as sum. -/
theorem finrank_hom_tensor_eq_one {g₁ g₂ : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (h₁ : g₁ ∉ Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
    (h₂ : g₂ ∉ Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
    (h₁₂ : g₁ + g₂ ∉ Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
    {V V₁ V₂ : WeightRep r} (hV : hasDegree r (g₁ + g₂) V)
    (hV₁ : hasDegree r g₁ V₁) (hV₂ : hasDegree r g₂ V₂) (hs : ModifiedTrace.IsSimple ℂ V)
    (hs₁ : ModifiedTrace.IsSimple ℂ V₁) (hs₂ : ModifiedTrace.IsSimple ℂ V₂) :
    Module.finrank ℂ (V ⟶ V₁ ⊗ V₂) = 1 := by
  have hr : 0 < r := NeZero.pos r
  obtain ⟨γ, hγ, hγg, ⟨e⟩⟩ := exists_iso_typical_of_isSimple hr h₁₂ hV hs
  obtain ⟨α, -, hα, ⟨e₁⟩⟩ := exists_iso_typical_of_isSimple hr h₁ hV₁ hs₁
  obtain ⟨β, hβ, hβg, ⟨e₂⟩⟩ := exists_iso_typical_of_isSimple hr h₂ hV₂ hs₂
  have hsum : ((α + r - 1 + (β + r - 1) : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = g₁ + g₂ := by
    rw [QuotientAddGroup.mk_add, hα, hβg]
  rw [← hγg, QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hsum
  obtain ⟨n, hn⟩ := hsum
  rw [zsmul_eq_mul] at hn
  rw [LinearEquiv.finrank_eq (Linear.homCongr ℂ e (e₁ ⊗ᵢ e₂))]
  refine finrank_hom_typical_tensor hβ (fun m hm => hγ (m + r - 1 + n * 2) ?_) n ?_
  · push_cast
    linear_combination hm - hn
  · linear_combination -hn

/-- A set with exactly one simple module of each isomorphism class of a generic degree has `r`
elements. -/
theorem card_eq_of_existsUnique {g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hg : g ∉ Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
    {S : Finset (WeightRep r)} (hS : ∀ V ∈ S, hasDegree r g V ∧ ModifiedTrace.IsSimple ℂ V)
    (hex : ∀ V : WeightRep r, hasDegree r g V → ModifiedTrace.IsSimple ℂ V →
      ∃! W, W ∈ S ∧ Nonempty (V ≅ W)) : S.card = r := by
  obtain ⟨α, hα, hαV⟩ := exists_representatives (r := r) hg
  choose! i hi hu using fun V (hV : V ∈ S) => (hαV V (hS V hV).1).2 (hS V hV).2
  refine (Finset.card_bij (t := Finset.univ) (fun V _ => i V) (fun _ _ => Finset.mem_univ _)
    (fun V hV W hW h => ?_) fun j _ => ?_).trans (by simp)
  · obtain ⟨e⟩ := hi V hV
    obtain ⟨e'⟩ := hi W hW
    rw [h] at e
    exact (hex V (hS V hV).1 (hS V hV).2).unique ⟨hV, ⟨Iso.refl _⟩⟩ ⟨hW, ⟨e ≪≫ e'.symm⟩⟩
  · have hj := parameter_ne_intCast hg (hα j)
    obtain ⟨W, ⟨hW, ⟨e⟩⟩, -⟩ := hex (typical r (α j)) (hα j ▸ hasDegree_typical (α j))
      (isSimple_typical (NeZero.pos r) hj)
    exact ⟨W, hW, (hu W hW j ⟨e.symm⟩).symm⟩

/-- In a generic degree a system of representatives has `r` modules. -/
theorem card_reps {g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hg : g ∉ Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
    (A : RelativeModular.RepresentativeSystem ℂ (hasDegree r)
      (Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))) :
    (A.finite g hg).toFinset.card = r := by
  refine card_eq_of_existsUnique hg
    (fun V hV => A.mem g V ((A.finite g hg).mem_toFinset.1 hV)) fun V hV hs => ?_
  obtain ⟨W, hW, ⟨e⟩⟩ := A.exists_iso g hg V hV hs
  exact ⟨W, ⟨by simpa using hW, ⟨e⟩⟩, fun W' ⟨hW', ⟨e'⟩⟩ =>
    A.eq_of_iso g W' (by simpa using hW') W hW (e'.symm ≪≫ e)⟩

/-- The constant `r⁻²` is a weight for the state sum of the weight modules. -/
theorem isStateSumWeight :
    RelativeModular.IsStateSumWeight ℂ (hasDegree r)
      (Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
      fun _ => ((r : ℂ) ^ 2)⁻¹ where
  eq_of_iso _ _ _ _ := rfl
  rightDual _ _ := rfl
  fusion A g₁ g₂ h₁ h₂ h₁₂ V hV := by
    have hr : (r : ℂ) ≠ 0 := NeZero.ne _
    have hmem {g} (hg) {W} (hW : W ∈ (A.finite g hg).toFinset) :=
      A.mem g W ((A.finite g hg).mem_toFinset.1 hW)
    rw [Finset.sum_congr rfl fun V₁ hV₁ => Finset.sum_congr rfl fun V₂ hV₂ => by
      rw [finrank_hom_tensor_eq_one h₁ h₂ h₁₂ (A.mem _ V hV).1 (hmem h₁ hV₁).1 (hmem h₂ hV₂).1
        (A.mem _ V hV).2 (hmem h₁ hV₁).2 (hmem h₂ hV₂).2], Finset.sum_const, Finset.sum_const,
      card_reps h₁ A, card_reps h₂ A, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_one]
    field_simp

end FurtherTheory.WeightModules
