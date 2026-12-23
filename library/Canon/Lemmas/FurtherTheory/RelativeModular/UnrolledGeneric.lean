/-
Generic simple weight modules of the unrolled quantum group of `sl(2)`.
-/
import Canon.Lemmas.QuantumGroup.UnrolledSigma
import Canon.RelativeModular.Spherical

/-!
# Generic simple weight modules

A simple object of a graded category is generic exactly when its one degree lies outside `X`. For
the weight modules of the unrolled quantum group of `sl(2)`, with `X` the classes of integers, the
simple modules `V_α` are generic for `α` not an integer, and the simple modules `S_i ⊗ ℂ^H_(k r)`,
of degree `i + k r`, are not.
-/

open CategoryTheory MonoidalCategory

universe w₁ w v u

namespace FurtherTheory

/-- The degree of a generic simple object lies outside `X`. -/
theorem notMem_of_isGenericSimple {k : Type w} [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C] {G : Type w₁}
    [AddCommGroup G] {𝒞 : G → ObjectProperty C} {X : Set G} {V : C} {g : G}
    (h𝒞 : RelativeModular.IsGrading 𝒞) (hV : RelativeModular.IsGenericSimple k 𝒞 X V)
    (hg : 𝒞 g V) : g ∉ X := by
  obtain ⟨hs, g', hg', hV'⟩ := hV
  obtain rfl : g = g' := by_contra fun hne => hs.id_ne_zero (h𝒞.eq_zero_of_ne hg hV' hne _)
  exact hg'

open QuantumGroup QuantumGroup.UnrolledSl2 QuantumGroup.UnrolledSl2.WeightModuleB

variable {r n : ℕ} {lam : ℂ}

/-- The endomorphisms of a highest weight module are the scalars. -/
theorem isSimple_highestWeightRep (h : hwCoeff r lam n = 0) (hn : 0 < n) (hr : n ≤ r) :
    ModifiedTrace.IsSimple ℂ
      (⟨highestWeightRep r n lam h, isWeightModule_highestWeightRep h hr⟩ : WeightModuleB r) := by
  let M : WeightModuleB r := ⟨highestWeightRep r n lam h, isWeightModule_highestWeightRep h hr⟩
  have hc (c : ℂ) : (c • 𝟙 M : M ⟶ M).hom.1 (Pi.single ⟨0, hn⟩ 1) =
      c • (Pi.single ⟨0, hn⟩ 1 : Fin n → ℂ) := rfl
  refine ⟨fun a b hab => ?_, fun f => ⟨f.hom.1 (Pi.single ⟨0, hn⟩ 1) ⟨0, hn⟩, ?_⟩⟩
  · have h1 : (a • 𝟙 M : M ⟶ M) = b • 𝟙 M := hab
    have h2 := (hc a).symm.trans ((congrArg (fun φ : M ⟶ M => φ.hom.1 (Pi.single ⟨0, hn⟩ 1))
      h1).trans (hc b))
    simpa using congrFun h2 ⟨0, hn⟩
  · refine ObjectProperty.hom_ext _ (Subtype.ext (highestWeightRep_hom_ext _ hn
      (_ • 𝟙 M : M ⟶ M).hom.2 f.hom.2 ((hc _).trans ?_)))
    have hH : (highestWeightRep r n lam h).ρ H (f.hom.1 (Pi.single ⟨0, hn⟩ 1)) =
        lam • f.hom.1 (Pi.single ⟨0, hn⟩ 1) := by
      have h1 := LinearMap.congr_fun (f.hom.2 H) (Pi.single ⟨0, hn⟩ 1)
      simp only [LinearMap.comp_apply] at h1
      rw [← h1, highestWeightRep_H_single, map_smul]
      simp
    exact (highestWeightRep_eq_smul_single_of_H_apply _ hn hH).symm

variable [NeZero r]

/-- The module `V_α` is simple for every `α`, and generic exactly when `α` is not an integer. -/
theorem isGenericSimple_typicalModule_iff {α : ℂ} :
    RelativeModular.IsGenericSimple ℂ (hasDegree r)
      (Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) (typicalModule r α) ↔
        ∀ n : ℤ, α ≠ n := by
  have hdeg : hasDegree r ((α + r - 1 : ℂ) : ℂ ⧸ _) (typicalModule r α) :=
    hasDegree_highestWeightRep _ le_rfl
  refine ⟨fun h n hn => notMem_of_isGenericSimple isGrading_hasDegree h hdeg ⟨n + r - 1, ?_⟩,
    fun h => ⟨isSimple_highestWeightRep _ (NeZero.pos r) le_rfl, _, ?_, hdeg⟩⟩
  · rw [hn]
    push_cast
    rfl
  · rintro ⟨n, hn⟩
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hn
    obtain ⟨m, hm⟩ := hn
    rw [zsmul_eq_mul] at hm
    exact h (n + 2 * m - r + 1) (by push_cast; linear_combination -hm)

/-- The module `S_i ⊗ ℂ^H_(k r)` is simple. -/
theorem isSimple_standardModule_tensor (i : Fin r) (k : ℤ) :
    ModifiedTrace.IsSimple ℂ (standardModule r i ⊗ oneDimModule r k) := by
  have h : hwCoeff r ((i : ℕ) + k * r) (i + 1) = 0 := by
    rw [hwCoeff_add_intCast_mul (NeZero.ne r), hwCoeff_natCast_succ, mul_zero]
  obtain ⟨e⟩ := nonempty_tensor_oneDim_iso (NeZero.ne r) (hwCoeff_natCast_succ r i) k rfl
    (hwCoeff_intCast_mul_one (NeZero.ne r) k) rfl h
  let M : WeightModuleB r := ⟨_, isWeightModule_highestWeightRep h i.2⟩
  let e' : standardModule r i ⊗ oneDimModule r k ≅ M := ObjectProperty.isoMk _ e
  have hM : ModifiedTrace.IsSimple ℂ M := isSimple_highestWeightRep h (Nat.succ_pos i) i.2
  refine ⟨fun a b hab => hM.1 ?_, fun f => ?_⟩
  · simpa using congrArg (fun f => e'.inv ≫ f ≫ e'.hom) hab
  · obtain ⟨a, ha⟩ := hM.2 (e'.inv ≫ f ≫ e'.hom)
    exact ⟨a, by simpa using congrArg (fun f => e'.hom ≫ f ≫ e'.inv) ha⟩

/-- The degree of `S_i ⊗ ℂ^H_(k r)` is the class of `i + k r`. -/
theorem hasDegree_standardModule_tensor (i : Fin r) (k : ℤ) :
    hasDegree r (((i : ℕ) + k * r : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (standardModule r i ⊗ oneDimModule r k) :=
  hasDegree_tensor (hasDegree_highestWeightRep _ i.2) (hasDegree_highestWeightRep _ NeZero.one_le)

/-- The simple module `S_i ⊗ ℂ^H_(k r)` is not generic. -/
theorem not_isGenericSimple_standardModule_tensor (i : Fin r) (k : ℤ) :
    ¬RelativeModular.IsGenericSimple ℂ (hasDegree r)
      (Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
      (standardModule r i ⊗ oneDimModule r k) := fun h =>
  notMem_of_isGenericSimple isGrading_hasDegree h (hasDegree_standardModule_tensor i k)
    ⟨i + k * r, by push_cast; rfl⟩

end FurtherTheory
