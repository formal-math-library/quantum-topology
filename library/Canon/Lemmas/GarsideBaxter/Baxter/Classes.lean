import Canon.Lemmas.GarsideBaxter.QChar.Multiplicity

/-!
# Equalities of classes from equalities of q-characters

As `χ_q` is injective on the Grothendieck group and the multiplicities are finite, an equality
between q-characters with natural coefficients is one between composition multiplicities.

## Main statements

* `GarsideBaxter.Baxter.compositionMultiplicity_eq_sum`
-/

open QuantumGroup QuantumGroup.QuantumAffine
open QuantumGroup.QuantumAffine.Borel hiding grothendieckClass
open scoped ModuleCat

namespace GarsideBaxter.Baxter

open GarsideBaxter.Borel (grothendieckClass grothendieckGroup)

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

/-- **An identity of q-characters is one of multiplicities.** -/
theorem compositionMultiplicity_eq_sum (hfin : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q)
    {ι : Type*} (s : Finset ι) (c : ι → ℤ) (hc : ∀ m ∈ s, 0 ≤ c m)
    {T₀ : ModuleCat.{0} (borel C q)} (hT₀ : IsCategoryO C q T₀)
    (T : ι → ModuleCat.{0} (borel C q)) (hT : ∀ m ∈ s, IsCategoryO C q (T m))
    (h : Borel.qCharacter C q T₀ = ∑ m ∈ s, c m • Borel.qCharacter C q (T m))
    (Ψ : I → PowerSeries ℂ) :
    compositionMultiplicity C q T₀ Ψ =
      ∑ m ∈ s, ((c m).toNat : ℕ∞) * compositionMultiplicity C q (T m) Ψ := by
  classical
  have hφ : ∀ (V : ModuleCat.{0} (borel C q)), IsCategoryO C q V →
      ∀ h : grothendieckClass C q V ∈ grothendieckGroup C q,
        (QChar.qCharacterHom hfin hind hq ⟨_, h⟩ : (I → PowerSeries ℂ) → ℤ) =
          Borel.qCharacter C q V :=
    fun V hV h => QChar.qCharacterHom_grothendieckClass hfin hind hq hV h
  have hfinite : ∀ V : ModuleCat.{0} (borel C q), IsCategoryO C q V →
      ∀ Ψ, compositionMultiplicity C q V Ψ ≠ ⊤ :=
    fun V hV Ψ => QChar.compositionMultiplicity_ne_top hfin hind hq hV Ψ
  have hmem : ∀ V : ModuleCat.{0} (borel C q), IsCategoryO C q V →
      grothendieckClass C q V ∈ grothendieckGroup C q := fun V hV => AddSubgroup.subset_closure ⟨V,
          hV, rfl⟩
  let y : ι → grothendieckGroup C q := fun m =>
    if hm : m ∈ s then ⟨_, hmem _ (hT m hm)⟩ else 0
  have key : (⟨_, hmem _ hT₀⟩ : grothendieckGroup C q) = ∑ m ∈ s, c m • y m := by
    refine QChar.qCharacterHom_injective hfin hind hq (Subtype.ext ?_)
    rw [hφ _ hT₀, map_sum, AddSubgroup.val_finsetSum, h]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [map_zsmul, AddSubgroup.coe_zsmul]
    simp only [y, dif_pos hm, hφ _ (hT m hm)]
  have hcls : ((compositionMultiplicity C q T₀ Ψ).toNat : ℤ) =
      ((∑ m ∈ s, (c m).toNat * (compositionMultiplicity C q (T m) Ψ).toNat : ℕ) : ℤ) := by
    have := congrFun (congrArg Subtype.val key) Ψ
    rw [AddSubgroup.val_finsetSum, Finset.sum_apply] at this
    refine this.trans ?_
    push_cast
    refine Finset.sum_congr rfl fun m hm => ?_
    simp [y, dif_pos hm, Borel.grothendieckClass, Int.toNat_of_nonneg (hc m hm)]
  rw [← ENat.natCast_toNat_eq_self.2 (hfinite _ hT₀ Ψ), Int.ofNat_inj.1 hcls, Nat.cast_sum]
  exact Finset.sum_congr rfl fun m hm => by
    rw [Nat.cast_mul, ENat.natCast_toNat_eq_self.2 (hfinite _ (hT m hm) Ψ)]

end GarsideBaxter.Baxter
