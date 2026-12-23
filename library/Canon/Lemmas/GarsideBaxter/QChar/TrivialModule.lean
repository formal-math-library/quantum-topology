import Canon.Lemmas.GarsideBaxter.Baxter.OneDimensionalWeights
import Canon.Lemmas.GarsideBaxter.Loop.Tensor
import Canon.Lemmas.GarsideBaxter.QChar.GrothendieckMul

/-!
# The trivial module and the unit of the Grothendieck ring

The one-dimensional module given by the counit is `L(1)`; its q-character is `[1]`, and its class
is the unit of the Grothendieck ring.

## Main statements

* `GarsideBaxter.QChar.exists_isCategoryO_isSimpleOfLWeight_one`.
* `GarsideBaxter.QChar.qCharacter_of_isSimpleOfLWeight_one`.
* `GarsideBaxter.QChar.grothendieckMul_one`.
-/

open Module QuantumGroup QuantumGroup.QuantumAffine
open QuantumGroup.QuantumAffine.Borel (IsCategoryO IsSimpleOfLWeight constantLWeight)
open GarsideBaxter.Borel (grothendieckClass qCharacter lClass grothendieckGroup grothendieckMul)
open scoped ModuleCat

namespace GarsideBaxter.QChar

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
  (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)
include hC hind hq

/-- **The trivial module is `L(1)`**, an object of category `O` of dimension one. -/
theorem exists_isCategoryO_isSimpleOfLWeight_one :
    ∃ V : ModuleCat.{0} (borel C q),
      IsCategoryO C q V ∧ IsSimpleOfLWeight C q V 1 ∧ finrank ℂ V = 1 := by
  obtain ⟨T, ⟨φ, hφ⟩, h⟩ := GarsideBaxter.Borel.exists_isTensorProduct_zero (C := C) (q := q)
    (![] : Fin 0 → ModuleCat.{0} (borel C q))
  set v : ((r : Fin 0) → (![] : Fin 0 → ModuleCat.{0} (borel C q)) r) := fun r => r.elim0
  have hv : φ (PiTensorProduct.tprod ℂ v) ≠ 0 := fun h0 => by
    have h1 := congrArg (PiTensorProduct.isEmptyEquiv (R := ℂ) (Fin 0))
      ((LinearEquiv.map_eq_zero_iff φ).1 h0)
    simp at h1
  have hω : QuantumAffine.Borel.weightSpace C q T 1 ≠ ⊥ := by
    refine (Submodule.ne_bot_iff _).2 ⟨_, (Submodule.mem_iInf _).2 fun i => ?_, hv⟩
    rw [End.mem_eigenspace_iff, Pi.one_apply, Units.val_one, one_smul]
    change QuantumAffine.Borel.k C q 1 i • φ (PiTensorProduct.tprod ℂ v) = _
    rw [(hφ v).1 1 i]
    exact congrArg (fun w => φ (PiTensorProduct.tprod ℂ w)) (funext fun r => r.elim0)
  refine ⟨T, Baxter.isCategoryO_of_finrank_eq_one h hω, ?_, h⟩
  convert Baxter.isSimpleOfLWeight_of_finrank_eq_one hC hind hq h hω using 1
  exact funext fun i => by simp [constantLWeight]

/-- A copy of `L(1)` is an object of category `O`. -/
theorem isCategoryO_of_isSimpleOfLWeight_one {V : ModuleCat.{0} (borel C q)}
    (hV : IsSimpleOfLWeight C q V 1) : IsCategoryO C q V := by
  obtain ⟨T, hT, hTs, -⟩ := exists_isCategoryO_isSimpleOfLWeight_one hC hind hq
  exact isCategoryO_of_equiv hT (Borel.IsSimpleOfLWeight.nonempty_equiv hC hind hq hTs hV).some

/-- **The q-character of the trivial module is `[1]`.** -/
theorem qCharacter_of_isSimpleOfLWeight_one {V : ModuleCat.{0} (borel C q)}
    (hV : IsSimpleOfLWeight C q V 1) : qCharacter C q V = lClass 1 := by
  obtain ⟨T, hT, hTs, h⟩ := exists_isCategoryO_isSimpleOfLWeight_one hC hind hq
  rw [← simpleCharacter_eq hC hind hq (isCategoryO_of_isSimpleOfLWeight_one hC hind hq hV) hV
    ⟨T, hT, hTs⟩, simpleCharacter_eq hC hind hq hT hTs ⟨T, hT, hTs⟩]
  exact Baxter.qCharacter_of_finrank_eq_one h hTs.2

/-- **The class of the trivial module is the unit of the Grothendieck ring.** -/
theorem grothendieckMul_one
    (hex : ∀ M N : ModuleCat.{0} (borel C q),
      ∃ T, QuantumAffine.Borel.IsTensorProduct C q ![M, N] T)
    {V : ModuleCat.{0} (borel C q)} (hV : IsSimpleOfLWeight C q V 1)
    {x : (I → PowerSeries ℂ) → ℤ} (hx : x ∈ grothendieckGroup C q) :
    grothendieckMul C q (grothendieckClass C q V) x = x := by
  have hVO := isCategoryO_of_isSimpleOfLWeight_one hC hind hq hV
  have hc : grothendieckClass C q V ∈ grothendieckGroup C q := AddSubgroup.subset_closure ⟨V, hVO,
      rfl⟩
  have hle := grothendieckGroup_le_admissible hC hind hq
  have hℰ := grothendieckGroup_le_lCharacterGroup hC hind hq
  refine eq_of_expansion_eq hC hind hq
    (grothendieckMul_mem_admissible hC hind hq hex (hle hc) (hℰ hc) (hle hx) (hℰ hx))
    (hle hx) ?_
  rw [expansion_grothendieckMul hC hind hq hex (hle hc) (hℰ hc) (hle hx) (hℰ hx),
    expansion_grothendieckClass hC hind hq hVO, qCharacter_of_isSimpleOfLWeight_one hC hind hq hV,
    Baxter.lClass_one_mul]

end GarsideBaxter.QChar
