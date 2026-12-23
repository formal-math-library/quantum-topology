/-
The Borel algebra is separated by type one modules and has a coproduct and an antipode.
-/
import Canon.Lemmas.GarsideBaxter.Loop.AffineSerre
import Canon.Lemmas.GarsideBaxter.Loop.Detection
import Canon.Lemmas.GarsideBaxter.Loop.Presentation
import Canon.Lemmas.GarsideBaxter.Loop.Tensor

/-!
# The structure of the Borel algebra

For a datum of finite type and `q` not a root of unity the Borel algebra has the presentation by
the affine Serre relations, is separated by the type one modules, and so has the coproduct and the
antipode.

## Main statements

* `GarsideBaxter.Borel.hasRadicalKernel`, `GarsideBaxter.Borel.typeOneSeparates`.
* `GarsideBaxter.Borel.exists_coproduct`, `GarsideBaxter.Borel.exists_borelAntipode`.
* `GarsideBaxter.Borel.exists_tensorProduct`.
-/

open QuantumGroup QuantumGroup.QuantumAffine TensorProduct
open scoped ModuleCat

namespace GarsideBaxter.Borel

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
  (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)
include hC hind hq

/-- **The relations of the Borel algebra are the affine Serre relations.** -/
theorem hasRadicalKernel (p : {p : List I × I // IsHighestRootPath C p.1 p.2}) :
    HasRadicalKernel (q := q) (Loop.affineDatum hC hind) p :=
  hasRadicalKernel_of_qSerre
    (fun _ hx => Loop.mem_radical_of_forall_typeOne hC hind hq (pathsProportional hC hind hq) hx)
    (qSerre_nodeLetter hC hind hq p) hq

/-- **The type one modules separate the Borel algebra.** -/
theorem typeOneSeparates : TypeOneSeparates C q := by
  obtain ⟨l, j, h⟩ := exists_isHighestRootPath hC hind hq
  exact separates_of_qSerre (p := ⟨(l, j), h⟩)
    (fun _ hx => Loop.mem_radical_of_forall_typeOne hC hind hq (pathsProportional hC hind hq) hx)
    (qSerre_nodeLetter hC hind hq _) hq (pathsProportional hC hind hq)

/-- **The coproduct of the Borel algebra.** -/
theorem exists_coproduct : ∃ Δ : borel C q →ₐ[ℂ] borel C q ⊗[ℂ] borel C q,
    ∀ a, Δ (generatorMap C q a) = comulGen C q a :=
  exists_comul hC hind hq (typeOneSeparates hC hind hq) (pathsProportional hC hind hq)

/-- **Tensor products of any finite family of modules exist.** -/
theorem exists_tensorProduct {n : ℕ} (M : Fin n → ModuleCat.{0} (borel C q)) :
    ∃ T, QuantumAffine.Borel.IsTensorProduct C q M T := by
  obtain ⟨Δ, hΔ⟩ := exists_coproduct hC hind hq
  exact exists_isTensorProduct hΔ M

/-- **The antipode of the Borel algebra.** -/
theorem exists_borelAntipode :
    ∃ S : borel C q ≃ₐ[ℂ] (borel C q)ᵐᵒᵖ,
      (∀ s i, S (QuantumAffine.Borel.k C q s i) =
        MulOpposite.op (QuantumAffine.Borel.k C q (-s) i)) ∧
      (∀ i, S (QuantumAffine.Borel.e C q i) = MulOpposite.op
        (-(QuantumAffine.Borel.k C q (-1) i * QuantumAffine.Borel.e C q i))) ∧
      ∀ p, S (eNought C q p) =
        MulOpposite.op (-(QuantumAffine.Borel.kZero C q (-1) * eNought C q p)) := by
  obtain ⟨l, j, h⟩ := exists_isHighestRootPath hC hind hq
  exact exists_antipode_generators (hasRadicalKernel hC hind hq ⟨(l, j), h⟩)
    (pathsProportional hC hind hq)

end GarsideBaxter.Borel
