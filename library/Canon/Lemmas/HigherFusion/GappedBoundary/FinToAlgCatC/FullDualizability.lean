/-
Separable tensor categories are fully dualizable in `Alg₁(Cat_k)`, and their regular modules are
2-dualizable.
-/
import Canon.HigherFusion.GappedBoundary.AlgCatC.Dualizable
import Canon.Lemmas.HigherFusion.GappedBoundary.FinToAlgCatC.Zigzag
import Canon.Lemmas.TensorCat.TCSep.VectSeparable

/-!
# Dualizability of separable tensor categories in `Alg₁(Cat_k)`

Let `C` be a separable tensor category over a perfect field, with dual `Cᵐᵒᵖ`, evaluation and
coevaluation as in Douglas, Schommer-Pries and Snyder, with their roles exchanged (see
`HigherFusion.exists_zigzag_finToCatC`).

* `HigherFusion.isSemisimpleMiddle_of_product`, `HigherFusion.isSemisimpleMiddle_vect`.
* `HigherFusion.dualityFinToCatC`: the duality, for semisimple `C`; with adjoint chains for
  separable `C` (`HigherFusion.nonempty_duality_finToCatC`).
* `HigherFusion.nonempty_fullDualizability_finToCatC`.
* `HigherFusion.exists_isLeftRegular_isTwoDualizable`.
-/

namespace HigherFusion

open CategoryTheory MonoidalCategory TensorCat

universe w

variable {k : Type w} [Field k] [PerfectField k]

/-- Composites over vector spaces of semisimple bimodule categories are semisimple. -/
theorem isSemisimpleMiddle_vect : IsSemisimpleMiddle (FinTensorCat.vect k) :=
  fun _ _ _ _ _ _ _ ⟨c⟩ => FinBimodCat.Composite.isSemisimple_of_vect c

omit [PerfectField k] in
/-- Composites over a product of separable tensor categories of semisimple bimodule categories
are semisimple. -/
theorem isSemisimpleMiddle_of_product {C₁ C₂ E : FinTensorCat.{w, w, w + 1} k}
    (T : FinTensorCat.Product C₁ C₂ E) (h₁ : IsSeparable k C₁.carrier)
    (h₂ : IsSeparable k C₂.carrier) : IsSemisimpleMiddle E :=
  fun _ _ _ _ _ _ _ ⟨c⟩ => FinBimodCat.Composite.isSemisimple_of_isSeparable T h₁ h₂ c

variable (C : FinTensorCat.{w, w, w + 1} k)

/-- Composites over a separable tensor category of semisimple bimodule categories are
semisimple. -/
theorem isSemisimpleMiddle_of_isSeparable (hC : IsSeparable k C.carrier) :
    IsSemisimpleMiddle C := by
  obtain ⟨U, -⟩ := C.exists_product_isRightUnit
  exact isSemisimpleMiddle_of_product U hC FinTensorCat.isSeparable_vect

section Duality

variable [IsSemisimple C.carrier] [IsSemisimple C.mop.carrier]
  {E E' : FinTensorCat.{w, w, w + 1} k}

/-- A semisimple finite tensor category and its monoidal opposite are dual in `Alg₁(Cat_k)`,
with the coevaluation and the evaluation of the finite 3-category, for any presentations of
their two products, as evaluation and coevaluation. -/
noncomputable def dualityFinToCatC (P : FinTensorCat.Product C C.mop E)
    (P' : FinTensorCat.Product C.mop C E') :
    TensorCatC.Duality (finToCatC C) (finToCatC C.mop) :=
  haveI : IsSemisimple E.carrier := P.isSemisimple
  haveI : IsSemisimple E'.carrier := P'.isSemisimple
  { prod := finToCatC E'
    prodPresentation := finProductToCatC P'.swap
    prod' := finToCatC E
    prodPresentation' := finProductToCatC P.swap
    ev := finBimodToCatC P'.coevaluation
    coev := finBimodToCatC P.evaluation
    zigzag := exists_zigzag_finToCatC C P P'
    zigzag' := exists_zigzag'_finToCatC C P P' }

end Duality

/-- A separable tensor category and its monoidal opposite are dual in `Alg₁(Cat_k)`, with the
coevaluation and the evaluation of the finite 3-category as evaluation and coevaluation. -/
theorem nonempty_duality_finToCatC (hC : IsSeparable k C.carrier)
    {E E' : FinTensorCat.{w, w, w + 1} k} (P : FinTensorCat.Product C C.mop E)
    (P' : FinTensorCat.Product C.mop C E') :
    ∃ d : TensorCatC.Duality (finToCatC C) (finToCatC C.mop),
      (∃ e : BimodCatC.AdjunctionChain d.ev, e.HasAdjointChains) ∧
        ∃ c : BimodCatC.AdjunctionChain d.coev, c.HasAdjointChains := by
  have hCs : IsSemisimple C.carrier := hC.2.1.toIsSemisimple
  have hD : IsSeparable k C.mop.carrier := C.isSeparable_mop hC
  have hDs : IsSemisimple C.mop.carrier := C.isSemisimple_mop
  have hV : IsSemisimple (FinTensorCat.vect k).carrier := fgModuleCat_isSemisimple
  have hE : IsSemisimple E.carrier := P.isSemisimple
  have hE' : IsSemisimple E'.carrier := P'.isSemisimple
  have hev : IsSemisimple P.evaluation.carrier := hCs
  have hcoev : IsSemisimple P'.coevaluation.carrier := hCs
  refine ⟨dualityFinToCatC C P P', ?_, ?_⟩
  · exact exists_adjunctionChain_finBimodToCatC isSemisimpleMiddle_vect
      (isSemisimpleMiddle_of_product P' hD hC) P'.coevaluation
  · exact exists_adjunctionChain_finBimodToCatC (isSemisimpleMiddle_of_product P hC hD)
      isSemisimpleMiddle_vect P.evaluation

/-- A separable tensor category over a perfect field is fully dualizable in `Alg₁(Cat_k)`. -/
theorem nonempty_fullDualizability_finToCatC (hC : IsSeparable k C.carrier) :
    Nonempty (finToCatC C).FullDualizability := by
  have hCs : IsSemisimple C.carrier := hC.2.1.toIsSemisimple
  have hDs : IsSemisimple C.mop.carrier := C.isSemisimple_mop
  obtain ⟨E, ⟨P⟩⟩ := FinTensorCat.exists_product_of_isSemisimple C C.mop
  obtain ⟨E', ⟨P'⟩⟩ := FinTensorCat.exists_product_of_isSemisimple C.mop C
  obtain ⟨d, hev, hcoev⟩ := nonempty_duality_finToCatC C hC P P'
  exact ⟨⟨_, d, hev, hcoev⟩⟩

/-- The regular left module of a separable tensor category lies in an infinite chain of
adjunctions whose units and counits lie in infinite chains again. -/
theorem exists_isLeftRegular_adjunctionChain (hC : IsSeparable k C.carrier) :
    ∃ M : BimodCatC k (TensorCatC.vect k) (finToCatC C), M.IsLeftRegular ∧
      ∃ c : BimodCatC.AdjunctionChain M, c.HasAdjointChains := by
  have hCs : IsSemisimple C.carrier := hC.2.1.toIsSemisimple
  have hV : IsSemisimple (FinTensorCat.vect k).carrier := fgModuleCat_isSemisimple
  have hM : IsSemisimple (regularToVect C).carrier := hCs
  refine ⟨finBimodToCatC (regularToVect C), ⟨CategoryTheory.Equivalence.refl, ?_, ?_⟩,
    exists_adjunctionChain_finBimodToCatC (isSemisimpleMiddle_of_isSeparable C hC)
      isSemisimpleMiddle_vect (regularToVect C)⟩
  · exact inferInstanceAs ((𝟭 C.carrier).LeftLinear C.carrier)
  · exact isRightExactLinear_id

/-- The regular left module of a separable tensor category is a 2-dualizable 1-morphism from
the unit object of `Alg₁(Cat_k)`. -/
theorem exists_isLeftRegular_isTwoDualizable (hC : IsSeparable k C.carrier) :
    ∃ M : BimodCatC k (TensorCatC.vect k) (finToCatC C), M.IsLeftRegular ∧ M.IsTwoDualizable :=
  have ⟨M, hM, c, hc⟩ := exists_isLeftRegular_adjunctionChain C hC
  ⟨M, hM, c.isTwoDualizable hc⟩

end HigherFusion
