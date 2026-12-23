import Canon.Lemmas.DerivedGeometry.StructureSheaf
import Canon.Lemmas.LanglandsTheory.RepresentationExistence.Criterion
import Canon.Lemmas.LanglandsSpectral.SL.UnitAlgebraSection
import Canon.Lemmas.LanglandsStatement.UnitTupleClasses

/-!
# The sheaf of the trivial line

At one position the algebras as algebras over themselves are the unit tuples, and the structure
sheaf is the sheaf of every trivial line.

## Main results

* `LanglandsTheory.pt_one_section_eq_unitSection`
* `LanglandsTheory.isRepresentationSheaf_structureSheaf_of_trivial`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  SimplicialCategory SSet DerivedGeometry DerivedGeometry.Koszul CommDGAlgCat InfinityCat
  LanglandsSpectral LanglandsStatement LanglandsStatement.UnitTupleClasses
open scoped TensorProduct

noncomputable section

namespace LanglandsTheory

variable {k : Type u}

/-- The map of unit tuples of a map of algebras is the product of one position. -/
theorem unitLevelHom_eq_levelHom [CommRing k] {R S : {A : CommDGAlgCat.{u} k // IsSemifree A}}
    {n n' : SimplexCategoryᵒᵖ} (σ : (tensorForms R.1).obj n ⟶ (tensorForms S.1).obj n') :
    unitLevelHom σ = UnitPower.levelHom σ (𝟙 (FinPtd.of.{u} 1)) := by
  refine UnitPower.eq_levelHom σ _ rfl rfl fun j i => ?_
  refine (unitLevelHom_toFun σ j _).trans ?_
  refine (congrArg (sectionUnitMap _ _ σ.hom)
    (congrArg DGModule.Homog.val (genTuple_of_mem i (mem_fibre.2 rfl)))).trans ?_
  exact unitMap_gen _ _ _ _

/-- At one position the algebras as algebras over themselves are the unit tuples. -/
theorem pt_one_section_eq_unitSection [CommRing k] :
    lift (𝟙 (DGAlgebra k)) (SSet.const (NFin.pt.{u + 1} 1)) ≫ UnitPower.section_ k =
      unitSection k := by
  ext d T
  refine EnrichedFunctor.ext _ (fun _ => rfl) fun i j => (Category.comp_id _).trans ?_
  ext e σ
  refine Subtype.ext (Functor.functorHom_ext fun n θ => ?_)
  exact (unitLevelHom_eq_levelHom _).symm

/-- **The structure sheaf is the sheaf of every trivial line.** -/
theorem isRepresentationSheaf_structureSheaf_of_trivial [Field k] [Algebra ℚ k] {H : Type u}
    [CommRing H] [HopfAlgebra k H] {n : ℕ} {Y : Prestack k}
    (η : powerClassifying k H n ⟶ Y.obj) (V : PowerRepresentation k H n)
    (hrank : Module.finrank k V.carrier = 1) (hV : ∀ i v, V.coact i v = v ⊗ₜ[k] 1) :
    IsRepresentationSheaf η V (Prestack.structureSheaf Y) := by
  have hact : ∀ (R : CommAlgCat.{u} k) g (v : V.carrier),
      V.action R g (1 ⊗ₜ[k] v) = 1 ⊗ₜ[k] v := by
    intro R g v
    have h1 : ∀ i, V.factorAction R i (g i) = 1 := fun i =>
      TensorProduct.AlgebraTensorModule.ext fun r w => by
        simp [PowerRepresentation.factorAction, hV, TensorProduct.smul_tmul']
    rw [PowerRepresentation.action, List.prod_eq_one (by simp [h1])]
    rfl
  obtain ⟨c⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
    (hrank.trans (Module.finrank_self k).symm)
  have hs : Prestack.sectionMap Y (Prestack.structureSheaf Y) =
      Prestack.dgPoints.algebra Y ≫ unitSection k :=
    (InfinityCat.homVertexEquiv _ _).symm_apply_apply _
  have hR : ∀ y, ∃ R, tupleOf ((Prestack.sectionMap Y (Prestack.structureSheaf Y)).app _ y) =
      unitTuple R := fun y => ⟨_, (congrArg tupleOf (ConcreteCategory.congr_hom
        (NatTrans.congr_app hs _) y)).trans (tupleOf_unitSection _)⟩
  choose R hR using hR
  refine isRepresentationSheaf_iff.2 ⟨fun y M hM j _ =>
      (unitMultiple M (R y) (hM.symm.trans (hR y)) j).comp c.toLinearMap.toAddMonoidHom,
    fun y M hM j e a v => by
      change unitMultiple _ _ _ _ (c (a • v)) = _ • unitMultiple _ _ _ _ (c v)
      rw [map_smul, smul_eq_mul, unitMultiple_mul], ?_, ?_, ?_⟩
  · intro y M hM j e b w hw
    obtain rfl : M = unitTuple (R y) := hM.symm.trans (hR y)
    intro m
    have hframe := fun i => isFrame_of_mk_eq _ (isFrame_unitCycle (R y) j) (w i) (c (b i))
      (fun h => b.ne_zero i (c.map_eq_zero_iff.1 h)) (hw i) m
    have : Unique (Fin (Module.finrank k V.carrier)) :=
      (finCongr hrank).unique
    refine ⟨fun z hz => ?_, fun r hr hb i => ?_⟩
    · obtain ⟨a, ha, hd, h⟩ := (hframe default).1 z hz
      exact ⟨fun _ => a, fun _ => ⟨ha, hd⟩, by simpa [Fintype.sum_unique] using h⟩
    · obtain rfl := Subsingleton.elim i default
      exact (hframe default).2 _ (hr default).1 (hr default).2
        (by simpa [Fintype.sum_unique] using hb)
  · intro y M hM j e e' m _ s _ v
    refine Eq.symm ?_
    rw [show V.frameChange m v = 1 ⊗ₜ[k] v from hact _ _ v]
    exact ((congrArg (· • _) (map_one s)).trans (one_smul _ _))
  · intro ε
    dsimp only
    intro hM hM' i j hij o e e' _ v x x' hx hx'
    exact single_sub_mem ((Prestack.dgPoints.algebra Y).app _ ε) _
      (ConcreteCategory.congr_hom (NatTrans.congr_app hs _) ε) (hM.symm.trans (hR _))
      (hM'.symm.trans (hR _)) i j hij (c v) x x' hx hx'

end LanglandsTheory

end
