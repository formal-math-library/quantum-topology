import Canon.InfinityCat.TensorPresentable
import Canon.InfinityCat.UnitAndTensor
import Canon.Lemmas.InfinityCat.CocontinuousEquivalence
import Canon.Lemmas.InfinityCat.TransportCalculus
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues

/-!
# ⊗-presentability read on the tensor product

A functor of the binary operation with one variable fixed at `V` is naturally equivalent to the
tensor product with `V`, so a symmetric monoidal infinity-category is ⊗-presentable exactly when
it is presentable and the tensor product with each object preserves small colimits.

## Main results

* `FoundationalLemmas.TensorPresentable.exists_isTensorFunctor_two`
* `FoundationalLemmas.TensorPresentable.areNaturallyEquivalent_of_isTensorFunctor`
* `FoundationalLemmas.TensorPresentable.isTensorPresentable_iff_of_isTensorProduct`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace FoundationalLemmas.TensorPresentable

variable {C : SymmetricMonoidalInfinityCategory.{u}}
  {T : (underlying C.proj : SSet.{u}) ⊗ (underlying C.proj : SSet.{u}) ⟶
    (underlying C.proj : SSet.{u})}

/-- A functor of the binary operation in its second variable, the first fixed at `V`, is
naturally equivalent to a tensor product with `V` in the first variable. -/
theorem areNaturallyEquivalent_of_isTensorFunctor (hT : C.IsTensorProduct T)
    {V : (underlying C.proj : SSet.{u}) _⦋0⦌}
    {G : (underlying C.proj : SSet.{u}) ⟶ underlying C.proj}
    (hG : IsCompatibleWithColimitsOfShape.IsTensorFunctor C.proj (NFin.rho 2) (NFin.fold 2) 1
      (fun _ => V) G) :
    AreNaturallyEquivalent (lift (SSet.const V) (𝟙 _) ≫ T) G := by
  have hc := C.isSymmetricMonoidal.isCoCartesianFibration
  have := hc.1
  obtain ⟨F, M, L, hF, hM, rfl, h₁, h₀⟩ := hG
  obtain ⟨N, R, hN, hR, hNT⟩ := hT
  have k : ∀ i, AreNaturallyEquivalent (L ≫ R i) (L ≫ F i) := fun i =>
    ((hR i).areNaturallyEquivalent hc rfl (hF i)).comp_left L
  have k₀ := (((k 0).trans (h₀ ⟨0, by decide⟩)).prod_lift ((k 1).trans h₁)).comp_right T
  rw [← comp_lift, Category.assoc] at k₀
  exact k₀.symm.trans
    ((hNT.comp_left L).symm.trans ((hN.areNaturallyEquivalent hc rfl hM).comp_left L))

/-- For each object there is a functor of the binary operation with the first variable fixed at
it. -/
theorem exists_isTensorFunctor_two (C : SymmetricMonoidalInfinityCategory.{u})
    (V : (underlying C.proj : SSet.{u}) _⦋0⦌) :
    ∃ G, IsCompatibleWithColimitsOfShape.IsTensorFunctor C.proj (NFin.rho 2) (NFin.fold 2) 1
      (fun _ => V) G := by
  obtain ⟨F, hF, -, -, E, -, hE⟩ := C.isSymmetricMonoidal.segal 2
  obtain ⟨M, hM⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration
    C.isSymmetricMonoidal.isCoCartesianFibration (NFin.fold.{u} 2)
  let P : Fin 2 → ((underlying C.proj : SSet.{u}) ⟶ underlying C.proj) := ![SSet.const V, 𝟙 _]
  have key : ∀ i, AreNaturallyEquivalent ((Limits.Pi.lift P ≫ E) ≫ F i) (P i) := fun i => by
    have h := (hE.comp_left (Limits.Pi.lift P)).comp_right (Limits.Pi.π _ i)
    simpa only [Category.assoc, Category.id_comp, Category.comp_id, Limits.Pi.lift_π] using h
  refine ⟨(Limits.Pi.lift P ≫ E) ≫ M, F, M, Limits.Pi.lift P ≫ E, hF, hM, rfl, key 1, ?_⟩
  rintro ⟨j, hj⟩
  obtain rfl : j = 0 := by omega
  exact key 0

/-- For a given tensor product, ⊗-presentability is presentability relative to the uncountable
regular cardinal together with preservation of small colimits by the tensor product with each
object. -/
theorem isTensorPresentable_iff_of_isTensorProduct (hT : C.IsTensorProduct T)
    (κ : Cardinal.{w}) :
    C.IsTensorPresentable κ ↔ κ.IsRegular ∧ Cardinal.aleph0 < κ ∧
      IsPresentableRelativeTo κ (underlying C.proj : SSet.{u}) ∧
        ∀ V, SSet.PreservesSmallColimits.{w}
          (lift (SSet.const V) (𝟙 _) ≫ T : (underlying C.proj : SSet.{u}) ⟶ underlying C.proj) := by
  have := C.isSymmetricMonoidal.isCoCartesianFibration.1
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun hP => ?_
  have hY : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)),
      HasColimitsOfShape K (underlying C.proj : SSet.{u}) :=
    fun K hK => hasColimitsOfShape_of_isCocomplete hP.1 hK
  refine ⟨fun h V => ?_, fun h V G hG => ?_⟩
  · obtain ⟨G, hG⟩ := exists_isTensorFunctor_two C V
    exact preservesSmallColimits_of_areNaturallyEquivalent hY (h V G hG)
      (areNaturallyEquivalent_of_isTensorFunctor hT hG).symm
  · exact preservesSmallColimits_of_areNaturallyEquivalent hY (h V)
      (areNaturallyEquivalent_of_isTensorFunctor hT hG)

end FoundationalLemmas.TensorPresentable
