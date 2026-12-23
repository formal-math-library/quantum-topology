/-
The framed HOMFLY-PT skein category of sign words and the one of all framed point sets.
-/
import Canon.Lemmas.FurtherTheory.HomflySkein.PlacedInsertion
import Canon.Lemmas.FurtherTheory.HomflySkein.PointSkein
import Canon.Lemmas.FurtherTheory.HomflySkein.Reading
import Canon.Lemmas.TensorCat.FreeLinearLift
import Canon.Lemmas.TensorCat.QuotientLift

/-!
# Sign words and framed point sets

The framed HOMFLY-PT skein category has the sign words as its objects and applies its relations
beside strands.  It is equivalent to the skein category of all framed point sets, in which the
relations are applied in embedded cubes.

## Main definitions

* `FurtherTheory.HomflySkein.pointFunctor`: the functor that sends a sign word to its row of points.

## Main statements

* `FurtherTheory.HomflySkein.pointFunctor` is an equivalence of categories.
* `FurtherTheory.HomflySkein.pointFunctor_map_mk`: the classes of framed tangles correspond.
-/

open CategoryTheory MonoidalCategory TangleB RibbonGraphB

universe w

noncomputable section

namespace FurtherTheory.HomflySkein

attribute [local instance] DefectTQFT.PointCategory.rightRigid

section Ring

variable (R : Type w) [CommRing R]

/-- The combinations of framed tangles between sign words, drawn between rows of points. -/
def drawLinear : FreeLinear R FT ⥤ FreeLinear R PointTangles :=
  FreeLinear.lift R (drawFunctor ⋙ single R)

instance : (drawLinear R).Additive :=
  FreeLinear.lift_additive _

instance : (drawLinear R).Linear R :=
  FreeLinear.lift_linear _

variable {R}

theorem drawLinear_single {X Y : FreeLinear R FT} (t : X.obj ⟶ Y.obj) :
    (drawLinear R).map (FreeLinear.single t : X ⟶ Y) = FreeLinear.single (drawFunctor.map t) :=
  FreeLinear.lift_map_single _ t

theorem drawLinear_bijective (X Y : FreeLinear R FT) :
    Function.Bijective ((drawLinear R).map : (X ⟶ Y) → _) := by
  have h : ((drawLinear R).map : (X ⟶ Y) → _) =
      Finsupp.mapDomain (drawFunctor.map : (X.obj ⟶ Y.obj) → _) := funext fun f => by
    induction f using FreeLinear.hom_induction with
    | zero => exact (Functor.map_zero _ _ _).trans Finsupp.mapDomain_zero.symm
    | add f g hf hg =>
      exact (Functor.map_add _).trans ((congrArg₂ _ hf hg).trans Finsupp.mapDomain_add.symm)
    | smul r f hf =>
      exact (Functor.map_smul _ _ _).trans
        ((congrArg _ hf).trans (Finsupp.mapDomain_smul r f).symm)
    | hsingle t => exact (drawLinear_single t).trans Finsupp.mapDomain_single.symm
  rw [h]
  exact ⟨Finsupp.mapDomain_injective drawFunctor.map_injective,
    Finsupp.mapDomain_surjective drawFunctor.map_surjective⟩

end Ring

section Field

variable {k : Type w} [Field k] (x v : kˣ) (z δ : k)

/-- The relations of the skein category hold between framed point sets. -/
theorem map_eq_zero_of_mem {X Y : FreeLinear k FT} {f : X ⟶ Y}
    (hf : f ∈ (Homfly.skeinTensorIdeal k x v z δ).hom X Y) :
    (drawLinear k ⋙ Quotient.functor (pointSkeinRel x v z δ)).map f = 0 := by
  replace hf := generate_hom_le_span _ k X Y hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain @⟨A, U, W, s, hs, a, b⟩ := hf
    obtain ⟨n, c, t, h, rfl⟩ := skeinRelator_iff.1 hs
    have e : (drawLinear k).map (A ◁ ∑ i, c i • (FreeLinear.single (t i) : U ⟶ W)) =
        ∑ i, c i • FreeLinear.single (drawFunctor.map (A.obj ◁ t i)) := by
      rw [CategoryTheory.whiskerLeft_sum, Functor.map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [MonoidalLinear.whiskerLeft_smul, Functor.map_smul, FreeLinear.whiskerLeft_single,
        drawLinear_single]
      rfl
    have h0 : (drawLinear k ⋙ Quotient.functor (pointSkeinRel x v z δ)).map
        (A ◁ ∑ i, c i • (FreeLinear.single (t i) : U ⟶ W)) = 0 :=
      (functor_map_eq_zero_iff _).2 (e ▸ Submodule.subset_span (.mk h (isInserted_draw A.obj t)))
    rw [Functor.map_comp, Functor.map_comp, h0, Limits.zero_comp, Limits.comp_zero]
  | zero => exact Functor.map_zero _ _ _
  | add f g _ _ hf hg => rw [Functor.map_add, hf, hg, add_zero]
  | smul r f _ hf => rw [Functor.map_smul, hf, smul_zero]

/-- The relations that hold between framed point sets are those of the skein category. -/
theorem mem_of_map_eq_zero {X Y : FreeLinear k FT} {f : X ⟶ Y}
    (hf : (drawLinear k ⋙ Quotient.functor (pointSkeinRel x v z δ)).map f = 0) :
    f ∈ (Homfly.skeinTensorIdeal k x v z δ).hom X Y := by
  have key : Submodule.span k {h : (drawLinear k).obj X ⟶ (drawLinear k).obj Y |
      CubeRelation x v z δ h} ≤ ((Homfly.skeinTensorIdeal k x v z δ).hom X Y).map
        ((drawLinear k).mapLinearMap k) := by
    refine Submodule.span_le.2 ?_
    rintro _ @⟨u, w, n, c, t, T, h, hT⟩
    rcases isEmpty_or_nonempty (Fin n) with hn | ⟨⟨i₀⟩⟩
    · rw [Finset.univ_eq_empty, Finset.sum_empty]
      exact zero_mem _
    choose T' hT' using fun i => drawFunctor.map_surjective (T i)
    obtain rfl := funext hT'
    obtain ⟨p, α, β, hαβ⟩ := hT.exists_placed k i₀
    have hs := (Homfly.skeinTensorIdeal k x v z δ).tensor_mem (X := ⟨FT.of u⟩) (Y := ⟨FT.of w⟩)
      (TensorIdeal.subset_generate _ _ _ (skeinRelator_iff.2 ⟨n, c, t, h, rfl⟩))
      (𝟙 (⟨FT.of p⟩ : FreeLinear k FT)) |>.2
    rw [id_tensorHom] at hs
    have hs' := ((Homfly.skeinTensorIdeal k x v z δ).comp_mem
      ((Homfly.skeinTensorIdeal k x v z δ).comp_mem hs β 0).2 0 α).1
    refine ⟨∑ i, c i • FreeLinear.single (T' i), ?_, ?_⟩
    · have e : (∑ i, c i • FreeLinear.single (T' i) : X ⟶ Y) = α ≫ (⟨FT.of p⟩ ◁ ∑ i, c i •
          (FreeLinear.single (t i) : (⟨FT.of u⟩ : FreeLinear k FT) ⟶ ⟨FT.of w⟩)) ≫ β := by
        rw [CategoryTheory.whiskerLeft_sum, Preadditive.sum_comp, Preadditive.comp_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [MonoidalLinear.whiskerLeft_smul, FreeLinear.whiskerLeft_single, Linear.smul_comp,
          Linear.comp_smul]
        exact congrArg _ (hαβ i)
      exact e ▸ hs'
    · rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul]
      exact congrArg _ (drawLinear_single (T' i))
  obtain ⟨f', hf', e⟩ := key ((functor_map_eq_zero_iff _).1 hf)
  exact (drawLinear_bijective X Y).1 e ▸ hf'

/-- The functor from the skein category of sign words to the skein category of all framed point
sets: a sign word goes to the row of its points. -/
def pointFunctor : Homfly.SkeinCategory k x v z δ ⥤ PointSkein k x v z δ :=
  (Homfly.skeinTensorIdeal k x v z δ).lift
    (drawLinear k ⋙ Quotient.functor (pointSkeinRel x v z δ)) fun _ => map_eq_zero_of_mem x v z δ

instance : (pointFunctor x v z δ).Additive :=
  TensorIdeal.lift_additive _ _ _

instance : (pointFunctor x v z δ).Linear k :=
  TensorIdeal.lift_linear _ _ _

/-- **Sign words suffice.** The skein category of sign words is equivalent to the skein category of
all framed point sets. -/
instance : (pointFunctor x v z δ).IsEquivalence :=
  TensorIdeal.lift_isEquivalence _ _ _ (fun _ => mem_of_map_eq_zero x v z δ) (fun {X Y} g => by
    obtain ⟨g, rfl⟩ := (Quotient.functor _).map_surjective g
    obtain ⟨f, rfl⟩ := (drawLinear_bijective X Y).2 g
    exact ⟨f, rfl⟩) fun ⟨⟨A⟩⟩ => by
    obtain ⟨u, ⟨e⟩⟩ := exists_iso_row A
    exact ⟨⟨FT.of u⟩, ⟨(pointClass k x v z δ).mapIso e⟩⟩

/-- The class of a framed tangle between sign words goes to the class of its drawings. -/
theorem pointFunctor_map_mk {u w : List Bool} (T : FT.of u ⟶ FT.of w) :
    (pointFunctor x v z δ).map (Homfly.SkeinCategory.mk x v z δ T) =
      (pointClass k x v z δ).map (drawFunctor.map T) :=
  congrArg (Quotient.functor (pointSkeinRel x v z δ)).map (drawLinear_single T)

end Field

end FurtherTheory.HomflySkein

end
