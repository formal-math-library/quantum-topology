/-
The braided functor from the linear product of a family induced by a multilinear functor.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.PiProduct
import Canon.Lemmas.FurtherTheory.RTDefect.FamilyFunctors

/-!
# The functor from the linear product of a family induced by a multilinear functor

A functor on the families of objects of `k`-linear categories that is multilinear on morphisms
induces a linear functor on their linear product (`FurtherTheory.RTDefect.multilinearLift`).  The
induced functor is monoidal or braided when the given one is.
-/

open CategoryTheory MonoidalCategory DefectTQFT.RTDefect PiTensorProduct
open Functor.LaxMonoidal
open scoped TensorProduct

noncomputable section

universe v u u'

namespace FurtherTheory.RTDefect

variable {k : Type v} [Field k] {ι : Type} {C : ι → Type u}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  {E : Type u'} [Category.{v} E] [Preadditive E] [Linear k E] {H : (∀ i, C i) ⥤ E}

section Lift

variable (hH : ∀ X Y : ∀ i, C i, ∃ e : (⨂[k] i, (X i ⟶ Y i)) →ₗ[k] (H.obj X ⟶ H.obj Y),
  ∀ f : ∀ i, X i ⟶ Y i, e (tprod k f) = H.map f)

/-- The functor on the linear product of a family that a multilinear functor induces. -/
def multilinearLift : PiLinearProduct k C ⥤ E where
  obj p := H.obj p.obj
  map {p q} s := (hH p.obj q.obj).choose s
  map_id p := ((hH p.obj p.obj).choose_spec _).trans (H.map_id p.obj)
  map_comp {p q r} s t := by
    induction s using PiLinearProduct.hom_induction with
    | add s s' hs hs' => rw [Preadditive.add_comp, map_add, map_add, hs, hs', Preadditive.add_comp]
    | smul_homMk a f =>
      induction t using PiLinearProduct.hom_induction with
      | add t t' ht ht' =>
        rw [Preadditive.comp_add, map_add, map_add, ht, ht', Preadditive.comp_add]
      | smul_homMk b g =>
        rw [Linear.smul_comp, Linear.comp_smul, PiLinearProduct.homMk_comp_homMk, map_smul,
          map_smul, map_smul, map_smul, Linear.smul_comp, Linear.comp_smul]
        refine congrArg (fun x => a • b • x) ?_
        exact ((hH _ _).choose_spec _).trans ((H.map_comp f g).trans
          (congrArg₂ (· ≫ ·) ((hH _ _).choose_spec _) ((hH _ _).choose_spec _)).symm)

/-- The induced functor takes a pure tensor to the value of the multilinear functor. -/
theorem multilinearLift_map_homMk {p q : PiLinearProduct k C} (f : ∀ i, p.obj i ⟶ q.obj i) :
    (multilinearLift hH).map (PiLinearProduct.homMk f) = H.map (X := p.obj) (Y := q.obj) f :=
  (hH p.obj q.obj).choose_spec f

instance multilinearLift_additive : (multilinearLift hH).Additive where
  map_add {p q s t} := (hH p.obj q.obj).choose.map_add s t

instance multilinearLift_linear : (multilinearLift hH).Linear k where
  map_smul {p q} s a := (hH p.obj q.obj).choose.map_smul a s

/-- If the pure tensors of morphisms correspond to all morphisms of the values, the induced functor
is bijective on morphisms. -/
theorem bijective_multilinearLift_map {p q : PiLinearProduct k C}
    (e : (⨂[k] i, (p.obj i ⟶ q.obj i)) ≃ₗ[k] (H.obj p.obj ⟶ H.obj q.obj))
    (he : ∀ f : ∀ i, p.obj i ⟶ q.obj i, e (tprod k f) = H.map f) :
    Function.Bijective ((multilinearLift hH).map : (p ⟶ q) → _) := by
  have h : (hH p.obj q.obj).choose = e.toLinearMap := PiTensorProduct.ext
    (MultilinearMap.ext fun f => ((hH p.obj q.obj).choose_spec f).trans (he f).symm)
  change Function.Bijective (hH p.obj q.obj).choose
  rw [h]
  exact e.bijective

variable [∀ i, MonoidalCategory (C i)] [∀ i, MonoidalPreadditive (C i)]
  [∀ i, MonoidalLinear k (C i)] [MonoidalCategory E] [MonoidalPreadditive E] [MonoidalLinear k E]

/-- The comparison of the induced functor with tensor products, that of the given functor. -/
abbrev liftTensor [H.Monoidal] (p q : PiLinearProduct k C) :
    (multilinearLift hH).obj p ⊗ (multilinearLift hH).obj q ⟶ (multilinearLift hH).obj (p ⊗ q) :=
  μ H p.obj q.obj

/-- The comparison is natural for all morphisms of the linear product. -/
theorem liftTensor_natural [H.Monoidal] {p p' q q' : PiLinearProduct k C} (s : p ⟶ p')
    (t : q ⟶ q') :
    ((multilinearLift hH).map s ⊗ₘ (multilinearLift hH).map t) ≫ liftTensor hH p' q' =
      liftTensor hH p q ≫ (multilinearLift hH).map (s ⊗ₘ t) := by
  induction s using PiLinearProduct.hom_induction with
  | add s s' hs hs' =>
    rw [Functor.map_add, MonoidalPreadditive.add_tensor, Preadditive.add_comp, hs, hs',
      MonoidalPreadditive.add_tensor, Functor.map_add, Preadditive.comp_add]
  | smul_homMk a f =>
    induction t using PiLinearProduct.hom_induction with
    | add t t' ht ht' =>
      rw [Functor.map_add, MonoidalPreadditive.tensor_add, Preadditive.add_comp, ht, ht',
        MonoidalPreadditive.tensor_add, Functor.map_add, Preadditive.comp_add]
    | smul_homMk b g =>
      rw [Functor.map_smul, Functor.map_smul, smul_tensorHom_smul, smul_tensorHom_smul,
        Functor.map_smul, Functor.map_smul, Linear.smul_comp, Linear.smul_comp, Linear.comp_smul,
        Linear.comp_smul]
      refine congrArg (fun x => a • b • x) ?_
      rw [multilinearLift_map_homMk, multilinearLift_map_homMk]
      refine (μ_natural H (X := p.obj) (Y := p'.obj) (X' := q.obj) (Y' := q'.obj) f g).trans ?_
      refine congrArg (μ H p.obj q.obj ≫ ·) ?_
      exact ((congrArg (multilinearLift hH).map (PiLinearProduct.tensorHomₗ_homMk f g)).trans
        (multilinearLift_map_homMk hH _)).symm

/-- The functor that a monoidal multilinear functor induces is monoidal, with the same
comparisons. -/
@[instance_reducible]
def multilinearLiftMonoidal [H.Monoidal] : (multilinearLift hH).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Functor.Monoidal.εIso H
      μIso := fun p q => Functor.Monoidal.μIso H p.obj q.obj
      μIso_hom_natural_left := fun {p p'} s q => by
        have key := liftTensor_natural hH s (𝟙 q)
        rw [(multilinearLift hH).map_id, MonoidalCategory.tensorHom_id,
          MonoidalCategory.tensorHom_id] at key
        exact key
      μIso_hom_natural_right := fun {q q'} p t => by
        have key := liftTensor_natural hH (𝟙 p) t
        rw [(multilinearLift hH).map_id, MonoidalCategory.id_tensorHom,
          MonoidalCategory.id_tensorHom] at key
        exact key
      associativity := fun p q r =>
        (congrArg (fun z => μ H p.obj q.obj ▷ H.obj r.obj ≫ μ H (p.obj ⊗ q.obj) r.obj ≫ z)
          (multilinearLift_map_homMk hH (p := (p ⊗ q) ⊗ r) (q := p ⊗ (q ⊗ r))
            fun i => (α_ (p.obj i) (q.obj i) (r.obj i)).hom)).trans
          (Functor.LaxMonoidal.associativity H p.obj q.obj r.obj)
      left_unitality := fun p => (Functor.LaxMonoidal.left_unitality H p.obj).trans
        (congrArg (fun z => ε H ▷ H.obj p.obj ≫ μ H (𝟙_ (∀ i, C i)) p.obj ≫ z)
          (multilinearLift_map_homMk hH (p := 𝟙_ (PiLinearProduct k C) ⊗ p) (q := p)
            fun i => (λ_ (p.obj i)).hom).symm)
      right_unitality := fun p => (Functor.LaxMonoidal.right_unitality H p.obj).trans
        (congrArg (fun z => H.obj p.obj ◁ ε H ≫ μ H p.obj (𝟙_ (∀ i, C i)) ≫ z)
          (multilinearLift_map_homMk hH (p := p ⊗ 𝟙_ (PiLinearProduct k C)) (q := p)
            fun i => (ρ_ (p.obj i)).hom).symm) }

attribute [local instance] multilinearLiftMonoidal

/-- The functor that a braided multilinear functor induces is braided. -/
@[instance_reducible]
def multilinearLiftBraided [∀ i, BraidedCategory (C i)] [BraidedCategory E] [H.Braided] :
    (multilinearLift hH).Braided where
  braided p q := (congrArg (μ H p.obj q.obj ≫ ·)
    (multilinearLift_map_homMk hH (p := p ⊗ q) (q := q ⊗ p)
      fun i => (β_ (p.obj i) (q.obj i)).hom)).trans
    (Functor.LaxBraided.braided (F := H) p.obj q.obj)

end Lift

end FurtherTheory.RTDefect

end
