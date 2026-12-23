import Canon.Lemmas.InfinityCat.RelativeNerveKanFibration
import Canon.Lemmas.InfinityCat.RelativeNerveReindex

/-!
# Relative nerves of diagrams over a base

A diagram of simplicial sets over a base has a relative nerve over the nerve of its index category
and over the base.  When its values are left fibrations over the base, so is the relative nerve over
the product.

## Main definitions and results

* `FurtherNotions.relativeNerveDesc`: the map to the base.
* `FurtherNotions.leftFibrations_relativeNerveDesc`: the relative nerve is a left fibration.
-/

universe w

open CategoryTheory Limits SSet Simplicial Opposite CartesianMonoidalCategory
  InfinityCat.Monadicity

open Export (RelativeNerveSimplex relativeNerve)

noncomputable section

namespace FurtherNotions

variable {I : Type w} [SmallCategory I] {F : I ⥤ SSet.{w}} {B K : SSet.{w}}
  (ε : F ⟶ (Functor.const I).obj B)

/-- The point of the base under a component of a simplex of the relative nerve. -/
private theorem desc_family_congr {n k : SimplexCategory} (s : RelativeNerveSimplex F n)
    {θ θ' : k ⟶ n} (h : θ = θ') :
    (ε.app _).app (op k) (s.family k θ) = (ε.app _).app (op k) (s.family k θ') := by
  subst h
  rfl

/-- The map of the relative nerve of a diagram over a base to the base. -/
def relativeNerveDesc : relativeNerve F ⟶ B where
  app n := ↾fun s : RelativeNerveSimplex F n.unop => (ε.app _).app n (s.family n.unop (𝟙 _))
  naturality n m θ := ConcreteCategory.hom_ext _ _ fun (s : RelativeNerveSimplex F n.unop) => by
    refine Eq.trans ?_ (NatTrans.naturality_apply (ε.app (s.chain.obj (Fin.last n.unop.len))) θ
      (s.family n.unop (𝟙 _)))
    refine Eq.trans ?_ (congrArg ((ε.app _).app m) (s.compat n.unop m.unop θ.unop (𝟙 _)))
    refine (desc_family_congr ε s ((Category.id_comp θ.unop).trans
      (Category.comp_id θ.unop).symm)).trans ?_
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (ε.naturality (s.chain.map
      (homOfLE (((θ.unop ≫ 𝟙 _).toOrderHom (Fin.last m.unop.len)).le_last)))) m)
        (s.family m.unop (θ.unop ≫ 𝟙 _))).symm

/-- The value of the map at a family. -/
theorem relativeNerveDesc_app {b : K ⟶ nerve I} (σ : K ⟶ relativeNerve F)
    (h : σ ≫ Export.relativeNerve.proj F = b) (k : SimplexCategory) (a : K.obj (op k)) :
    (σ ≫ relativeNerveDesc ε).app (op k) a =
      (ε.app _).app (op k) ((Family.ofHom σ h).val k a) := by
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (ε.naturality (eqToHom
    (congrArg (fun c : ComposableArrows I k.len => c.obj (Fin.last _)) (simplexAt_chain σ h a))))
      (op k)) ((simplexAt σ a).family k (𝟙 k))).symm

/-- Values pushed to the last object lie over the same points of the base. -/
theorem pushLast_desc {n : SimplexCategory} (b : stdSimplex.obj n ⟶ nerve I)
    (g : K ⟶ stdSimplex.obj n) (σ : K ⟶ relativeNerve F)
    (h : σ ≫ Export.relativeNerve.proj F = g ≫ b) :
    pushLast b g σ h ≫ ε.app _ = σ ≫ relativeNerveDesc ε := by
  refine SSet.hom_ext fun k => ConcreteCategory.hom_ext _ _ fun a => ?_
  refine Eq.trans ?_ (relativeNerveDesc_app ε σ h k.unop a).symm
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    (ε.naturality (toLast b (g.app (op k.unop) a))) k) ((Family.ofHom σ h).val k.unop a)

/-- **The relative nerve of a diagram of left fibrations over a base is a left fibration** over the
nerve of the index category and the base. -/
theorem leftFibrations_relativeNerveDesc (hε : ∀ i, leftFibrations (ε.app i)) :
    leftFibrations (lift (Export.relativeNerve.proj F) (relativeNerveDesc ε)) := by
  rintro _ _ _ ⟨i, hn⟩
  constructor
  intro σ τ sq
  have h₁ : σ ≫ Export.relativeNerve.proj F = Λ[_, i].ι ≫ τ ≫ fst _ _ := by
    rw [← lift_fst (Export.relativeNerve.proj F) (relativeNerveDesc ε), ← Category.assoc, sq.w,
      Category.assoc]
  have h₂ : σ ≫ relativeNerveDesc ε = Λ[_, i].ι ≫ τ ≫ snd _ _ := by
    rw [← lift_snd (Export.relativeNerve.proj F) (relativeNerveDesc ε), ← Category.assoc, sq.w,
      Category.assoc]
  have sq' : CommSq (pushLast (τ ≫ fst _ _) _ σ h₁) Λ[_, i].ι (ε.app _) (τ ≫ snd _ _) :=
    ⟨(pushLast_desc ε _ _ σ h₁).trans h₂⟩
  have := (hε _ _ (.intro i hn)).sq_hasLift sq'
  obtain ⟨L, hL, hLA, hLl⟩ := exists_extension_of_last _ (last_mem_of_notMem_horn hn.ne) σ h₁
    sq'.lift sq'.fac_left
  refine ⟨⟨⟨L, hLA, CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩⟩⟩
  · rw [Category.assoc, lift_fst, hL, Category.id_comp]
  · rw [Category.assoc, lift_snd, ← pushLast_desc ε _ _ L hL, hLl, sq'.fac_right]

end FurtherNotions

end
