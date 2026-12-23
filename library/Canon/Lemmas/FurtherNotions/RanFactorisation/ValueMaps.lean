import Canon.Lemmas.FurtherNotions.RanFactorisation.DiagramOverBase
import Canon.Lemmas.FurtherNotions.RanFactorisation.ValuesOver

/-!
# Maps out of the values of a diagram

Let `F` be a diagram of simplicial sets on the target of a functor `G`.  Natural maps from the
values of `F` at the images under `G` to a space give a map to this space from every simplicial set
over the source of `G` with a map to the relative nerve of `F`.

## Main definitions and results

* `FurtherNotions.valuesDesc`: the map.
* `FurtherNotions.valuesDesc_comp`: its points in a base.
* `FurtherNotions.comp_valuesDesc`: its value over a constant chain.
-/

universe w

open CategoryTheory SSet Simplicial Opposite InfinityCat.Monadicity

open Export (relativeNerve)

noncomputable section

namespace FurtherNotions

variable {C I : Type w} [Category.{0} C] [SmallCategory I] {G : C ⥤ I} {F : I ⥤ SSet.{w}}
  {B K Y Z : SSet.{w}} {b : Z ⟶ nerve C}

/-- The transition between the last values of a chain comes from one between its last objects. -/
theorem exists_map_eq_lastTransition (b : Z ⟶ nerve C) {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m)
    (z : Z.obj n) :
    ∃ t : (b.app m (Z.map θ z) : ComposableArrows C m.unop.len).obj (Fin.last _) ⟶
        (b.app n z : ComposableArrows C n.unop.len).obj (Fin.last _),
      G.map t = lastTransition (b ≫ largeNerveMap G) θ.unop z := by
  have e : b.app m (Z.map θ z) = (nerve C).map θ (b.app n z) := NatTrans.naturality_apply b θ z
  refine ⟨eqToHom (congrArg (fun σ : ComposableArrows C m.unop.len => σ.obj (Fin.last _)) e) ≫
    (b.app n z : ComposableArrows C n.unop.len).map (homOfLE (Fin.le_last _)), ?_⟩
  exact (G.map_comp _ _).trans (congrArg (· ≫ _) (eqToHom_map G _))

variable (s : Z ⟶ relativeNerve F)
  (h : s ≫ Export.relativeNerve.proj F = b ≫ largeNerveMap G)
  (ε : G ⋙ F ⟶ (Functor.const C).obj K)

/-- **The map out of the values of a diagram** given by natural maps of these. -/
def valuesDesc : Z ⟶ K where
  app n := ↾fun z => (ε.app ((b.app n z : ComposableArrows C n.unop.len).obj (Fin.last _))).app n
    ((Family.ofHom s h).val n.unop z)
  naturality n m θ := ConcreteCategory.hom_ext _ _ fun z => by
    obtain ⟨t, ht⟩ := exists_map_eq_lastTransition (G := G) b θ z
    refine Eq.trans ?_ (NatTrans.naturality_apply (ε.app _) θ _)
    refine Eq.trans ?_ (congrArg ((ε.app _).app m) ((Family.ofHom s h).compat θ.unop z))
    rw [← ht]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (ε.naturality t) m) _).symm

/-- It lies over a base if the maps of the values do. -/
theorem valuesDesc_comp (β : F ⟶ (Functor.const I).obj B) {a : K ⟶ B}
    (ha : ∀ c, ε.app c ≫ a = β.app (G.obj c)) :
    valuesDesc s h ε ≫ a = s ≫ relativeNerveDesc β := by
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun z => ?_
  refine Eq.trans ?_ (relativeNerveDesc_app β s h n.unop z).symm
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (ha _) n) _

/-- **Over a constant chain** the map is that of the value at its object. -/
theorem comp_valuesDesc {d : Y ⟶ Z} {c : C} {v : Y ⟶ F.obj (G.obj c)}
    (hd : d ≫ b = SSet.const (nerveEquiv.symm c)) (hv : d ≫ s = v ≫ valueIncl F (G.obj c)) :
    d ≫ valuesDesc s h ε = v ≫ ε.app c := by
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun y => ?_
  have e : (b.app n (d.app n y) : ComposableArrows C n.unop.len).obj (Fin.last _) = c := congrArg
    (fun σ : Y ⟶ nerve C => (σ.app n y : ComposableArrows C n.unop.len).obj (Fin.last _)) hd
  have h₁ : (d ≫ s) ≫ Export.relativeNerve.proj F = SSet.const (objVertex (G.obj c)) := by
    rw [hv, Category.assoc, valueIncl_proj, SSet.comp_const]
  have h₂ : ∀ (σ : Y ⟶ relativeNerve F)
      (hσ : σ ≫ Export.relativeNerve.proj F = SSet.const (objVertex (G.obj c))),
      σ = v ≫ valueIncl F _ → (Family.ofHom σ hσ).val n.unop y = v.app n y := by
    rintro _ _ rfl
    exact congrArg (fun φ : Family _ F => φ.val n.unop (v.app n y)) (constFamily F _).ofHom_toHom
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (ε.naturality (eqToHom e)) n) _).symm.trans
    (congrArg ((ε.app c).app n) (Eq.trans ?_ (h₂ _ h₁ hv)))
  refine Eq.trans ?_ (Family.ofHom_congr (d ≫ s)
    ((Category.assoc _ _ _).trans (congrArg (d ≫ ·) h)) h₁ n.unop y).symm
  exact congrArg (fun g => (F.map g).app n _) (eqToHom_map G e)

end FurtherNotions

end
