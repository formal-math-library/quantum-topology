import Canon.InfinityCat.ClassifyingFibration
import Canon.Lemmas.InfinityCat.CatColimits.CylinderSheaf
import Canon.Lemmas.InfinityCat.CatLimits.SimplexSheafOver
import Canon.Lemmas.InfinityCat.CoherentApexNerve
import Canon.Lemmas.InfinityCat.CompactObjects.SliceOver

/-!
# Cocones with a fixed apex, as a family over the shapes

For a diagram of infinity-categories and an infinity-category `T` the cocones with apex `T` under
its restrictions form a contravariant functor of the shapes over its shape.  A family of such
cocones is the compatible family of its restrictions to simplices.

## Main definitions and results

* `InfinityCat.coconeFamily p T`: the functor.
* `InfinityCat.isSheafOnSimplicesOver_coconeFamily`: it is glued on simplices.
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
  CoherentNerve

namespace InfinityCat

variable {K : SSet.{w}} (p : SSet.uliftFunctor.{w + 1, w}.obj K ⟶ CatInfty.{w}) (T : CatObj.{w})

/-- The apex, as a family of objects indexed by the point. -/
noncomputable abbrev apexMap : (Δ[0] : SSet.{w + 1}) ⟶ CatInfty.{w} :=
  SSet.const (CoherentNerve.vertexOf (C := CatObj.{w}) T)

/-- The diagram on a shape over the shape. -/
noncomputable abbrev overDiagram (C : Over K) :
    SSet.uliftFunctor.{w + 1, w}.obj C.left ⟶ CatInfty.{w} :=
  SSet.uliftFunctor.{w + 1, w}.map C.hom ≫ p

theorem overDiagram_comp {C D : Over K} (g : C ⟶ D) :
    SSet.uliftFunctor.{w + 1, w}.map g.left ≫ overDiagram p D = overDiagram p C := by
  rw [← Category.assoc, ← Functor.map_comp, Over.w]

/-- Restriction of cocones along a map over the shape. -/
noncomputable def coconeRestrict {C D : Over K} (g : C ⟶ D) :
    sliceOver (apexMap T) (overDiagram p D) ⟶ sliceOver (apexMap T) (overDiagram p C) :=
  sliceOver.restrict (apexMap T) (SSet.uliftFunctor.{w + 1, w}.map g.left) (overDiagram_comp p g)

theorem coconeRestrict_id (C : Over K) : coconeRestrict p T (𝟙 C) = 𝟙 _ := by
  obtain ⟨G, h₀, h₁, hf⟩ := sliceOver.exists_hom_eq (𝟙 (sliceOver (apexMap T) (overDiagram p C)))
  refine (Category.id_comp _).symm.trans ((congrArg (· ≫ coconeRestrict p T (𝟙 C)) hf.symm).trans
    (((sliceOver.hom_restrict _ _ _ _ _ _).trans ?_).trans hf))
  congr 1

theorem coconeRestrict_comp {C D E : Over K} (g : C ⟶ D) (g' : D ⟶ E) :
    coconeRestrict p T (g ≫ g') = coconeRestrict p T g' ≫ coconeRestrict p T g := by
  obtain ⟨G, h₀, h₁, hf⟩ := sliceOver.exists_hom_eq (𝟙 (sliceOver (apexMap T) (overDiagram p E)))
  refine ((Category.id_comp _).symm.trans ((congrArg (· ≫ coconeRestrict p T (g ≫ g')) hf.symm).trans
    (sliceOver.hom_restrict _ _ _ _ _ _))).trans (Eq.trans ?_
    ((congrArg (· ≫ coconeRestrict p T g) (((Category.id_comp _).symm.trans
      ((congrArg (· ≫ coconeRestrict p T g') hf.symm).trans
        (sliceOver.hom_restrict _ _ _ _ _ _))))).trans (sliceOver.hom_restrict _ _ _ _ _ _)).symm)
  congr 1

/-- Cocones with apex `T` under the restricted diagrams, as a functor of the shapes over the
base. -/
noncomputable def coconeFamily : (Over K)ᵒᵖ ⥤ SSet.{w + 1} where
  obj C := sliceOver (apexMap T) (overDiagram p C.unop)
  map g := coconeRestrict p T g.unop
  map_id C := coconeRestrict_id p T C.unop
  map_comp g g' := coconeRestrict_comp p T g'.unop g.unop

variable {p T}

/-- Families of cocones with equal cylinders are equal. -/
theorem coconeFamily_hom_congr {C : Over K} {W : SSet.{w + 1}}
    {G G' : (SSet.uliftFunctor.{w + 1, w}.obj C.left ⊗ W) ⊗ Δ[1] ⟶ CatInfty.{w}} {c c' : W ⟶ Δ[0]}
    {h₀ : ι₀ ≫ G = fst _ W ≫ overDiagram p C} {h₁ : ι₁ ≫ G = snd _ W ≫ c ≫ apexMap T}
    {h₀' : ι₀ ≫ G' = fst _ W ≫ overDiagram p C} {h₁' : ι₁ ≫ G' = snd _ W ≫ c' ≫ apexMap T}
    (h : G = G') : sliceOver.hom G c h₀ h₁ = sliceOver.hom G' c' h₀' h₁' := by
  subst h
  obtain rfl : c = c' := stdSimplex.isTerminalObj₀.hom_ext _ _
  rfl

/-- The restriction of a family of cocones, on cylinders. -/
theorem cylinder_restrict {C D : Over K} {g : C ⟶ D} {W : SSet.{w + 1}}
    {G : (SSet.uliftFunctor.{w + 1, w}.obj D.left ⊗ W) ⊗ Δ[1] ⟶ CatInfty.{w}} {c : W ⟶ Δ[0]}
    {h₀ : ι₀ ≫ G = fst _ W ≫ overDiagram p D} {h₁ : ι₁ ≫ G = snd _ W ≫ c ≫ apexMap T}
    {G' : (SSet.uliftFunctor.{w + 1, w}.obj C.left ⊗ W) ⊗ Δ[1] ⟶ CatInfty.{w}} {c' : W ⟶ Δ[0]}
    {h₀' : ι₀ ≫ G' = fst _ W ≫ overDiagram p C} {h₁' : ι₁ ≫ G' = snd _ W ≫ c' ≫ apexMap T} :
    sliceOver.hom G c h₀ h₁ ≫ coconeRestrict p T g = sliceOver.hom G' c' h₀' h₁' ↔
      (SSet.uliftFunctor.{w + 1, w}.map g.left ▷ W) ▷ Δ[1] ≫ G = G' :=
  ⟨fun e => sliceOver.hom_inj ((sliceOver.hom_restrict _ _ _ _ _ _).symm.trans e),
    fun e => (sliceOver.hom_restrict _ _ _ _ _ _).trans (coconeFamily_hom_congr e)⟩

/-- A point of a cylinder end lies in the end of the cylinder on a simplex. -/
theorem whisker_app_top {L : SSet.{w}} {W : SSet.{w + 1}} {d : SimplexCategoryᵒᵖ}
    (z : (SSet.uliftFunctor.{w + 1, w}.obj L ⊗ W).obj d) :
    (SSet.uliftFunctor.{w + 1, w}.map
        (SSet.yonedaEquiv.symm z.1.down : (Δ[d.unop.len] : SSet.{w}) ⟶ L) ▷ W).app d
      (⟨SSet.yonedaEquiv (𝟙 (Δ[d.unop.len] : SSet.{w}))⟩, z.2) = z :=
  Prod.ext (ULift.ext _ _ (app_top z.1.down)) rfl

/-- An end of a cylinder on a shape is determined by the ends on the simplices. -/
theorem end_ext {L : SSet.{w}} {W X : SSet.{w + 1}}
    {f f' : SSet.uliftFunctor.{w + 1, w}.obj L ⊗ W ⟶ X}
    (h : ∀ (n : ℕ) (t : (Δ[n] : SSet.{w}) ⟶ L),
      SSet.uliftFunctor.{w + 1, w}.map t ▷ W ≫ f = SSet.uliftFunctor.{w + 1, w}.map t ▷ W ≫ f') :
    f = f' :=
  NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun z => by
    rw [← whisker_app_top z]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (h _ _) d) _)

/-- A map out of the cylinder on a shape that restricts to families of cocones on its simplices
gives a family of cocones on the shape. -/
theorem ends_of_simplices {C : Over K} {W : SSet.{w + 1}}
    (H : (SSet.uliftFunctor.{w + 1, w}.obj C.left ⊗ W) ⊗ Δ[1] ⟶ CatInfty.{w})
    (h₀ : ∀ (n : ℕ) (t : (Δ[n] : SSet.{w}) ⟶ C.left),
      ι₀ ≫ (SSet.uliftFunctor.{w + 1, w}.map t ▷ W) ▷ Δ[1] ≫ H =
        fst _ W ≫ overDiagram p (Over.mk (t ≫ C.hom)))
    (h₁ : ∀ (n : ℕ) (t : (Δ[n] : SSet.{w}) ⟶ C.left), ∃ c : W ⟶ Δ[0],
      ι₁ ≫ (SSet.uliftFunctor.{w + 1, w}.map t ▷ W) ▷ Δ[1] ≫ H = snd _ W ≫ c ≫ apexMap T) :
    ι₀ ≫ H = fst _ W ≫ overDiagram p C ∧
      ι₁ ≫ H = snd _ W ≫ stdSimplex.isTerminalObj₀.from W ≫ apexMap T := by
  refine ⟨end_ext fun n t => ?_, end_ext fun n t => ?_⟩
  · refine (ι₀_comp_assoc _ _).symm.trans ((h₀ n t).trans ?_)
    rw [whiskerRight_fst_assoc]
    exact congrArg (fst _ W ≫ ·)
      (overDiagram_comp p (Over.homMk t : Over.mk (t ≫ C.hom) ⟶ C)).symm
  · obtain ⟨c, hc⟩ := h₁ n t
    refine (ι₁_comp_assoc _ _).symm.trans (hc.trans ?_)
    rw [whiskerRight_snd_assoc]
    exact congrArg (fun c : W ⟶ Δ[0] => snd _ W ≫ c ≫ apexMap T)
      (stdSimplex.isTerminalObj₀.hom_ext c _)

/-- A family of cocones is glued from cylinders that agree on the simplices. -/
theorem existsUnique_family {C : Over K} {W : SSet.{w + 1}}
    (x : ∀ (n : ℕ) (t : (Δ[n] : SSet.{w}) ⟶ C.left),
      W ⟶ sliceOver (apexMap T) (overDiagram p (Over.mk (t ≫ C.hom))))
    (hx : ∀ (m n : ℕ) (θ : (Δ[m] : SSet.{w}) ⟶ Δ[n]) (t : Δ[n] ⟶ C.left),
      x n t ≫ coconeRestrict p T
        (Over.homMk θ : Over.mk ((θ ≫ t) ≫ C.hom) ⟶ Over.mk (t ≫ C.hom)) = x m (θ ≫ t)) :
    ∃! f : W ⟶ sliceOver (apexMap T) (overDiagram p C), ∀ (n : ℕ) (t : Δ[n] ⟶ C.left),
      f ≫ coconeRestrict p T (Over.homMk t : Over.mk (t ≫ C.hom) ⟶ C) = x n t := by
  choose G h₀ h₁ hG using fun n t => sliceOver.exists_hom_eq (x n t)
  have compat : ∀ (m n : ℕ) (θ : (Δ[m] : SSet.{w}) ⟶ Δ[n]) (t : Δ[n] ⟶ C.left),
      (SSet.uliftFunctor.{w + 1, w}.map θ ▷ W) ▷ Δ[1] ≫ G n t = G m (θ ≫ t) := by
    intro m n θ t
    have e := hx m n θ t
    rw [← hG n t, ← hG m (θ ≫ t)] at e
    exact (cylinder_restrict
      (g := (Over.homMk θ : Over.mk ((θ ≫ t) ≫ C.hom) ⟶ Over.mk (t ≫ C.hom)))).1 e
  obtain ⟨H, hH, hH'⟩ := SSet.existsUnique_cylinder.{w + 1, w} G compat
  obtain ⟨e₀, e₁⟩ := ends_of_simplices (p := p) (T := T) H
    (fun n t => (congrArg (ι₀ ≫ ·) (hH n t)).trans (h₀ n t))
    (fun n t => ⟨_, (congrArg (ι₁ ≫ ·) (hH n t)).trans (h₁ n t)⟩)
  refine ⟨sliceOver.hom H (stdSimplex.isTerminalObj₀.from W) e₀ e₁, fun n t => ?_, fun f hf => ?_⟩
  · rw [← hG n t]
    exact (cylinder_restrict (g := (Over.homMk t : Over.mk (t ≫ C.hom) ⟶ C))).2 (hH n t)
  obtain ⟨H', e₀', e₁', hH''⟩ := sliceOver.exists_hom_eq f
  rw [← hH'']
  refine coconeFamily_hom_congr (hH' H' fun n t =>
    (cylinder_restrict (g := (Over.homMk t : Over.mk (t ≫ C.hom) ⟶ C))).1
    ((congrArg (· ≫ coconeRestrict p T (Over.homMk t : Over.mk (t ≫ C.hom) ⟶ C)) hH'').trans
      ((hf n t).trans (hG n t).symm)))

variable (p T)

/-- Families of cocones are glued on simplices. -/
theorem isSheafOnSimplicesOver_coconeFamily (W : SSet.{w + 1}) :
    IsSheafOnSimplicesOver (coconeFamily p T ⋙ coyoneda.obj (op W)) :=
  fun _ x hx => existsUnique_family x hx

end InfinityCat
