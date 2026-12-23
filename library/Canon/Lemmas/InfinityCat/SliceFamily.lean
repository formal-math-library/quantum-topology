import Canon.InfinityCat.OperadFibration
import Canon.Lemmas.CobordismProgram.SequentialWeakEquivalence
import Canon.Lemmas.InfinityCat.CatColimits.CylinderSheaf
import Canon.Lemmas.InfinityCat.CatLimits.SimplexSheafOver
import Canon.Lemmas.InfinityCat.CoherentQuasiHorn
import Canon.Lemmas.InfinityCat.CompactObjects.SliceOver
import Canon.Lemmas.InfinityCat.Filtered.LeftKan
import Canon.Lemmas.InfinityCat.KanFibrationIsofibration

/-!
# Cocones with a given vertex, as a family over the shapes

For a diagram on a small shape `K` in a simplicial set `D` and a vertex `x` of `D`, the cocones
with vertex `x` under the restrictions of the diagram depend contravariantly on the simplicial
sets over `K`. They are determined by the restrictions to simplices, and if `D` is a quasicategory
restriction along a monomorphism is a Kan fibration of Kan complexes.

## Main definitions and results

* `InfinityCat.sliceFamily q x`: the functor.
* `InfinityCat.isSheafOnSimplicesOver_sliceFamily`: it is glued on simplices.
* `InfinityCat.isIsofibration_sliceFamily_map`: restriction along a monomorphism.
-/

universe v u w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet Limits
  HomotopicalAlgebra SSet.modelCategoryQuillen

namespace InfinityCat

variable {D : SSet.{max u v}} {K : SSet.{v}} (q : SSet.uliftFunctor.{u, v}.obj K ⟶ D)
  (x : D _⦋0⦌)

/-- A diagram on a shape over its shape. -/
noncomputable abbrev shapeDiagram (C : Over K) : SSet.uliftFunctor.{u, v}.obj C.left ⟶ D :=
  SSet.uliftFunctor.{u, v}.map C.hom ≫ q

theorem shapeDiagram_comp {C C' : Over K} (g : C ⟶ C') :
    SSet.uliftFunctor.{u, v}.map g.left ≫ shapeDiagram q C' = shapeDiagram q C := by
  rw [shapeDiagram, shapeDiagram, ← Category.assoc, ← Functor.map_comp, Over.w]

/-- Restriction of cocones with vertex `x` along a map over the shape. -/
noncomputable def sliceFamilyMap {C C' : Over K} (g : C ⟶ C') :
    sliceOver (SSet.const x : (Δ[0] : SSet.{max u v}) ⟶ D) (shapeDiagram q C') ⟶
      sliceOver (SSet.const x : (Δ[0] : SSet.{max u v}) ⟶ D) (shapeDiagram q C) :=
  sliceOver.restrict _ (SSet.uliftFunctor.{u, v}.map g.left) (shapeDiagram_comp q g)

/-- The cocones with vertex `x`, as a functor of the shapes over `K`. -/
noncomputable def sliceFamily : (Over K)ᵒᵖ ⥤ SSet.{max u v} where
  obj C := sliceOver (SSet.const x : (Δ[0] : SSet.{max u v}) ⟶ D) (shapeDiagram q C.unop)
  map g := sliceFamilyMap q x g.unop
  map_id C := by
    obtain ⟨G, h₀, h₁, hf⟩ := sliceOver.exists_hom_eq
      (𝟙 (sliceOver (SSet.const x : (Δ[0] : SSet.{max u v}) ⟶ D) (shapeDiagram q C.unop)))
    refine (Category.id_comp _).symm.trans ((congrArg (· ≫ _) hf.symm).trans
      (((sliceOver.hom_restrict _ _ _ _ _ _).trans ?_).trans hf))
    congr 1
  map_comp {C C' C''} g g' := by
    obtain ⟨G, h₀, h₁, hf⟩ := sliceOver.exists_hom_eq
      (𝟙 (sliceOver (SSet.const x : (Δ[0] : SSet.{max u v}) ⟶ D) (shapeDiagram q C.unop)))
    refine ((Category.id_comp _).symm.trans ((congrArg (· ≫ _) hf.symm).trans
      (sliceOver.hom_restrict _ _ _ _ _ _))).trans (Eq.trans ?_
        ((congrArg (· ≫ sliceFamilyMap q x g'.unop) (((Category.id_comp _).symm.trans
          ((congrArg (· ≫ sliceFamilyMap q x g.unop) hf.symm).trans
            (sliceOver.hom_restrict _ _ _ _ _ _))))).trans
              (sliceOver.hom_restrict _ _ _ _ _ _)).symm)
    congr 1

variable {q x}

/-- Families of cocones with equal cylinders are equal. -/
theorem sliceOver_hom_congr {E N W : SSet.{w}} {y : E _⦋0⦌} {r : N ⟶ E}
    {G G' : (N ⊗ W) ⊗ Δ[1] ⟶ E} {c c' : W ⟶ Δ[0]} {h₀ : ι₀ ≫ G = fst N W ≫ r}
    {h₁ : ι₁ ≫ G = snd N W ≫ c ≫ SSet.const y} {h₀' : ι₀ ≫ G' = fst N W ≫ r}
    {h₁' : ι₁ ≫ G' = snd N W ≫ c' ≫ SSet.const y} (h : G = G') :
    sliceOver.hom G c h₀ h₁ = sliceOver.hom G' c' h₀' h₁' := by
  subst h
  obtain rfl : c = c' := stdSimplex.isTerminalObj₀.hom_ext _ _
  rfl

/-- The restriction of a family of cocones, on cylinders. -/
theorem hom_sliceFamilyMap_iff {C C' : Over K} {g : C ⟶ C'} {W : SSet.{max u v}}
    {G : (SSet.uliftFunctor.{u, v}.obj C'.left ⊗ W) ⊗ Δ[1] ⟶ D} {c : W ⟶ Δ[0]}
    {h₀ : ι₀ ≫ G = fst _ W ≫ shapeDiagram q C'} {h₁ : ι₁ ≫ G = snd _ W ≫ c ≫ SSet.const x}
    {G' : (SSet.uliftFunctor.{u, v}.obj C.left ⊗ W) ⊗ Δ[1] ⟶ D} {c' : W ⟶ Δ[0]}
    {h₀' : ι₀ ≫ G' = fst _ W ≫ shapeDiagram q C}
    {h₁' : ι₁ ≫ G' = snd _ W ≫ c' ≫ SSet.const x} :
    sliceOver.hom G c h₀ h₁ ≫ sliceFamilyMap q x g = sliceOver.hom G' c' h₀' h₁' ↔
      (SSet.uliftFunctor.{u, v}.map g.left ▷ W) ▷ Δ[1] ≫ G = G' :=
  ⟨fun e => sliceOver.hom_inj ((sliceOver.hom_restrict _ _ _ _ _ _).symm.trans e),
    fun e => (sliceOver.hom_restrict _ _ _ _ _ _).trans (sliceOver_hom_congr e)⟩

/-- Maps out of a product with a shape are determined on the simplices of the shape. -/
theorem uliftProduct_hom_ext {L : SSet.{v}} {W X : SSet.{max u v}}
    {f f' : SSet.uliftFunctor.{u, v}.obj L ⊗ W ⟶ X}
    (h : ∀ (n : ℕ) (t : (Δ[n] : SSet.{v}) ⟶ L),
      SSet.uliftFunctor.{u, v}.map t ▷ W ≫ f = SSet.uliftFunctor.{u, v}.map t ▷ W ≫ f') :
    f = f' :=
  NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun z => by
    have e : (SSet.uliftFunctor.{u, v}.map
        (SSet.yonedaEquiv.symm z.1.down : (Δ[d.unop.len] : SSet.{v}) ⟶ L) ▷ W).app d
        (⟨SSet.yonedaEquiv (𝟙 (Δ[d.unop.len] : SSet.{v}))⟩, z.2) = z :=
      Prod.ext (ULift.ext _ _ (app_top z.1.down)) rfl
    rw [← e]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (h _ _) d) _)

variable (q x)

/-- Families of cocones with vertex `x` are glued on simplices. -/
theorem isSheafOnSimplicesOver_sliceFamily (W : SSet.{max u v}) :
    IsSheafOnSimplicesOver (sliceFamily q x ⋙ coyoneda.obj (op W)) := by
  intro C f hf
  choose G h₀ h₁ hG using fun n t => sliceOver.exists_hom_eq (f n t)
  have compat : ∀ (m n : ℕ) (θ : (Δ[m] : SSet.{v}) ⟶ Δ[n]) (t : Δ[n] ⟶ C.left),
      (SSet.uliftFunctor.{u, v}.map θ ▷ W) ▷ Δ[1] ≫ G n t = G m (θ ≫ t) := by
    intro m n θ t
    have e : f n t ≫ sliceFamilyMap q x
        (Over.homMk θ : Over.mk ((θ ≫ t) ≫ C.hom) ⟶ Over.mk (t ≫ C.hom)) = f m (θ ≫ t) :=
      hf m n θ t
    rw [← hG n t, ← hG m (θ ≫ t)] at e
    exact (hom_sliceFamilyMap_iff
      (g := (Over.homMk θ : Over.mk ((θ ≫ t) ≫ C.hom) ⟶ Over.mk (t ≫ C.hom)))).1 e
  obtain ⟨H, hH, hH'⟩ := SSet.existsUnique_cylinder.{u, v} G compat
  have e₀ : ι₀ ≫ H = fst _ W ≫ shapeDiagram q C := uliftProduct_hom_ext fun n t => by
    refine (ι₀_comp_assoc _ _).symm.trans ((congrArg (ι₀ ≫ ·) (hH n t)).trans ((h₀ n t).trans ?_))
    rw [whiskerRight_fst_assoc]
    exact congrArg (fst _ W ≫ ·)
      (shapeDiagram_comp q (Over.homMk t : Over.mk (t ≫ C.hom) ⟶ C)).symm
  have e₁ : ι₁ ≫ H = snd _ W ≫ stdSimplex.isTerminalObj₀.from W ≫ SSet.const x :=
    uliftProduct_hom_ext fun n t => by
      refine (ι₁_comp_assoc _ _).symm.trans ((congrArg (ι₁ ≫ ·) (hH n t)).trans ((h₁ n t).trans ?_))
      simp only [comp_const]
  refine ⟨sliceOver.hom H (stdSimplex.isTerminalObj₀.from W) e₀ e₁, fun n t => ?_, fun g hg => ?_⟩
  · rw [← hG n t]
    exact (hom_sliceFamilyMap_iff (g := (Over.homMk t : Over.mk (t ≫ C.hom) ⟶ C))).2 (hH n t)
  obtain ⟨H', e₀', e₁', hH''⟩ := sliceOver.exists_hom_eq g
  rw [← hH'']
  refine sliceOver_hom_congr (hH' H' fun n t =>
    (hom_sliceFamilyMap_iff (g := (Over.homMk t : Over.mk (t ≫ C.hom) ⟶ C))).1
    ((congrArg (· ≫ sliceFamilyMap q x (Over.homMk t : Over.mk (t ≫ C.hom) ⟶ C)) hH'').trans
      ((hg n t).trans (hG n t).symm)))

section Kan

variable [Quasicategory D]

instance kanComplex_sliceFamily_obj (C : (Over K)ᵒᵖ) : KanComplex ((sliceFamily q x).obj C) := by
  have : KanComplex (Δ[0] : SSet.{max u v}) :=
    (HomotopicalAlgebra.isFibrant_iff_of_isTerminal (𝟙 _) stdSimplex.isTerminalObj₀).2 inferInstance
  have : Fibration (sliceOver.proj (SSet.const x : (Δ[0] : SSet.{max u v}) ⟶ D)
      (shapeDiagram q C.unop)) :=
    (sliceOver.leftFibrations_proj (π := (SSet.const x : (Δ[0] : SSet.{max u v}) ⟶ D))
      (q := shapeDiagram q C.unop)).fibration_of_kanComplex
  exact @CobordismProgram.kanComplex_of_fibration _ _ _ ‹Fibration _› _

/-- Restriction of cocones with vertex `x` along a monomorphism is a Kan fibration. -/
theorem fibration_sliceFamily_map {C C' : Over K} (g : C ⟶ C') [Mono g.left] :
    Fibration ((sliceFamily q x).map g.op) :=
  have : Mono (SSet.uliftFunctor.{u, v}.map g.left) :=
    have : ∀ m, Mono ((SSet.uliftFunctor.{u, v}.map g.left).app m) := fun m =>
      (mono_iff_injective _).2 fun _ _ h =>
        ULift.ext _ _ ((mono_iff_injective (g.left.app m)).1 inferInstance (congrArg ULift.down h))
    NatTrans.mono_of_mono_app _
  have : KanComplex (sliceOver (SSet.const x : (Δ[0] : SSet.{max u v}) ⟶ D) (shapeDiagram q C)) :=
    kanComplex_sliceFamily_obj q x (op C)
  SSet.leftFibrations.fibration_of_kanComplex
    (sliceOver.leftFibrations_restrict _ (shapeDiagram_comp q g))

/-- Restriction of cocones with vertex `x` along a monomorphism is an isofibration. -/
theorem isIsofibration_sliceFamily_map {C C' : Over K} (g : C ⟶ C') [Mono g.left] :
    InfinityCat.IsIsofibration ((sliceFamily q x).map g.op) :=
  have := fibration_sliceFamily_map q x g
  isIsofibration_of_fibration _

end Kan

end InfinityCat
