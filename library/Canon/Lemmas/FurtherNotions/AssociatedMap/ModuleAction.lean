import Canon.Lemmas.FurtherTheory.LeftTensored.SelfTensored
import Canon.Lemmas.FurtherNotions.AssociatedMap.Actions
import Canon.Lemmas.FurtherNotions.BimoduleTuples.Levels

/-!
# Strict actions on the target of a monoidal functor

Let `f : A ⟶ B` be a monoidal functor that is compatible with strict actions on `A` and `B`.
Families with a marked entry, whose other entries act on `A` and all of whose entries act on `B`,
act on `B` as left tensored over `A`.

## Main results

* `FurtherNotions.AssociatedMap.moduleAction`
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open InfinityCat FurtherTheory.LeftTensored FurtherNotions.BimoduleTuples
open MonoidalClosed (curry uncurry)

noncomputable section

namespace FurtherNotions.AssociatedMap

section Value

variable {I : Type u} [Category.{0} I] {K K' X : SSet.{u}} {h i j : I}

/-- The objects of an action at a map out of the index. -/
abbrev atMap (K : SSet.{u}) (l : i ⟶ j) : K ⟶ K ⊗ nerve (Under i) :=
  lift (𝟙 K) (SSet.const (nerveEquiv.symm (Under.mk l) : (nerve (Under i)) _⦋0⦌))

/-- At a map an action lies over the target. -/
theorem atMap_forget (l : i ⟶ j) : atMap K l ≫ snd _ _ ≫ nerveMap (Under.forget i) =
    SSet.const (nerveEquiv.symm j : (nerve I) _⦋0⦌) :=
  (lift_snd_assoc _ _ _).trans ((SSet.const_comp _ _).trans
    (congrArg SSet.const (ComposableArrows.ext₀ rfl)))

/-- Values at a map are natural in the objects. -/
theorem comp_atMap (φ : K ⟶ K') (l : i ⟶ j) (α : K' ⊗ nerve (Under i) ⟶ X) :
    φ ≫ atMap K' l ≫ α = atMap K l ≫ φ ▷ nerve (Under i) ≫ α :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl

/-- Values at a map of moved chains are those at a composite. -/
theorem atMap_map (g : h ⟶ i) (l : i ⟶ j) (α : K ⊗ nerve (Under h) ⟶ X) :
    atMap K l ≫ K ◁ nerveMap (Under.map g) ≫ α = atMap K (g ≫ l) ≫ α :=
  SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x =>
    congrArg (fun φ : K ⟶ nerve (Under h) => α.app d (x, φ.app d x))
      ((SSet.const_comp (nerveEquiv.symm (Under.mk l) : (nerve (Under i)) _⦋0⦌)
        (nerveMap (Under.map g))).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl)))

/-- Values at the image of a map. -/
theorem atMap_post (F : I ⥤ I) (φ : K ⟶ K') (l : i ⟶ j)
    (α : K' ⊗ nerve (Under (F.obj i)) ⟶ X) :
    atMap K l ≫ (φ ⊗ₘ nerveMap (Under.post (X := i) F)) ≫ α = φ ≫ atMap K' (F.map l) ≫ α :=
  SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x =>
    congrArg (fun ψ : K ⟶ nerve (Under (F.obj i)) => α.app d (φ.app d x, ψ.app d x))
      ((SSet.const_comp (nerveEquiv.symm (Under.mk l) : (nerve (Under i)) _⦋0⦌)
        (nerveMap (Under.post (X := i) F))).trans (congrArg SSet.const
          (show _ = (nerveEquiv.symm (Under.mk (F.map l)) : (nerve (Under (F.obj i))) _⦋0⦌) from
            ComposableArrows.ext₀ rfl)))

end Value

/-- The values at a map out of `i` are those at the identity after transport. -/
theorem areNaturallyEquivalent_of_act {I : Type u} [Category.{0} I] {K X : SSet.{u}}
    {q : X ⟶ (nerve I : SSet.{u})} (hq : IsCoCartesianFibration q) {i j : I} (l : i ⟶ j)
    {F : (fibre q (nerveEquiv.symm i : (nerve I : SSet.{u}) _⦋0⦌) : SSet.{u}) ⟶
      fibre q (nerveEquiv.symm j : (nerve I : SSet.{u}) _⦋0⦌)}
    (hF : IsAssociatedFunctor q (nerve.edgeMk l) F) {α : K ⊗ nerve (Under i) ⟶ X}
    (hα : α ≫ q = snd _ _ ≫ nerveMap (Under.forget i))
    (hc : ∀ (k : K _⦋0⦌) (v : (nerve (Under i)) _⦋1⦌),
      IsCoCartesianEdge q (α.app _ (K.σ 0 k, v)))
    {J : K ⟶ (fibre q (nerveEquiv.symm i : (nerve I : SSet.{u}) _⦋0⦌) : SSet.{u})}
    {J' : K ⟶ (fibre q (nerveEquiv.symm j : (nerve I : SSet.{u}) _⦋0⦌) : SSet.{u})}
    (hJ : J ≫ (fibre q _).ι = atMap K (𝟙 i) ≫ α) (hJ' : J' ≫ (fibre q _).ι = atMap K l ≫ α) :
    AreNaturallyEquivalent (J ≫ F) J' := by
  let ε : (nerve (Under i)) _⦋1⦌ := ComposableArrows.mk₁
    (Under.homMk (U := Under.mk (𝟙 i)) (V := Under.mk l) l (Category.id_comp _))
  refine hF.areNaturallyEquivalent_comp_of_transformation hq
    (h := K ◁ SSet.yonedaEquiv.symm ε ≫ α) ⟨?_, fun k => ?_⟩ ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hα).trans
      ((whiskerLeft_snd_assoc _ _ _).trans (congrArg (snd _ _ ≫ ·)
        ((SSet.yonedaEquiv_symm_comp _ _).trans (congrArg SSet.yonedaEquiv.symm
          (ComposableArrows.ext₁ rfl rfl
            ((Category.id_comp _).trans (Category.comp_id _)).symm))))))
  · refine (congrArg (IsCoCartesianEdge _) ?_).mpr (hc k ε)
    exact congrArg (α.app _)
      (Prod.ext
        (CatTransfer.const_app_one (A := (Δ[1] : SSet.{u})) k (SSet.yonedaEquiv (𝟙 Δ[1])))
        (Equiv.apply_symm_apply SSet.yonedaEquiv ε))
  · refine Eq.trans ?_ hJ.symm
    rw [← Category.assoc]
    refine congrArg (· ≫ α) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
    rw [Category.assoc, whiskerLeft_snd, lift_snd, ι₀_snd_assoc, SSet.const_comp]
    exact congrArg SSet.const (ComposableArrows.ext₀ rfl)
  · refine Eq.trans ?_ hJ'.symm
    rw [← Category.assoc]
    refine congrArg (· ≫ α) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
    rw [Category.assoc, whiskerLeft_snd, lift_snd, ι₁_snd_assoc, SSet.const_comp]
    exact congrArg SSet.const (ComposableArrows.ext₀ rfl)

/-- Leaving out the marked vertex, read in the opposite category. -/
abbrev leaveMarked : DeltaN.addMarked.{u}.op ⟶ 𝟭 (DeltaN.{u} 1)ᵒᵖ :=
  NatTrans.op DeltaN.skipMarked

/-- The maps out of `i` with the marked vertex added, and with it left out. -/
def underMarked (i : (DeltaN.{u} 1)ᵒᵖ) :
    Under.post (X := i) DeltaN.addMarked.{u}.op ⟶ Under.map (leaveMarked.app i) where
  app φ := Under.homMk (leaveMarked.app φ.right) (leaveMarked.naturality φ.hom)
  naturality _ _ g := Under.UnderMorphism.ext (leaveMarked.naturality g.right)

/-- The chains of maps out of `i`, with the marked vertex added or left out. -/
def markedChains (i : (DeltaN.{u} 1)ᵒᵖ) :
    nerve (Under i) ⊗ Δ[1] ⟶ nerve (Under (DeltaN.addMarked.op.obj i)) :=
  KanExtension.timesJoin (Under i) 1 ≫ nerveMap (levels (underMarked i))

/-- The targets of the chains. -/
theorem markedChains_forget (i : (DeltaN.{u} 1)ᵒᵖ) :
    markedChains i ≫ nerveMap (Under.forget _) =
      nerveMap (Under.forget i) ▷ Δ[1] ≫ nerveHomotopy leaveMarked.{u} := by
  have h : levels (underMarked i) ⋙ Under.forget _ =
      (Under.forget i).prod (𝟭 (Fin 2)) ⋙ levels leaveMarked.{u} :=
    (levels_comp (underMarked i) (Under.forget _)).trans
      (prod_levels leaveMarked.{u} (Under.forget i)).symm
  rw [← timesJoin_nerveMap_levels]
  exact SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun x =>
    congrArg (fun L : Under i × Fin 2 ⥤ (DeltaN.{u} 1)ᵒᵖ =>
      (show ComposableArrows (Under i × Fin 2) n.unop.len from
        (KanExtension.timesJoin (Under i) 1).app n x) ⋙ L) h

variable {A B : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {q : B ⟶ NDelta.{u} 1} {f : A ⟶ B}
  {G H H' : (DeltaN.{u} 1)ᵒᵖ ⥤ CatObj.{u}} (σ : StrictAction H p) (σ' : StrictAction H' q)
  (a : G ⟶ H) (b : G ⟶ DeltaN.addMarked.op ⋙ H')

/-- A component of a transformation of infinity-categories, as a map of simplicial sets. -/
abbrev part {I : Type u} [Category.{0} I] {F F' : I ⥤ CatObj.{u}} (τ : F ⟶ F') (i : I) :
    (F.obj i).carrier ⟶ (F'.obj i).carrier :=
  τ.app i

/-- The values of all entries, with the marked one and without it. -/
def markedFamily (i : (DeltaN.{u} 1)ᵒᵖ) :
    ((G.obj i).carrier ⊗ nerve (Under i)) ⊗ Δ[1] ⟶ B :=
  lift (fst _ _ ≫ fst _ _ ≫ part b i)
    (snd (G.obj i).carrier (nerve (Under i)) ▷ Δ[1] ≫ markedChains i) ≫
      σ'.act (DeltaN.addMarked.op.obj i)

/-- The values lie over the leaving out of the marked vertex. -/
theorem markedFamily_proj (i : (DeltaN.{u} 1)ᵒᵖ) : markedFamily σ' b i ≫ q =
    (snd _ _ ≫ nerveMap (Under.forget i)) ▷ Δ[1] ≫ nerveHomotopy leaveMarked.{u} := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
  exact (σ'.proj_act _ _).trans (congrArg
    (fun φ : nerve (Under i) ⊗ Δ[1] ⟶ NDelta.{u} 1 => φ.app d (x.1.2, x.2))
    (markedChains_forget i))

/-- Without the marked entry the values are those of the other ones. -/
theorem ι₁_markedFamily (i : (DeltaN.{u} 1)ᵒᵖ) : ι₁ ≫ markedFamily σ' b i =
    part (b ≫ Functor.whiskerRight leaveMarked H') i ▷ nerve (Under i) ≫ σ'.act i := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
  exact (σ'.act_map (leaveMarked.app i) ((part b i).app d x.1) x.2).symm

/-- With the marked entry the values are those of all entries. -/
theorem ι₀_markedFamily (i : (DeltaN.{u} 1)ᵒᵖ) : ι₀ ≫ markedFamily σ' b i =
    (part b i ⊗ₘ nerveMap (Under.post (X := i) DeltaN.addMarked.{u}.op)) ≫
      σ'.act (DeltaN.addMarked.op.obj i) :=
  rfl

/-- A degenerate edge of a value is invertible. -/
theorem isInvertibleEdge_σ_carrier (X : CatObj.{u}) (x : X.carrier _⦋0⦌) :
    X.carrier.IsInvertibleEdge (X.carrier.σ 0 x) :=
  have := X.property
  (InfinityCat.isInvertibleEdge_iff_edge _).1 (isInvertibleEdge_id x)

/-- The marked entry is left out along coCartesian edges. -/
theorem isCoCartesianEdge_markedFamily (i : (DeltaN.{u} 1)ᵒᵖ)
    (y : ((G.obj i).carrier ⊗ nerve (Under i) : SSet.{u}) _⦋0⦌) :
    IsCoCartesianEdge q
      (SSet.yonedaEquiv (lift (SSet.const y) (𝟙 Δ[1]) ≫ markedFamily σ' b i)) := by
  refine (congrArg (IsCoCartesianEdge q) ?_).mpr (σ'.isCoCartesianEdge_act
    (DeltaN.addMarked.op.obj i) _ ((markedChains i).app _
      ((nerve (Under i)).σ 0 y.2, SSet.yonedaEquiv (𝟙 Δ[1])))
        (isInvertibleEdge_σ_carrier _ ((part b i).app _ y.1)))
  refine (SSet.yonedaEquiv_comp _ _).trans ((congrArg
    (fun z : ((G.obj i).carrier ⊗ nerve (Under i) : SSet.{u}) _⦋1⦌ =>
      (markedFamily σ' b i).app _ (z, SSet.yonedaEquiv (𝟙 Δ[1])))
    (CatTransfer.const_app_one (A := (Δ[1] : SSet.{u})) y (SSet.yonedaEquiv (𝟙 Δ[1])))).trans ?_)
  exact congrArg (fun w => (σ'.act (DeltaN.addMarked.op.obj i)).app _ (w, (markedChains i).app _
      ((nerve (Under i)).σ 0 y.2, SSet.yonedaEquiv (𝟙 Δ[1]))))
    (σ_naturality_apply (part b i) 0 y.1)

/-- The edges that leave out the marked entry lie over the leaving out of the marked vertex. -/
theorem curry_markedFamily_map (i : (DeltaN.{u} 1)ᵒᵖ) :
    curry ((β_ _ _).hom ≫ markedFamily σ' b i) ≫ (ihom (Δ[1] : SSet.{u})).map q =
      (snd _ _ ≫ nerveMap (Under.forget i)) ≫ NDelta.markedArrow := by
  rw [← MonoidalClosed.curry_natural_right, Category.assoc, markedFamily_proj, NDelta.markedArrow]
  refine Eq.trans ?_ (MonoidalClosed.curry_natural_left _ _)
  rfl

/-- The edges that leave out the marked entry end at the other entries. -/
theorem curry_markedFamily_one (i : (DeltaN.{u} 1)ᵒᵖ) :
    curry ((β_ _ _).hom ≫ markedFamily σ' b i) ≫ arrowEnd B 1 = ι₁ ≫ markedFamily σ' b i :=
  (curry_arrowEnd _ _).trans rfl

/-- The edges that leave out the marked entry start at all entries. -/
theorem curry_markedFamily_zero (i : (DeltaN.{u} 1)ᵒᵖ) :
    curry ((β_ _ _).hom ≫ markedFamily σ' b i) ≫ arrowEnd B 0 = ι₀ ≫ markedFamily σ' b i :=
  (curry_arrowEnd _ _).trans rfl

/-- The edges that leave out the marked entry. -/
def arrowPart (i : (DeltaN.{u} 1)ᵒᵖ) :
    (G.obj i).carrier ⊗ nerve (Under i) ⟶ (selfTensored q : SSet.{u}) :=
  Subcomplex.lift (curry ((β_ _ _).hom ≫ markedFamily σ' b i)) (selfTensored.range_le _
    (by
      refine (curry_markedFamily_map σ' b i).trans (congrArg (· ≫ NDelta.markedArrow) ?_)
      rw [← Category.assoc, curry_markedFamily_one, ι₁_markedFamily, Category.assoc]
      exact ((congrArg (part (b ≫ Functor.whiskerRight leaveMarked H') i ▷ nerve (Under i) ≫ ·)
        (σ'.act_proj i)).trans rfl).symm) fun y => by
      rw [ihomEdge_app, MonoidalClosed.uncurry_curry]
      exact isCoCartesianEdge_markedFamily σ' b i y)

/-- The edges end at the values of the other entries. -/
theorem arrowPart_toOperad (i : (DeltaN.{u} 1)ᵒᵖ) :
    arrowPart σ' b i ≫ selfTensored.toOperad q =
      part (b ≫ Functor.whiskerRight leaveMarked H') i ▷ nerve (Under i) ≫ σ'.act i := by
  rw [selfTensored.toOperad, ← Category.assoc, arrowPart, Subcomplex.lift_ι,
    curry_markedFamily_one, ι₁_markedFamily]

/-- The edges lie over the maps out of the indices. -/
theorem arrowPart_toBase (i : (DeltaN.{u} 1)ᵒᵖ) :
    arrowPart σ' b i ≫ selfTensored.toBase q = snd _ _ ≫ nerveMap (Under.forget i) := by
  rw [selfTensored.toBase, ← Category.assoc, arrowPart_toOperad, Category.assoc]
  exact (congrArg (part (b ≫ Functor.whiskerRight leaveMarked H') i ▷ nerve (Under i) ≫ ·)
    (σ'.act_proj i)).trans rfl

/-- The edges start at the values of all entries. -/
theorem arrowPart_source (i : (DeltaN.{u} 1)ᵒᵖ) :
    arrowPart σ' b i ≫ selfTensored.source q = ι₀ ≫ markedFamily σ' b i := by
  rw [selfTensored.source, ← Category.assoc, arrowPart, Subcomplex.lift_ι, curry_markedFamily_zero]

/-- The maps out of a target, with the marked vertex added or left out, are those of the source. -/
theorem levels_underMarked_natural {i j : (DeltaN.{u} 1)ᵒᵖ} (g : i ⟶ j) :
    (Under.map g).prod (𝟭 (Fin 2)) ⋙ levels (underMarked i) =
      levels (underMarked j) ⋙ Under.map (DeltaN.addMarked.op.map g) := by
  have h₀ : ∀ k, ((Under.map g).prod (𝟭 (Fin 2)) ⋙ levels (underMarked i)).obj k =
      (levels (underMarked j) ⋙ Under.map (DeltaN.addMarked.op.map g)).obj k := by
    rintro ⟨φ, ε⟩
    match ε with
    | 0 => exact congrArg Under.mk (DeltaN.addMarked.op.map_comp g φ.hom)
    | 1 => exact congrArg Under.mk (((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ φ.hom) (leaveMarked.naturality g).symm)).trans (Category.assoc _ _ _))
  refine CategoryTheory.Functor.ext h₀ fun ⟨φ, ε⟩ ⟨ψ, ε'⟩ h => Under.UnderMorphism.ext ?_
  rw [Under.comp_right, Under.comp_right, Under.eqToHom_right, Under.eqToHom_right]
  match ε, ε', h with
  | 0, 0, h => exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  | 0, 1, h => exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  | 1, 1, h => exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  | 1, 0, h => exact (not_down h).elim

/-- Chains of maps out of a source are those of the target. -/
theorem markedChains_natural {i j : (DeltaN.{u} 1)ᵒᵖ} (g : i ⟶ j) :
    nerveMap (Under.map g) ▷ Δ[1] ≫ markedChains i =
      markedChains j ≫ nerveMap (Under.map (DeltaN.addMarked.op.map g)) :=
  SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun x =>
    congrArg (fun L : Under j × Fin 2 ⥤ Under (DeltaN.addMarked.op.obj i) =>
      (show ComposableArrows (Under j × Fin 2) n.unop.len from
        (KanExtension.timesJoin (Under j) 1).app n x) ⋙ L) (levels_underMarked_natural g)

/-- The edges are natural. -/
theorem arrowPart_natural {i j : (DeltaN.{u} 1)ᵒᵖ} (g : i ⟶ j) :
    (show (G.obj i).carrier ⟶ (G.obj j).carrier from G.map g) ▷ nerve (Under j) ≫
        arrowPart σ' b j = (G.obj i).carrier ◁ nerveMap (Under.map g) ≫ arrowPart σ' b i := by
  refine (cancel_mono (selfTensored q).ι).1 ?_
  rw [Category.assoc, Category.assoc, arrowPart, arrowPart, Subcomplex.lift_ι, Subcomplex.lift_ι]
  refine (MonoidalClosed.curry_natural_left _ _).symm.trans (Eq.trans (congrArg curry ?_)
    (MonoidalClosed.curry_natural_left _ _))
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_
  let y := (markedChains j).app n (x.2.2, x.1)
  have h₁ : (part b j).app n
      ((show (G.obj i).carrier ⟶ (G.obj j).carrier from G.map g).app n x.2.1) =
      (show (H'.obj (DeltaN.addMarked.op.obj i)).carrier ⟶
        (H'.obj (DeltaN.addMarked.op.obj j)).carrier from H'.map (DeltaN.addMarked.op.map g)).app n
          ((part b i).app n x.2.1) :=
    congrArg (fun φ : G.obj i ⟶ H'.obj (DeltaN.addMarked.op.obj j) =>
      (show (G.obj i).carrier ⟶ (H'.obj (DeltaN.addMarked.op.obj j)).carrier from φ).app n x.2.1)
      (b.naturality g)
  refine (congrArg (fun w => (σ'.act (DeltaN.addMarked.op.obj j)).app n (w, y)) h₁).trans
    ((σ'.act_map (DeltaN.addMarked.op.map g) _ y).trans ?_)
  exact congrArg (fun φ : nerve (Under j) ⊗ Δ[1] ⟶ nerve (Under (DeltaN.addMarked.op.obj i)) =>
    (σ'.act (DeltaN.addMarked.op.obj i)).app n ((part b i).app n x.2.1, φ.app n (x.2.2, x.1)))
    (markedChains_natural g).symm

variable {d : H ⟶ H'} (hd : ∀ i, part d i ▷ nerve (Under i) ≫ σ'.act i = σ.act i ≫ f)
  (hab : a ≫ d = b ≫ Functor.whiskerRight leaveMarked H')

include hd hab in
/-- The values of the other entries agree. -/
theorem part_act_comp (i : (DeltaN.{u} 1)ᵒᵖ) :
    (part a i ▷ nerve (Under i) ≫ σ.act i) ≫ f = arrowPart σ' b i ≫ selfTensored.toOperad q := by
  rw [arrowPart_toOperad, ← hab, Category.assoc, ← hd]
  rfl

/-- The values of the entries, as objects of the target of the functor with a marked entry. -/
def moduleAct (i : (DeltaN.{u} 1)ᵒᵖ) :
    (G.obj i).carrier ⊗ nerve (Under i) ⟶ leftModuleOfFunctor q f :=
  pullback.lift (part a i ▷ nerve (Under i) ≫ σ.act i) (arrowPart σ' b i)
    (part_act_comp σ σ' a b hd hab i)

/-- The family of the other entries. -/
theorem moduleAct_toAlgebra (i : (DeltaN.{u} 1)ᵒᵖ) :
    moduleAct σ σ' a b hd hab i ≫ leftModuleOfFunctor.toAlgebra q f =
      part a i ▷ nerve (Under i) ≫ σ.act i :=
  pullback.lift_fst _ _ _

/-- The edge that leaves out the marked entry. -/
theorem moduleAct_snd (i : (DeltaN.{u} 1)ᵒᵖ) :
    moduleAct σ σ' a b hd hab i ≫ pullback.snd f (selfTensored.toOperad q) = arrowPart σ' b i :=
  pullback.lift_snd _ _ _

/-- The values of the entries are natural. -/
theorem moduleAct_natural {i j : (DeltaN.{u} 1)ᵒᵖ} (g : i ⟶ j) :
    (show (G.obj i).carrier ⟶ (G.obj j).carrier from G.map g) ▷ nerve (Under j) ≫
        moduleAct σ σ' a b hd hab j =
      (G.obj i).carrier ◁ nerveMap (Under.map g) ≫ moduleAct σ σ' a b hd hab i := by
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans (((congrArg (_ ≫ ·)
      (moduleAct_toAlgebra σ σ' a b hd hab j)).trans ?_).trans ((congrArg (_ ≫ ·)
        (moduleAct_toAlgebra σ σ' a b hd hab i)).symm.trans (Category.assoc _ _ _).symm))
    refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_
    refine Eq.trans (congrArg (fun w => (σ.act j).app n (w, x.2)) ?_)
      (σ.act_map g ((part a i).app n x.1) x.2)
    exact congrArg (fun φ : G.obj i ⟶ H.obj j =>
      (show (G.obj i).carrier ⟶ (H.obj j).carrier from φ).app n x.1) (a.naturality g)
  · refine (Category.assoc _ _ _).trans (((congrArg (_ ≫ ·)
      (moduleAct_snd σ σ' a b hd hab j)).trans (arrowPart_natural σ' b g)).trans ((congrArg (_ ≫ ·)
        (moduleAct_snd σ σ' a b hd hab i)).symm.trans (Category.assoc _ _ _).symm))

/-- The edges move along coCartesian edges. -/
theorem isCoCartesianEdge_arrowPart (hq : IsCoCartesianFibration q) (i : (DeltaN.{u} 1)ᵒᵖ)
    (x : (G.obj i).carrier _⦋1⦌) (v : (nerve (Under i)) _⦋1⦌)
    (hx : (G.obj i).carrier.IsInvertibleEdge x) :
    IsCoCartesianEdge (selfTensored.toBase q) ((arrowPart σ' b i).app _ (x, v)) := by
  refine selfTensored.isCoCartesianEdge_toBase hq ((congrArg (IsCoCartesianEdge q) (congrArg
    (fun φ : (G.obj i).carrier ⊗ nerve (Under i) ⟶ B => φ.app _ (x, v))
      (arrowPart_source σ' b i))).mpr ?_)
  exact σ'.isCoCartesianEdge_act _ _ _ (LocalizationExistence.isInvertibleEdge_app (part b i) hx)

variable (hq : IsDeltaMonoidal 1 q)

include hq in
/-- The values of the entries move along coCartesian edges. -/
theorem isCoCartesianEdge_moduleAct (i : (DeltaN.{u} 1)ᵒᵖ) (x : (G.obj i).carrier _⦋1⦌)
    (v : (nerve (Under i)) _⦋1⦌) (hx : (G.obj i).carrier.IsInvertibleEdge x) :
    IsCoCartesianEdge (leftModuleOfFunctor.toAlgebra q f ≫ p)
      ((moduleAct σ σ' a b hd hab i).app _ (x, v)) := by
  have hs := isLeftTensored_selfTensored hq
  have hc := hq.isCoCartesianFibration
  have := hs.isIsofibration.2.2.1
  refine isCoCartesianEdge_fibreProduct (qY := selfTensored.toOperad q ≫ q) (qZ := q)
    (IsPullback.of_hasPullback f (selfTensored.toOperad q)).flip rfl hc.1 hs.isCoCartesianEdge_map
      ?_ ?_
  · refine (congrArg (IsCoCartesianEdge (selfTensored.toBase q)) (congrArg
      (fun φ : (G.obj i).carrier ⊗ nerve (Under i) ⟶ (selfTensored q : SSet.{u}) =>
        φ.app _ (x, v)) (moduleAct_snd σ σ' a b hd hab i))).mpr ?_
    exact isCoCartesianEdge_arrowPart σ' b hc i x v hx
  · refine (congrArg (IsCoCartesianEdge p) (congrArg
      (fun φ : (G.obj i).carrier ⊗ nerve (Under i) ⟶ A => φ.app _ (x, v))
        (moduleAct_toAlgebra σ σ' a b hd hab i))).mpr ?_
    exact σ.isCoCartesianEdge_act i _ v (LocalizationExistence.isInvertibleEdge_app (part a i) hx)

variable (hp : IsDeltaMonoidal 1 p) (hf : IsMonoidalFunctor p q f)

/-- The inclusion of the last vertex of an interval. -/
abbrev lastVertex (n : ℕ) :
    op (DeltaN.of.{u} fun _ : Fin 1 => ⦋n⦌) ⟶ op (DeltaN.of fun _ : Fin 1 => ⦋0⦌) :=
  Quiver.Hom.op (show DeltaN.of.{u} (fun _ : Fin 1 => ⦋0⦌) ⟶ DeltaN.of fun _ => ⦋n⦌ from
    fun _ => SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n))

/-- The marked entry of a value. -/
abbrev markedPart (n : ℕ) : (G.obj (op (DeltaN.of fun _ : Fin 1 => ⦋n⦌))).carrier ⟶
    (H'.obj (DeltaN.addMarked.op.obj (op (DeltaN.of fun _ : Fin 1 => ⦋0⦌)))).carrier :=
  part b _ ≫ (show (H'.obj (DeltaN.addMarked.op.obj _)).carrier ⟶ (H'.obj _).carrier from
    H'.map (DeltaN.addMarked.{u}.op.map (lastVertex.{u} n)))

include hp hq hf in
/-- The values over `[n]` are the objects of the target of the functor with a marked entry. -/
theorem isEquivalence_moduleValue (n : ℕ)
    (h₀ : IsEquivalence (lift (part a (op (DeltaN.of fun _ : Fin 1 => ⦋n⦌))) (markedPart b n)))
    {J : (G.obj (op (DeltaN.of fun _ : Fin 1 => ⦋n⦌))).carrier ⟶
      (fibre (leftModuleOfFunctor.toAlgebra q f ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋n⦌) : SSet.{u})}
    (hJ : J ≫ (fibre _ _).ι = lift (𝟙 _) (SSet.const (nerveEquiv.symm
      (Under.mk (𝟙 (op (DeltaN.of fun _ : Fin 1 => ⦋n⦌)))))) ≫ moduleAct σ σ' a b hd hab _) :
    IsEquivalence J := by
  have hs := isLeftTensored_selfTensored hq
  have hc := hq.isCoCartesianFibration
  have sq := (IsPullback.of_hasPullback f (selfTensored.toOperad q)).flip
  obtain ⟨F, hF⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hs.isCoCartesianFibration
    (NDelta.lastVertexEdge n)
  have key := isEquivalence_lift_of_isPullback hp hs hf.1 sq n hF
  obtain ⟨JA, hJA, hJA'⟩ := σ.exists_isEquivalence (op (DeltaN.of fun _ : Fin 1 => ⦋n⦌))
  obtain ⟨JB, hJB, hJB'⟩ := σ'.exists_isEquivalence
    (DeltaN.addMarked.op.obj (op (DeltaN.of fun _ : Fin 1 => ⦋0⦌)))
  have hS : IsEquivalence (fibreSource q 0) := isEquivalence_fibreSource hc 0
  have := hp.isCoCartesianFibration.1
  have := hc.1
  have := hs.isCoCartesianFibration.1
  have : Quasicategory (fibre p (NDelta.pt fun _ : Fin 1 => ⦋n⦌) : SSet.{u}) :=
    quasicategory_fibre p _
  have : Quasicategory (fibre q (NDelta.pt fun _ : Fin 1 => ⦋0 + 1⦌) : SSet.{u}) :=
    quasicategory_fibre q _
  have hP := LanglandsTheory.isEquivalence_tensorHom (isEquivalence_of_isIso
    (𝟙 (fibre p (NDelta.pt fun _ : Fin 1 => ⦋n⦌) : SSet.{u}))) hS
  refine (key.comp hP).of_comp_right
    ((h₀.comp (LanglandsTheory.isEquivalence_tensorHom hJA hJB)).of_areNaturallyEquivalent ?_)
  let i₀ := op (DeltaN.of.{u} fun _ : Fin 1 => ⦋n⦌)
  let J' : (G.obj i₀).carrier ⟶ tensoredUnderlying q (selfTensored.toOperad q) :=
    Subcomplex.lift (atMap _ (lastVertex.{u} n) ≫ arrowPart σ' b i₀) (range_le_fibre _ _ _
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (arrowPart_toBase σ' b i₀)).trans
        (atMap_forget (lastVertex.{u} n)))))
  have e₁ : part a i₀ ≫ JA = J ≫ fibreMap (leftModuleOfFunctor.toAlgebra q f) rfl _ := by
    refine (cancel_mono (fibre p _).ι).1 ?_
    have h : fibreMap (leftModuleOfFunctor.toAlgebra q f) rfl (NDelta.pt fun _ : Fin 1 => ⦋n⦌) ≫
        (fibre p _).ι = (fibre _ _).ι ≫ leftModuleOfFunctor.toAlgebra q f := Subcomplex.lift_ι _ _
    refine (Category.assoc _ _ _).trans ((congrArg (part a i₀ ≫ ·) hJA').trans (Eq.trans ?_
      ((Category.assoc _ _ _).trans (congrArg (J ≫ ·) h)).symm))
    refine Eq.trans ?_ ((congrArg (· ≫ leftModuleOfFunctor.toAlgebra q f) hJ).symm.trans
      (Category.assoc _ _ _))
    refine (comp_atMap (part a i₀) (𝟙 i₀) (σ.act i₀)).trans ((congrArg (atMap _ (𝟙 i₀) ≫ ·)
      (moduleAct_toAlgebra σ σ' a b hd hab i₀)).symm.trans (Category.assoc _ _ _).symm)
  have e₂ : J' ≫ fibreSource q 0 = markedPart b n ≫ JB := by
    let l := DeltaN.addMarked.{u}.op.map (lastVertex.{u} n)
    refine (cancel_mono (fibre q _).ι).1 ?_
    have h₁ : (J' ≫ fibreSource q 0) ≫ (fibre q _).ι =
        part b i₀ ≫ atMap _ l ≫ σ'.act (DeltaN.addMarked.op.obj i₀) := by
      refine (Category.assoc _ _ _).trans ((congrArg (J' ≫ ·) (fibreSource_ι q 0)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ selfTensored.source q)
          (Subcomplex.lift_ι _ _)).trans ((Category.assoc _ _ _).trans
            ((congrArg (atMap _ (lastVertex.{u} n) ≫ ·) (arrowPart_source σ' b i₀)).trans ?_)))))
      exact atMap_post DeltaN.addMarked.{u}.op (part b i₀) (lastVertex.{u} n) _
    have h₂ : (markedPart b n ≫ JB) ≫ (fibre q _).ι =
        part b i₀ ≫ atMap _ l ≫ σ'.act (DeltaN.addMarked.op.obj i₀) := by
      refine (Category.assoc _ _ _).trans ((congrArg (markedPart b n ≫ ·) hJB').trans
        ((Category.assoc _ _ _).trans (congrArg (part b i₀ ≫ ·) ?_)))
      refine (comp_atMap _ (𝟙 _) _).trans ((congrArg (atMap _ (𝟙 _) ≫ ·)
        (σ'.act_natural l)).trans ((atMap_map l (𝟙 _) _).trans ?_))
      exact congrArg (fun r => atMap _ r ≫ σ'.act (DeltaN.addMarked.op.obj i₀)) (Category.comp_id l)
    exact h₁.trans h₂.symm
  have e₃ : AreNaturallyEquivalent ((J ≫ fibreMap (pullback.snd f (selfTensored.toOperad q))
      (comp_eq_of_isPullback hf.1 sq) _) ≫ F) J' := by
    refine areNaturallyEquivalent_of_act hs.isCoCartesianFibration (lastVertex.{u} n) hF
      (α := arrowPart σ' b i₀) (arrowPart_toBase σ' b i₀) (fun k v =>
        isCoCartesianEdge_arrowPart σ' b hc i₀ _ v (isInvertibleEdge_σ_carrier _ k)) ?_
          (Subcomplex.lift_ι _ _)
    refine (Category.assoc _ _ _).trans ((congrArg (J ≫ ·) (Subcomplex.lift_ι _ _)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.snd f _) hJ).trans
        ((Category.assoc _ _ _).trans ?_))))
    exact congrArg (atMap _ (𝟙 i₀) ≫ ·) (moduleAct_snd σ σ' a b hd hab i₀)
  have h := ((e₃.comp_right (fibreSource q 0)).symm).lift (part a i₀ ≫ JA)
  refine (congrArg₂ AreNaturallyEquivalent ?_ ?_).mp h
  · rw [e₂]
    exact (lift_map _ _ _ _).symm
  · rw [e₁]
    have key : ∀ {K M P S T R : SSet.{u}} (J : K ⟶ M) (r : M ⟶ P) (v : M ⟶ S) (F : S ⟶ T)
        (g : T ⟶ R), lift (J ≫ r) (((J ≫ v) ≫ F) ≫ g) = J ≫ lift r (v ≫ F) ≫ (𝟙 P ⊗ₘ g) :=
      fun J r v F g => by
        rw [lift_map, comp_lift, Category.comp_id, Category.assoc, Category.assoc, Category.assoc]
    exact key _ _ _ _ _

/-- Every index is an interval. -/
theorem exists_eq_op_of (i : (DeltaN.{u} 1)ᵒᵖ) : ∃ n : ℕ, op (DeltaN.of fun _ : Fin 1 => ⦋n⦌) = i :=
  ⟨(i.unop.shape 0).len, congrArg op (congrArg DeltaN.of
    (funext fun j => congrArg i.unop.shape (Subsingleton.elim 0 j)))⟩

/-- The values of the entries lie over the maps out of the indices. -/
theorem moduleAct_proj (i : (DeltaN.{u} 1)ᵒᵖ) :
    moduleAct σ σ' a b hd hab i ≫ leftModuleOfFunctor.toAlgebra q f ≫ p =
      snd _ _ ≫ nerveMap (Under.forget i) :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ p)
    (moduleAct_toAlgebra σ σ' a b hd hab i)).trans ((Category.assoc _ _ _).trans
      ((congrArg (part a i ▷ nerve (Under i) ≫ ·) (σ.act_proj i)).trans rfl)))

/-- **Families with a marked entry act on the target of a monoidal functor.** -/
def moduleAction (h₀ : ∀ n : ℕ, IsEquivalence
      (lift (part a (op (DeltaN.of fun _ : Fin 1 => ⦋n⦌))) (markedPart b n))) :
    StrictAction G (leftModuleOfFunctor.toAlgebra q f ≫ p) where
  act := moduleAct σ σ' a b hd hab
  act_proj := moduleAct_proj σ σ' a b hd hab
  act_natural := moduleAct_natural σ σ' a b hd hab
  isCoCartesianEdge_act := isCoCartesianEdge_moduleAct σ σ' a b hd hab hq
  exists_isEquivalence i := by
    obtain ⟨n, rfl⟩ := exists_eq_op_of i
    let J : (G.obj (op (DeltaN.of fun _ : Fin 1 => ⦋n⦌))).carrier ⟶
        (fibre (leftModuleOfFunctor.toAlgebra q f ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋n⦌) :
          SSet.{u}) :=
      Subcomplex.lift (atMap _ (𝟙 _) ≫ moduleAct σ σ' a b hd hab _) (range_le_fibre _ _ _
        ((Category.assoc _ _ _).trans ((congrArg (atMap _ (𝟙 _) ≫ ·)
          (moduleAct_proj σ σ' a b hd hab _)).trans (atMap_forget (𝟙 _)))))
    exact ⟨J, isEquivalence_moduleValue σ σ' a b hd hab hq hp hf n (h₀ n) (Subcomplex.lift_ι _ _),
      Subcomplex.lift_ι _ _⟩

end FurtherNotions.AssociatedMap

end
