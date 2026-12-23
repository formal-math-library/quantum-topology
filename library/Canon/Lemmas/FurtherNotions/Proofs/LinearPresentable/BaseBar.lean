import Canon.Bridge.Proofs.InfinityCat.BarContraction.Squares
import Canon.Bridge.Proofs.InfinityCat.ExteriorProduct.BarComponents
import Canon.InfinityCat.EnvelopingAlgebra.TraceFunctor
import Canon.Lemmas.FurtherTheory.ExteriorProduct.Bar
import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.InfinityCat.HochschildTrace.Unit
import Canon.Lemmas.InfinityCat.ModuleCategory.TrivialCentre

/-!
# The bar construction of a base

A monoidal infinity-category `p : A ⟶ N(Δᵒᵖ)` acts on itself from both sides.  An object of the
bar construction over `[n]` is a family of `n` objects of `A` with a further first and a further
last one, and so a family of `A` over `[n + 2]`.  For a symmetric monoidal presentable
infinity-category this is the bar construction of the trace of the unit.

## Main results

* `InfinityCat.BaseBar.exists_isEquivalenceOver`
* `InfinityCat.BaseBar.exists_isClassifyingEquivalence`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open FurtherTheory

namespace InfinityCat.BaseBar

section Bar

variable {A : SSet.{u}} {p : A ⟶ NDelta.{u} 1}

variable (p) in
/-- The top family of a square, with the further first and the further last object. -/
noncomputable def toTop : (rightSelfTensored (selfTensored.toBase p) : SSet.{u}) ⟶
    pullback p (NDelta.addMarkedFirst.{u} ≫ NDelta.addMarked) :=
  pullback.lift (rightSelfTensored.source _ ≫ selfTensored.source p) (rightSelfTensored.toBase _)
    (by rw [Category.assoc, selfTensored.source_comp, ← Category.assoc,
      rightSelfTensored.source_comp, Category.assoc])

/-- A square is determined up to a contractible choice by its top family. -/
theorem trivialFibrations_toTop (hp : IsCoCartesianFibration p) : trivialFibrations (toTop p) := by
  intro X K i hi
  have : Mono i := hi
  refine ⟨fun {a b} sq => ?_⟩
  have h₁ : a ≫ rightSelfTensored.source (selfTensored.toBase p) ≫ selfTensored.source p =
      i ≫ b ≫ pullback.fst _ _ := by
    rw [← reassoc_of% sq.w, toTop, pullback.lift_fst]
  have h₂ : a ≫ rightSelfTensored.toBase (selfTensored.toBase p) = i ≫ b ≫ pullback.snd _ _ := by
    rw [← reassoc_of% sq.w, toTop, pullback.lift_snd]
  obtain ⟨s, hs, hsb, hss⟩ := selfTensored.exists_extension hp i
    (a ≫ rightSelfTensored.source (selfTensored.toBase p))
    (b ≫ pullback.snd _ _ ≫ NDelta.addMarkedFirst) (b ≫ pullback.fst _ _)
    (by rw [Category.assoc, rightSelfTensored.source_comp, reassoc_of% h₂])
    (by simp only [Category.assoc, pullback.condition])
    (by rw [Category.assoc, h₁])
  obtain ⟨t, ht, htb, hts⟩ := rightSelfTensored.exists_extension
    (selfTensored.isCoCartesianFibration_toBase hp) i a (b ≫ pullback.snd _ _) s h₂
    (by rw [hsb, Category.assoc]) hs
  exact ⟨⟨⟨t, ht, pullback.hom_ext (by rw [Category.assoc, toTop, pullback.lift_fst,
    reassoc_of% hts, hss]) (by rw [Category.assoc, toTop, pullback.lift_snd, htb])⟩⟩⟩

/-- Squares are trivially fibred over the bar construction of the two actions of a monoidal
infinity-category on itself. -/
theorem exists_toBar (hp : IsDeltaMonoidal 1 p) :
    ∃ t : (rightSelfTensored (selfTensored.toBase p) : SSet.{u}) ⟶
        pullback (rightModuleOfFunctor.toAlgebra p (𝟙 A)) (leftModuleOfFunctor.toAlgebra p (𝟙 A)),
      trivialFibrations t ∧ t ≫ barToBase p _ _ = rightSelfTensored.toBase _ := by
  obtain ⟨t, -, ht, h⟩ := ExteriorProduct.exists_toSides hp
  let i := inv (pullback.snd (𝟙 A) (rightSelfTensored.toOperad p))
  let j := inv (pullback.snd (𝟙 A) (selfTensored.toOperad p))
  have hi : i ≫ rightModuleOfFunctor.toAlgebra p (𝟙 A) = rightSelfTensored.toOperad p := by
    rw [IsIso.inv_comp_eq, ← pullback.condition, Category.comp_id]
    rfl
  have hj : j ≫ leftModuleOfFunctor.toAlgebra p (𝟙 A) = selfTensored.toOperad p := by
    rw [IsIso.inv_comp_eq, ← pullback.condition, Category.comp_id]
    rfl
  let e := pullback.map (rightSelfTensored.toOperad p) (selfTensored.toOperad p)
    (rightModuleOfFunctor.toAlgebra p (𝟙 A)) (leftModuleOfFunctor.toAlgebra p (𝟙 A)) i j (𝟙 A)
    (by rw [hi, Category.comp_id]) (by rw [hj, Category.comp_id])
  refine ⟨t ≫ e, trivialFibrations_comp h (trivialFibrations_of_isIso e), ?_⟩
  rw [barToBase, ← Category.assoc (pullback.fst _ _), pullback.condition, Category.assoc,
    Category.assoc, pullback.lift_snd_assoc, Category.assoc, reassoc_of% hj, reassoc_of% ht]
  rfl

/-- **The bar construction of a monoidal infinity-category** that acts on itself from both sides
consists of its families with a further first and a further last object. -/
theorem exists_isEquivalenceOver (hp : IsDeltaMonoidal 1 p) :
    IsCoCartesianFibration (barToBase p (rightModuleOfFunctor.toAlgebra p (𝟙 A))
      (leftModuleOfFunctor.toAlgebra p (𝟙 A))) ∧
    ∃ e, IsEquivalenceOver (pullback.snd p (NDelta.addMarkedFirst.{u} ≫ NDelta.addMarked))
      (barToBase p (rightModuleOfFunctor.toAlgebra p (𝟙 A))
        (leftModuleOfFunctor.toAlgebra p (𝟙 A))) e := by
  have := quasicategory_nDelta_one.{u}
  have hpc := hp.isCoCartesianFibration
  have hs : IsCoCartesianFibration
      (pullback.snd p (NDelta.addMarkedFirst.{u} ≫ NDelta.addMarked)) :=
    hpc.of_isPullback (IsPullback.of_hasPullback _ _)
  have := hs.1
  have := quasicategory_of_innerFibration
    (pullback.snd p (NDelta.addMarkedFirst.{u} ≫ NDelta.addMarked))
  obtain ⟨t, ht, htb⟩ := exists_toBar hp
  have hid : IsMonoidalFunctor p p (𝟙 A) := ⟨Category.id_comp _, fun _ => id⟩
  have hb := functorBar.isCoCartesianFibration_barToBase hpc hpc hpc hid hid
  have h := trivialFibrations_toTop hpc
  refine ⟨hb, spanMap h t, (isEquivalence_spanMap h ht).isEquivalenceOver hs hb ?_⟩
  have e : toTop p ≫ pullback.snd _ _ = rightSelfTensored.toBase _ := pullback.lift_snd _ _ _
  rw [spanMap, Category.assoc, htb, ← e, trivialFibrationSection_comp_assoc]

end Bar

section Cells

/-- The map of the two-sided bar construction adds a first and a last vertex. -/
theorem barMap_eq {a b : SimplexCategory} (f : a ⟶ b) :
    DeltaN.barMap f = SimplexCategory.addBottom.map (SimplexCategory.addTop.map f) := by
  ext i : 3
  induction i using Fin.cases with
  | zero => rfl
  | succ i =>
    induction i using Fin.lastCases with
    | last =>
      exact (DeltaN.barFun_last f.toOrderHom).trans
        (congrArg Fin.succ (SimplexCategory.addTop_map_apply_last f).symm)
    | cast i =>
      exact (DeltaN.barFun_mid f.toOrderHom i).trans
        (congrArg Fin.succ (SimplexCategory.addTop_map_apply_castSucc f i).symm)

/-- The two-sided bar construction adds a last and a first vertex, which every map fixes. -/
theorem bar_eq : DeltaN.bar.{u} ⋙ (DeltaN.cellular DeltaN.two).ι ⋙ Over.forget _ =
    DeltaN.addMarked ⋙ DeltaN.addMarkedFirst :=
  Functor.hext
    (fun X => congrArg DeltaN.of (funext fun k => by
      obtain rfl := Subsingleton.elim k 0
      rfl))
    fun X Y f => Function.hfunext rfl fun k k' h => by
      obtain rfl := eq_of_heq h
      obtain rfl := Subsingleton.elim k 0
      exact heq_of_eq (barMap_eq (f 0))

/-- The cells of the bar construction, in two universes. -/
theorem barCells_changeUniverse :
    DeltaN.changeUniverse.{u + 1, u} 1 ⋙ TrivialTrace.barCells.{u + 1} =
      (DeltaN.addMarked.{u}.op ⋙ DeltaN.addMarkedFirst.op ⋙ DeltaN.cut.{u} 1) ⋙
        FinPtd.changeUniverse.{u + 1, u} :=
  (congrArg (fun F : DeltaN.{u + 1} 1 ⥤ DeltaN.{u + 1} 1 =>
    DeltaN.changeUniverse.{u + 1, u} 1 ⋙ F.op ⋙ DeltaN.cut.{u + 1} 1) bar_eq).trans
      (Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq rfl)

end Cells

/-- The infinity-categories of the bar construction of the unit are those of the families with a
further first and a further last object. -/
theorem barCategory_cone (s : NFin.{u + 1} ⟶ PrLTensor.{w, u}) :
    barCategory (nerveMap TrivialTrace.cone ≫ s) = SSet.uliftFunctor.{u + 1, u}.map
      ((NDelta.addMarkedFirst.{u} ≫ NDelta.addMarked) ≫ NDelta.cut 1) ≫ PrLTensor.diagram s := by
  have h : SSet.uliftFunctor.{u + 1, u}.map (nerveMap (Join.inclLeft (DeltaN.{u} 1)ᵒᵖ (Fin 1))) ≫
      liftedNerveMap (Join.mapPair (DeltaN.changeUniverse 1) (𝟭 (Fin 1))) ≫
        nerveMap TrivialTrace.cone.{u + 1} = SSet.uliftFunctor.{u + 1, u}.map
          ((NDelta.addMarkedFirst.{u} ≫ NDelta.addMarked) ≫ NDelta.cut 1) ≫ NFin.ofULift := by
    rw [NDelta.addMarkedFirst_comp_addMarked]
    exact SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun x =>
      congrArg ((x.down : ComposableArrows _ _) ⋙ ·) barCells_changeUniverse
  exact congrArg (· ≫ s ≫ PrLTensor.inclusion ≫ CatInftyTimes.product) h

/-- **The bar construction of the unit** is that of the two actions on itself of the symmetric
monoidal infinity-category that the unit is. -/
theorem exists_isClassifyingEquivalence {s : NFin.{u + 1} ⟶ PrLTensor.{w, u}} {D : SSet.{u}}
    {q : D ⟶ NFin.{u}} (hq : IsSymmetricMonoidal q) {c : catElements (PrLTensor.diagram s) ⟶ D}
    (h : IsClassifyingEquivalence (PrLTensor.diagram s) q c) :
    ∃ f, IsClassifyingEquivalence (barCategory (nerveMap TrivialTrace.cone ≫ s))
      (barToBase (associativeMonoidal q)
        (rightModuleOfFunctor.toAlgebra (associativeMonoidal q) (𝟙 _))
        (leftModuleOfFunctor.toAlgebra (associativeMonoidal q) (𝟙 _))) f := by
  have := quasicategory_nDelta_one.{u}
  have sq := IsPullback.of_hasPullback q (NDelta.cut.{u} 1)
  obtain ⟨hb, e, he⟩ := exists_isEquivalenceOver (isDeltaMonoidal_of_isPullback_cut sq hq)
  obtain ⟨c', -, hc'⟩ := h.2.exists_baseChange (isCoCartesianFibration_catElementsProj _) h.1
    (isPullback_elementsPull CatObj.forget
      ((NDelta.addMarkedFirst.{u} ≫ NDelta.addMarked) ≫ NDelta.cut 1) _)
    ((IsPullback.of_hasPullback (associativeMonoidal q)
      (NDelta.addMarkedFirst.{u} ≫ NDelta.addMarked)).flip.paste_vert sq.flip).flip
  rw [barCategory_cone]
  exact ⟨c' ≫ e, hb, hc'.comp he (isCoCartesianFibration_catElementsProj _)⟩

end InfinityCat.BaseBar
