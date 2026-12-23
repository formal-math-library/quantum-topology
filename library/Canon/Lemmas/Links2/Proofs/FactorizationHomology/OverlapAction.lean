/-
Gluing a disc to a surface in an overlap acts as the official module category of an interval.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Endgame.ReadingElements
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.RingOverlap

/-!
# The action on an overlap

In an overlap of two gluings the proofs of the theorems on factorization homology glue a ring to a
marked object, which gives the functor of two variables `RingOverlap.actIn`.  When the ring is a
disc, attached to a surface along an interval marked in its boundary, and the values are those of an
official factorization homology, this is the official action of the module category of the interval.

## Main results

* `Published2.Links.FactorizationHomology.exists_ringOverlap`: there are such overlaps.
* `Published2.Links.FactorizationHomology.exists_actIn_iso`: the official action.
-/

universe v u vC uC w

open CategoryTheory MonoidalCategory InfinityCat InfinityCat.OperadicNerve FactorizationHomology
  FactorizationHomology.Bridge FactorizationHomology.Mfld2Op PrTensor PrTensor.PrOp.Fam

noncomputable section

namespace Published2.Links.FactorizationHomology

section Value

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} (F : DiskFunctor.{v, u} hC P)

/-- Isomorphic objects have equivalent values. -/
def valueEquiv {X Y : {D : C // P D}} (i : X.1 ≅ Y.1) : F.obj X ≌ F.obj Y :=
  CategoryTheory.Equivalence.mk (F.app i.hom) (F.app i.inv)
    ((F.mapId X).symm ≪≫ F.mapComp i.hom i.inv (𝟙 _) i.hom_inv_id)
    ((F.mapComp i.inv i.hom (𝟙 _) i.inv_hom_id).symm ≪≫ F.mapId Y)

/-- The functors of the two sides of a commutative square. -/
def squareIso {W X Y Z : {D : C // P D}} {f : W.1 ⟶ X.1} {g : X.1 ⟶ Z.1} {f' : W.1 ⟶ Y.1}
    {g' : Y.1 ⟶ Z.1} (h : f ≫ g = f' ≫ g') : F.app f ⋙ F.app g ≅ F.app f' ⋙ F.app g' :=
  (F.mapComp f g _ rfl).symm ≪≫ F.mapComp f' g' _ h.symm

end Value

/-- Two functors that are the projections of a product are jointly the identity. -/
def prodIso {M A X Y Z : Type*} [Category M] [Category A] [Category X] [Category Y] [Category Z]
    {V : M × A ⥤ Z} {f : Z ⥤ X} {g : Z ⥤ Y} {e : M ⥤ X} {d : A ⥤ Y}
    (i : V ⋙ f ≅ CategoryTheory.Prod.fst M A ⋙ e) (j : V ⋙ g ≅ CategoryTheory.Prod.snd M A ⋙ d) :
    V ⋙ f.prod' g ≅ e.prod d :=
  NatIso.ofComponents (fun x => Iso.prod (i.app x) (j.app x))
    fun f => Prod.ext (i.hom.naturality f) (j.hom.naturality f)

/-- A morphism of families that discards everything does so after any morphism. -/
theorem comp_apply_of_discards {X Y Z : OperadicNerve.Fam (Surface.forget.{w + 1} false)
      (Surface.continuous_comp.{w + 1} false)} (f : X ⟶ Y) {g : Y ⟶ Z}
    (hg : ∀ i, g.1 i = Sum.inl PUnit.unit) (i : Fin X.1) : (f ≫ g).1 i = Sum.inl PUnit.unit := by
  rw [Fam.comp_apply]
  rcases f.1 i with _ | ⟨j, _⟩
  exacts [rfl, Fam.compComponent_inr_of_eq_inl _ (hg j)]

variable {k : Type w} [CommRing k] {𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k}
  {S : Surface.{w + 1} false} {c : Surface.plane.{w + 1} false ⟶ S}
  {A M : CategoryTheory.Pr.{w, w, w + 1} k} [MonoidalCategory A.carrier] [BraidedCategory A.carrier]
  {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier} [MonoidalCategory.MonoidalRightAction A.carrier M.carrier]

/-- A surface beside a disc is their pair. -/
def withDiskPairing (hM : IsIntervalModuleOf 𝔽 c A θ M) :
    (familiesReading 𝔽).Pairing ⟨single S, trivial⟩ ⟨Disk2Op.planes 1, trivial⟩
      ⟨withDisk S, trivial⟩ where
  fst := Fam.memberHom (withDisk S) 0
  snd := Fam.memberHom (withDisk S) 1
  base_ext f g h₁ h₂ := Fam.hom_ext_memberHom f g fun j =>
    Fin.cases h₁ (fun i => Fin.cases h₂ (fun i => i.elim0) i) j
  isEquivalence := by
    have := isEquivalence_planeIn hM.2.1
    have := isEquivalence_pairIn hM.2.1
    have : ((surfaceEquiv hM.2.1).functor.prod (planeIn hM.2.1)).IsEquivalence :=
      ((surfaceEquiv hM.2.1).prod (planeIn hM.2.1).asEquivalence).isEquivalence_functor
    obtain ⟨i⟩ := nonempty_fstIso hM.2.1 hM.1.2.1.1
    have := Functor.isEquivalence_of_iso (prodIso i (pairInSndIso hM.2.1)).symm
    exact Functor.isEquivalence_of_comp_left (pairIn hM.2.1) _

/-- There are overlaps with a surface as marked object and a disc as ring, attached along the
collar. -/
theorem exists_ringOverlap (hM : IsIntervalModuleOf 𝔽 c A θ M) :
    ∃ (G : DiskFunctor.RingOverlap (familiesReading 𝔽)) (s : single S ≅ G.right₀.1)
      (r : Disk2Op.planes 1 ≅ G.ring.1) (p : withDisk S ⟶ G.besideIn.1),
      p ≫ G.pairIn.fst = Fam.memberHom (withDisk S) 0 ≫ s.hom ∧
        p ≫ G.pairIn.snd = Fam.memberHom (withDisk S) 1 ≫ r.hom ∧
          p ≫ G.attachIn = attachHom c hM.2.1.choose ≫ s.hom := by
  let π := withDiskPairing hM
  let o := Fam.memberHom (withDisk S) 1 ≫ Fam.memberIncl (withDisk S) 1
  have ho : ∀ i, (o ≫ π.fst).1 i = Sum.inl PUnit.unit := by
    rw [Category.assoc]
    exact comp_apply_of_discards _ fun _ => Fam.compComponent_inr_of_eq_inl (𝟙 _)
      (Fam.memberHom_apply_of_ne (withDisk S) one_ne_zero)
  let z := Fam.memberIncl (withDisk S) 0 ≫ o ≫ π.fst
  have hz {f : withDisk S ⟶ single S} : f ≫ z = o ≫ π.fst := Subtype.ext (funext fun i =>
    (comp_apply_of_discards f (comp_apply_of_discards _ ho) i).trans (ho i).symm)
  refine ⟨
    { left₀ := ⟨single S, trivial⟩
      ring := ⟨Disk2Op.planes 1, trivial⟩
      right₀ := ⟨single S, trivial⟩
      besideOut := ⟨withDisk S, trivial⟩
      besideIn := ⟨withDisk S, trivial⟩
      pairOut := π
      pairIn := π
      attachOut := π.fst
      attachIn := attachHom c hM.2.1.choose
      both := ⟨single S, trivial⟩
      fst := z
      snd := 𝟙 _
      three := ⟨withDisk S, trivial⟩
      pickLeft := o ≫ π.fst
      pickRing := π.snd
      pickRight := π.fst
      toOut := o
      toIn := 𝟙 _
      toOut_fst := rfl
      toOut_snd := (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (Fam.memberIncl_comp_memberHom (withDisk S) 1)).trans (Category.comp_id _))
      toIn_fst := Category.id_comp _
      toIn_snd := Category.id_comp _
      left := attachHom c hM.2.1.choose
      right := π.fst
      left_fst := hz
      left_snd := (Category.comp_id _).trans (Category.id_comp _).symm
      right_fst := hz
      right_snd := Category.comp_id _ }, Iso.refl _, Iso.refl _, 𝟙 _, ?_, ?_, ?_⟩
  all_goals exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- **Gluing a disc to a surface in an overlap is the official action.**  Let `M` be the module
category of an interval marked in the boundary of `S` with collar `c`, for the factorization
homology `𝔽`.  In an overlap of the values of `𝔽`, let the marked object be `S` and the ring a disc,
so that a morphism `p` from `S` beside a disc to the marked object beside the ring commutes with
keeping `S`, with keeping the disc and with attaching the disc along `c`.  Then `M` and `A` are
equivalent to the values at the marked object and at the ring, and `RingOverlap.actIn` is the right
action of `A` on `M`, naturally in both arguments. -/
theorem exists_actIn_iso (hM : IsIntervalModuleOf 𝔽 c A θ M)
    {G : DiskFunctor.RingOverlap (familiesReading 𝔽)} (s : single S ≅ G.right₀.1)
    (r : Disk2Op.planes 1 ≅ G.ring.1) (p : withDisk S ⟶ G.besideIn.1)
    (hs : p ≫ G.pairIn.fst = Fam.memberHom (withDisk S) 0 ≫ s.hom)
    (hr : p ≫ G.pairIn.snd = Fam.memberHom (withDisk S) 1 ≫ r.hom)
    (ha : p ≫ G.attachIn = attachHom c hM.2.1.choose ≫ s.hom) :
    ∃ (e : M.carrier ≌ (familiesReading 𝔽).obj G.right₀)
      (d : A.carrier ≌ (familiesReading 𝔽).obj G.ring),
      Nonempty (e.functor.prod d.functor ⋙ Functor.uncurry.obj G.actIn ≅
        Functor.uncurry.obj (MonoidalRightAction.curriedAction A.carrier M.carrier).flip ⋙
          e.functor) := by
  have := isEquivalence_planeIn hM.2.1
  obtain ⟨i₀⟩ := nonempty_fstIso hM.2.1 hM.1.2.1.1
  let F := familiesReading 𝔽
  let V := pairIn hM.2.1 ⋙ F.app (X := ⟨withDisk S, trivial⟩) p
  let Q := (F.app G.pairIn.fst).prod' (F.app G.pairIn.snd)
  let e₁ := valueEquiv F (X := ⟨single S, trivial⟩) s
  let d₁ := valueEquiv F (X := ⟨Disk2Op.planes 1, trivial⟩) r
  let e := (surfaceEquiv hM.2.1).trans e₁
  let d := (planeIn hM.2.1).asEquivalence.trans d₁
  let j : V ⋙ Q ≅ e.functor.prod d.functor := prodIso
    (Functor.isoWhiskerLeft (pairIn hM.2.1) (squareIso F (W := ⟨withDisk S, trivial⟩)
      (Y := ⟨single S, trivial⟩) hs) ≪≫ Functor.isoWhiskerRight i₀ e₁.functor)
    (Functor.isoWhiskerLeft (pairIn hM.2.1) (squareIso F (W := ⟨withDisk S, trivial⟩)
      (Y := ⟨Disk2Op.planes 1, trivial⟩) hr) ≪≫
      Functor.isoWhiskerRight (pairInSndIso hM.2.1) d₁.functor)
  let i : V ⋙ F.app G.attachIn ≅ Functor.uncurry.obj
      (MonoidalRightAction.curriedAction A.carrier M.carrier).flip ⋙ e.functor :=
    Functor.isoWhiskerLeft (pairIn hM.2.1) (squareIso F (W := ⟨withDisk S, trivial⟩)
      (Y := ⟨single S, trivial⟩) ha) ≪≫
      Functor.isoWhiskerRight (pairInAttachIso hM.2.1 hM.2.1.choose) e₁.functor
  exact ⟨e, d, ⟨Functor.isoWhiskerLeft _ (Functor.currying.counitIso.app (Q.inv ⋙ _)) ≪≫
    Functor.isoWhiskerRight j.symm (Q.inv ⋙ F.app G.attachIn) ≪≫
      Functor.isoWhiskerLeft V
        (Functor.isoWhiskerRight Q.asEquivalence.unitIso.symm (F.app G.attachIn)) ≪≫ i⟩⟩

end Published2.Links.FactorizationHomology

end
