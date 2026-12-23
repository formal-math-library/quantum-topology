/-
Free local modules over a transparent algebra, in the proofs and in the official library.
-/
import Canon.Lemmas.Links3.Proofs.Category.LocalModuleBraiding
import Canon.Other.Proofs.Lemmas.Category.CentralAlgebra.Transparent
import Canon.Published3.TensorCat.FreeLocalModule
import Canon.Published3.TensorCat.LocalProjection

/-!
# Free local modules over a transparent algebra

Let `A` be a commutative algebra that every object of a braided category `Q` centralizes, so that
all free modules over `A` are local.  In the proofs a local module is a direct summand of a free
module, given by an idempotent.  `LocalModuleBraiding.functor A` takes it to its image, a local
module in the official sense.

## Main results

* `map_localProjection`: the local projections of free modules agree.
* `freeIso`: the free module functors agree.
* `map_retractFree`: an official local module `M` is a summand of the free module on its underlying
  object, and for this summand the two retracts agree.
* `map_retractFree_r`: in the proofs a summand of the free module on `X` is a retract of that
  module; the retraction comes from the official one and the map of free modules given by the
  generator.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj CategoryTheory.Idempotents
open Canon Canon.CentralAlgebra Canon.ModuleCompletion TensorCat
open Published3.Links.LocalModules Published3.Links.LocalModuleBraiding

noncomputable section

namespace Published3.Links.TransparentAlgebra

variable {Q : Type u} [Category.{v} Q] [MonoidalCategory Q] [BraidedCategory Q] {A : Q} [MonObj A]
  [IsCommMonObj A]

omit [IsCommMonObj A] in
/-- The local projection of the proofs is the official local projector. -/
theorem map_localProjection (s : A ⟶ A ⊗ A)
    (hr : μ[A] ≫ s = s ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A]) (X : Q) :
    (FreeModule.localProjection s hr X).map = localProjection s X :=
  rfl

variable [IsIdempotentComplete Q] (hA : ∀ X : Q, Canon.Centralizes X A)

/-- The functor that takes an object to itself in the centralizer of `A`, if every object
centralizes `A`. -/
abbrev toCentralizer : Q ⥤ (TensorCat.centralizer (.singleton A)).FullSubcategory :=
  ObjectProperty.lift (TensorCat.centralizer (.singleton A)) (𝟭 Q) fun X _ ⟨_⟩ => hA X

/-- The free local modules of the proofs over an algebra that every object centralizes are the
official ones. -/
def freeIso : Canon.LocalModules.free hA ⋙ LocalModuleBraiding.functor A ≅
    toCentralizer hA ⋙ freeLocalModule A :=
  NatIso.ofComponents (fun X => LocalMod.isoMk
    { hom := ι ((LocalModules.free hA).obj X).obj
      inv := π ((LocalModules.free hA).obj X).obj
      hom_inv_id := ι_π _
      inv_hom_id := π_ι _ } (act_ι _)) fun {X Y} f => LocalMod.hom_ext <| by
    let g := ((LocalModules.free hA).map f).hom
    change (ι _ ≫ under g.f ≫ π _) ≫ ι _ = ι _ ≫ under g.f
    rw [Category.assoc, Category.assoc, π_ι]
    exact congrArg (ι _ ≫ ·) (Category.comp_id (f ▷ A))

/-- The underlying local module of a summand of a free module is the image of its idempotent. -/
def isoOfSplit {M : TensorCat.LocalMod A} (P : Canon.LocalModules A) (i : M.X ⟶ P.obj.X.of ⊗ A)
    (r : P.obj.X.of ⊗ A ⟶ M.X) (hr : FreeMod.act A P.obj.X.of ≫ r = r ▷ A ≫ M.act)
    (hir : i ≫ r = 𝟙 M.X) (hri : r ≫ i = under P.obj.p) : toLocal P ≅ M :=
  LocalMod.isoMk (M := toLocal P)
    { hom := ι P.obj ≫ r
      inv := i ≫ π P.obj
      hom_inv_id := by
        rw [Category.assoc, reassoc_of% hri, ← π_ι, Category.assoc, ι_π_assoc, ι_π]
      inv_hom_id := by
        have h := π_ι P.obj
        rw [Category.assoc, reassoc_of% h, ← hri, Category.assoc, hir, Category.comp_id, hir] }
    (by rw [act_ι_assoc, hr, comp_whiskerRight, Category.assoc])

section Retract

variable {M : TensorCat.LocalMod A} {X : Q}
  (h : Retract M ((toCentralizer hA ⋙ freeLocalModule A).obj X))

/-- A retract of a free local module as a summand of it, given by an idempotent. -/
def ofRetract : Canon.LocalModules A where
  obj :=
    { X := ⟨X⟩
      p := ⟨(h.r ≫ h.i).1, (h.r ≫ h.i).2.symm.trans (Category.assoc _ _ _)⟩
      idem := FreeModule.hom_ext <| congrArg Subtype.val <|
        show (h.r ≫ h.i) ≫ h.r ≫ h.i = h.r ≫ h.i by simp }
  property := FreeModule.absorbsMonodromy_of_transparent hA _

/-- The underlying local module of the summand given by a retract. -/
def ofRetractIso : (LocalModuleBraiding.functor A).obj (ofRetract hA h) ≅ M :=
  isoOfSplit (ofRetract hA h) h.i.1 h.r.1 h.r.2 (congrArg Subtype.val h.retract) rfl

/-- The retract that the proofs give for the summand is the given one. -/
theorem map_retractFree_ofRetract :
    ((LocalModules.retractFree hA (ofRetract hA h)).map (LocalModuleBraiding.functor A)).trans
      (.ofIso ((freeIso hA).app X)) = (Retract.ofIso (ofRetractIso hA h)).trans h := by
  have key : ∀ {Y U V N : Q} (i : U ⟶ Y) (p : Y ⟶ U) (q : Y ⟶ V) (j : V ⟶ Y) (r : Y ⟶ N)
      (t : N ⟶ Y), q ≫ j = 𝟙 Y → (i ≫ (r ≫ t) ≫ q) ≫ j = (i ≫ r) ≫ t ∧
        q ≫ j ≫ (r ≫ t) ≫ p = r ≫ t ≫ p := by
    intro Y U V N i p q j r t hq
    rw [reassoc_of% hq]
    simp [hq]
  let F := ((LocalModules.free hA).obj X).obj
  have h' := key (ι (ofRetract hA h).obj) (π (ofRetract hA h).obj) (π F) (ι F) h.r.1 h.i.1 (π_ι F)
  have e : ∀ {a b : Retract ((LocalModuleBraiding.functor A).obj (ofRetract hA h))
      ((toCentralizer hA ⋙ freeLocalModule A).obj X)}, a.i = b.i → a.r = b.r → a = b := by
    rintro ⟨_, _, _⟩ ⟨_, _, _⟩ rfl rfl
    rfl
  exact e (LocalMod.hom_ext h'.1) (LocalMod.hom_ext h'.2)

end Retract

section Separable

variable (s : A ⟶ A ⊗ A) (hs : s ≫ μ[A] = 𝟙 A)
  (hl : A ◁ s ≫ (α_ A A A).inv ≫ μ[A] ▷ A = μ[A] ≫ s)
  (hr : s ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] = μ[A] ≫ s)

/-- **Local modules as retracts of free ones.** A local module `M` over a separable algebra is, by
the official retract, a summand of the free module on its underlying object.  For this summand the
retract of the proofs is the official one. -/
theorem map_retractFree (M : TensorCat.LocalMod A) :
    ((LocalModules.retractFree hA (ofRetract hA
        (localModRetractFree s hs hl hr M (hA M.X)))).map (LocalModuleBraiding.functor A)).trans
          (.ofIso ((freeIso hA).app M.X)) =
      (Retract.ofIso (ofRetractIso hA (localModRetractFree s hs hl hr M (hA M.X)))).trans
        (localModRetractFree s hs hl hr M (hA M.X)) :=
  map_retractFree_ofRetract hA _

/-- For any summand `P` of the free module on `X` the retraction of the proofs is the map of free
modules given by the generator `X ⟶ P`, followed by the official retraction. -/
theorem map_retractFree_r (P : Canon.LocalModules A) :
    (LocalModuleBraiding.functor A).map (LocalModules.retractFree hA P).r =
      (freeIso hA).hom.app P.obj.X.of ≫ (toCentralizer hA ⋙ freeLocalModule A).map (gen P.obj) ≫
        (localModRetractFree s hs hl hr (toLocal P) (hA _)).r := by
  have h : under P.obj.p ≫ π P.obj = gen P.obj ▷ A ≫ act P.obj := by
    rw [gen_act, ← π_ι, Category.assoc, ι_π, Category.comp_id]
  exact LocalMod.hom_ext (congrArg (ι ((LocalModules.free hA).obj P.obj.X.of).obj ≫ ·) h)

end Separable

end Published3.Links.TransparentAlgebra
