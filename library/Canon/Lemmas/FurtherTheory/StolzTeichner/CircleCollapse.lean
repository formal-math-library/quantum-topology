import Canon.Lemmas.FurtherTheory.StolzTeichner.CircleFamily
import Canon.Lemmas.FurtherTheory.StolzTeichner.PlusSpectrum
import Canon.Lemmas.StableHomotopy.Preadditive

/-!
# The suspension spectrum of the product with a circle

In the homotopy category of spectra `Σ^∞₊ (X × S¹)` is the direct sum of `Σ^∞₊ X` and its
suspension. The first summand belongs to a point of the circle, and the product collapses onto the
second. A section of the collapse comes from the universal map of the product to the loops of its
suspension: the difference of this map and its restriction to `X` is null-homotopic on `X`, so it
factors through the collapse.
-/

universe u

open CategoryTheory SequentialSpectrum
open scoped unitInterval

noncomputable section

namespace FurtherTheory

namespace CircleProduct

open PlusSpectrum

variable (X : Type u) [TopologicalSpace X]

/-- The inclusion of `X` in its product with the circle. -/
def inclusion : plusSpectrum X ⟶ plusSpectrum (X × UnitAddCircle) :=
  desc ((incl _).comp ⟨fun x => (x, 0), by fun_prop⟩)

/-- The projection of the product with the circle to `X`. -/
def projection : plusSpectrum (X × UnitAddCircle) ⟶ plusSpectrum X := desc ((incl X).comp .fst)

/-- The loops `t ↦ [x, t]` of the suspension. -/
def unitLoops :
    C(X, Path ((plusSpectrum X).suspension.base 0) ((plusSpectrum X).suspension.base 0)) :=
  (Hom.app (plusSpectrum X).loopUnit 0).comp (incl X)

/-- The collapse of the product with the circle onto the suspension. -/
def collapse : plusSpectrum (X × UnitAddCircle) ⟶ (plusSpectrum X).suspension :=
  desc (CircleFamily.freeLoop (unitLoops X))

theorem inclusion_projection : inclusion X ≫ projection X = 𝟙 _ := PlusSpectrum.hom_ext fun _ => rfl

theorem collapse_glue (a : X × I) : Hom.app (collapse X) 0 (incl _ (CircleFamily.glue X a)) =
    suspensionMk _ 0 (incl X a.1, a.2) :=
  CircleFamily.freeLoop_glue (unitLoops X) a

theorem inclusion_collapse : inclusion X ≫ collapse X = 0 := PlusSpectrum.hom_ext fun x =>
  (collapse_glue X (x, 0)).trans (unitLoops X x).source

/-- The collapse followed by a family of loops is the family as a map out of the product. -/
theorem collapse_suspensionDesc {Y : SequentialSpectrum.{u}}
    (v : C(X, Path (Y.base 0) (Y.base 0))) :
    collapse X ≫ suspensionDesc v = desc (CircleFamily.freeLoop v) :=
  PlusSpectrum.hom_ext fun a => congrFun
    (f := fun a => Hom.app (collapse X ≫ suspensionDesc v) 0 (incl _ a))
    (g := CircleFamily.freeLoop v) (CircleFamily.ext fun a =>
      (congrArg (Hom.app (suspensionDesc v) 0) (collapse_glue X a)).trans
        (CircleFamily.freeLoop_glue v a).symm) a

/-- The universal map of the product to the loops of its suspension, followed by the reverse of its
restriction to `X`. -/
def difference :
    plusSpectrum (X × UnitAddCircle) ⟶ (plusSpectrum (X × UnitAddCircle)).suspension.loop :=
  prodLift (loopUnit _) (projection X ≫ inclusion X ≫ loopUnit _ ≫ loopInv _) ≫ loopMul _

theorem map_difference : toHomotopyCategory.map (difference X) =
    (𝟙 _ - toHomotopyCategory.map (projection X ≫ inclusion X)) ≫
      toHomotopyCategory.map (loopUnit _) := by
  have h := neg_map_loop (projection X ≫ inclusion X ≫ loopUnit _)
  rw [difference, ← map_add_map_loop, Preadditive.sub_comp, Category.id_comp, sub_eq_add_neg,
    ← Functor.map_comp]
  simp only [Category.assoc] at h ⊢
  rw [h]

/-- The difference as a family of closed paths of loops. -/
def differencePath : C(X × UnitAddCircle,
    Path ((plusSpectrum (X × UnitAddCircle)).suspension.base 0)
      ((plusSpectrum (X × UnitAddCircle)).suspension.base 0)) :=
  (Hom.app (difference X) 0).comp (incl _)

/-- The contraction of the difference on `X`. -/
def contraction : C(X × I,
    Path ((plusSpectrum (X × UnitAddCircle)).suspension.base 0)
      ((plusSpectrum (X × UnitAddCircle)).suspension.base 0)) :=
  ((Hom.app (loopMulInvHomotopy (plusSpectrum (X × UnitAddCircle)).suspension).hom 0).comp
    ((Hom.app (inclusion X ≫ loopUnit _) 0).comp (incl X))).uncurry

theorem contraction_zero (x : X) : contraction X (x, 0) = Path.refl _ :=
  congrArg (fun f => Hom.app f 0 (Hom.app (inclusion X ≫ loopUnit _) 0 (incl X x)))
    (loopMulInvHomotopy (plusSpectrum (X × UnitAddCircle)).suspension).eval_zero

theorem contraction_one (x : X) : contraction X (x, 1) = differencePath X (x, 0) :=
  congrArg (fun f => Hom.app f 0 (Hom.app (inclusion X ≫ loopUnit _) 0 (incl X x)))
    (loopMulInvHomotopy (plusSpectrum (X × UnitAddCircle)).suspension).eval_one

/-- The factor of the difference through the collapse. -/
def factor : (plusSpectrum X).suspension ⟶ (plusSpectrum (X × UnitAddCircle)).suspension.loop :=
  suspensionDesc (CircleFamily.loops (differencePath X) (contraction X) (contraction_one X)
    (contraction_zero X))

theorem map_collapse_factor :
    toHomotopyCategory.map (collapse X ≫ factor X) = toHomotopyCategory.map (difference X) := by
  refine (congrArg toHomotopyCategory.map (collapse_suspensionDesc X _)).trans
    ((map_desc_eq (CircleFamily.homotopic_freeLoop_loops _ _ _ _)).trans
      (congrArg toHomotopyCategory.map ?_))
  exact PlusSpectrum.hom_ext fun _ => rfl

theorem collapse_zero (x : X) :
    Hom.app (collapse X) 0 (incl _ (x, 0)) = (plusSpectrum X).suspension.base 0 :=
  congrArg (fun f => Hom.app f 0 (incl X x)) (inclusion_collapse X)

/-- The collapse sends the difference to the universal map of the suspension, followed by a
constant loop. -/
theorem difference_loopMap : difference X ≫ loopMap (suspensionMap (collapse X)) =
    collapse X ≫ (plusSpectrum X).suspension.loopUnit ≫
      prodLift (𝟙 _) (toPoint _ ≫ fromPoint _) ≫ loopMul _ := by
  rw [difference, Category.assoc, loopMul_loopMap, ← Category.assoc, comp_prodLift,
    ← Category.assoc, prodLift_fst, ← Category.assoc, prodLift_snd, ← loopUnit_naturality]
  show _ = prodLift (collapse X ≫ loopUnit _)
    (collapse X ≫ loopUnit _ ≫ toPoint _ ≫ fromPoint _) ≫ loopMul _
  refine congrArg (fun g => prodLift (collapse X ≫ loopUnit _) g ≫ loopMul _) ?_
  exact PlusSpectrum.hom_ext fun a => Path.ext (funext fun u =>
    (congrArg (fun y => (plusSpectrum X).suspension.suspensionMk 0 (y, σ u))
      (collapse_zero X a.1)).trans ((plusSpectrum X).suspension.suspensionMk_eq_base (Or.inl rfl)))

theorem map_factor_loopMap :
    toHomotopyCategory.map (factor X ≫ loopMap (suspensionMap (collapse X))) =
      toHomotopyCategory.map (plusSpectrum X).suspension.loopUnit := by
  let T := (plusSpectrum X).suspension
  let f : T ⟶ T.suspension.loop :=
    T.loopUnit ≫ prodLift (𝟙 _) (toPoint _ ≫ fromPoint _) ≫ loopMul _
  let v : C(X, Path (T.suspension.loop.base 0) (T.suspension.loop.base 0)) :=
    (Hom.app (loopMap f) 0).comp (unitLoops X)
  refine (congrArg toHomotopyCategory.map (suspensionDesc_comp _ _)).trans
    ((map_suspensionDesc_eq (CircleFamily.homotopic_of_apply_eq (v := v) fun x t => ?_)).trans ?_)
  · exact CircleFamily.apply_conjugate (differencePath X) (contraction X) (contraction_one X)
      (Hom.app (loopMap (suspensionMap (collapse X))) 0) v
      (fun a => Path.ext (funext fun u =>
        (congrArg (fun y => T.suspensionMk 0 (y, Path.foldFamily (a.2, u)))
          (collapse_zero X a.1)).trans (T.suspensionMk_eq_base (Or.inl rfl))))
      (fun a => (congrArg (fun g => Hom.app g 0 (incl _ (CircleFamily.glue X a)))
        (difference_loopMap X)).trans (congrArg (Hom.app f 0) (collapse_glue X a))) x _
  · have h₀ : desc (unitLoops X) = (plusSpectrum X).loopUnit := PlusSpectrum.hom_ext fun _ => rfl
    have h : suspensionDesc (unitLoops X) = 𝟙 T :=
      (congrArg (fun g => suspensionMap g ≫ T.loopCounit) h₀).trans
        (plusSpectrum X).suspensionMap_loopUnit_loopCounit
    refine (congrArg toHomotopyCategory.map ((suspensionDesc_comp (unitLoops X) f).symm.trans
      ((congrArg (· ≫ f) h).trans (Category.id_comp f)))).trans ?_
    rw [Functor.map_comp, ← (loopMulReflHomotopy T.suspension).eq_in_ho, ← Functor.map_comp,
      Category.comp_id]

/-- The collapse has a section, and the two summands add up to the product with the circle. -/
theorem exists_section :
    ∃ s : HomotopyClasses (plusSpectrum X).suspension (plusSpectrum (X × UnitAddCircle)),
      s ≫ toHomotopyCategory.map (collapse X) = 𝟙 _ ∧
      toHomotopyCategory.map (projection X) ≫ toHomotopyCategory.map (inclusion X) +
        toHomotopyCategory.map (collapse X) ≫ s = 𝟙 _ := by
  let c := toHomotopyCategory.map (plusSpectrum (X × UnitAddCircle)).loopUnit
  let c' := toHomotopyCategory.map (plusSpectrum X).suspension.loopUnit
  have : IsIso c := weakEquivalences.Q_inverts _ (weakEquivalences_loopUnit _)
  have : IsIso c' := weakEquivalences.Q_inverts _ (weakEquivalences_loopUnit _)
  refine ⟨toHomotopyCategory.map (factor X) ≫ inv c, ?_, ?_⟩
  · rw [← cancel_mono c', Category.assoc, Category.assoc, ← Functor.map_comp, loopUnit_naturality,
      Functor.map_comp, IsIso.inv_hom_id_assoc, ← Functor.map_comp, map_factor_loopMap,
      Category.id_comp]
  · rw [← Category.assoc, ← Functor.map_comp, ← Functor.map_comp, map_collapse_factor,
      map_difference, Category.assoc, IsIso.hom_inv_id, Category.comp_id, add_sub_cancel]

/-- Maps out of the product with the circle are pairs of a map out of the space and a map out of its
suspension. -/
theorem nonempty_addEquiv_hom (Y : HomotopyCategory.{u}) :
    Nonempty ((toHomotopyCategory.obj (plusSpectrum (X × UnitAddCircle)) ⟶ Y) ≃+
      (toHomotopyCategory.obj (plusSpectrum X) ⟶ Y) ×
        (toHomotopyCategory.obj (plusSpectrum X).suspension ⟶ Y)) := by
  obtain ⟨s, h₁, h₂⟩ := exists_section X
  have h₃ := congrArg toHomotopyCategory.map (inclusion_projection X)
  have h₄ := congrArg toHomotopyCategory.map (inclusion_collapse X)
  rw [Functor.map_comp] at h₃ h₄
  rw [CategoryTheory.Functor.map_id] at h₃
  rw [Functor.map_zero] at h₄
  have h₅ : s ≫ toHomotopyCategory.map (projection X) = 0 := by
    have h := congrArg (s ≫ · ≫ toHomotopyCategory.map (projection X)) h₂
    simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, Category.id_comp, h₃,
      Category.comp_id] at h
    rwa [← Category.assoc s, h₁, Category.id_comp, add_eq_left] at h
  exact ⟨{
    toFun := fun f => (toHomotopyCategory.map (inclusion X) ≫ f, s ≫ f)
    invFun := fun f => toHomotopyCategory.map (projection X) ≫ f.1 +
      toHomotopyCategory.map (collapse X) ≫ f.2
    left_inv := fun f => by
      dsimp only
      rw [← Category.assoc, ← Category.assoc, ← Preadditive.add_comp, h₂, Category.id_comp]
    right_inv := fun f => by
      dsimp only
      rw [Preadditive.comp_add, Preadditive.comp_add, ← Category.assoc, ← Category.assoc,
        ← Category.assoc, ← Category.assoc, h₁, h₃, h₄, h₅]
      simp
    map_add' := fun f g =>
      Prod.ext (Preadditive.comp_add _ _ _ _ _ _) (Preadditive.comp_add _ _ _ _ _ _) }⟩

end CircleProduct

end FurtherTheory
