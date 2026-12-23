import Canon.DerivedGeometry.PullbackHomotopy
import Canon.Lemmas.LanglandsTheory.Hecke.SegalJoin.TransportSquares

/-!
# Transports of parts on dg points

Transports of parts over animated algebras, their composites and their cylinders pull back to
dg algebras, where the maps of spaces and the cylinder are those of dg points of the maps of
prestacks and of their homotopy.

## Main definitions and results

* `LanglandsTheory.Hecke.dgTransport`: the transport on dg points.
* `LanglandsTheory.Hecke.operationDGPointsIso_hom_dgTarget`: its map of spaces.
* `LanglandsTheory.Hecke.dgPartSquare`: **the square on dg points**.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry LanglandsSpectral

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.Hecke

variable {k : Type u} [CommRing k] {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}
  {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {a : W ⟶ animatedAlgebras k}
  {n : ℕ} {σ : ComposableArrows O n} {x y : SubOperation π σ}


variable (ω a) in
/-- A point of a part on dg points, as a point of the part. -/
abbrev partForget (x : SubOperation π σ) : partSpace (pullback.fst a (toAnimated k) ≫ ω) x ⟶
    partSpace ω x :=
  operationDGPointsForget ω a ((SubOperation.toOperation σ).obj x)

/-- A point of a part on dg points lies over the algebra of its point. -/
theorem partForget_base (x : SubOperation π σ) :
    partForget ω a x ≫ partSpace.base ω a x =
      partSpace.base (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k)) x ≫
        toAnimated k :=
  (isPullback_operationDGPointsForget _).w

/-- A map of spaces of parts over the algebras, on dg points. -/
def dgTarget (t : partSpace ω x ⟶ partSpace ω y)
    (ht : t ≫ partSpace.base ω a y = partSpace.base ω a x) :
    partSpace (pullback.fst a (toAnimated k) ≫ ω) x ⟶
      partSpace (pullback.fst a (toAnimated k) ≫ ω) y :=
  (isPullback_operationDGPointsForget _).lift (partForget ω a x ≫ t)
    (partSpace.base (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k)) x)
    (by rw [Category.assoc, ht]; exact partForget_base x)

/-- It is the map under the dg points. -/
@[reassoc]
theorem dgTarget_forget (t : partSpace ω x ⟶ partSpace ω y)
    (ht : t ≫ partSpace.base ω a y = partSpace.base ω a x) :
    dgTarget t ht ≫ partForget ω a y = partForget ω a x ≫ t :=
  IsPullback.lift_fst _ _ _ _

/-- It keeps the dg algebras. -/
@[reassoc]
theorem dgTarget_base (t : partSpace ω x ⟶ partSpace ω y)
    (ht : t ≫ partSpace.base ω a y = partSpace.base ω a x) :
    dgTarget t ht ≫ partSpace.base (pullback.fst a (toAnimated k) ≫ ω)
        (pullback.snd a (toAnimated k)) y =
      partSpace.base (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k)) x :=
  IsPullback.lift_snd _ _ _ _

/-- Its point in the family of dg points. -/
@[reassoc]
theorem dgTarget_point (t : partSpace ω x ⟶ partSpace ω y)
    (ht : t ≫ partSpace.base ω a y = partSpace.base ω a x) :
    dgTarget t ht ≫ pullback.snd _ _ ≫ pullback.fst a (toAnimated k) =
      partForget ω a x ≫ t ≫ pullback.snd _ _ := by
  rw [← operationDGPointsForget_snd]
  exact dgTarget_forget_assoc t ht _

/-- A family of points under the part, constant in the algebra, on dg points. -/
def dgFamily {P : SSet.{u + 1}} (x : SubOperation π σ)
    (v : P ⟶ partSpace (pullback.fst a (toAnimated k) ≫ ω) x) (L : P ⟶ W)
    (h : L ≫ a = v ≫ partForget ω a x ≫ partSpace.base ω a x) :
    P ⟶ pullback a (toAnimated k) :=
  pullback.lift L (v ≫ partSpace.base (pullback.fst a (toAnimated k) ≫ ω)
      (pullback.snd a (toAnimated k)) x) (by
    rw [h, partForget_base]; exact (Category.assoc _ _ _).symm)

/-- **A transport of parts on dg points.** -/
def dgTransport {f : x ⟶ y} (T : PartTransport ω a f) :
    PartTransport (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k)) f where
  target := dgTarget T.target T.target_base
  path := dgFamily x (fst _ _) (partForget ω a x ▷ Δ[1] ≫ T.path)
    (by rw [Category.assoc, T.path_base, whiskerRight_fst_assoc])
  path_toOperation := by
    erw [pullback.lift_fst_assoc, Category.assoc, T.path_toOperation, whiskerRight_snd_assoc]
  path_base := pullback.lift_snd _ _ _
  ι₀_path := by
    apply pullback.hom_ext
    · erw [Category.assoc, pullback.lift_fst, ι₀_comp_assoc, T.ι₀_path]
      exact operationDGPointsForget_snd _
    · erw [Category.assoc, pullback.lift_snd, ι₀_fst_assoc]
  ι₁_path := by
    apply pullback.hom_ext
    · erw [Category.assoc, pullback.lift_fst, ι₁_comp_assoc, T.ι₁_path]
      exact (dgTarget_point _ _).symm.trans (Category.assoc _ _ _).symm
    · erw [Category.assoc, pullback.lift_snd, ι₁_fst_assoc]
      exact (dgTarget_base _ _).symm.trans (Category.assoc _ _ _).symm

/-- Composites stay composites on dg points. -/
theorem isComposite_dgTransport {y' : SubOperation π σ} {f : x ⟶ y} {g : y ⟶ y'}
    {T : PartTransport ω a f} {T' : PartTransport ω a g} {T'' : PartTransport ω a (f ≫ g)}
    (h : PartTransport.IsComposite T T' T'') :
    PartTransport.IsComposite (dgTransport T) (dgTransport T') (dgTransport T'') := by
  obtain ⟨ht, L, hω, ha, h₂, h₀, h₁⟩ := h
  refine ⟨(isPullback_operationDGPointsForget _).hom_ext ?_ ?_,
    dgFamily x (fst _ _) (partForget ω a x ▷ Δ[2] ≫ L)
      (by rw [Category.assoc, ha, whiskerRight_fst_assoc]), ?_, pullback.lift_snd _ _ _, ?_, ?_, ?_⟩
  · refine (dgTarget_forget T''.target T''.target_base).trans ?_
    rw [ht]
    exact ((Category.assoc _ _ _).trans ((congrArg (fun m => dgTarget T.target T.target_base ≫ m)
      (dgTarget_forget T'.target T'.target_base)).trans
        (dgTarget_forget_assoc T.target T.target_base _))).symm
  · refine (dgTarget_base T''.target T''.target_base).trans ?_
    exact ((Category.assoc _ _ _).trans ((congrArg (fun m => dgTarget T.target T.target_base ≫ m)
      (dgTarget_base T'.target T'.target_base)).trans
        (dgTarget_base T.target T.target_base))).symm
  · erw [pullback.lift_fst_assoc, Category.assoc, hω, whiskerRight_snd_assoc]
  · apply pullback.hom_ext
    · erw [Category.assoc, pullback.lift_fst, pullback.lift_fst, whisker_exchange_assoc, h₂]
    · erw [Category.assoc, pullback.lift_snd, pullback.lift_snd, whiskerLeft_fst_assoc]
  · apply pullback.hom_ext
    · erw [Category.assoc, pullback.lift_fst, Category.assoc, pullback.lift_fst,
        whisker_exchange_assoc, h₀, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
        dgTarget_forget T.target T.target_base]
    · erw [Category.assoc, pullback.lift_snd, Category.assoc, pullback.lift_snd,
        whiskerLeft_fst_assoc, whiskerRight_fst_assoc, dgTarget_base T.target T.target_base]
  · apply pullback.hom_ext
    · erw [Category.assoc, pullback.lift_fst, pullback.lift_fst, whisker_exchange_assoc, h₁]
    · erw [Category.assoc, pullback.lift_snd, pullback.lift_snd, whiskerLeft_fst_assoc]

/-- A homotopy of maps of spaces of parts over the algebras, on dg points. -/
def dgCylinder (r : partSpace ω x ⊗ (Δ[1] : SSet.{u + 1}) ⟶ partSpace ω y)
    (hr : r ≫ partSpace.base ω a y = fst _ _ ≫ partSpace.base ω a x) :
    partSpace (pullback.fst a (toAnimated k) ≫ ω) x ⊗ (Δ[1] : SSet.{u + 1}) ⟶
      partSpace (pullback.fst a (toAnimated k) ≫ ω) y :=
  (isPullback_operationDGPointsForget _).lift (partForget ω a x ▷ Δ[1] ≫ r)
    (fst _ _ ≫ partSpace.base (pullback.fst a (toAnimated k) ≫ ω)
      (pullback.snd a (toAnimated k)) x)
    (by
      rw [Category.assoc, hr, whiskerRight_fst_assoc, Category.assoc]
      exact congrArg (fst _ _ ≫ ·) (partForget_base x))

/-- It is the homotopy under the dg points. -/
@[reassoc]
theorem dgCylinder_forget (r : partSpace ω x ⊗ (Δ[1] : SSet.{u + 1}) ⟶ partSpace ω y)
    (hr : r ≫ partSpace.base ω a y = fst _ _ ≫ partSpace.base ω a x) :
    dgCylinder r hr ≫ partForget ω a y = partForget ω a x ▷ Δ[1] ≫ r :=
  IsPullback.lift_fst _ _ _ _

/-- It keeps the dg algebras. -/
@[reassoc]
theorem dgCylinder_base (r : partSpace ω x ⊗ (Δ[1] : SSet.{u + 1}) ⟶ partSpace ω y)
    (hr : r ≫ partSpace.base ω a y = fst _ _ ≫ partSpace.base ω a x) :
    dgCylinder r hr ≫ partSpace.base (pullback.fst a (toAnimated k) ≫ ω)
        (pullback.snd a (toAnimated k)) y =
      fst _ _ ≫ partSpace.base (pullback.fst a (toAnimated k) ≫ ω)
        (pullback.snd a (toAnimated k)) x :=
  IsPullback.lift_snd _ _ _ _

/-- Cylinders stay cylinders on dg points. -/
theorem isCylinder_dgTransport {f : x ⟶ y} {T T' : PartTransport ω a f}
    {r : partSpace ω x ⊗ (Δ[1] : SSet.{u + 1}) ⟶ partSpace ω y}
    (h : PartTransport.IsCylinder T T' r) :
    PartTransport.IsCylinder (dgTransport T) (dgTransport T') (dgCylinder r h.2.2.1) := by
  obtain ⟨r₀, r₁, hr, H, hω, ha, H₀, H₁, P₀, P₁⟩ := h
  refine ⟨(isPullback_operationDGPointsForget _).hom_ext ?_ ?_,
    (isPullback_operationDGPointsForget _).hom_ext ?_ ?_, IsPullback.lift_snd _ _ _ _,
    dgFamily x (fst _ _ ≫ fst _ _) (partForget ω a x ▷ Δ[1] ▷ Δ[1] ≫ H)
      (by
        rw [Category.assoc, ha, whiskerRight_fst_assoc, whiskerRight_fst_assoc, Category.assoc]),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · erw [Category.assoc, IsPullback.lift_fst, ι₀_comp_assoc, r₀]
    exact (dgTarget_forget T.target T.target_base).symm
  · erw [Category.assoc, IsPullback.lift_snd, ι₀_fst_assoc]
    exact (dgTarget_base T.target T.target_base).symm
  · erw [Category.assoc, IsPullback.lift_fst, ι₁_comp_assoc, r₁]
    exact (dgTarget_forget T'.target T'.target_base).symm
  · erw [Category.assoc, IsPullback.lift_snd, ι₁_fst_assoc]
    exact (dgTarget_base T'.target T'.target_base).symm
  · erw [pullback.lift_fst_assoc, Category.assoc, hω, whiskerRight_snd_assoc]
  · exact (pullback.lift_snd _ _ _).trans (Category.assoc _ _ _)
  · apply pullback.hom_ext
    · erw [Category.assoc, pullback.lift_fst, ι₀_comp_assoc, H₀, whiskerRight_fst_assoc]
      exact ((Category.assoc _ _ _).trans
        (congrArg (fst _ _ ≫ ·) (operationDGPointsForget_snd _).symm)).symm
    · erw [Category.assoc, pullback.lift_snd, Category.assoc, ι₀_fst_assoc]
  · apply pullback.hom_ext
    · erw [Category.assoc, pullback.lift_fst, ι₁_comp_assoc]
      refine (congrArg (fun m => partForget ω a x ▷ Δ[1] ≫ m) H₁).trans ?_
      exact ((Category.assoc _ _ _).trans ((congrArg (fun m => dgCylinder r hr ≫ m)
        (operationDGPointsForget_snd _).symm).trans
          (dgCylinder_forget_assoc r hr _))).symm
    · erw [Category.assoc, pullback.lift_snd, Category.assoc, ι₁_fst_assoc]
      exact ((Category.assoc _ _ _).trans (dgCylinder_base r hr)).symm
  · apply pullback.hom_ext
    · erw [Category.assoc, pullback.lift_fst, pullback.lift_fst, ← comp_whiskerRight_assoc,
        ι₀_comp, comp_whiskerRight_assoc, P₀]
    · erw [Category.assoc, pullback.lift_snd, pullback.lift_snd, Category.assoc,
        whiskerRight_fst_assoc, ι₀_fst_assoc]
  · apply pullback.hom_ext
    · erw [Category.assoc, pullback.lift_fst, pullback.lift_fst, ← comp_whiskerRight_assoc,
        ι₁_comp, comp_whiskerRight_assoc, P₁]
    · erw [Category.assoc, pullback.lift_snd, pullback.lift_snd, Category.assoc,
        whiskerRight_fst_assoc, ι₁_fst_assoc]

/-- Cylinders from a transport along an equal map of parts stay cylinders on dg points. -/
theorem isCylinder_dgTransport_cast {f f' : x ⟶ y} (e : f = f') {T : PartTransport ω a f}
    {T' : PartTransport ω a f'} {r : partSpace ω x ⊗ (Δ[1] : SSet.{u + 1}) ⟶ partSpace ω y}
    (h : PartTransport.IsCylinder (castTransport e T) T' r) :
    PartTransport.IsCylinder (castTransport e (dgTransport T)) (dgTransport T')
      (dgCylinder r h.2.2.1) := by
  subst e
  exact isCylinder_dgTransport h

variable (hW : SSet.leftFibrations (lift ω a))

/-- **The map of spaces of a transport on dg points is that of dg points of its map of
prestacks.** -/
theorem operationDGPointsIso_hom_dgTarget {f : x ⟶ y} (T : PartTransport ω a f) :
    (operationDGPointsIso hW ((SubOperation.toOperation σ).obj x)).hom ≫ (dgTransport T).target =
      Prestack.dgPointsMap (targetMap hW T) ≫
        (operationDGPointsIso hW ((SubOperation.toOperation σ).obj y)).hom := by
  refine (isPullback_operationDGPointsForget _).hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg ((operationDGPointsIso hW _).hom ≫ ·)
      (dgTarget_forget T.target T.target_base)).trans ?_)
    erw [operationDGPointsIso_hom_forget_assoc]
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg
      (Prestack.dgPointsMap (targetMap hW T) ≫ ·) (operationDGPointsIso_hom_forget hW _))).symm
    erw [Prestack.dgPointsMap, Subcomplex.lift_ι_assoc, Category.assoc]
  · refine (Category.assoc _ _ _).trans ((congrArg ((operationDGPointsIso hW _).hom ≫ ·)
      (dgTarget_base T.target T.target_base)).trans ?_)
    erw [operationDGPointsIso_hom_base, Category.assoc,
      operationDGPointsIso_hom_base, Prestack.dgPointsMap_algebra]

/-- **The cylinder on dg points is the homotopy of dg points.** -/
theorem operationDGPointsIso_hom_dgCylinder
    (r : partSpace ω x ⊗ (Δ[1] : SSet.{u + 1}) ⟶ partSpace ω y)
    (hr : r ≫ partSpace.base ω a y = fst _ _ ≫ partSpace.base ω a x) :
    (operationDGPointsIso hW ((SubOperation.toOperation σ).obj x)).hom ▷ Δ[1] ≫ dgCylinder r hr =
      Prestack.dgPointsHomotopy
          (X := operationPrestack ω a hW ((SubOperation.toOperation σ).obj x))
          (Y := operationPrestack ω a hW ((SubOperation.toOperation σ).obj y)) r hr ≫
        (operationDGPointsIso hW ((SubOperation.toOperation σ).obj y)).hom := by
  let X := operationPrestack ω a hW ((SubOperation.toOperation σ).obj x)
  let I := (operationDGPointsIso hW ((SubOperation.toOperation σ).obj x)).hom
  let D := Prestack.dgPointsHomotopy (X := X)
    (Y := operationPrestack ω a hW ((SubOperation.toOperation σ).obj y)) r hr
  refine (isPullback_operationDGPointsForget _).hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (fun m => I ▷ Δ[1] ≫ m)
      (dgCylinder_forget r hr)).trans ?_)
    refine ((Category.assoc _ _ _).symm.trans (congrArg (fun m => m ≫ r)
      ((comp_whiskerRight _ _ _).symm.trans (congrArg (fun m => m ▷ Δ[1])
        (operationDGPointsIso_hom_forget hW _))))).trans ?_
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (fun m => D ≫ m)
      (operationDGPointsIso_hom_forget hW _))).symm
    exact ((Subcomplex.lift_ι_assoc _ _ _).trans (lift_fst _ _)).symm
  · refine (Category.assoc _ _ _).trans ((congrArg (fun m => I ▷ Δ[1] ≫ m)
      (dgCylinder_base r hr)).trans ?_)
    refine ((whiskerRight_fst_assoc _ _ _).trans (congrArg (fun m => fst _ _ ≫ m)
      (operationDGPointsIso_hom_base hW _))).trans ?_
    exact ((Category.assoc _ _ _).trans ((congrArg (fun m => D ≫ m)
      (operationDGPointsIso_hom_base hW _)).trans
        (Prestack.dgPointsHomotopy_algebra (X := X)
          (Y := operationPrestack ω a hW ((SubOperation.toOperation σ).obj y)) r hr))).symm

/-- A square of transports on dg points. -/
def dgPartSquare {f : x ⟶ y} {T : PartTransport ω a f} (S : PartSquare T) :
    PartSquare (dgTransport T) where
  left := S.left
  right := S.right
  toLeft := S.toLeft
  push := S.push
  toRight := S.toRight
  leftTransport := dgTransport S.leftTransport
  pushTransport := dgTransport S.pushTransport
  rightTransport := dgTransport S.rightTransport
  viaLeft := dgTransport S.viaLeft
  viaLeft_isComposite := isComposite_dgTransport S.viaLeft_isComposite
  viaRight := dgTransport S.viaRight
  viaRight_isComposite := isComposite_dgTransport S.viaRight_isComposite
  comm := S.comm
  cylinder := dgCylinder S.cylinder S.isCylinder.2.2.1
  isCylinder := isCylinder_dgTransport_cast S.comm S.isCylinder

end LanglandsTheory.Hecke

end
