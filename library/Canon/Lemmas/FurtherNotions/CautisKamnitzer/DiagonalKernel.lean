/-
The diagonal as a kernel in the bounded derived category of coherent sheaves.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.PointDiagonal
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.DiagonalUnit
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.FourierMukaiPoint
import Canon.Lemmas.FurtherNotions.CautisKamnitzer.CoherentOperations
import Canon.Lemmas.FurtherNotions.CautisKamnitzer.WeightPart

/-!
# The diagonal as a kernel

On the varieties `Y_n` the functors `F ↦ π₂₊ (π₁⁺ F ⊗ 𝒪_Δ)` and `K ↦ π₁₃₊ (π₁₂⁺ K ⊗ π₂₃⁺ 𝒪_Δ)`
between bounded derived categories of coherent sheaves are the identity.  The diagonal of the point
is not a shift of itself.

## Main definitions

* `FurtherNotions.CautisKamnitzer.diagonal`: the structure sheaf of the diagonal.
* `FurtherNotions.CautisKamnitzer.diagonalTransformIso`, `diagonalConvolutionIso`
-/

open CategoryTheory Limits AlgebraicGeometry GradedRingDiagram

open CautisKamnitzer FurtherTheory FurtherTheory.EquivariantSheaf

noncomputable section

namespace FurtherNotions.CautisKamnitzer

variable {N b c : ℕ} (hb : b ≤ N) (hc : c ≤ N) (d : ℤ) (w : Fin 2 → ℤ)

/-- The structure sheaf of the diagonal. -/
abbrev diagonal : BoundedDerived ((chartDiagram hb d w).prod (chartDiagram hb d w)) :=
  ofSheaf (diagonalSheaf hb d w) (isCoherent_diagonalSheaf hb d w) 0 0

/-- The structure sheaf of the diagonal as a complex of modules. -/
abbrev diagonalModules :
    DerivedCategory ((chartDiagram hb d w).prod (chartDiagram hb d w)).Modules :=
  (DerivedCategory.singleFunctor _ 0).obj (diagonalSheaf hb d w)

/-- The first is the second as a complex of modules. -/
def diagonalToModules : (toModules _).obj (diagonal hb d w) ≅ diagonalModules hb d w :=
  ofSheafZeroIso _ (isCoherent_diagonalSheaf hb d w) 0

attribute [local instance] wordOrder

/-- **The transform of the diagonal is the identity.** -/
def diagonalTransformIso :
    pullback (Map.fst (chartDiagram hb d w) (chartDiagram hb d w)) ⋙ tensor (diagonal hb d w) ⋙
      (pullback (Map.snd (chartDiagram hb d w) (chartDiagram hb d w))).rightAdjoint ≅ 𝟭 _ :=
  let X := chartDiagram hb d w
  let p := Map.fst X X
  Functor.fullyFaithfulCancelRight (toModules X) <|
    Functor.isoWhiskerLeft (pullback p ⋙ tensor (diagonal hb d w)) (rightAdjointToModules X X) ≪≫
      Functor.isoWhiskerRight (Functor.isoWhiskerLeft (pullback p) (tensorToModules _))
        (derivedPushforwardSnd X X) ≪≫
      Functor.isoWhiskerRight (pullbackToModules p) ((derivedTensor _).flip.obj _ ⋙
        derivedPushforwardSnd X X) ≪≫
      Functor.isoWhiskerLeft (toModules X)
        ((fourierMukai X X).mapIso (diagonalToModules hb d w)) ≪≫
      Functor.isoWhiskerLeft (ObjectProperty.lift _ (toModules X) isBoundedCoherent_toModules)
        (CautisKamnitzer.fourierMukaiDiagonalSheafIso hb d w)

/-- **The convolution with the diagonal is the identity.** -/
def diagonalConvolutionIso :
    pullback (Map.proj₁₂ (chartDiagram hc d w) (chartDiagram hb d w) (chartDiagram hb d w)) ⋙
      tensor ((pullback (Map.proj₂₃ (chartDiagram hc d w) (chartDiagram hb d w)
        (chartDiagram hb d w))).obj (diagonal hb d w)) ⋙
      (pullback (Map.snd (chartDiagram hb d w)
        ((chartDiagram hc d w).prod (chartDiagram hb d w)))).rightAdjoint ≅ 𝟭 _ :=
  let X := chartDiagram hc d w
  let Y := chartDiagram hb d w
  let p := Map.proj₁₂ X Y Y
  let q := Map.proj₂₃ X Y Y
  Functor.fullyFaithfulCancelRight (toModules (X.prod Y)) <|
    Functor.isoWhiskerLeft (pullback p ⋙ tensor _) (rightAdjointToModules Y (X.prod Y)) ≪≫
      Functor.isoWhiskerRight (Functor.isoWhiskerLeft (pullback p) (tensorToModules _ ≪≫
        Functor.isoWhiskerLeft _ ((derivedTensor (Y.prod (X.prod Y))).flip.mapIso
          ((pullbackToModules q).app _))))
        (derivedPushforwardSnd Y (X.prod Y)) ≪≫
      Functor.isoWhiskerRight (pullbackToModules p) ((derivedTensor _).flip.obj _ ⋙
        derivedPushforwardSnd Y (X.prod Y)) ≪≫
      Functor.isoWhiskerLeft (toModules _)
        ((convolution X Y Y).mapIso (diagonalToModules hb d w)) ≪≫
      Functor.isoWhiskerLeft (ObjectProperty.lift _ (toModules _) isBoundedCoherent_toModules)
        (CautisKamnitzer.convolutionDiagonalSheafRightIso hb d w X)

/-! ### The point -/

section PointLike

variable {P : Type} [Preorder P] {X : GradedRingDiagram P}

/-- The functions on the point have the weight zero. -/
theorem nontrivial_unitSheaf_obj_iff [IsPointLike X] (A : X.Site) :
    Nontrivial ((unitSheaf X).obj.obj A) ↔ A.wt = 0 := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := @exists_ne _ h 0
    by_contra hA
    exact hx (unitValue_injective A ((pointLike_eq_zero_of_mem_piece hA (unitValue_mem A x)).trans
      (map_zero (unitValue A)).symm))
  · obtain ⟨U, j⟩ := A
    rintro rfl
    refine nontrivial_of_ne (unitOne U) 0 fun h => ?_
    have h' := congrArg (X.constEquiv U).symm
      ((unitValue_unitOne U).symm.trans ((congrArg (unitValue _) h).trans (map_zero _)))
    rw [map_one, map_zero] at h'
    exact one_ne_zero h'

variable [IsSmoothVariety X]

/-- **The structure sheaf of the point** is one line, in the degree zero and of the weight zero. -/
theorem nontrivial_weightPart_structureSheaf_iff [IsPointLike X] (i : ℤ) (A : X.Site) :
    Nontrivial (weightPart (structureSheaf X) i A) ↔ i = 0 ∧ A.wt = 0 :=
  (nontrivial_weightPart_single (F := ⟨unitSheaf X, _⟩)
    (DerivedCategory.Bounded.ι.mapIso (twistZeroIso.app _)) i A).trans
      (and_congr_right fun _ => nontrivial_unitSheaf_obj_iff A)

/-- The structure sheaf of the point is not a shift of itself. -/
theorem isEmpty_shift_structureSheaf_iso [IsPointLike X] [Nonempty P] {n : ℤ} (hn : n ≠ 0) :
    IsEmpty ((structureSheaf X)⟦n⟧ ≅ structureSheaf X) := by
  refine ⟨fun e => ?_⟩
  let A : X.Site := ⟨Classical.arbitrary P, 0⟩
  let V := (isCoherent X).ι ⋙ Linear.RightModule.valueAt ℂ A
  let i : weightPart (structureSheaf X) n A ≅ weightPart (structureSheaf X) 0 A :=
    V.mapIso ((((DerivedCategory.homologyFunctor (Coh X) 0).shiftIso n 0 n (add_zero n)).app
        (structureSheaf X).obj).symm ≪≫
      (DerivedCategory.homologyFunctor (Coh X) 0).mapIso
        ((DerivedCategory.Bounded.ι.commShiftIso n).symm.app _ ≪≫
          DerivedCategory.Bounded.ι.mapIso e))
  exact hn ((nontrivial_weightPart_structureSheaf_iff n A).1
    (i.toLinearEquiv.toEquiv.nontrivial_congr.2
      ((nontrivial_weightPart_structureSheaf_iff 0 A).2 ⟨rfl, rfl⟩))).1

/-- The structure sheaf of the point has no two isomorphic twists. -/
theorem isEmpty_twist_structureSheaf_iso [IsPointLike X] [Nonempty P] {k l : ℤ} (h : k ≠ l) :
    IsEmpty ((EquivariantSheaf.twist k).obj (structureSheaf X) ≅
      (EquivariantSheaf.twist l).obj (structureSheaf X)) := by
  refine ⟨fun e => h ?_⟩
  let U := Classical.arbitrary P
  obtain ⟨i⟩ := nonempty_weightPart_twist_iso ((twistToModules k).app (structureSheaf X)) 0 U (-k)
  obtain ⟨j⟩ := nonempty_weightPart_twist_iso ((twistToModules l).app (structureSheaf X)) 0 U (-k)
  let V := (isCoherent X).ι ⋙ Linear.RightModule.valueAt ℂ (⟨U, -k⟩ : X.Site)
  let m := i.symm ≪≫ V.mapIso ((DerivedCategory.homologyFunctor (Coh X) 0).mapIso
    (DerivedCategory.Bounded.ι.mapIso e)) ≪≫ j
  have hl := ((nontrivial_weightPart_structureSheaf_iff 0 _).1
    (m.toLinearEquiv.toEquiv.nontrivial_congr.1
      ((nontrivial_weightPart_structureSheaf_iff 0 _).2 ⟨rfl, by simp⟩))).2
  simp at hl
  omega

end PointLike

/-- Tensor products with isomorphic complexes are isomorphic. -/
def tensorCongr {P : Type} [Preorder P] {X : GradedRingDiagram P} [IsSmoothVariety X]
    {K L : BoundedDerived X} (e : K ≅ L) : tensor K ≅ tensor L :=
  Functor.fullyFaithfulCancelRight (toModules X) <| tensorToModules K ≪≫
    Functor.isoWhiskerLeft _ ((derivedTensor X).flip.mapIso ((toModules X).mapIso e)) ≪≫
      (tensorToModules L).symm

variable (N)

/-- The diagonal of the point is the structure sheaf. -/
def diagonalPointIso : diagonal (Nat.zero_le N) d w ≅ structureSheaf _ :=
  (toModules _).preimageIso (diagonalToModules (Nat.zero_le N) d w ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso (diagonalSheafZeroIso N d w) ≪≫
    structureSheafToModules.symm)

/-- Pulling back to the square of the point and pushing forward changes nothing. -/
def pointTransformIso :
    pullback (Map.fst (chartDiagram (Nat.zero_le N) d w) (chartDiagram (Nat.zero_le N) d w)) ⋙
      (pullback (Map.snd (chartDiagram (Nat.zero_le N) d w)
        (chartDiagram (Nat.zero_le N) d w))).rightAdjoint ≅ 𝟭 _ :=
  Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight
    (tensorCongr (diagonalPointIso N d w) ≪≫ tensorUnitIso).symm _) ≪≫
    diagonalTransformIso (Nat.zero_le N) d w

/-- The same for the cube of the point. -/
def pointConvolutionIso :
    pullback (Map.proj₁₂ (chartDiagram (Nat.zero_le N) d w) (chartDiagram (Nat.zero_le N) d w)
        (chartDiagram (Nat.zero_le N) d w)) ⋙
      (pullback (Map.snd (chartDiagram (Nat.zero_le N) d w) ((chartDiagram (Nat.zero_le N) d w).prod
        (chartDiagram (Nat.zero_le N) d w)))).rightAdjoint ≅ 𝟭 _ :=
  Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight
    (tensorCongr ((EquivariantSheaf.pullback _).mapIso (diagonalPointIso N d w) ≪≫
      pullbackUnitIso _) ≪≫ tensorUnitIso).symm _) ≪≫
    diagonalConvolutionIso (Nat.zero_le N) (Nat.zero_le N) d w

/-- The diagonal of the point is not a shift of itself. -/
theorem isEmpty_diagonal_iso_shift {n : ℤ} (hn : n ≠ 0) :
    IsEmpty (diagonal (Nat.zero_le N) d w ≅ (diagonal (Nat.zero_le N) d w)⟦n⟧) :=
  ⟨fun e => (isEmpty_shift_structureSheaf_iso hn).false
    ((shiftFunctor _ n).mapIso (diagonalPointIso N d w).symm ≪≫ e.symm ≪≫ diagonalPointIso N d w)⟩

/-- The diagonal of the point is not zero. -/
theorem not_isZero_diagonal : ¬ IsZero (diagonal (Nat.zero_le N) d w) := fun h =>
  (isEmpty_diagonal_iso_shift N d w one_ne_zero).false (h.iso (Functor.map_isZero _ h))

end FurtherNotions.CautisKamnitzer

end
