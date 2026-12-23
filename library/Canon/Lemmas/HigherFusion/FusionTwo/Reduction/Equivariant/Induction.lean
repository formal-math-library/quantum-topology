/-
Induction to equivariant objects.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.ConeSquares
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.InductionCells
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.LiftData
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.OfModuleMergeData

/-!
# Induction to equivariant objects

For a finite group acting weakly by linear module 2-functors with invertible products and
pentagons that hold, the direct sum of the module 2-functors of the action lifts to equivariant
objects: the transformations into its images permute the summands.

* `HigherFusion.Reduction.ModuleMergeData.inductionLift`: the lift.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory Limits
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.Reduction.ModuleMergeData

open ModuleTwoFunctor

variable {k : Type w} [Field k] {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] [∀ a b : M, Preadditive (a ⟶ b)]
  [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)] [LocallyLinear k M]
  [A.IsLinear k]

variable [IsLocallyAdditive M] [IsLocallyAdditive (LinearModuleEnd k A)]
  {K : Type} [Group K] [Fintype K] (D : ModuleMergeData k K A)

/-- A module 2-functor of the action, as a linear one. -/
abbrev part (g : K) : LinearModuleEnd k A :=
  ⟨D.φ g, D.linear g⟩

/-- The transformation of a product, between linear module 2-functors. -/
def partMul {f h u : K} (p : f * h = u) : compEnd (D.part f) (D.part h) ⟶ D.part u :=
  InducedBicategory.mkHom (D.m p)

variable (hm : ∀ {g h u : K} (p : g * h = u) (X : M), IsEquivalence ((D.m p).trans.app X))
  (S : FamilyDirectSum D.part)

omit [IsLocallyAdditive M] in
include hm in
/-- The transformations into the images that permute the summands exist. -/
theorem exists_shift (h : K) : ∃ P : S.pt ⟶ compEnd S.pt (D.part h),
    ∀ f, Nonempty (P ≫ postHom (S.π f) (D.part h) ≫ D.partMul (rfl : f * h = f * h) ≅
      S.π (f * h)) := by
  have hinv : ∀ f : K, ∃ j : D.part (f * h) ⟶ compEnd (D.part f) (D.part h),
      Nonempty (j ≫ D.partMul (rfl : f * h = f * h) ≅ 𝟙 _) := fun f ↦ by
    obtain ⟨j, -, ⟨ε⟩⟩ := isEquivalence_of_app (D.m (rfl : f * h = f * h)) (hm rfl)
    exact ⟨InducedBicategory.mkHom j, ⟨InducedBicategory.isoMk ε⟩⟩
  choose j hj using hinv
  refine exists_comp_iso_of_orthogonal
    (fun f ↦ postHom (S.π f) (D.part h) ≫ D.partMul (rfl : f * h = f * h))
    (fun f ↦ j f ≫ postHom (S.incl f) (D.part h)) (fun f ↦ ⟨?_⟩) (fun {a b} hab ↦ ?_)
    fun f ↦ S.π (f * h)
  · exact α_ _ _ _ ≪≫ whiskerLeftIso (j f) ((α_ _ _ _).symm ≪≫
      whiskerRightIso (postUnit (S.unit f) (D.part h)) _ ≪≫ λ_ _) ≪≫ (hj f).some
  · exact (isZero_comp_of_right (j a) (isZero_comp_of_left
      (isZero_postHom (S.orth hab) (D.part h)) _)).of_iso
        (α_ _ _ _ ≪≫ whiskerLeftIso (j a) (α_ _ _ _).symm)

/-- The transformations into the images that permute the summands. -/
def shift (h : K) : S.pt ⟶ compEnd S.pt (D.part h) :=
  (D.exists_shift hm S h).choose

/-- The permutation of the summands. -/
def shiftIso {f h u : K} (p : f * h = u) :
    (D.shift hm S h ≫ postHom (S.π f) (D.part h)) ≫ D.partMul p ≅ S.π u := by
  subst p
  exact α_ _ _ _ ≪≫ ((D.exists_shift hm S h).choose_spec f).some

omit [IsLocallyAdditive M] in
/-- Transformations back from the images exist. -/
theorem exists_unshift (h : K) : ∃ Q : compEnd S.pt (D.part h) ⟶ S.pt,
    ∀ f, Nonempty (Q ≫ S.π (f * h) ≅
      postHom (S.π f) (D.part h) ≫ D.partMul (rfl : f * h = f * h)) :=
  exists_comp_iso_of_orthogonal (fun f ↦ S.π (f * h)) (fun f ↦ S.incl (f * h))
    (fun f ↦ ⟨S.unit (f * h)⟩) (fun hab ↦ S.orth fun e ↦ hab (mul_right_cancel e))
    fun f ↦ postHom (S.π f) (D.part h) ≫ D.partMul (rfl : f * h = f * h)

include hm in
/-- The images of the components of the projections are jointly full. -/
theorem exists_whiskerRight_image (X : M) {W : M} {u : K} {a b : W ⟶ (D.φ u).obj (S.pt.1.obj X)}
    (γ : ∀ {f n : K} (p : f * u = n),
      a ≫ (D.φ u).map ((S.π f).hom.trans.app X) ≫ (D.m p).trans.app X ≅
        b ≫ (D.φ u).map ((S.π f).hom.trans.app X) ≫ (D.m p).trans.app X) :
    ∃ η : a ≅ b, ∀ {f n : K} (p : f * u = n),
      whiskerRightIso η ((D.φ u).map ((S.π f).hom.trans.app X) ≫ (D.m p).trans.app X) = γ p := by
  have := D.linear u
  let T := (appSum S X).map (D.φ u).toPseudofunctor fun x y ↦
    Pseudofunctor.IsLinear.additive (k := k) (F := (D.φ u).toPseudofunctor) x y
  choose θ hθ using fun f ↦ exists_whiskerRightIso_of_isEquivalence
    (hm (rfl : f * u = f * u) X) (α_ a (T.π f) _ ≪≫ γ (f := f) rfl ≪≫ (α_ b (T.π f) _).symm)
  obtain ⟨η, hη⟩ := T.exists_whiskerRightIso θ
  refine ⟨η, fun {f n} p ↦ ?_⟩
  subst p
  refine Iso.ext ((whiskerRight_comp _ _ _).trans ?_)
  refine (congrArg (fun z ↦ _ ≫ z ≫ _)
    (congrArg Iso.hom ((congrArg (whiskerRightIso · _) (hη f)).trans (hθ f)))).trans ?_
  exact inv_conj_hom _ _ _

include hm in
/-- The images of the components of the projections are jointly faithful. -/
theorem eq_of_whiskerRight_image (X : M) {W : M} {u : K}
    {a b : W ⟶ (D.φ u).obj (S.pt.1.obj X)} {η θ : a ⟶ b}
    (h : ∀ {f n : K} (p : f * u = n),
      η ▷ ((D.φ u).map ((S.π f).hom.trans.app X) ≫ (D.m p).trans.app X) =
        θ ▷ ((D.φ u).map ((S.π f).hom.trans.app X) ≫ (D.m p).trans.app X)) : η = θ := by
  have := D.linear u
  let T := (appSum S X).map (D.φ u).toPseudofunctor fun x y ↦
    Pseudofunctor.IsLinear.additive (k := k) (F := (D.φ u).toPseudofunctor) x y
  refine T.eq_of_whiskerRight fun f ↦ ?_
  have := isEquivalence_postcomp (hm (rfl : f * u = f * u) X) W
  refine ((postcomposing W _ _).obj ((D.m (rfl : f * u = f * u)).trans.app X)).map_injective ?_
  have e := (whiskerRight_comp η _ _).symm.trans
    ((h (f := f) rfl).trans (whiskerRight_comp θ _ _))
  exact (cancel_mono (α_ _ _ _).hom).1 ((cancel_epi (α_ _ _ _).inv).1 e)

/-- The components of the sum, as a cone. -/
def inductionCone (X : M) : D.toModuleMerge.mergeData.Cone X where
  obj := S.pt.1.obj X
  pt g := (D.shift hm S g).hom.trans.app X
  π f := (S.π f).hom.trans.app X
  β p := appIso (D.shiftIso hm S p) X
  exists_whiskerRight γ := D.exists_whiskerRight_image hm S X γ
  eq_of_whiskerRight h := D.eq_of_whiskerRight_image hm S X h

/-- The components of the transformations that permute the summands are equivalences. -/
theorem isEquivalence_shift (g : K) (X : M) :
    IsEquivalence ((D.shift hm S g).hom.trans.app X) := by
  obtain ⟨Q, hQ⟩ := D.exists_unshift S g
  let P' := (D.shift hm S g).hom.trans.app X
  let Q' := Q.hom.trans.app X
  let q (f : K) : Q' ≫ (S.π (f * g)).hom.trans.app X ≅
      (D.φ g).map ((S.π f).hom.trans.app X) ≫ (D.m (rfl : f * g = f * g)).trans.app X :=
    appIso (hQ f).some X
  let r (f : K) : P' ≫ ((D.φ g).map ((S.π f).hom.trans.app X) ≫
      (D.m (rfl : f * g = f * g)).trans.app X) ≅ (S.π (f * g)).hom.trans.app X :=
    (α_ _ _ _).symm ≪≫ appIso (D.shiftIso hm S (rfl : f * g = f * g)) X
  obtain ⟨η, -⟩ := ((appSum S X).reindex (Equiv.mulRight g)).exists_whiskerRightIso
    (a := P' ≫ Q') (b := 𝟙 (S.pt.1.obj X))
    fun f ↦ α_ _ _ _ ≪≫ whiskerLeftIso P' (q f) ≪≫ r f ≪≫ (λ_ _).symm
  obtain ⟨ε, -⟩ := D.exists_whiskerRight_image hm S X (u := g) (a := Q' ≫ P') (b := 𝟙 _)
    fun {f n} p ↦ by
      subst p
      exact α_ _ _ _ ≪≫ whiskerLeftIso Q' (r f) ≪≫ q f ≪≫ (λ_ _).symm
  exact ⟨Q', ⟨η.symm⟩, ⟨ε⟩⟩

omit [IsLocallyAdditive M] in
/-- The comparisons of the projections are natural. -/
theorem shiftIso_natural {f h u : K} (p : f * h = u) {X Y : M} (x : X ⟶ Y) :
    SquareComm
      (pasteNat (pasteNat ((D.shift hm S h).hom.trans.naturality x)
        ((D.φ h).toPseudofunctor.mapSquare ((S.π f).hom.trans.naturality x)))
        ((D.m p).trans.naturality x))
      ((S.π u).hom.trans.naturality x) (appIso (D.shiftIso hm S p) X).hom
      (appIso (D.shiftIso hm S p) Y).hom := by
  have h' := (D.shiftIso hm S p).hom.hom.1.as.naturality x
  refine Eq.trans h' (congrArg (· ≫ _) (congrArg Iso.hom ?_))
  exact (naturality_comp_eq_pasteNat _ _ x).trans
    (congrArg (fun z ↦ pasteNat z ((D.m p).trans.naturality x))
      (naturality_comp_eq_pasteNat _ _ x))

omit [IsLocallyAdditive M] in
/-- The comparisons of the projections commute with acting. -/
theorem shiftIso_module {f h u : K} (p : f * h = u) (c : C) (X : M) :
    SquareComm
      (liftPaste (actLeft A c)
        (liftPaste (actLeft A c) ((D.shift hm S h).hom.comparison c X)
          (liftMap (actLeft A c) (chiLeft c (D.φ h)) ((S.π f).hom.comparison c X)))
        ((D.m p).comparison c X))
      ((S.π u).hom.comparison c X) ((actLeft A c).map₂ (appIso (D.shiftIso hm S p) X).hom)
      (appIso (D.shiftIso hm S p) (A.actObj c X)).hom := by
  have h' := (D.shiftIso hm S p).hom.hom.2 c X
  refine Eq.trans h' (congrArg (· ≫ _) (congrArg Iso.hom ?_))
  exact (comp_comparison_eq_liftPaste _ _ c X).trans
    (congrArg (fun z ↦ liftPaste (actLeft A c) z ((D.m p).comparison c X))
      (comp_comparison_eq_liftPaste _ _ c X))

variable (hD : D.toMergeData.Defect fun _ _ _ _ ↦ (1 : k))

/-- The merging cells of the sum commute with the comparisons. -/
theorem inductionCone_μ_module {g h v : K} (q : g * h = v) (c : C) (X : M) :
    SquareComm
      (D.toModuleMerge.mergeData.prodSquare
        (X := (D.toModuleMerge.endo c).pointedObj (D.inductionCone hm S X).pointed)
        (Y := (D.inductionCone hm S (A.actObj c X)).pointed) q
        ⟨S.pt.1.χApp c X,
          fun i ↦ (D.shift hm S i).hom.comparison c X ≪≫ (α_ _ _ _).symm⟩)
      ((D.shift hm S v).hom.comparison c X ≪≫ (α_ _ _ _).symm)
      ((λ_ _).symm ≪≫ (D.toModuleMerge.endo c).pathLift (D.inductionCone hm S X).pointed q ≪≫
        whiskerRightIso ((actLeft A c).map₂Iso ((D.inductionCone hm S X).μ q))
          ((D.φ v).χApp c (S.pt.1.obj X))).hom
      ((D.inductionCone hm S (A.actObj c X)).μ q).hom := by
  have key := MergeData.Cone.μ_lift (D.toModuleMerge.endo c) (D.inductionCone hm S X)
    (D.inductionCone hm S (A.actObj c X)) (S.pt.1.χApp c X)
    (fun i ↦ (D.shift hm S i).hom.comparison c X) (fun f ↦ (S.π f).hom.comparison c X)
    (fun p ↦ D.shiftIso_module hm S p c X) q
  have e := MergeData.Endo.lift_prodSquare (D.toModuleMerge.endo c)
    (D.inductionCone hm S X).pointed (D.inductionCone hm S (A.actObj c X)).pointed
    (S.pt.1.χApp c X) (fun i ↦ (D.shift hm S i).hom.comparison c X) q
  exact (congrArg (fun z ↦ SquareComm _ _ z _) (Category.assoc _ _ _)).mp
    (squareComm_of_lift (actLeft A c) key e)

/-- **The lift of the sum to equivariant objects.** -/
def inductionLift : (D.toModuleMerge).LiftData S.pt.1 where
  P g := (D.shift hm S g).hom
  P_isEquivalence g X := D.isEquivalence_shift hm S g X
  μ p X := (D.inductionCone hm S X).μ p
  μ_natural {_ _ _} p {X Y} x := MergeData.Cone.μ_squareComm x (D.inductionCone hm S X)
    (D.inductionCone hm S Y)
    ⟨S.pt.1.map x, fun i ↦ (D.shift hm S i).hom.trans.naturality x⟩
    (fun f ↦ (S.π f).hom.trans.naturality x) (fun p' ↦ D.shiftIso_natural hm S p' x) p
  μ_module p c X := D.inductionCone_μ_module hm S p c X
  coherence p q r s X := (D.inductionCone hm S X).coherence
    (fun {_ _ _ _ _ _ _ _ _ _} hgh hhl hlp hal hgb hbp hhc hdp hac hge Y ↦
      (hD hgh hhl hlp hal hgb hbp hhc hdp hac hge Y).trans (one_smul k _)) p q r s

end HigherFusion.Reduction.ModuleMergeData
