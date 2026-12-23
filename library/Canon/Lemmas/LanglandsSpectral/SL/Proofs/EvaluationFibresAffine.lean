import Canon.Bridge.Proofs.InfinityCat.Presheaves.FibrewiseOver
import Canon.Lemmas.LanglandsSpectral.HK.Proofs.SliceCriterion
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.AffineOverPerfect
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.EvaluationRoundTrip

/-!
# Affineness of the fibres of evaluation

Let `ev : Y ⟶ W` and `p : Y ⟶ L` be maps of prestacks.  That the fibre product of `u : A ⟶ W` with
`ev` is affine over `L × A` needs only be seen for affine `A`, and there it follows from the same
for the strict base change of `ev` along a left fibration of prestacks through which `u` factors.
Then the fibres of `ev` have perfect sheaves over a perfect `L`, and the map to the pairs of
points of `L` from the fibre product of `ev` with itself is affine.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.3.

## Main results

* `LanglandsSpectral.isAffineMorphism_points_fibreToProd`: reduction to affines.
* `LanglandsSpectral.isAffineMorphism_points_fibreToProd_of_isPullback`: strict base change.
* `LanglandsSpectral.qcoh_perfect_fibres_of_affine`: perfect fibres.
* `LanglandsSpectral.isAffineMorphism_evaluationPairMap`: the pairs.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
open scoped Cardinal

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k] {A U W L Y : Prestack k}

/-- The point of `L` and the first point of a point of a fibre product with a prestack over
`L`. -/
abbrev fibreToProd (p : Y ⟶ L) (u : A ⟶ W) (g : Y ⟶ W) : fibreProduct u g ⟶ prod L A :=
  prod.lift (fibreProduct.snd u g ≫ p) (fibreProduct.fst u g)

omit [CharZero k] in
/-- A pointwise equivalence is an equivalence on points. -/
theorem isEquivalence_points_of_isPointwiseEquivalence {X Z : Prestack k} {a : X ⟶ Z}
    (ha : IsPointwiseEquivalence a) : InfinityCat.IsEquivalence (Hom.points a) := by
  have := animatedAlgebras.quasicategory k
  have := pointSlice.quasicategory_base X
  have := pointSlice.quasicategory_base Z
  exact (SSet.leftFibrations.isEquivalenceOver_of_fibrewise X.property Z.property (Hom.points a)
    (Hom.points_proj a) ha).isEquivalence

omit [CharZero k] in
/-- A base change of a pointwise equivalence along a left fibration is one. -/
theorem isPointwiseEquivalence_of_isPullback_left {X X' Z Z' : Prestack k} {a : X ⟶ X'}
    (ha : IsPointwiseEquivalence a) {κ : Z ⟶ Z'} {β : Z ⟶ X} {φ : Z' ⟶ X'}
    (hφ : SSet.leftFibrations φ.hom.left)
    (h : CategoryTheory.IsPullback κ.hom.left β.hom.left φ.hom.left a.hom.left) :
    IsPointwiseEquivalence κ := by
  have w : κ ≫ φ = β ≫ a := ObjectProperty.hom_ext _ (Over.OverMorphism.ext h.w)
  have e := (isPointwiseEquivalence_lift_left hφ h w).comp
    (isPointwiseEquivalence_of_rlp (ha.rlp_monomorphisms_fst φ))
  rwa [fibreProduct.lift_fst] at e

/-- The path replacement of a map is affine on dg points exactly when the map is affine on
points. -/
theorem isAffineMorphism_pathReplacement_iff {X Z : Prestack k} (f : X ⟶ Z) :
    IsAffineMorphism (dgPointsMap (pathReplacement.proj f)) ↔
      IsAffineMorphism (Hom.points f) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_dgAlgebra k
  have := pointSlice.quasicategory_base X
  have := pointSlice.quasicategory_base Z
  have := pointSlice.quasicategory_base (pathReplacement f)
  have hi : InfinityCat.IsEquivalence (Hom.points (pathReplacement.incl f)) :=
    isEquivalence_points_of_isPointwiseEquivalence (isPointwiseEquivalence_of_section
      (pathReplacement.incl_snd f)
      (InfinityCat.pathFibreProduct.trivialFibrations_snd_id f.hom Z.property))
  have e : Hom.points (pathReplacement.incl f) ≫ Hom.points (pathReplacement.proj f) =
      Hom.points f := congrArg (fun m : X ⟶ Z => Hom.points m) (pathReplacement.incl_proj f)
  refine ⟨fun h => ?_, fun h => isAffineMorphism_dgPointsMap _
    (pathReplacement.leftFibrations_points f) (isEquivalence_toAnimated k) ?_⟩
  · exact e ▸ (isAffineMorphism_of_isEquivalence hi).comp
      (isAffineMorphism_points_of_dgPointsMap _ h)
  · exact IsAffineMorphism.of_isEquivalence_comp (i := Hom.points (pathReplacement.incl f))
      (e.symm ▸ h) hi

omit [CharZero k] in
/-- Changing the first factor is a strict base change of the maps to the products. -/
theorem isPullback_mapLeft_fibreToProd (p : Y ⟶ L) (s : U ⟶ A) (u : A ⟶ W) (g : Y ⟶ W) :
    CategoryTheory.IsPullback (Hom.points (fibreProduct.mapLeft (g := g) s rfl))
      (Hom.points (fibreToProd p (s ≫ u) g)) (Hom.points (fibreToProd p u g))
      (Hom.points (prod.map (𝟙 L) s)) := by
  have hA : CategoryTheory.IsPullback (Hom.points (prod.fst L A)) (Hom.points (prod.snd L A))
      L.proj A.proj := IsPullback.of_hasPullback L.proj A.proj
  have hU : CategoryTheory.IsPullback (Hom.points (prod.fst L U)) (Hom.points (prod.snd L U))
      L.proj U.proj := IsPullback.of_hasPullback L.proj U.proj
  have e₁ : Hom.points (prod.map (𝟙 L) s) ≫ Hom.points (prod.fst L A) =
      Hom.points (prod.fst L U) :=
    congrArg (fun m : prod L U ⟶ L => Hom.points m) ((prod.map_fst _ _).trans (Category.comp_id _))
  have hs : CategoryTheory.IsPullback (Hom.points (prod.map (𝟙 L) s))
      (Hom.points (prod.snd L U)) (Hom.points (prod.snd L A)) (Hom.points s) :=
    IsPullback.of_right (by rw [e₁, Hom.points_proj]; exact hU)
      (congrArg (fun m : prod L U ⟶ A => Hom.points m) (prod.map_snd _ _)) hA
  have hm : fibreProduct.mapLeft (g := g) s rfl ≫ fibreToProd p u g =
      fibreToProd p (s ≫ u) g ≫ prod.map (𝟙 L) s := by
    refine prod.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, prod.map_fst, Category.comp_id, prod.lift_fst,
        prod.lift_fst, fibreProduct.mapLeft_snd_assoc]
    · rw [Category.assoc, Category.assoc, prod.map_snd, prod.lift_snd, fibreProduct.mapLeft_fst,
        ← Category.assoc, prod.lift_snd]
  refine IsPullback.of_bot (h₁₁ := Hom.points (fibreProduct.mapLeft (g := g) s rfl))
    (v₁₁ := Hom.points (fibreToProd p (s ≫ u) g)) ?_
    (congrArg (fun m : fibreProduct (s ≫ u) g ⟶ prod L A => Hom.points m) hm) hs
  have e₂ : Hom.points (fibreToProd p (s ≫ u) g) ≫ Hom.points (prod.snd L U) =
      Hom.points (fibreProduct.fst (s ≫ u) g) :=
    congrArg (fun m : fibreProduct (s ≫ u) g ⟶ U => Hom.points m) (prod.lift_snd _ _)
  have e₃ : Hom.points (fibreToProd p u g) ≫ Hom.points (prod.snd L A) =
      Hom.points (fibreProduct.fst u g) :=
    congrArg (fun m : fibreProduct u g ⟶ A => Hom.points m) (prod.lift_snd _ _)
  rw [e₂, e₃]
  exact (fibreProduct.isPullback_fst_mapLeft s u g).flip

/-- **Affineness of the fibres needs only be seen over affines.** -/
theorem isAffineMorphism_points_fibreToProd (p : Y ⟶ L) (g : Y ⟶ W)
    (h : ∀ (U : Prestack k) (u : U ⟶ W),
      (∃ y : (dgPoints U : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial y) →
        IsAffineMorphism (Hom.points (fibreToProd p u g)))
    (u : A ⟶ W) : IsAffineMorphism (Hom.points (fibreToProd p u g)) := by
  have := animatedAlgebras.quasicategory k
  have := pointSlice.quasicategory_base A
  have := pointSlice.quasicategory_base (prod L A)
  refine isAffineMorphism_iff_forall_underObjects.2 fun z => ?_
  let a := (Hom.points (prod.snd L A)).app _ z
  let s := pointSlice.toBase A a
  have := pointSlice.quasicategory_base (prod L (pointSlice A a))
  have hU : ∃ y : (dgPoints (pointSlice A a) : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial y :=
    (exists_isStronglyInitial_iff_of_isEquivalence
      (isEquivalence_dgPoints_fst (isEquivalence_toAnimated k) (pointSlice A a))).2
        ⟨_, HomInitial.isStronglyInitial_identity a⟩
  have hl : CategoryTheory.IsPullback (Hom.points (prod.map (𝟙 L) s))
      (Hom.points (prod.snd L (pointSlice A a))) (Hom.points (prod.snd L A)) (Hom.points s) := by
    refine IsPullback.of_right (h₁₂ := Hom.points (prod.fst L A)) ?_
      (congrArg (fun m : prod L (pointSlice A a) ⟶ A => Hom.points m) (prod.map_snd _ _))
      (IsPullback.of_hasPullback L.proj A.proj)
    rw [show Hom.points (prod.map (𝟙 L) s) ≫ Hom.points (prod.fst L A) =
      Hom.points (prod.fst L (pointSlice A a)) from congrArg
        (fun m : prod L (pointSlice A a) ⟶ L => Hom.points m)
        ((prod.map_fst _ _).trans (Category.comp_id _)), Hom.points_proj]
    exact IsPullback.of_hasPullback L.proj (pointSlice A a).proj
  obtain ⟨z', hz', -⟩ := ((Limits.Types.isPullback_iff _ _ _ _).1
    (hl.map ((CategoryTheory.evaluation _ _).obj (op ⦋0⦌)))).2.2 z (pointSlice.identityPoint A a)
      (pointSlice.toBase_identityPoint A a).symm
  rw [← hz']
  exact (exists_isStronglyInitial_underObjects_iff_of_isPullback
    (isPullback_mapLeft_fibreToProd p s u g) (MorphismProperty.of_isPullback
      (P := SSet.leftHornInclusions.rlp) hl.flip (pointSlice.leftFibrations_points A a)) z').1
    (isAffineMorphism_iff_forall_underObjects.1 (h _ (s ≫ u) hU) z')

/-- **Affineness of the fibres passes down strict base changes along left fibrations.** -/
theorem isAffineMorphism_points_fibreToProd_of_isPullback (p : Y ⟶ L) (g : Y ⟶ W)
    {W₀ Y₀ : Prestack k} (s : W₀ ⟶ W) (hs : SSet.leftFibrations s.hom.left) (res : Y₀ ⟶ W₀)
    (t : Y₀ ⟶ Y)
    (h : CategoryTheory.IsPullback res.hom.left t.hom.left s.hom.left g.hom.left) (u : U ⟶ W₀)
    (haff : IsAffineMorphism (Hom.points (fibreToProd (t ≫ p) u res))) :
    IsAffineMorphism (Hom.points (fibreToProd p (u ≫ s) g)) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_dgAlgebra k
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  have w : res ≫ s = t ≫ g := ObjectProperty.hom_ext _ (Over.OverMorphism.ext h.w)
  obtain ⟨ι, hι₁, hι₂, hι⟩ : ∃ ι : Y₀ ⟶ fibreProduct s g,
      ι ≫ fibreProduct.fst s g = res ∧ ι ≫ fibreProduct.snd s g = t ∧ IsPointwiseEquivalence ι :=
    ⟨_, fibreProduct.lift_fst _ _ w, fibreProduct.lift_snd _ _ w,
      isPointwiseEquivalence_lift_left hs h w⟩
  subst hι₁ hι₂
  let κ : fibreProduct u (ι ≫ fibreProduct.fst s g) ⟶ fibreProduct u (fibreProduct.fst s g) :=
    fibreProduct.mapRight u ι rfl
  let Φ := fibreToProd (fibreProduct.snd s g ≫ p) u (fibreProduct.fst s g)
  have hκ : InfinityCat.IsEquivalence (Hom.points κ) :=
    isEquivalence_points_of_isPointwiseEquivalence (isPointwiseEquivalence_of_isPullback_left hι
      (fibreProduct.leftFibrations_snd _ _) (fibreProduct.isPullback_mapRight_snd _ _ ι))
  have hρ : InfinityCat.IsEquivalence (Hom.points (fibreProduct.pasteFst u s g)) :=
    isEquivalence_points_of_isPointwiseEquivalence (isPointwiseEquivalence_lift_right
      (fibreProduct.leftFibrations_fst s g) (fibreProduct.isPullback_fst_mapLeft u s g) _)
  have := pointSlice.quasicategory_base (prod L U)
  have := pointSlice.quasicategory_base (fibreProduct u (fibreProduct.fst s g))
  have e₁ : κ ≫ Φ = fibreToProd ((ι ≫ fibreProduct.snd s g) ≫ p) u
      (ι ≫ fibreProduct.fst s g) := by
    refine prod.hom_ext ?_ ?_
    · rw [Category.assoc, prod.lift_fst, prod.lift_fst, fibreProduct.mapRight_snd_assoc,
        Category.assoc]
    · rw [Category.assoc, prod.lift_snd, prod.lift_snd, fibreProduct.mapRight_fst]
  have e₂ : fibreProduct.pasteFst u s g ≫ Φ = fibreToProd p (u ≫ s) g := by
    refine prod.hom_ext ?_ ?_
    · rw [Category.assoc, prod.lift_fst, prod.lift_fst, fibreProduct.pasteFst,
        fibreProduct.lift_snd_assoc, fibreProduct.mapLeft_snd_assoc]
    · rw [Category.assoc, prod.lift_snd, prod.lift_snd, fibreProduct.pasteFst,
        fibreProduct.lift_fst]
  rw [← e₂]
  exact (isAffineMorphism_of_isEquivalence hρ).comp
    (IsAffineMorphism.of_isEquivalence_comp (ρ := Hom.points Φ) (i := Hom.points κ)
      (e₁ ▸ haff : IsAffineMorphism (Hom.points (κ ≫ Φ))) hκ)

/-- **Affine fibres over a perfect Artin stack are perfect.** -/
theorem qcoh_perfect_fibres_of_affine (p : Y ⟶ L) (g : Y ⟶ W) (hL : IsPerfectArtinStack L)
    (h : ∀ (U : Prestack k) (u : U ⟶ W),
      (∃ y : (dgPoints U : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial y) →
        IsAffineMorphism (Hom.points (fibreToProd p u g)))
    (U : Prestack k) (u : U ⟶ W)
    (hU : ∃ y : (dgPoints U : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial y) :
    InfinityCat.IsCompactlyGenerated.{u} (QCoh (fibreProduct u g) : SSet.{u + 1}) ∧
      ∀ x : (QCoh (fibreProduct u g) : SSet.{u + 1}) _⦋0⦌,
        SSet.IsCardinalCompact.{u} ℵ₀ x ↔
          InfinityCat.IsDualisable (qcohProj (fibreProduct u g)) x :=
  qcoh_perfect_of_isAffineMorphism_pathReplacement _
    ((isAffineMorphism_pathReplacement_iff _).2 (h U u hU))
    (isPerfectArtinStack_prod_of_perfect hL (hU.elim fun _ hy =>
      isPerfectArtinStack_of_isStronglyInitial hy))

/-- **The pairs of points with equal evaluations are affine** over the pairs of points of `L`
with a parameter. -/
theorem isAffineMorphism_evaluationPairMap {T : Prestack k} (ev : prod L T ⟶ W)
    (h : ∀ (U : Prestack k) (u : U ⟶ W),
      (∃ y : (dgPoints U : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial y) →
        IsAffineMorphism (Hom.points (fibreToProd (prod.fst L T) u ev))) :
    IsAffineMorphism (dgPointsMap (pathReplacement.proj (evaluationPairMap ev))) := by
  have := animatedAlgebras.quasicategory k
  have l₁ : ∀ {P A B C : Prestack k} (a : P ⟶ A) (b : P ⟶ B) (c : A ⟶ C),
      prod.lift a b ≫ prod.fst A B ≫ c = a ≫ c := fun a b c => by
    rw [← Category.assoc, prod.lift_fst]
  have l₂ : ∀ {P A B C : Prestack k} (a : P ⟶ A) (b : P ⟶ B) (c : B ⟶ C),
      prod.lift a b ≫ prod.snd A B ≫ c = b ≫ c := fun a b c => by
    rw [← Category.assoc, prod.lift_snd]
  let e : prod L (prod L T) ≅ prod (prod L L) T :=
    ⟨prod.lift (prod.map (𝟙 L) (prod.fst L T)) (prod.snd L (prod L T) ≫ prod.snd L T),
      prod.lift (prod.fst (prod L L) T ≫ prod.fst L L) (prod.map (prod.snd L L) (𝟙 T)), by
        refine prod.hom_ext ?_ (prod.hom_ext ?_ ?_) <;>
          simp [l₁, prod.lift_fst, prod.lift_snd, prod.map_fst, prod.map_snd], by
        refine prod.hom_ext (prod.hom_ext ?_ ?_) ?_ <;>
          simp [l₂, prod.lift_fst, prod.lift_snd, prod.map_fst, prod.map_snd]⟩
  have he : fibreToProd (prod.fst L T) ev ev ≫ e.hom = evaluationPairMap ev := by
    refine prod.hom_ext (prod.hom_ext ?_ ?_) ?_ <;>
      simp [e, evaluationPairMap, l₂, prod.lift_fst, prod.lift_snd, prod.map_fst, prod.map_snd]
  have : IsIso (Hom.points e.hom) :=
    ((ObjectProperty.ι _ ⋙ Over.forget _).mapIso e).isIso_hom
  have := pointSlice.quasicategory_base (prod L (prod L T))
  have := pointSlice.quasicategory_base (prod (prod L L) T)
  rw [isAffineMorphism_pathReplacement_iff, ← he]
  exact (isAffineMorphism_points_fibreToProd (prod.fst L T) ev h ev).comp
    (isAffineMorphism_of_isEquivalence (isEquivalence_of_isIso_map (Hom.points e.hom)))

end LanglandsSpectral

end
