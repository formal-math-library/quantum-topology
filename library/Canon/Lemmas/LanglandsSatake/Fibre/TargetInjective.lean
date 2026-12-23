/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.FibreDescentDirectImage
import Canon.Lemmas.LanglandsSatake.HolonomicOperations
import Canon.Lemmas.LanglandsSatake.Fibre.DegreeBounds
import Canon.Lemmas.LanglandsSatake.Fibre.FamilyLowest
import Canon.Lemmas.LanglandsSatake.Convolution.LowestDegreeComposite
import Canon.Lemmas.LanglandsSatake.InverseImage.SmoothPullbackSingle
import Canon.Lemmas.ClassicalLanglands.SixOperations.ProjectionStarSmooth
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.ProjectiveLineSections
import Canon.Lemmas.ClassicalLanglands.SixOperations.SmoothRelativeShift

/-!
# The classes of the target of a fibre inject into those of its source

Let `pr : P ⟶ Y` have a section and let inverse image along it be full on the maps between the
modules in question, as for the product with a connected smooth affine variety with a rational
point. Then the lowest cohomology of `s_* pr_* pr^* N` maps to it by a monomorphism, for `s` a
closed immersion, so the classes of the lowest cohomology inject into the classes of `pr^* N`.
This is the fibre of a family where the classes of pairs are those of pairs pulled back to the
source.

## Main results

* `LanglandsSatake.mono_of_full_of_faithful`: the categorical statement.
* `LanglandsSatake.faithful_star_of_section`
* `LanglandsSatake.surjective_star_map_of_connected`
* `LanglandsSatake.mono_of_connected_fibres`
* `LanglandsSatake.mono_of_lowestTriangle`
* `LanglandsSatake.injective_comp_push_map_pull_push`
-/

noncomputable section

universe w w' u v v' u₁ u₂ v₁ v₂

open AlgebraicGeometry CategoryTheory Limits Pretriangulated DerivedGeometry DerivedCategory
  ClassicalLanglands ClassicalLanglands.ProperComparison ClassicalLanglands.SixOperations

namespace LanglandsSatake

section Adjunction

variable {B : Type u₁} [Category.{v₁} B] {C : Type u₂} [Category.{v₂} C] {L : B ⥤ C} {R : C ⥤ B}

/-- **A map to `R L N` which is lowest is a monomorphism.** Let `L` be faithful and every map
`L A ⟶ L N` come from `A ⟶ N`. If the unit at `N` lifts along `ι : A ⟶ R L N` and composition
with `ι` is injective on the endomorphisms of `A`, then `ι` is a monomorphism. -/
theorem mono_of_full_of_faithful (adj : L ⊣ R) [L.Faithful] {A N : B} (ι : A ⟶ R.obj (L.obj N))
    (hfull : Function.Surjective fun f : A ⟶ N => L.map f)
    (hlift : ∃ u : N ⟶ A, u ≫ ι = adj.unit.app N)
    (hinj : Function.Injective fun g : A ⟶ A => g ≫ ι) : Mono ι := by
  obtain ⟨u, hu⟩ := hlift
  obtain ⟨f, hf⟩ := hfull ((adj.homEquiv _ _).symm ι)
  dsimp only at hf
  have hι : ι = f ≫ adj.unit.app N :=
    ((adj.homEquiv _ _).apply_symm_apply ι).symm.trans
      ((congrArg _ hf.symm).trans ((adj.homEquiv_unit (f := L.map f)).trans
        (adj.unit.naturality f).symm))
  have hfu : f ≫ u = 𝟙 A := hinj (by
    change (f ≫ u) ≫ ι = 𝟙 A ≫ ι
    rw [Category.assoc, hu, ← hι, Category.id_comp])
  have : IsSplitMono f := IsSplitMono.mk' ⟨u, hfu⟩
  rw [hι]
  infer_instance

end Adjunction

section Surjective

variable {B : Type u₁} [Category.{v₁} B] {C : Type u₂} [Category.{v₂} C]

/-- Surjectivity on morphisms passes along a natural isomorphism. -/
theorem surjective_map_of_iso {F G : B ⥤ C} (i : F ≅ G) {X Y : B}
    (h : Function.Surjective fun f : X ⟶ Y => G.map f) :
    Function.Surjective fun f : X ⟶ Y => F.map f := fun y => by
  obtain ⟨f, hf⟩ := h (i.inv.app X ≫ y ≫ i.hom.app Y)
  refine ⟨f, (cancel_mono (i.hom.app Y)).1 ((i.hom.naturality f).trans ?_)⟩
  exact (congrArg (i.hom.app X ≫ ·) hf).trans (i.hom_inv_id_app_assoc X _)

/-- A functor is surjective on morphisms between objects in the image of another as soon as the
composite is. -/
theorem surjective_map_of_surjective_comp {A : Type*} [Category A] {S : A ⥤ B} (F : B ⥤ C)
    {X Y : B} {X' Y' : A} (eX : X ≅ S.obj X') (eY : Y ≅ S.obj Y')
    (h : Function.Surjective fun f : X' ⟶ Y' => (S ⋙ F).map f) :
    Function.Surjective fun f : X ⟶ Y => F.map f := fun y => by
  obtain ⟨f, hf⟩ := h (F.map eX.inv ≫ y ≫ F.map eY.hom)
  refine ⟨eX.hom ≫ S.map f ≫ eY.inv, ?_⟩
  dsimp only [Functor.comp_map] at hf
  simp only [Functor.map_comp, hf]
  simp

end Surjective

section Lowest

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasDerivedCategory.{v₂} A]

/-- Composition with a map from an object in degree `n` which is invertible on cohomology there,
to an object in degrees at least `n`, is bijective on the maps out of objects in degrees at most
`n`. -/
theorem bijective_comp_of_isIso_homology {L M : DerivedCategory A} (n : ℤ) [L.IsGE n] [L.IsLE n]
    [M.IsGE n] (φ : L ⟶ M) (hφ : IsIso ((homologyFunctor A n).map φ)) (V : DerivedCategory A)
    [V.IsLE n] : Function.Bijective fun f : V ⟶ L => f ≫ φ := by
  obtain ⟨Q, π, δ, hT⟩ := distinguished_cocone_triangle φ
  let T := Triangle.mk φ π δ
  have : T.obj₁.IsGE n := ‹L.IsGE n›
  have : T.obj₁.IsLE n := ‹L.IsLE n›
  have : T.obj₂.IsGE n := ‹M.IsGE n›
  have hQ : Q.IsGE (n + 1) := (isGE_cone_of_isIso_homology (T := T) hT n hφ).1
  refine ⟨fun f g h => ?_, fun f => ?_⟩
  · obtain ⟨x, hx⟩ := Triangle.coyoneda_exact₂ _ (inv_rot_of_distTriang _ hT) (f - g)
      (by
        change (f - g) ≫ φ = 0
        rw [Preadditive.sub_comp, sub_eq_zero]
        exact h)
    have h2 : (T.invRotate.obj₁).IsGE (n + 2) :=
      TStructure.t.isGE_shift Q (n + 1) (-1) (n + 2) (by omega)
    rw [← sub_eq_zero, hx, TStructure.t.zero x n (n + 2) (by omega)]
    exact zero_comp
  · obtain ⟨x, hx⟩ := Triangle.coyoneda_exact₂ _ hT f
      (TStructure.t.zero (f ≫ π) n (n + 1) (by omega))
    exact ⟨x, hx.symm⟩

end Lowest

section Operations

variable {k : Type u} [Field k] {H : SmoothVariety k → Type v} [∀ X, Category.{v'} (H X)]
  [∀ X, HasShift (H X) ℤ] [∀ X, HasZeroObject (H X)] [∀ X, Preadditive (H X)]
  [∀ X (n : ℤ), (shiftFunctor (H X) n).Additive] [∀ X, Pretriangulated (H X)] (O : Operations H)
  {T₀ Y P : SmoothVariety k}

/-- Inverse image along a map with a section is faithful. -/
theorem faithful_star_of_section {pr : P ⟶ Y} {σ : Y ⟶ P} (hσ : σ ≫ pr = 𝟙 Y) :
    (O.star pr).Faithful :=
  Functor.Faithful.of_comp_iso ((O.starComp σ pr).some ≪≫ eqToIso (congrArg O.star hσ) ≪≫
    (O.star_id Y).some)

/-- **The lowest part maps by a monomorphism.** Let `pr` have a section, let `s` be a closed
immersion and let `a : L ⟶ M` be a map with `L = s_* L'` and `M = s_* pr_* pr^* N`, such that
`pr^*` is full on the maps `L' ⟶ N` and composition with `a` is surjective on the maps from
`s_* N` and injective on the endomorphisms of `L`, as for the lowest cohomology. Then `a` is a
monomorphism. -/
theorem mono_of_section (pr : P ⟶ Y) {σ : Y ⟶ P} (hσ : σ ≫ pr = 𝟙 Y)
    (s : Y ⟶ T₀) [IsClosedImmersion (toSchemeHom s)] {L' N : H Y} {L M : H T₀}
    (eL : L ≅ (O.push s).obj L')
    (eM : M ≅ (O.push s).obj ((O.push pr).obj ((O.star pr).obj N))) (a : L ⟶ M)
    (hfull : Function.Surjective fun f : L' ⟶ N => (O.star pr).map f)
    (hlift : Function.Surjective fun g : (O.push s).obj N ⟶ L => g ≫ a)
    (hinj : Function.Injective fun g : L ⟶ L => g ≫ a) : Mono a := by
  have := faithful_star_of_section O hσ
  let hs := O.pushFullyFaithful_of_isClosedImmersion s
  let ι : L' ⟶ (O.push pr).obj ((O.star pr).obj N) := hs.preimage (eL.inv ≫ a ≫ eM.hom)
  have hι : (O.push s).map ι = eL.inv ≫ a ≫ eM.hom := hs.map_preimage _
  have : Mono ι := by
    refine mono_of_full_of_faithful (O.starAdj pr) ι hfull ?_ fun g g' h => ?_
    · obtain ⟨g, hg⟩ := hlift ((O.push s).map ((O.starAdj pr).unit.app N) ≫ eM.inv)
      refine ⟨hs.preimage (g ≫ eL.hom), hs.map_injective ?_⟩
      dsimp only at hg
      rw [Functor.map_comp, hs.map_preimage, hι]
      simp [reassoc_of% hg]
    · have h' := congrArg (O.push s).map h
      simp only [Functor.map_comp, hι] at h'
      rw [← cancel_mono eM.inv] at h'
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h'
      refine hs.map_injective ((cancel_mono eL.inv).1 ((cancel_epi eL.hom).1 (hinj ?_)))
      simp [h']
  have : (O.push s).PreservesMonomorphisms :=
    Functor.preservesMonomorphisms_of_adjunction (O.starAdj s)
  rw [show a = eL.hom ≫ (O.push s).map ι ≫ eM.inv by simp [hι]]
  infer_instance

/-- **Monomorphisms of a fibre give injectivity on classes.** If the restriction of `b : L ⟶ M`
to the fibre of `T'` is a monomorphism, composition with the restriction of its direct image along
`g : T' ⟶ T` is injective on the classes of the fibre of `T`. -/
theorem injective_comp_push_map_pull_push {T T' T₀' : SmoothVariety k} (g : T' ⟶ T) (i : T₀ ⟶ T)
    (i' : T₀' ⟶ T') (g₀ : T₀' ⟶ T₀)
    (hsq : IsPullback (toSchemeHom i') (toSchemeHom g₀) (toSchemeHom g) (toSchemeHom i))
    (f₀ : T₀ ⟶ point) {U : H point} {L M : H T'} (b : L ⟶ M) [Mono ((O.pull i').map b)] :
    Function.Injective fun z : U ⟶ (O.push f₀).obj ((O.pull i).obj ((O.push g).obj L)) =>
      z ≫ (O.push f₀).map ((O.pull i).map ((O.push g).map b)) := by
  obtain ⟨c⟩ := O.baseChange i' g₀ g i hsq
  have : (O.push g₀).PreservesMonomorphisms :=
    Functor.preservesMonomorphisms_of_adjunction (O.starAdj g₀)
  have : (O.push f₀).PreservesMonomorphisms :=
    Functor.preservesMonomorphisms_of_adjunction (O.starAdj f₀)
  have : Mono ((O.pull i).map ((O.push g).map b)) := by
    rw [show (O.pull i).map ((O.push g).map b) =
      c.hom.app L ≫ (O.push g₀).map ((O.pull i').map b) ≫ c.inv.app M from
      (NatIso.naturality_2 c b).symm]
    infer_instance
  exact fun z z' h => (cancel_mono _).1 h

/-- **The fibre of a direct image through a factorisation.** If on a fibre `K` is the direct image
along `γ` of `pr^* N` and `γ ≫ g₀ = pr ≫ s`, the fibre of the direct image of `K` is
`s_* pr_* pr^* N`. -/
theorem nonempty_pull_push_iso_of_factor {T T' T₀' : SmoothVariety k} (g : T' ⟶ T) (i : T₀ ⟶ T)
    (i' : T₀' ⟶ T') (g₀ : T₀' ⟶ T₀)
    (hsq : IsPullback (toSchemeHom i') (toSchemeHom g₀) (toSchemeHom g) (toSchemeHom i))
    (γ : P ⟶ T₀') (pr : P ⟶ Y) (s : Y ⟶ T₀) (h : γ ≫ g₀ = pr ≫ s) {K : H T'} {N : H Y}
    (e : (O.pull i').obj K ≅ (O.push γ).obj ((O.star pr).obj N)) :
    Nonempty ((O.pull i).obj ((O.push g).obj K) ≅
      (O.push s).obj ((O.push pr).obj ((O.star pr).obj N))) :=
  ⟨(O.baseChange i' g₀ g i hsq).some.app K ≪≫ (O.push g₀).mapIso e ≪≫
    (O.pushComp γ g₀).some.app _ ≪≫ (eqToIso (congrArg O.push h)).app _ ≪≫
      ((O.pushComp pr s).some.app _).symm⟩

end Operations

section Holonomic

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P) {Y Z : SmoothVariety k}

include I in
/-- Along a smooth map of relative dimension `d`, `f^*` is `Lf^*[-d]` on holonomic complexes. -/
theorem nonempty_holStar_iso_derivedInverseImage (f : Z ⟶ Y) (d : ℕ)
    [SmoothOfRelativeDimension d f.hom.left] :
    Nonempty (P.holStar f ⋙ (holonomicComplexes Z.obj).ι ≅ (holonomicComplexes Y.obj).ι ⋙
      derivedInverseImage f.hom ⋙ shiftFunctor _ (-(d : ℤ))) := by
  have := Y.property.1
  have := Z.property.1
  have := Z.property.2.2
  have hL : ∀ N : Hol.{w} Y, holonomicComplexes Z.obj (((holonomicComplexes Y.obj).ι ⋙
      derivedInverseImage f.hom ⋙ shiftFunctor _ (-(d : ℤ))).obj N) := fun N =>
    (holonomicComplexes Z.obj).prop_of_iso
      ((shiftFunctor _ (-(2 * d : ℤ))).mapIso ((shriekPullbackSmoothIso f.hom d).app N.obj) ≪≫
        ((shiftFunctorAdd' _ (d : ℤ) (-(2 * d : ℤ)) (-(d : ℤ)) (by ring)).app _).symm)
      (ObjectProperty.IsStableUnderShiftBy.le_shift
        (P := holonomicComplexes Z.obj) (a := (-(2 * d : ℤ))) _ (P.pull f _ N.property))
  obtain ⟨adj⟩ := nonempty_inverseImage_adjunction_directImage f.hom d
    (P := holonomicComplexes Y.obj) (Q := holonomicComplexes Z.obj)
    (fun _ h => h.1.2) (fun _ h => h.1.2) hL (fun M => P.push f _ M.property)
  exact ⟨Functor.isoWhiskerRight ((I.nonempty_adjunctions f).2.some.leftAdjointUniq adj) _ ≪≫
    ObjectProperty.liftCompιIso _ _ _⟩

include I in
/-- Along a smooth map of relative dimension `d`, `f^! = f^*[2d]` on holonomic complexes. -/
theorem nonempty_holPull_iso_holStar (f : Z ⟶ Y) (d : ℕ)
    [SmoothOfRelativeDimension d f.hom.left] (N : Hol.{w} Y) :
    Nonempty ((P.holPull f).obj N ≅ (P.holStar f).obj (N⟦(2 * d : ℤ)⟧)) := by
  have := Y.property.1
  have := Z.property.1
  have := Z.property.2.2
  obtain ⟨e⟩ := nonempty_holStar_iso_derivedInverseImage I f d
  let c : ((P.holStar f).obj (N⟦(2 * d : ℤ)⟧)) ≅ ((P.holStar f).obj N)⟦(2 * d : ℤ)⟧ :=
    (((I.operations.star f).commShiftIso (2 * d : ℤ)).app N)
  let ι := (holonomicComplexes Z.obj).ι
  exact ⟨ι.preimageIso ((shriekPullbackSmoothIso f.hom d).app N.obj ≪≫
    (shiftFunctorAdd' _ (-(d : ℤ)) (2 * d : ℤ) (d : ℤ) (by ring)).app _ ≪≫
    (shiftFunctor _ (2 * d : ℤ)).mapIso (e.app N).symm ≪≫
    ((ι.commShiftIso (2 * d : ℤ)).app _).symm) ≪≫ c.symm⟩

include I in
/-- **Fullness on modules along a connected smooth affine family.** Let `pr : Z ⟶ Y` be the
projection from the product with the spectrum of a smooth domain with a rational point. Then `pr^*`
is full on the maps between holonomic complexes which are modules in one degree, the target
quasi-coherent. -/
theorem surjective_star_map_of_connected (pr : Z ⟶ Y) (d : ℕ)
    [SmoothOfRelativeDimension d pr.hom.left] {K : Type u} [CommRing K] [Algebra k K]
    [Algebra.Smooth k K] [IsDomain K] (ε : K →ₐ[k] k)
    (q : Z.obj.left ⟶ Spec (CommRingCat.of K))
    (hq : IsPullback pr.hom.left q Y.obj.hom
      (Spec.map (CommRingCat.ofHom (algebraMap k K))))
    {L N : Hol.{w} Y} {A B : SheafOfModules.{u} (differentialOperatorSheaf Y.obj)} {n : ℤ}
    (hB : isQuasicoherentDModule Y.obj B) (eL : L.obj ≅ (singleFunctor _ n).obj A)
    (eN : N.obj ≅ (singleFunctor _ n).obj B) :
    Function.Surjective fun f : L ⟶ N => (P.holStar pr).map f := by
  have := Y.property.1
  have := Z.property.1
  have : Smooth pr.hom.left := SmoothOfRelativeDimension.smooth d pr.hom.left
  obtain ⟨e⟩ := nonempty_holStar_iso_derivedInverseImage I pr d
  have hder : Function.Surjective fun f : L.obj ⟶ N.obj => (derivedInverseImage pr.hom).map f :=
    surjective_map_of_surjective_comp _ eL eN (surjective_map_of_iso
      (derivedInverseImageSingleIso pr.hom n) fun z => by
        obtain ⟨z', rfl⟩ := (singleFunctor _ n).map_surjective z
        obtain ⟨g, rfl⟩ := (bijective_map_transferPullback pr.hom d ε q hq A hB).2 z'
        exact ⟨g, rfl⟩)
  have hstar : Function.Surjective fun f : L ⟶ N =>
      (P.holStar pr ⋙ (holonomicComplexes Z.obj).ι).map f := surjective_map_of_iso e fun y => by
    obtain ⟨y', rfl⟩ := (shiftFunctor _ (-(d : ℤ))).map_surjective y
    obtain ⟨g, rfl⟩ := hder y'
    exact ⟨ObjectProperty.homMk g, rfl⟩
  intro y
  obtain ⟨f, hf⟩ := hstar y.hom
  exact ⟨f, (holonomicComplexes Z.obj).ι.map_injective hf⟩

include I in
/-- **The lowest part maps by a monomorphism along connected fibres.** In the situation of
`mono_of_section` for holonomic complexes, `pr` a product with a connected smooth affine variety
with a rational point, it is enough that `a : L ⟶ M` be invertible
on the cohomology in degree `n`, `L` and `s_* N` being in degree `n` and `M` in degrees at least
`n`. -/
theorem mono_of_connected_fibres {T₀ : SmoothVariety k} (pr : Z ⟶ Y) (d : ℕ)
    [SmoothOfRelativeDimension d pr.hom.left] {σ : Y ⟶ Z} (hσ : σ ≫ pr = 𝟙 Y) {K : Type u}
    [CommRing K] [Algebra k K] [Algebra.Smooth k K] [IsDomain K] (ε : K →ₐ[k] k)
    (q : Z.obj.left ⟶ Spec (CommRingCat.of K))
    (hq : IsPullback pr.hom.left q Y.obj.hom
      (Spec.map (CommRingCat.ofHom (algebraMap k K))))
    (s : Y ⟶ T₀) [IsClosedImmersion (toSchemeHom s)] {L' N : Hol.{w} Y} {L M : Hol.{w} T₀}
    {A B : SheafOfModules.{u} (differentialOperatorSheaf Y.obj)} {n : ℤ}
    (hB : isQuasicoherentDModule Y.obj B) (eA : L'.obj ≅ (singleFunctor _ n).obj A)
    (eB : N.obj ≅ (singleFunctor _ n).obj B) (eL : L ≅ (P.holPush s).obj L')
    (eM : M ≅ (P.holPush s).obj ((P.holPush pr).obj ((P.holStar pr).obj N)))
    [L.obj.IsGE n] [L.obj.IsLE n] [((P.holPush s).obj N).obj.IsLE n] [M.obj.IsGE n]
    (a : L ⟶ M) (ha : IsIso ((homologyFunctor _ n).map a.hom)) : Mono a := by
  have hbij : ∀ V : Hol.{w} T₀, V.obj.IsLE n →
      Function.Bijective fun g : V ⟶ L => g ≫ a := fun V hV => by
    have h := bijective_comp_of_isIso_homology n a.hom ha V.obj
    exact ⟨fun g g' e => ObjectProperty.hom_ext _ (h.1 (congrArg (fun x => x.hom) e)),
      fun y => by
        obtain ⟨g, hg⟩ := h.2 y.hom
        exact ⟨ObjectProperty.homMk g, ObjectProperty.hom_ext _ hg⟩⟩
  exact mono_of_section I.operations pr hσ s eL eM a
    (surjective_star_map_of_connected I pr d ε q hq hB eA eB)
    (hbij ((P.holPush s).obj N) inferInstance).2 (hbij L inferInstance).1

include I in
/-- The direct image of the inverse image along a smooth map of relative dimension `d` of a module
in degree `n` is in degrees at least `n`. -/
theorem isGE_push_star_of_single (pr : Z ⟶ Y) (d : ℕ) [SmoothOfRelativeDimension d pr.hom.left]
    {N : Hol.{w} Y} {B : SheafOfModules.{u} (differentialOperatorSheaf Y.obj)} {n : ℤ}
    (eB : N.obj ≅ (singleFunctor _ n).obj B) :
    ((P.holPush pr).obj ((P.holStar pr).obj N)).obj.IsGE n := by
  have := Y.property.1
  have := Z.property.1
  have : Smooth pr.hom.left := SmoothOfRelativeDimension.smooth d pr.hom.left
  obtain ⟨e⟩ := nonempty_holStar_iso_derivedInverseImage I pr d
  let i : ((P.holStar pr).obj N).obj ≅ ((singleFunctor _ n).obj
      ((transferBimodule pr.hom).sheafTensorOnSheaves.obj B))⟦-(d : ℤ)⟧ :=
    e.app N ≪≫ (shiftFunctor _ (-(d : ℤ))).mapIso
      ((derivedInverseImage pr.hom).mapIso eB ≪≫ (derivedInverseImageSingleIso pr.hom n).app B)
  have h : ((P.holStar pr).obj N).obj.IsGE (n + d) :=
    @Triangulated.TStructure.isGE_of_iso _ _ _ _ _ _ _ TStructure.t _ _ i.symm _
      (TStructure.t.isGE_shift ((singleFunctor _ n).obj
        ((transferBimodule pr.hom).sheafTensorOnSheaves.obj B)) n (-(d : ℤ)) (n + d) (by omega))
  obtain ⟨⟨-, b, hb⟩, hM⟩ := ((P.holStar pr).obj N).property
  have hb' := isGE_obj_of_single (directImage pr.hom) IsHolonomicDModule
    (fun M _ => isGE_directImage_single pr.hom d M) h hb hM
  rw [show n + (d : ℤ) + -(d : ℤ) = n by omega] at hb'
  exact hb'

include I in
/-- **The lowest truncation at a fibre of connected products maps by a monomorphism.** With the
hypotheses on `pr`, `s` and `N` of `mono_of_connected_fibres`, the first map of a triangle whose
middle term is `s_* pr_* pr^* N`, with first term in degrees at most `n` and third term above, is a
monomorphism. -/
theorem mono_of_lowestTriangle {T₀ : SmoothVariety k} (pr : Z ⟶ Y) (d : ℕ)
    [SmoothOfRelativeDimension d pr.hom.left] {σ : Y ⟶ Z} (hσ : σ ≫ pr = 𝟙 Y) {K : Type u}
    [CommRing K] [Algebra k K] [Algebra.Smooth k K] [IsDomain K] (ε : K →ₐ[k] k)
    (q : Z.obj.left ⟶ Spec (CommRingCat.of K))
    (hq : IsPullback pr.hom.left q Y.obj.hom
      (Spec.map (CommRingCat.ofHom (algebraMap k K))))
    (s : Y ⟶ T₀) [IsClosedImmersion (toSchemeHom s)] {N : Hol.{w} Y}
    {B : SheafOfModules.{u} (differentialOperatorSheaf Y.obj)} {n : ℤ}
    (hB : isQuasicoherentDModule Y.obj B) (eB : N.obj ≅ (singleFunctor _ n).obj B)
    (Δ : Triangle (Hol.{w} T₀)) (hΔ : Δ ∈ distTriang _) (h₁ : Δ.obj₁.obj.IsLE n)
    (h₃ : Δ.obj₃.obj.IsGE (n + 1))
    (e : Δ.obj₂ ≅ (P.holPush s).obj ((P.holPush pr).obj ((P.holStar pr).obj N))) :
    Mono Δ.mor₁ := by
  let X := (P.holPush pr).obj ((P.holStar pr).obj N)
  have hX : X.obj.IsGE n := isGE_push_star_of_single I pr d eB
  obtain ⟨hL', G', b', c', hd', hG'⟩ := exists_lowestTruncation_triangle X n hX
  let L' : Hol.{w} Y := ⟨_, hL'⟩
  have hle : L'.obj.IsLE n :=
    inferInstanceAs (TStructure.t.IsLE ((TStructure.t.truncLE n).obj X.obj) n)
  have hge : L'.obj.IsGE n :=
    haveI : TStructure.t.IsGE X.obj n := hX
    inferInstanceAs (TStructure.t.IsGE ((TStructure.t.truncLE n).obj X.obj) n)
  obtain ⟨A, ⟨eA⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE L'.obj n
  let ι := (holonomicComplexes T₀.obj).ι
  have k₁ := isLE_holPush_of_closedImmersion P s L' n hle
  have k₁' := isGE_holPush_of_closedImmersion P s L' n hge
  have k₃ := isGE_holPush_of_closedImmersion P s G' (n + 1) hG'
  have kN := isLE_holPush_of_closedImmersion P s N n
    (@Triangulated.TStructure.isLE_of_iso _ _ _ _ _ _ _ TStructure.t _ _ eB.symm _
      (inferInstanceAs (((singleFunctor _ n).obj B).IsLE n)))
  have kX := isGE_holPush_of_closedImmersion P s X n hX
  simp only [add_zero] at k₁ k₁' k₃ kN kX
  let Δ' := (P.holPush s).mapTriangle.obj (Triangle.mk (ObjectProperty.homMk
    ((TStructure.t.truncLEι n).app X.obj) : L' ⟶ X) b' c')
  have hΔ' : Δ' ∈ distTriang _ := (P.holPush s).map_distinguished _ hd'
  obtain ⟨φ, -⟩ := Triangulated.TStructure.triangle_iso_exists TStructure.t
    (ι.map_distinguished _ hΔ) (ι.map_distinguished _ hΔ') (ι.mapIso e) n (n + 1) h₁ h₃ k₁ k₃
  let e₁ : Δ.obj₁ ≅ (P.holPush s).obj L' := ι.preimageIso (Triangle.π₁.mapIso φ)
  have : Δ.obj₁.obj.IsLE n := h₁
  have : Δ.obj₁.obj.IsGE n :=
    @Triangulated.TStructure.isGE_of_iso _ _ _ _ _ _ _ TStructure.t _ _ (ι.mapIso e₁).symm _ k₁'
  have : Δ.obj₂.obj.IsGE n :=
    @Triangulated.TStructure.isGE_of_iso _ _ _ _ _ _ _ TStructure.t _ _ (ι.mapIso e).symm _ kX
  let T := ι.mapTriangle.obj Δ
  have hT : T ∈ distTriang _ := ι.map_distinguished _ hΔ
  have hH : IsIso ((homologyFunctor _ n).map T.mor₁) :=
    have : T.obj₃.IsGE (n + 1) := h₃
    have := (HomologySequence.mono_homologyMap_mor₁_iff T hT (n - 1) n (by omega)).2
      ((isZero_of_isGE T.obj₃ (n + 1) (n - 1) (by omega)).eq_of_src _ _)
    have := (HomologySequence.epi_homologyMap_mor₁_iff T hT n).2
      ((isZero_of_isGE T.obj₃ (n + 1) n (by omega)).eq_of_tgt _ _)
    isIso_of_mono_of_epi _
  exact mono_of_connected_fibres I pr d hσ ε q hq s hB eA eB e₁ e Δ.mor₁ hH

end Holonomic

end LanglandsSatake

end
