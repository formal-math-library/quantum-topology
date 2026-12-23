import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohHomotopy
import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransform.SliceDetection
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.ColourRightAdjoint
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.LeftAdjointColours
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.SliceProjectionFormula
import Canon.Lemmas.LanglandsSpectral.SL.SwapOfGeneration

/-!
# Left adjoints of pullback commute with pushforward from perfect stacks

Let `π : Z ⟶ Y` be a universally left adjointable left fibration on points and `f : X ⟶ Y` a map
of perfect Artin stacks.  Pushforward from the fibre product to `Z` and pushforward from `X` to
`Y` carry arrows universal to pullback along the two maps `π` to one another, so the left adjoints
commute with them: both sides are exact, preserve coproducts and agree on exterior products.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.3.

## Main results

* `LanglandsSpectral.exists_exchangeIso`: base change along `π`.
* `LanglandsSpectral.isUniversalArrowTo_pushforward`: the commutation.
-/

universe u

open CategoryTheory Limits Pretriangulated Simplicial Opposite SSet InfinityCat
    InfinityCat.Operators
open DerivedGeometry DerivedGeometry.Prestack InfinityCat.SymmetricMonoidalInfinityCategory
open MonoidalCategory

namespace LanglandsSpectral

/-- Invertible exchange maps of a square form an isomorphism with the equation of the counits. -/
theorem exists_iso_of_exchangeMap {A B A' B' : Type*} [Category* A] [Category* B] [Category* A']
    [Category* B'] {P : A ⥤ B} {Q : A ⥤ A'} {P' : A' ⥤ B'} {Q' : B ⥤ B'} {R : B ⥤ A}
    {R' : B' ⥤ A'} (adj : P ⊣ R) (adj' : P' ⊣ R') (α : Q ⋙ P' ⟶ P ⋙ Q')
    (h : ∀ N, IsIso (Adjunction.exchangeMap adj adj' α N)) :
    ∃ e : Q' ⋙ R' ≅ R ⋙ Q, ∀ N, P'.map (e.inv.app N) ≫ adj'.counit.app _ =
      α.app (R.obj N) ≫ Q'.map (adj.counit.app N) := by
  refine ⟨(NatIso.ofComponents (F := R ⋙ Q) (G := Q' ⋙ R')
    (fun N => asIso (Adjunction.exchangeMap adj adj' α N))
    fun {N N'} g => Adjunction.exchangeMap_naturality adj adj' _ g).symm, fun N => ?_⟩
  exact (adj'.homEquiv_counit _ _ _).symm.trans (Equiv.symm_apply_apply _ _)

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  (hq : IsCoCartesianFamily (moduleFamilyProj k)) {X Y Z : Prestack k} (f : X ⟶ Y)
  (hX : IsPerfectArtinStack X) (hY : IsPerfectArtinStack Y) (π : Z ⟶ Y)
  (hπl : leftFibrations (dgPointsMap π))

include hX hY hπl in
/-- Base change along a left fibration is invertible on colours. -/
theorem isIso_exchangeMap_leftFibration {R}
    (adj : colourPullback hq (pathReplacement.proj f) ⊣ R)
    {R'} (adj' : colourPullback hq (fibreProduct.fst π f) ⊣ R') (N) :
    IsIso (Adjunction.exchangeMap adj adj' (colourSquare hq π f).hom N) := by
  have : InnerFibration (moduleFamilyProj k) := hq.1.1
  have := quasicategory_moduleFamily k
  obtain ⟨G, ⟨adjf⟩⟩ := exists_adjunction_underlyingPullback hq exists_isPresentable_moduleCategory
    isStableCategory_moduleCategory exists_adjunction_baseChange f hX.2.1.1 hY.2.1.1 hX hY
  obtain ⟨G', adjG', -⟩ := exists_cocontinuous_pushforward_fst hq f hX hY π hπl
  let adjf₁ : InfinityCat.Adjunction (qcatPullback hq f) G := adjf
  let adjG₁ : InfinityCat.Adjunction (qcatPullback hq (fibreProduct.fst π f)) G' := adjG'
  exact isIso_exchangeMap_fst hq π f adjf₁ adjG₁
    (isExchangeEquivalence_of_isPerfectArtinStack hq f hX hY π adjf₁ adjG₁) adj adj' N

include hX hY hπl in
/-- **Base change along a left fibration**, as an isomorphism on colours. -/
theorem exists_exchangeIso {R} (adj : colourPullback hq (pathReplacement.proj f) ⊣ R)
    {R'} (adj' : colourPullback hq (fibreProduct.fst π f) ⊣ R') :
    ∃ e : colourPullback hq (fibreProduct.toPathReplacement π f) ⋙ R' ≅
        R ⋙ colourPullback hq π,
      ∀ N, (colourPullback hq (fibreProduct.fst π f)).map (e.inv.app N) ≫ adj'.counit.app _ =
        (colourSquare hq π f).hom.app (R.obj N) ≫
          (colourPullback hq (fibreProduct.toPathReplacement π f)).map (adj.counit.app N) := by
  exact exists_iso_of_exchangeMap adj adj' (colourSquare hq π f).hom
    (isIso_exchangeMap_leftFibration hq f hX hY π hπl adj adj')

variable (hπ : IsUniversallyLeftAdjointable π)

include hX hY hπl hπ in
/-- **Left adjoints of pullback commute with pushforward from perfect stacks.** -/
theorem isUniversalArrowTo_pushforward {R} (adj : colourPullback hq (pathReplacement.proj f) ⊣ R)
    {R'} (adj' : colourPullback hq (fibreProduct.fst π f) ⊣ R')
    (e : colourPullback hq (fibreProduct.toPathReplacement π f) ⋙ R' ≅ R ⋙ colourPullback hq π)
    (he : ∀ N, (colourPullback hq (fibreProduct.fst π f)).map (e.inv.app N) ≫ adj'.counit.app _ =
      (colourSquare hq π f).hom.app (R.obj N) ≫
        (colourPullback hq (fibreProduct.toPathReplacement π f)).map (adj.counit.app N))
    {M : Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hq (fibreProduct π f)))}
    {N : Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hq (pathReplacement f)))}
    {η : M ⟶ (colourPullback hq (fibreProduct.toPathReplacement π f)).obj N}
    (hη : (colourPullback hq (fibreProduct.toPathReplacement π f)).IsUniversalArrowTo η) :
    (colourPullback hq π).IsUniversalArrowTo (R'.map η ≫ e.hom.app N) := by
  have : InnerFibration (moduleFamilyProj k) := hq.1.1
  have := quasicategory_moduleFamily k
  have hsm := fun R : {R : CommDGAlgCat.{u} k // IsSemifree R} => isSymmetricMonoidal_modProj R
  have hpres := exists_isPresentable_moduleCategory (k := k)
  have hst := fun R : {R : CommDGAlgCat.{u} k // IsSemifree R} => isStableCategory_moduleCategory R
  have hmod := fun (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) (K : SSet.{u + 1})
    (hK : ∀ m, Small.{u} (K.obj m)) => isCompatibleWithColimitsOfShape_modProj R K hK
  have hadj := exists_adjunction_baseChange (k := k)
  let D := fun V : Prestack k => qcohMonoidal hq V
  have hS : ∀ V, SSet.IsStableCategory (underlyingSSet (D V)) := isStableCategory_qcoh
  have hco : ∀ V, SSet.IsCocomplete.{u} (underlyingSSet (D V)) := isCocomplete_qcoh
  have hT : ∀ V T, (D V).IsTensorProduct T → PreservesColimitsInEachVariable.{u} T :=
    fun V _ hT => preservesColimitsInEachVariable_qcoh_of_field hq V hT
  have := fun V => (hS V).quasicategory
  let P := fibreProduct π f
  let Xr := pathReplacement f
  -- triangulated structures
  obtain ⟨_, _, _, _, _, φY, tY, dY⟩ :=
    InfinityFoundations.exists_isTriangulated_hoFunctor (underlyingSSet (D Y)) (hS Y)
  obtain ⟨_, _, _, _, _, φX, tX, dX⟩ :=
    InfinityFoundations.exists_isTriangulated_hoFunctor (underlyingSSet (D Xr)) (hS Xr)
  obtain ⟨_, _, _, _, _, φZ, tZ, dZ⟩ :=
    InfinityFoundations.exists_isTriangulated_hoFunctor (underlyingSSet (D Z)) (hS Z)
  obtain ⟨_, _, _, _, _, φP, tP, dP⟩ :=
    InfinityFoundations.exists_isTriangulated_hoFunctor (underlyingSSet (D P)) (hS P)
  obtain ⟨_, _, _, _, _, _, _, LY, _, hLY, hLYt, -⟩ :=
    exists_triangulated_monoidal_of_cocomplete (hco Y) (hT Y) (hS Y).exists_zero φY dY
  obtain ⟨_, _, _, _, _, _, _, LX, _, hLX, hLXt, -⟩ :=
    exists_triangulated_monoidal_of_cocomplete (hco Xr) (hT Xr) (hS Xr).exists_zero φX dX
  obtain ⟨_, _, _, _, _, _, _, LZ, _, hLZ, hLZt, -⟩ :=
    exists_triangulated_monoidal_of_cocomplete (hco Z) (hT Z) (hS Z).exists_zero φZ dZ
  obtain ⟨_, _, _, _, _, _, _, LP, _, hLP, hLPt, hXP, hcop, hJP, htri⟩ :=
    exists_triangulated_monoidal_of_cocomplete (hco P) (hT P) (hS P).exists_zero φP dP
  have := hLYt
  have := hLXt
  have := hLZt
  have := hLPt
  have := hXP
  have := hcop
  have := hJP
  have := htri tP
  obtain ⟨_, _, _⟩ := exists_isTriangulated_colourMap LY hLY LX hLX
    (isSymmetricMonoidalFunctor_pullback hq (pathReplacement.proj f)) φY dY φX dX
    (hS Y).exists_zero (hS Xr).exists_zero (hco Y)
    (preservesSmallColimits_underlyingPullback_field _)
  obtain ⟨_, _, _⟩ := exists_isTriangulated_colourMap LY hLY LZ hLZ
    (isSymmetricMonoidalFunctor_pullback hq π) φY dY φZ dZ
    (hS Y).exists_zero (hS Z).exists_zero (hco Y)
    (preservesSmallColimits_underlyingPullback_field _)
  obtain ⟨_, _, _⟩ := exists_isTriangulated_colourMap LZ hLZ LP hLP
    (isSymmetricMonoidalFunctor_pullback hq (fibreProduct.fst π f)) φZ dZ φP dP
    (hS Z).exists_zero (hS P).exists_zero (hco Z)
    (preservesSmallColimits_underlyingPullback_field _)
  obtain ⟨_, _, _⟩ := exists_isTriangulated_colourMap LX hLX LP hLP
    (isSymmetricMonoidalFunctor_pullback hq (fibreProduct.toPathReplacement π f)) φX dX φP dP
    (hS Xr).exists_zero (hS P).exists_zero (hco Xr)
    (preservesSmallColimits_underlyingPullback_field _)
  let _ := adj.rightAdjointCommShift ℤ
  let _ := adj'.rightAdjointCommShift ℤ
  have := adj.commShift_of_leftAdjoint ℤ
  have := adj'.commShift_of_leftAdjoint ℤ
  have := adj.isTriangulated_rightAdjoint
  have := adj'.isTriangulated_rightAdjoint
  -- pushforwards preserve coproducts
  obtain ⟨⟨Gp, ⟨adjp⟩⟩, hGp⟩ := pathReplacement.exists_pushforward_proj hq hsm hpres hst hmod hadj
    f hX hY
  obtain ⟨G', adjG', hG'⟩ := exists_cocontinuous_pushforward_fst hq f hX hY π hπl
  have : ∀ J : Type u, PreservesColimitsOfShape (Discrete J) R :=
    preservesCoproducts_colourRightAdjoint _ (hco Xr) adjp (hGp Gp adjp).1 adj
  have : ∀ J : Type u, PreservesColimitsOfShape (Discrete J) R' :=
    preservesCoproducts_colourRightAdjoint _ (hco P) adjG' hG' adj'
  -- generators
  obtain ⟨κ, n, hn, hndet⟩ := hX.exists_dualisable_detecting hq hsm hpres hst hmod hadj
  choose d hd using hn
  let S := colourPullback hq (fibreProduct.snd (𝟙 Y) f)
  let p' := colourPullback hq (fibreProduct.toPathReplacement π f)
  let q' := colourPullback hq (fibreProduct.fst π f)
  let j : S ⋙ p' ≅ colourPullback hq (fibreProduct.snd π f) :=
    colourMapComp _ _ (isSymmetricMonoidalFunctor_pullback hq _)
      ((pullback_comp _ _).symm.trans (congrArg Prestack.pullback
        (fibreProduct.toPathReplacement_snd π f)))
  let pair := fun a : κ => (letI := (hd a).some
    letI := Functor.Monoidal.mapExactPairing S (n a) (d a)
    Functor.Monoidal.mapExactPairing p' (S.obj (n a)) (S.obj (d a)))
  let LR := fun a : κ => q' ⋙ tensorRight (p'.obj (S.obj (n a)))
  let Q := fun a : κ => tensorRight (p'.obj (S.obj (d a))) ⋙ R'
  have : NatTrans.IsMonoidal (colourSquare hq π f).hom := by
    rw [colourSquare]
    exact isMonoidal_colourStrictSquare _ _ _ _ _
  have := isRightAdjoint_colourPullback hq hπ
  have := isRightAdjoint_colourPullback hq (hπ.toPathReplacement f)
  refine isUniversalArrowTo_rightAdjoint_of_generation.{u} (colourSquare hq π f) adj adj' e he
    (fun a => S.obj (n a)) (LR := LR) (Q := Q)
    (fun a => adj'.comp (letI := pair a; tensorRightAdjunction _ _)) (fun a H => ⟨Iso.refl _⟩)
    (fun W hW => ?_) (fun η hη => isUniversalArrowTo_colourPullback_baseChange hq hπ f hη)
    (fun η hη b => isUniversalArrowTo_whiskerRight_colourPullback hq hπ hη b)
    (fun η hη a =>
      isUniversalArrowTo_whiskerRight_colourPullback hq (hπ.toPathReplacement f) hη _)
    (fun a N => ⟨adj.projectionMap N _, isIso_projectionMap _ adjp (hGp Gp adjp).2 adj N _, ?_⟩)
    (fun a H => ⟨adj'.projectionMap H _,
      isIso_projectionMap_fst_of_leftFibration hq f hX hY π hπl adj' H _, ?_⟩) hη
  · refine fibreProduct.isZero_of_exterior_products_leftFibration hq f hX hY π hπl
      (fun m => m) n (fun a => ⟨d a, hd a⟩)
      (fun V hV => (IsZero.iff_id_eq_zero V).2 ((hV V).elim _ _)) hndet W fun m a => ?_
    let _ := pair a
    let i : q'.obj m ⊗ p'.obj (S.obj (n a)) ≅
        q'.obj m ⊗ (colourPullback hq (fibreProduct.snd π f)).obj (n a) :=
      whiskerLeftIso _ (j.app (n a))
    exact (((i.homCongr (Iso.refl W)).symm.trans (tensorRightHomEquiv _ _ _ W)).trans
      (adj'.homEquiv _ _)).subsingleton_congr.2 ⟨fun g g' => (hW a).eq_of_tgt g g'⟩
  · exact (adj.homEquiv_counit _ _ _).symm.trans (Equiv.symm_apply_apply _ _)
  · exact (adj'.homEquiv_counit _ _ _).symm.trans (Equiv.symm_apply_apply _ _)

end LanglandsSpectral
