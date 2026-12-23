import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.SpacesCospans
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.SpacesInvariance
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.SpacesPushouts
import Canon.Lemmas.FurtherTheorems.PerfectStacks.SmallTensor.Objects
import Canon.Lemmas.FurtherNotions.PointCompact.Point

/-!
# Spheres are compact spaces

The empty space and the point are compact objects of the ∞-category of spaces.  A union of two
simplicial sets is a homotopy pushout along their intersection, so by induction all unions of faces
of a simplex are compact, in particular its boundary.

See more: Lurie, *Higher topos theory*, Section 5.3.4.

## Main definitions and results

* `FurtherNotions.HasCompactReplacement R X`: the Kan replacement of `X` is a compact space.
* `FurtherNotions.hasCompactReplacement_sup`: unions of two simplicial subsets.
* `FurtherNotions.exists_isCardinalCompact_boundary`: spheres.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits SSet
  InfinityCat
open InfinityCat.SpacesProduct (edgeOfHom pointKan)
open Cardinal
open scoped SSet.modelCategoryQuillen
open FoundationalLemmas
open FoundationalLemmas.SigmaInfinity hiding cornerMap

noncomputable section

namespace FurtherNotions

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces

/-- A space is compact if it has no points. -/
theorem isCardinalCompact_vertexOf_of_isEmpty (K : InfinityCat.Kan.{u})
    (hK : ∀ d, IsEmpty (K.obj.obj d)) :
    SSet.IsCardinalCompact.{u} ℵ₀
      (CoherentNerve.vertexOf K : infinityCategoryOfSpaces.{u} _⦋0⦌) := by
  refine FurtherTheorems.PerfectStacks.isCardinalCompact_of_isHomInitial
    (IsStronglyInitial.isHomInitial (CoherentNerve.isStronglyInitial_of_initial
      (C := InfinityCat.Kan.{u}) K (fun y d => ?_) _ rfl))
  let F : K.obj.HomObj y.obj (coyoneda.obj (op d)) :=
    ⟨fun m _ => ↾fun z => (hK m).elim z, fun _ _ => by ext z; exact (hK _).elim z⟩
  exact ⟨⟨F⟩, fun a => CategoryTheory.Functor.HomObj.ext (funext fun m => funext fun f => by
    ext z
    exact (hK m).elim z)⟩

/-- A space is compact if a point includes in it by a weak equivalence. -/
theorem isCardinalCompact_vertexOf_of_point (K : InfinityCat.Kan.{u}) {f : Δ[0] ⟶ K.obj}
    (hf : HigherCat.IsWeakEquivalence f) :
    SSet.IsCardinalCompact.{u} ℵ₀
      (CoherentNerve.vertexOf K : infinityCategoryOfSpaces.{u} _⦋0⦌) := by
  have : SSet.KanComplex K.obj := K.property
  have : SSet.KanComplex pointKan.{u}.obj := pointKan.property
  have h := (isInvertibleEdge_edgeOfHom_iff (ObjectProperty.homMk f : pointKan ⟶ K)).2
    (isHomotopyEquivalence_of_isWeakEquivalence hf)
  have hi : IsIso (homotopyHom (edgeOfHom (ObjectProperty.homMk f : pointKan ⟶ K))) :=
    (SSet.isInvertibleEdge_iff_isIso_homMk _).1 h
  have hp := isCardinalCompact_point.{u}
  rw [show kanComplexNerve.point.{u} = CoherentNerve.vertexOf pointKan from
    SpacesPoint.vertex_ext _ _ rfl] at hp
  exact isCardinalCompact_of_retract (Retract.ofIso (@asIso _ _ _ _ _ hi).symm) hp

attribute [local instance 2000] Preorder.smallCategory

variable {R : SSet.{u} ⥤ InfinityCat.Kan.{u}}

variable (R) in
/-- A simplicial set whose Kan replacement is a compact space. -/
abbrev HasCompactReplacement (X : SSet.{u}) : Prop :=
  SSet.IsCardinalCompact.{u} ℵ₀
    (CoherentNerve.vertexOf (R.obj X) : infinityCategoryOfSpaces.{u} _⦋0⦌)

variable {η : 𝟭 SSet.{u} ⟶ R ⋙ ObjectProperty.ι _} (hη : ∀ X, anodyneExtensions (η.app X))

include hη

/-- The union of two simplicial subsets is compact if they and their intersection are. -/
theorem hasCompactReplacement_sup {X : SSet.{u}} {A B : X.Subcomplex}
    (hA : HasCompactReplacement R A) (hB : HasCompactReplacement R B)
    (hAB : HasCompactReplacement R (A ⊓ B : X.Subcomplex)) :
    HasCompactReplacement R (A ⊔ B : X.Subcomplex) := by
  have sq : Subcomplex.BicartSq (A ⊓ B) A B (A ⊔ B) := ⟨rfl, rfl⟩
  let T₀ : Fin 2 × Fin 2 ⥤ SSet.{u} := squareOfMaps (Subcomplex.homOfLE sq.le₁₃)
    (Subcomplex.homOfLE sq.le₁₂) (Subcomplex.homOfLE sq.le₃₄) (Subcomplex.homOfLE sq.le₂₄) rfl
  have e₀₁ : SigmaInfinity.cornerMap T₀ (0, 0) (0, 1) = _ := squareOfMaps_left ..
  have e₁₀ : SigmaInfinity.cornerMap T₀ (0, 0) (1, 0) = _ := squareOfMaps_top ..
  have : Mono (SigmaInfinity.cornerMap T₀ (0, 0) (0, 1)) := e₀₁ ▸ Subcomplex.mono_homOfLE _
  have : Mono (SigmaInfinity.cornerMap T₀ (0, 0) (1, 0)) := e₁₀ ▸ Subcomplex.mono_homOfLE _
  have hT₀ : IsPushout (SigmaInfinity.cornerMap T₀ (0, 0) (0, 1))
      (SigmaInfinity.cornerMap T₀ (0, 0) (1, 0)) (SigmaInfinity.cornerMap T₀ (0, 1) (1, 1))
      (SigmaInfinity.cornerMap T₀ (1, 0) (1, 1)) := by
    rw [e₀₁, e₁₀, show SigmaInfinity.cornerMap T₀ (0, 1) (1, 1) = _ from squareOfMaps_bottom ..,
      show SigmaInfinity.cornerMap T₀ (1, 0) (1, 1) = _ from squareOfMaps_right ..]
    exact sq.isPushout
  obtain ⟨s, hs, hv⟩ := exists_isPushoutSquare_spaces (T₀ ⋙ R) hT₀ (Functor.whiskerLeft T₀ η)
    fun c => hη _
  have h := isCardinalCompact_corner.{u} hs fun a b hab => by
    rw [hv]
    fin_cases a <;> fin_cases b
    exacts [hAB, hA, hB, absurd ⟨rfl, rfl⟩ hab]
  rwa [hv] at h

/-- Faces of simplices are compact. -/
theorem hasCompactReplacement_face {n : ℕ} (S : Finset (Fin (n + 1))) :
    HasCompactReplacement R (stdSimplex.face S : (Δ[n] : SSet.{u}).Subcomplex) := by
  let i := η.app (stdSimplex.face.{u} S : SSet.{u})
  have hi : HigherCat.IsWeakEquivalence i := .of_anodyneExtensions (hη _)
  obtain rfl | hS := S.eq_empty_or_nonempty
  · refine isCardinalCompact_vertexOf_of_isEmpty _ fun d => ⟨fun z => ?_⟩
    obtain ⟨c, -⟩ := hi.bijective_mapπ₀.2
      (π₀.mk ((R.obj _).obj.map (SimplexCategory.const ⦋0⦌ d.unop 0).op z))
    induction c using π₀.rec with
    | mk x => exact (stdSimplex.face_empty.{u} n).le _ x.2
  · let m := S.card - 1
    have hm : S.card = m + 1 := (Nat.succ_pred_eq_of_pos hS.card_pos).symm
    let e : Δ[m] ≅ (stdSimplex.face.{u} S : SSet.{u}) := stdSimplex.isoOfRepresentableBy
      (stdSimplex.faceRepresentableBy S m (S.orderIsoOfFin hm))
    have hv : anodyneExtensions (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[m]) :=
      fun _ _ p hp => leftAnodyne_vertexZero m p
        (HigherCat.leftFibrations_of_fibration p (hp := ⟨hp⟩))
    exact isCardinalCompact_vertexOf_of_point _
      ((HigherCat.IsWeakEquivalence.of_anodyneExtensions hv).comp
        ((HigherCat.isWeakEquivalence_of_isIso e.hom).comp hi))

/-- Unions of faces of a simplex are compact. -/
theorem hasCompactReplacement_sup_face {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Finset (Fin (n + 1))) : HasCompactReplacement R
      (s.sup fun i => stdSimplex.face (f i) : (Δ[n] : SSet.{u}).Subcomplex) := by
  induction s using Finset.cons_induction generalizing f with
  | empty =>
    rw [Finset.sup_empty, ← stdSimplex.face_empty]
    exact hasCompactReplacement_face hη ∅
  | cons a s ha ih =>
    rw [Finset.sup_cons]
    refine hasCompactReplacement_sup hη (hasCompactReplacement_face hη _) (ih f) ?_
    let : DistribLattice (Δ[n] : SSet.{u}).Subcomplex :=
      { (inferInstance : Lattice (Δ[n] : SSet.{u}).Subcomplex) with
        le_sup_inf := fun A B C d => (Set.union_inter_distrib_left (A.obj d) _ _).ge }
    have h : (stdSimplex.face (f a) ⊓ s.sup fun i => stdSimplex.face (f i) :
        (Δ[n] : SSet.{u}).Subcomplex) = s.sup fun i => stdSimplex.face (f a ⊓ f i) :=
      (Finset.sup_inf_distrib_left s (fun i => stdSimplex.face (f i)) (stdSimplex.face (f a))).trans
        (Finset.sup_congr rfl fun i _ => stdSimplex.face_inter_face _ _)
    exact h ▸ ih _

omit hη in
/-- **Spheres are compact spaces.**  The boundary of a simplex has a Kan replacement that is a
compact object of the ∞-category of spaces. -/
theorem exists_isCardinalCompact_boundary (n : ℕ) :
    ∃ (K : InfinityCat.Kan.{u}) (i : ((∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ K.obj),
      anodyneExtensions i ∧ SSet.IsCardinalCompact.{u} ℵ₀
        (CoherentNerve.vertexOf K : infinityCategoryOfSpaces.{u} _⦋0⦌) := by
  obtain ⟨R, η, hR, hη⟩ := HigherCat.exists_functor_anodyneExtensions_kanComplex.{u}
  refine ⟨⟨R.obj _, hR _⟩, η.app _, hη _, ?_⟩
  have h := hasCompactReplacement_sup_face (R := ObjectProperty.lift _ R hR) (η := η) hη
    Finset.univ fun i : Fin (n + 1) => {i}ᶜ
  rw [Finset.sup_univ_eq_iSup, ← boundary_eq_iSup] at h
  exact h

end FurtherNotions

end
