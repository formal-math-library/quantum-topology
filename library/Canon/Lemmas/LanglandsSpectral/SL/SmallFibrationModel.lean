import Canon.Lemmas.DerivedGeometry.AffineSheaves.InitialPoint
import Canon.Lemmas.InfinityCat.DiscreteLeftFibration
import Canon.Lemmas.InfinityCat.SectionsSmall.SmallTotalModel

/-!
# Small models over a small set of vertices

Let `T ⟶ A` be a discrete left fibration and `E ⟶ T` a left fibration.  Over a small set `P` of
vertices of `A` with small sets of points above them, the total space `E` has a small model as
soon as `A` has small fillers and the fibres of `E ⟶ T` over these points have small fillers and
small sets of classes of objects.

See more: Lurie, *Higher topos theory*, Proposition 5.4.1.2.

## Main results

* `LanglandsSpectral.exists_small_isEquivalence_of_classes`: from small fillers and classes.
* `LanglandsSpectral.exists_small_isEquivalence_fullSubcomplex_pullback`: over a set of vertices.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open InfinityCat

namespace LanglandsSpectral

/-- A quasicategory with small fillers and a small set of classes of objects has a small model. -/
theorem exists_small_isEquivalence_of_classes {R : SSet.{u + 1}} [Quasicategory R]
    (hR : HasSmallFillers.{u} R) (S : Set (R _⦋0⦌)) [Small.{u} S]
    (hS : ∀ x, ∃ t ∈ S, ∃ e : Edge t x, IsInvertibleEdge e) :
    ∃ (C : SSet.{u + 1}) (_ : Quasicategory C), (∀ d, Small.{u} (C.obj d)) ∧
      ∃ i : C ⟶ R, IsEquivalence i := by
  let F : R.Subcomplex := InfinityCat.fullSubcomplex R S
  have := quasicategory_fullSubcomplex (X := R) S
  have : Small.{u} ((F : SSet.{u + 1}) _⦋0⦌) := small_of_injective
    (f := fun x : (F : SSet.{u + 1}) _⦋0⦌ =>
      (⟨x.1, (vertex_mem_fullSubcomplex_iff _).1 x.2⟩ : S))
    fun x y h => Subtype.ext (congrArg (fun z : S => z.1) h)
  obtain ⟨J, hJ, i, r, H, hir, H₀, H₁, -, hH⟩ := (hR.fullSubcomplex S).exists_smallRetract
  have hJq : Quasicategory J := quasicategory_of_retract i r hir
  refine ⟨J, hJq, hJ, i ≫ F.ι, IsEquivalence.comp ⟨hJq, inferInstance, r, ?_, ?_⟩
    (isEquivalence_fullSubcomplex_ι hS)⟩
  · rw [hir]
    exact areNaturallyEquivalent_refl _
  · exact AreNaturallyEquivalent.symm ⟨H, H₀, H₁, hH⟩

/-- **The part of a composite of left fibrations over a small set of vertices has a small
model**, the lower one being discrete with small sets of points over these vertices. -/
theorem exists_small_isEquivalence_fullSubcomplex_pullback {A T E : SSet.{u + 1}}
    [Quasicategory A] (hA : HasSmallFillers.{u} A) {f : T ⟶ A} (hf : leftFibrations f)
    (hfd : IsDiscreteLeftFibration f) {g : E ⟶ T} (hg : leftFibrations g) (P : Set (A _⦋0⦌))
    [Small.{u} P] (hfs : ∀ a ∈ P, Small.{u} {t : T _⦋0⦌ // f.app _ t = a})
    (hfib : ∀ t : T _⦋0⦌, f.app _ t ∈ P →
      HasSmallFillers.{u} (InfinityCat.fibre g t : SSet.{u + 1}) ∧
        ∃ S : Set ((InfinityCat.fibre g t : SSet.{u + 1}) _⦋0⦌), Small.{u} S ∧
          ∀ x, ∃ s ∈ S, ∃ e : Edge s x, IsInvertibleEdge e) :
    ∃ (C : SSet.{u + 1}) (_ : Quasicategory C), (∀ d, Small.{u} (C.obj d)) ∧
      ∃ i : C ⟶ pullback (InfinityCat.fullSubcomplex A P).ι (g ≫ f), IsEquivalence i := by
  let F : A.Subcomplex := InfinityCat.fullSubcomplex A P
  have := quasicategory_fullSubcomplex (X := A) P
  -- a small model of the base
  have : Small.{u} ((F : SSet.{u + 1}) _⦋0⦌) := small_of_injective
    (f := fun x : (F : SSet.{u + 1}) _⦋0⦌ =>
      (⟨x.1, (vertex_mem_fullSubcomplex_iff _).1 x.2⟩ : P))
    fun x y h => Subtype.ext (congrArg (fun z : P => z.1) h)
  obtain ⟨J, _, hJ, i₀, hi₀⟩ := exists_small_isEquivalence_of_classes (hA.fullSubcomplex P)
    Set.univ fun x => ⟨x, trivial, Edge.id x, isInvertibleEdge_id x⟩
  let b : J ⟶ A := i₀ ≫ F.ι
  have hb : ∀ j : J _⦋0⦌, b.app _ j ∈ P := fun j =>
    (vertex_mem_fullSubcomplex_iff _).1 (i₀.app _ j).2
  -- the points over it
  let TJ : SSet.{u + 1} := pullback b f
  have hsq := IsPullback.of_hasPullback b f
  have hTJ : leftFibrations (pullback.fst b f) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.{u + 1}.rlp) hsq.flip hf
  have := leftFibrations.innerFibration hTJ
  have : Quasicategory TJ := quasicategory_of_innerFibration (pullback.fst b f)
  have hT : ∀ d, Small.{u} (TJ.obj d) := fun d => by
    obtain ⟨⟨n⟩⟩ := d
    have := hJ (op ⦋n⦌)
    have := hJ (op ⦋0⦌)
    have hfj : ∀ j : J _⦋0⦌, Small.{u} {t : T _⦋0⦌ // f.app _ t = b.app _ j} :=
      fun j => hfs _ (hb j)
    have key : ∀ z : TJ.obj (op ⦋n⦌),
        f.app _ (vertexOf ((pullback.snd b f).app _ z) 0) =
          b.app _ (vertexOf ((pullback.fst b f).app _ z) 0) := fun z => by
      rw [← vertexOf_app, ← vertexOf_app]
      exact congrArg (fun y => vertexOf y 0)
        (congrArg (fun φ : TJ ⟶ A => φ.app _ z) pullback.condition).symm
    refine small_of_injective
      (β := (J.obj (op ⦋n⦌)) × Σ j : J _⦋0⦌, {t : T _⦋0⦌ // f.app _ t = b.app _ j})
      (f := fun z => ((pullback.fst b f).app _ z, ⟨_, _, key z⟩)) fun z z' h => ?_
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg (fun w => (w.2.2 : T _⦋0⦌)) h
    have he : ∀ z, f.app _ ((pullback.snd b f).app _ z) = b.app _ ((pullback.fst b f).app _ z) :=
      fun z => (congrArg (fun φ : TJ ⟶ A => φ.app (op ⦋n⦌) z) pullback.condition).symm
    refine Types.ext_of_isPullback (hsq.map ((evaluation _ _).obj (op ⦋n⦌))) h₁ ?_
    obtain ⟨y, -, hy⟩ := hfd n (f.app _ ((pullback.snd b f).app _ z))
      (vertexOf ((pullback.snd b f).app _ z) 0) (vertexOf_app _ _ _).symm
    exact (hy _ ⟨rfl, rfl⟩).trans
      (hy _ ⟨by rw [he, he]; exact congrArg _ h₁.symm, h₂.symm⟩).symm
  -- the total space over it
  let q := pullback.snd g (pullback.snd b f)
  have hEq := IsPullback.of_hasPullback g (pullback.snd b f)
  have hq : leftFibrations q :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.{u + 1}.rlp) hEq hg
  have := leftFibrations.innerFibration hq
  have : Quasicategory (pullback g (pullback.snd b f) : SSet.{u + 1}) :=
    quasicategory_of_innerFibration q
  have hmem : ∀ s : TJ _⦋0⦌, f.app _ ((pullback.snd b f).app _ s) ∈ P := fun s =>
    (congrArg (fun φ : TJ ⟶ A => φ.app (op ⦋0⦌) s) pullback.condition).subst (hb _)
  have hE : HasSmallFillers.{u} (pullback g (pullback.snd b f) : SSet.{u + 1}) :=
    (isCoCartesianFibration_of_leftFibrations hq).hasSmallFillers hT fun s =>
      HasSmallFillers.of_iso (fibreIsoOfIsPullback hEq s) (hfib _ (hmem s)).1
  choose S hS hScl using fun s : TJ _⦋0⦌ => (hfib _ (hmem s)).2
  let V : Set ((pullback g (pullback.snd b f) : SSet.{u + 1}) _⦋0⦌) :=
    ⋃ s, (fun x => (InfinityCat.fibre q s).ι.app _
      ((fibreIsoOfIsPullback hEq s).inv.app _ x)) '' S s
  have := hT (op ⦋0⦌)
  have : ∀ s, Small.{u} ((fun x => (InfinityCat.fibre q s).ι.app _
      ((fibreIsoOfIsPullback hEq s).inv.app _ x)) '' S s) := fun s =>
    have := hS s
    small_image _ _
  have : Small.{u} V := small_iUnion _
  obtain ⟨C, hC, hCs, i, hi⟩ := exists_small_isEquivalence_of_classes hE V fun x => by
    let s := q.app _ x
    let x' : (InfinityCat.fibre q s : SSet.{u + 1}) _⦋0⦌ :=
      ⟨x, (vertex_mem_fibre_iff _ _ _).2 rfl⟩
    obtain ⟨y, hy, e, he⟩ := hScl s ((fibreIsoOfIsPullback hEq s).hom.app _ x')
    refine ⟨_, Set.mem_iUnion.2 ⟨s, y, hy, rfl⟩, ?_⟩
    have h : ∀ z, (InfinityCat.fibre q s).ι.app _ ((fibreIsoOfIsPullback hEq s).inv.app _
        ((fibreIsoOfIsPullback hEq s).hom.app (op ⦋0⦌) x')) = z →
        ∃ e' : Edge ((InfinityCat.fibre q s).ι.app _
          ((fibreIsoOfIsPullback hEq s).inv.app _ y)) z,
          IsInvertibleEdge e' := fun z hz => by
      subst hz
      exact ⟨_, (he.map _).map _⟩
    exact h _ (congrArg (fun z => (InfinityCat.fibre q s).ι.app _ z)
      (congrArg (fun φ => φ.app (op ⦋0⦌) x') (fibreIsoOfIsPullback hEq s).hom_inv_id))
  -- back to the full part
  let p := pullback.fst F.ι (g ≫ f)
  have hp : leftFibrations p := MorphismProperty.of_isPullback
    (P := leftHornInclusions.{u + 1}.rlp) (IsPullback.of_hasPullback F.ι (g ≫ f)).flip
    (MorphismProperty.comp_mem _ g f hg hf)
  have hbig : IsPullback (pullback.fst g (pullback.snd b f))
      (q ≫ pullback.fst b f) (g ≫ f) b := hEq.paste_vert hsq.flip
  let t : pullback g (pullback.snd b f) ⟶ pullback F.ι (g ≫ f) :=
    pullback.lift ((q ≫ pullback.fst b f) ≫ i₀) (pullback.fst g (pullback.snd b f))
      (by rw [Category.assoc]; exact hbig.w.symm)
  have hsqt : IsPullback t (q ≫ pullback.fst b f) p i₀ :=
    IsPullback.of_right (by rw [pullback.lift_snd]; exact hbig) (pullback.lift_fst _ _ _)
      (IsPullback.of_hasPullback F.ι (g ≫ f)).flip
  obtain ⟨-, -, G, -, hG⟩ := id hi₀
  obtain ⟨ht, -⟩ := (isCoCartesianFibration_of_leftFibrations
    hp).exists_isEquivalence_lift_of_isPullback hsqt hi₀ hG.symm
  exact ⟨C, hC, hCs, i ≫ t, hi.comp ht⟩

end LanglandsSpectral
