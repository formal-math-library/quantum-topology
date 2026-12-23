import Canon.Bridge.Proofs.InfinityCat.Equivalence.ColimitGenerated
import Canon.InfinityCat.PresentableTensor.Proofs.UniversalArrow
import Canon.Lemmas.InfinityCat.CoreflectionRestrictionAdjoint
import Canon.Lemmas.InfinityCat.Generation.LegImages
import Canon.Lemmas.InfinityCat.Proofs.CocontinuousEquivalence
import Canon.Lemmas.InfinityCat.UniversalArrowIso

/-!
# Equivalences recognised on free objects

A conservative functor `R` that preserves small colimits out of a cocomplete quasicategory is an
equivalence as soon as it is fully faithful out of a set of objects whose images generate the
target under small colimits.  The objects out of which `R` is fully faithful are closed under
small colimits, so `R` restricted to them is an equivalence, and conservativity makes them all
objects.  Full faithfulness out of the value of a left adjoint is read off the transpose: for
`f ⊣ q` and `f' ⊣ R ≫ q` it holds at `f' H` when the transpose `f H ⟶ R (f' H)` is invertible.

See more: Lurie, *Higher topos theory*, proof of Proposition 5.3.5.11.

## Main results

* `InfinityCat.isEquivalence_of_isConservative_of_closure`: the criterion.
* `InfinityCat.isHomotopyEquivalence_mapSpaceMap_of_universalArrows`,
  `InfinityCat.isHomotopyEquivalence_mapSpaceMap_of_units`: full faithfulness out of free objects.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X Y Z : SSet.{u}} [Quasicategory X] [Quasicategory Y]

/-- **Equivalences recognised on free objects.**  A conservative functor preserving small colimits
out of a cocomplete quasicategory is an equivalence when it is fully faithful out of the objects
of `S` and their images generate the target under small colimits. -/
theorem isEquivalence_of_isConservative_of_closure (R : X ⟶ Y) (hX : IsCocomplete.{w} X)
    (hR : PreservesSmallColimits.{w} R) (hcons : IsConservative R) (S : Set (X _⦋0⦌))
    (hS : ∀ x ∈ S, ∀ y, InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap R x y))
    (hgen : ∀ z, z ∈ Generation.smallColimitClosure.{w} Y ((fun x => R.app _ x) '' S)) :
    IsEquivalence R := by
  set G : Set (X _⦋0⦌) :=
    {a | ∀ y, InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap R a y)} with hGdef
  have hRK := (preservesSmallColimits_iff R).1 hR
  have hG : IsClosedUnderSmallColimits.{w} X G := fun K hK p c hp hc y =>
    isHomotopyEquivalence_mapSpaceMap_of_isColimitCocone R (isColimitCocone_of_sset hc)
      (hRK K hK _ _ (isColimitCocone_of_sset hc)) y fun k => by
        rw [ι₀_coconeCylinder]
        exact hp k y
  have := quasicategory_fullSubcomplex G
  let i := (fullSubcomplex X G).ι
  have hiK := (preservesSmallColimits_iff i).1 (hG.preservesSmallColimits_ι hX)
  have hRi : IsEquivalence (i ≫ R) := by
    refine isEquivalence_of_generated_of_fullyFaithful (i ≫ R) (fun K => ∀ n, Small.{w} (K.obj n))
      (fun K hK q => ?_) (fun K hK h x hh => ?_) Set.univ (fun a _ b => ?_)
      (fun P hP _ x => hP x (Set.mem_univ x)) fun P hP hcl z => ?_
    · obtain ⟨c, hc, -⟩ := hG.exists_isColimitCocone hX K hK q
      exact ⟨coconeCylinder c, coconeApex c, ι₀_coconeCylinder c, isColimitCocone_of_sset hc⟩
    · rw [← Category.assoc]
      exact hRK K hK _ _ (hiK K hK h x hh)
    · rw [mapSpaceMap_comp]
      exact MapSpace.isHomotopyEquivalence_comp
        (isFullyFaithful_iff.1 (isFullyFaithful_fullSubcomplex_ι G) a b)
        ((vertex_mem_fullSubcomplex_iff _).1 a.2 _)
    · refine hgen z P ?_ (fun {a b} e he ha => ?_) fun K hK p c hp hc => ?_
      · rintro _ ⟨s, hs, rfl⟩
        exact hP ⟨s, (vertex_mem_fullSubcomplex_iff _).2 (hS s hs)⟩ (Set.mem_univ _)
      · refine hcl Δ[0] (constEdge Δ[0] e) b (fun n => inferInstance)
          (isColimitCocone_constEdge_point he) fun k => ?_
        rwa [ι₀_constEdge, MapSpace.const_app_vertex]
      · exact hcl K _ _ hK (isColimitCocone_of_sset hc) fun k => by
          rw [ι₀_coconeCylinder]
          exact hp k
  have hess : ∀ z, ∃ a : X _⦋0⦌, a ∈ G ∧ ∃ e : Edge (R.app _ a) z, IsInvertibleEdge e := by
    intro z
    obtain ⟨-, -, inv, -, H, h₀, h₁, hH⟩ := hRi
    exact ⟨(inv.app _ z).1, (vertex_mem_fullSubcomplex_iff _).1 (inv.app _ z).2,
      MapEdge.component H h₀ h₁ z, isInvertibleEdge_of_edge_eq
        (f := Edge.mk' (SSet.yonedaEquiv (lift (const z) (𝟙 Δ[1]) ≫ H))) rfl (hH z)⟩
  refine isEquivalence_of_isFullyFaithful_of_essSurj (isFullyFaithful_iff.2 fun x y => ?_)
    fun z => ?_
  · obtain ⟨a, ha, u, hu⟩ := hess (R.app _ x)
    obtain ⟨g, hg⟩ := exists_edge_homMk_map_eq R (ha x) u
    refine isHomotopyEquivalence_mapSpaceMap_of_isInvertibleEdge R (hcons g ?_) y (ha y)
    refine (isInvertibleEdge_iff_edge _).2 ((SSet.isInvertibleEdge_iff_isIso_homMk _).2 ?_)
    rw [hg]
    exact (SSet.isInvertibleEdge_iff_isIso_homMk u).1 ((isInvertibleEdge_iff_edge u).1 hu)
  · obtain ⟨a, -, he⟩ := hess z
    exact ⟨a, he⟩

variable [Quasicategory Z]

/-- A functor `R` is fully faithful out of `a` when an arrow `η` universal for `q`, followed by the
image of an invertible edge `t : d ⟶ R a`, is an arrow universal for `R ≫ q` at `a`. -/
theorem isHomotopyEquivalence_mapSpaceMap_of_universalArrows {R : X ⟶ Y} {q : Y ⟶ Z}
    {z : Z _⦋0⦌} {a : X _⦋0⦌} {d : Y _⦋0⦌} {η : Edge z (q.app _ d)} (hη : IsUniversalArrow q η)
    {η' : Edge z (q.app _ (R.app _ a))} (hη' : IsUniversalArrow (d := a) (R ≫ q) η')
    {t : Edge d (R.app _ a)} (ht : IsInvertibleEdge t)
    (h : Truncated.HomotopyCategory.homMk η.toTruncated ≫
        Truncated.HomotopyCategory.homMk (t.map q).toTruncated =
      Truncated.HomotopyCategory.homMk η'.toTruncated) (y : X _⦋0⦌) :
    InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap R a y) := by
  have : IsIso (Truncated.HomotopyCategory.homMk t.toTruncated) :=
    (SSet.isInvertibleEdge_iff_isIso_homMk t).1 ((isInvertibleEdge_iff_edge t).1 ht)
  exact IsUniversalArrow.isHomotopyEquivalence_mapSpaceMap (η := η') (η' := η') rfl
    (hη.of_homMk_eq t h) hη' y

/-- **Full faithfulness out of free objects.**  Let `f ⊣ q` and `f' ⊣ R ≫ q` by the units `u` and
`u'`.  At an object `H` whose transpose `t : f H ⟶ R (f' H)` is invertible, `R` is fully faithful
out of `f' H`. -/
theorem isHomotopyEquivalence_mapSpaceMap_of_units {R : X ⟶ Y} {q : Y ⟶ Z} {f : Z ⟶ Y}
    {f' : Z ⟶ X} {u u' : Z ⊗ Δ[1] ⟶ Z} (hu : IsUnitTransformation f q u)
    (hu' : IsUnitTransformation f' (R ≫ q) u') (H : Z _⦋0⦌)
    {e : Edge H (q.app _ (f.app _ H))} (he : e.edge = yonedaEquiv (lift (const H) (𝟙 Δ[1]) ≫ u))
    {e' : Edge H (q.app _ (R.app _ (f'.app _ H)))}
    (he' : e'.edge = yonedaEquiv (lift (const H) (𝟙 Δ[1]) ≫ u'))
    {t : Edge (f.app _ H) (R.app _ (f'.app _ H))} (ht : IsInvertibleEdge t)
    (h : Truncated.HomotopyCategory.homMk e.toTruncated ≫
        Truncated.HomotopyCategory.homMk (t.map q).toTruncated =
      Truncated.HomotopyCategory.homMk e'.toTruncated) (y : X _⦋0⦌) :
    InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap R (f'.app _ H) y) := by
  obtain ⟨e₁, he₁, hu₁⟩ := hu.2.2 H
  obtain ⟨e₂, he₂, hu₂⟩ := hu'.2.2 H
  obtain rfl : e₁ = e := Edge.ext (he₁.trans he.symm)
  obtain rfl : e₂ = e' := Edge.ext (he₂.trans he'.symm)
  exact isHomotopyEquivalence_mapSpaceMap_of_universalArrows hu₁ hu₂ ht h y

end InfinityCat
