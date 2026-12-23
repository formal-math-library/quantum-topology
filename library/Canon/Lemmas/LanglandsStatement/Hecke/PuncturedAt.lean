import Canon.Lemmas.LanglandsStatement.Hecke.DiscGlue
import Canon.Lemmas.ClassicalLanglands.DiscSubtuple

/-!
# The disc away from some of its points

The inverse image in the disc around a tuple of the complement of the graphs of some of its points
is the disc punctured at those points.  When the ideal of these graphs is locally principal, this
open is affine, so torsors on it are torsors over its functions.

## Main results

* `ClassicalLanglands.IsDiscInclusion.preimage_graphsComplementOpens`
* `ClassicalLanglands.isAffineHom_graphsComplementι`
* `ClassicalLanglands.IsDiscInclusion.isAffineOpen_puncturedAt`
-/

noncomputable section

universe u v w

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open TopologicalSpace (Opens)

namespace ClassicalLanglands

/-- Where the ideal of the graphs is locally principal their complement is affine over the
product. -/
theorem isAffineHom_graphsComplementι {B : Scheme.{u}} {X S : Over B} {ι : Type v} [Fintype ι]
    (x : ι → (S ⟶ X))
    (hloc : ∀ y, ∃ W : (pullback X.hom S.hom).affineOpens, y ∈ W.1 ∧
      ∃ f, (graphsIdeal x).ideal W = Ideal.span {f}) :
    IsAffineHom (graphsComplementι x).left := by
  choose W hyW f hf using hloc
  refine isAffineHom_of_forall_exists_isAffineOpen _ fun y => ⟨(W y).1, hyW y, (W y).2, ?_⟩
  change IsAffineOpen ((graphsComplementOpens x).ι ⁻¹ᵁ (W y).1)
  refine ((graphsComplementOpens x).ι.isAffineOpen_iff_of_isOpenImmersion).1 ?_
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
  convert (W y).2.basicOpen (f y) using 1
  ext z
  constructor
  · rintro ⟨hz, hzW⟩
    by_contra hzf
    refine hz (((graphsIdeal x).mem_support_iff_of_mem hzW).2 ?_)
    rw [hf y, Scheme.zeroLocus_span, Scheme.zeroLocus_singleton]
    exact hzf
  · intro hz
    have hzW := (pullback X.hom S.hom).basicOpen_le _ hz
    refine ⟨fun h => ?_, hzW⟩
    have h' := ((graphsIdeal x).mem_support_iff_of_mem hzW).1 h
    rw [hf y, Scheme.zeroLocus_span, Scheme.zeroLocus_singleton] at h'
    exact h' hz

variable {B : Scheme.{u}} {X S : Over B} {ι : Type v} [Fintype ι] [IsProper X.hom]
  [IsAffine S.left]

/-- A point of the disc lies on the graph of one point exactly when it comes from such a point of
the first neighbourhood. -/
theorem mem_zeroLocus_pointDiscIdeal_iff (x : ι → (S ⟶ X)) (j : ι) (p : Spec (discRing x)) :
    p ∈ PrimeSpectrum.zeroLocus (pointDiscIdeal x j : Set (discRing x)) ↔
      ∃ q, neighbourhoodToDisc x 0 q = p ∧ (graphsIdeal x ^ (0 + 1)).subschemeι q ∈
        Set.range (pullback.lift (x j).left (𝟙 S.left) (by simp) :
          S.left ⟶ pullback X.hom S.hom) := by
  set γ : S.left ⟶ pullback X.hom S.hom := pullback.lift (x j).left (𝟙 S.left) (by simp) with hγ
  have := isClosedImmersion_graph (x j)
  have hq : ∀ q : ↑((graphsNeighbourhood x).obj 0),
      (neighbourhoodToDisc x 0 q : Spec (discRing x)) ∈
        PrimeSpectrum.zeroLocus (pointDiscIdeal x j : Set (discRing x)) ↔
      (graphsIdeal x ^ (0 + 1)).subschemeι q ∈ Set.range γ := fun q => by
    have hrange : SetLike.coe (γ.ker.comap (graphsIdeal x ^ (0 + 1)).subschemeι).support =
        (graphsIdeal x ^ (0 + 1)).subschemeι ⁻¹' Set.range γ := by
      rw [Scheme.IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_preimage]
      refine congrArg (_ ⁻¹' ·) ?_
      rw [Scheme.Hom.support_ker]
      exact γ.isClosedEmbedding.isClosed_range.closure_eq
    refine Iff.trans ?_ (Set.ext_iff.1 hrange q)
    have hmem : ∀ g : discRing x, neighbourhoodToDisc x 0 q ∈
        PrimeSpectrum.basicOpen g ↔ q ∈ ((graphsNeighbourhood x).obj 0).basicOpen
          (discRestrict x 0 g) := fun g => by
      have h1 : discRestrict x 0 g = (neighbourhoodToDisc x 0).appTop
          ((Scheme.ΓSpecIso (discRing x)).inv g) := by
        rw [appTop_neighbourhoodToDisc]
        exact congrArg (discRestrict x 0)
          ((Scheme.ΓSpecIso (discRing x)).commRingCatIsoToRingEquiv.apply_symm_apply g).symm
      refine Iff.trans ?_ (Iff.of_eq
        (congrArg (fun t => q ∈ ((graphsNeighbourhood x).obj 0).basicOpen t) h1.symm))
      refine Iff.trans ?_ (Iff.of_eq (congrArg (fun U => q ∈ U)
        (Scheme.preimage_basicOpen_top (neighbourhoodToDisc x 0) _)))
      exact Iff.of_eq (congrArg (fun U => neighbourhoodToDisc x 0 q ∈ U)
        (basicOpen_eq_of_affine g).symm)
    refine Iff.trans ?_ (Scheme.IdealSheafData.mem_support_iff_of_mem
      (U := ⟨⊤, isAffineOpen_top ((graphsNeighbourhood x).obj 0)⟩) trivial).symm
    simp only [Scheme.mem_zeroLocus_iff, SetLike.mem_coe]
    constructor
    · intro h f hf hqf
      obtain ⟨g, hg, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ (surjective_discRestrict x 0)).1
        ((map_discRestrict_pointDiscIdeal x j 0).ge hf)
      exact ((hmem g).2 hqf) (h hg)
    · intro h g hg
      by_contra hgp
      exact h _ ((map_discRestrict_pointDiscIdeal x j 0).le (Ideal.mem_map_of_mem _ hg))
        ((hmem g).1 hgp)
  refine ⟨fun hp => ?_, fun ⟨q, hqp, h⟩ => hqp ▸ (hq q).2 h⟩
  have hp0 : p ∈ PrimeSpectrum.zeroLocus (RingHom.ker (discRestrict x 0) : Set (discRing x)) :=
    PrimeSpectrum.zeroLocus_anti_mono (fun r hr => by
      show discRestrict x 0 r ∈ pointNbhdIdeal x j 0
      rw [RingHom.mem_ker.1 hr]
      exact zero_mem _) hp
  obtain ⟨q', hq'⟩ := (range_comap_of_surjective _ _
    (surjective_discRestrict x 0)).ge hp0
  obtain ⟨q, hqq'⟩ := ((graphsNeighbourhood x).obj 0).isoSpec.hom.homeomorph.surjective q'
  have hqp : neighbourhoodToDisc x 0 q = p := by
    rw [← hq', ← hqq']
    rfl
  exact ⟨q, hqp, (hq q).1 (hqp ▸ hp)⟩

/-- The inverse image in the disc of the complement of the graphs of some of the points is the
disc punctured at them. -/
theorem IsDiscInclusion.preimage_graphsComplementOpens {x : ι → (S ⟶ X)}
    {i : Spec (discRing x) ⟶ pullback X.hom S.hom} (hi : IsDiscInclusion x i)
    {μ : Type w} [Fintype μ] (φ : μ → ι) :
    i ⁻¹ᵁ graphsComplementOpens (x ∘ φ) = puncturedAt x (Set.range φ) := by
  have hi0 : ∀ q, i (neighbourhoodToDisc x 0 q) = (graphsIdeal x ^ (0 + 1)).subschemeι q :=
    fun q => congrArg (fun t : (graphsNeighbourhood x).obj 0 ⟶ pullback X.hom S.hom => t q) (hi 0)
  ext p
  show i p ∈ graphsComplementOpens (x ∘ φ) ↔
    p ∈ (⋃ j ∈ Set.range φ, PrimeSpectrum.zeroLocus (pointDiscIdeal x j : Set (discRing x)))ᶜ
  rw [mem_graphsComplementOpens]
  refine Iff.trans (forall_congr' fun m => ⟨fun h hp => ?_, fun h => ?_⟩ :
    (∀ m, _) ↔ ∀ m, p ∉ PrimeSpectrum.zeroLocus (pointDiscIdeal x (φ m) : Set (discRing x))) ?_
  · obtain ⟨q, rfl, hq⟩ := (mem_zeroLocus_pointDiscIdeal_iff x (φ m) p).1 hp
    obtain ⟨s, hs⟩ := hq
    exact h ⟨s, hs.trans (hi0 q).symm⟩
  · rintro ⟨s, hs⟩
    have hp : p ∉ puncturedDisc x := by
      rw [← hi.preimage_compl_support]
      intro hp
      refine hp ?_
      rw [SetLike.mem_coe, ← SetLike.mem_coe, coe_support_graphsIdeal]
      exact Set.mem_iUnion.2 ⟨φ m, s, hs⟩
    obtain ⟨q', hq'⟩ := (range_comap_of_surjective _ _
      (surjective_discRestrict x 0)).ge (not_not.1 hp)
    obtain ⟨q, hqq'⟩ := ((graphsNeighbourhood x).obj 0).isoSpec.hom.homeomorph.surjective q'
    have hqp : neighbourhoodToDisc x 0 q = p := by
      rw [← hq', ← hqq']
      rfl
    exact h ((mem_zeroLocus_pointDiscIdeal_iff x (φ m) p).2
      ⟨q, hqp, s, hs.trans ((congrArg i hqp).symm.trans (hi0 q))⟩)
  · refine ⟨fun h hp => ?_, fun h m hm => h (Set.mem_iUnion₂.2 ⟨φ m, ⟨m, rfl⟩, hm⟩)⟩
    obtain ⟨j, ⟨m, rfl⟩, hj⟩ := Set.mem_iUnion₂.1 hp
    exact h m hj

section Curve

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {I : Type u} [Fintype I] {R : Type u} [CommRing R] [Algebra k R]
  {x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)}
  {i : Spec (discRing x) ⟶ pullback X.hom ((Spec (.of R)).asOver (Spec (.of k))).hom}

/-- An affine spectrum stays affine over the base. -/
instance isAffine_spec_asOver : IsAffine ((Spec (CommRingCat.of R)).asOver (Spec (.of k))).left :=
  inferInstanceAs (IsAffine (Spec (.of R)))

/-- The disc punctured at some of the points is affine. -/
theorem IsDiscInclusion.isAffineOpen_puncturedAt
    (hi : IsDiscInclusion x i) (P : Set I) : IsAffineOpen (puncturedAt x P) := by
  classical
  let φ : P → I := Subtype.val
  have hU := isAffineHom_graphsComplementι (x ∘ φ) fun y => by
    obtain ⟨W, hy, f, -, hf⟩ := exists_regular_equation (x ∘ φ) y
    exact ⟨W, hy, f, hf⟩
  rw [show P = Set.range φ from Subtype.range_val.symm, ← hi.preimage_graphsComplementOpens φ]
  have h : IsPullback (i ∣_ graphsComplementOpens (x ∘ φ))
      (i ⁻¹ᵁ graphsComplementOpens (x ∘ φ)).ι (graphsComplementOpens (x ∘ φ)).ι i :=
    isPullback_morphismRestrict i _
  have : IsAffineHom (i ⁻¹ᵁ graphsComplementOpens (x ∘ φ)).ι :=
    MorphismProperty.of_isPullback h hU
  exact isAffine_of_isAffineHom (i ⁻¹ᵁ graphsComplementOpens (x ∘ φ)).ι

end Curve

end ClassicalLanglands
