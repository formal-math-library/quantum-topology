/-
The mapping classes of twists along open annular bands as official classes of Dehn twists.
-/
import Canon.Bridge.Proofs.Surface.MappingClass
import Canon.Lemmas.Links2.Proofs.DehnTwist.Twist
import Canon.Lemmas.Links2.Proofs.Surface.MarkedMappingClassGroup
import Canon.Published2.DehnTwist.MappingClass

/-!
# Mapping classes of twists along bands

On an oriented surface without boundary and without marked points, compact or not, the official
mapping class group `Surface.Mod` is the group `Canon.MappingClassGroup` of the proofs.  The twist
along a band and its class on one side are the twist and its class on the other.

## Main results

* `Published2.Links.DehnTwist.modEquiv`: the isomorphism of the mapping class groups.
* `Published2.Links.DehnTwist.diffeoGroupEquivOther_twistDiffeo`: the twist as a diffeomorphism.
* `Published2.Links.DehnTwist.modEquiv_twistClass`,
  `Published2.Links.DehnTwist.modEquiv_twistClass_openBand`: its mapping class.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.DehnTwist

open Published2.DehnTwist (AnnularBand Profile)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {e : ℝ × ℝ → S} (o : Manifold.Orientation I S)

omit [T2Space S] in
/-- Without boundary the two official groups of diffeomorphisms are equal. -/
theorem diffeoGroup_eq_markedDiffeoGroup (P : Set S) :
    Surface.diffeoGroup o P = Surface.markedDiffeoGroup o P :=
  SetLike.ext fun _ => (Surface.mem_diffeoGroup_iff_other o P).trans
    (MarkedMappingClassGroup.mem_markedDiffeoGroup_iff o P).symm

/-- The two notions of a diffeomorphism isotopic to the identity agree. -/
theorem mem_smoothIsotopicToOne_iff (f : Surface.diffeoGroup o (∅ : Set S)) :
    f ∈ Surface.smoothIsotopicToOne o (∅ : Set S) ↔
      Canon.IsSmoothlyIsotopicToId I (∅ : Set S) (f : S ≃ₜ S) := by
  have h : (f : S ≃ₜ S) ∈ Surface.markedDiffeoGroup o (∅ : Set S) :=
    diffeoGroup_eq_markedDiffeoGroup o (∅ : Set S) ▸ f.2
  refine Iff.trans ?_ (MarkedMappingClassGroup.mem_markedIsotopicToOne_iff
    (f := (⟨f, h⟩ : Surface.markedDiffeoGroup o (∅ : Set S))) isTotallyDisconnected_empty)
  exact Iff.of_eq (congrArg (fun G => Surface.SmoothIsotopicThrough I G (f : S ≃ₜ S) 1)
    (diffeoGroup_eq_markedDiffeoGroup o (∅ : Set S)))

/-- **The mapping class groups agree** on a Hausdorff surface without boundary and without marked
points: the class of a diffeomorphism corresponds to its class. -/
def modEquiv : Surface.Mod o (∅ : Set S) ≃* Canon.MappingClassGroup o.toOther (∅ : Set S) :=
  QuotientGroup.congr (Surface.smoothIsotopicToOne o (∅ : Set S))
    (Canon.isotopicToIdSubgroup o.toOther (∅ : Set S)) (Surface.diffeoGroupEquivOther o ∅) (by
      ext g
      obtain ⟨f, rfl⟩ := (Surface.diffeoGroupEquivOther o (∅ : Set S)).surjective g
      refine ⟨fun ⟨f', hf', hff'⟩ => ?_, fun h => ⟨f, ?_, rfl⟩⟩
      · obtain rfl : f' = f := (Surface.diffeoGroupEquivOther o (∅ : Set S)).injective hff'
        exact (mem_smoothIsotopicToOne_iff o f').1 hf'
      · exact (mem_smoothIsotopicToOne_iff o f).2 h)

/-- The isomorphism on representatives. -/
@[simp] theorem modEquiv_mk (f : Surface.diffeoGroup o (∅ : Set S)) :
    modEquiv o (QuotientGroup.mk f) =
      Canon.MappingClassGroup.mk o.toOther ∅ (Surface.diffeoGroupEquivOther o ∅ f) :=
  rfl

/-- The twist along an open band, as an orientation preserving diffeomorphism, is the official twist
along the closed part of the band. -/
theorem diffeoGroupEquivOther_twistDiffeo (he : Canon.IsAnnularBand I e) (n : ℤ) :
    Surface.diffeoGroupEquivOther o ∅
        ((middleBand he).twistDiffeo o (disjoint_empty _) stepProfile n) =
      Canon.Band.twistDiffeo o.toOther he n :=
  Subtype.ext (twistHomeomorph_eq he n).symm

/-- **The classes of twists agree.**  The mapping class of the twist along an open band in the sense
of the proofs corresponds to the official class of the Dehn twist along its closed part. -/
theorem modEquiv_twistClass (he : Canon.IsAnnularBand I e) (n : ℤ) :
    modEquiv o ((middleBand he).twistClass o (disjoint_empty _) n) =
      Canon.Band.twistClass o.toOther he n := by
  rw [← AnnularBand.mk_twistDiffeo (f := stepProfile), modEquiv_mk,
    diffeoGroupEquivOther_twistDiffeo]
  rfl

/-- The official class of the Dehn twist along an annular band corresponds to the class of the twist
along the open band inside it. -/
theorem modEquiv_twistClass_openBand (b : AnnularBand I S) (n : ℤ) :
    modEquiv o (b.twistClass o (disjoint_empty _) n) =
      Canon.Band.twistClass o.toOther (isAnnularBand_openBand b) n := by
  rw [← AnnularBand.mk_twistDiffeo (f := stepProfile), modEquiv_mk]
  exact congrArg (Canon.MappingClassGroup.mk o.toOther ∅)
    (Subtype.ext (Homeomorph.ext (congrFun (twist_openBand b n).symm)))

end Published2.Links.DehnTwist
