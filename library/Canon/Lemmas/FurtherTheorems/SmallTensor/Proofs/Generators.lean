import Canon.Bridge.Proofs.InfinityCat.IndCompletion.Criterion
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.Invariance
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.StableCriterion
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.StableExtension
import Canon.Bridge.Proofs.InfinityCat.PerfectPushforward
import Canon.Lemmas.FoundationalLemmas.CatInftyStar.EquivalenceInvariance
import Canon.Lemmas.FoundationalLemmas.FullyFaithful.MapSpaceComparison
import Canon.Lemmas.InfinityCat.CompactAdjoint
import Canon.Lemmas.InfinityCat.PresentableTensor.FullEmbedding
import Canon.Lemmas.FurtherTheorems.SmallTensor.Proofs.CoherentIdempotent

/-!
# Exact functors to an Ind-completion

The compact objects of the Ind-completion of an idempotent complete infinity-category are the
values of the inclusion.  So an exact functor from a small stable infinity-category to the
Ind-completion of another one has its values in the latter as soon as those at generators lie there.

## Main results

* `FurtherTheorems.SmallTensor.mem_imageClosure_of_isCardinalCompact`: compact objects are values.
* `FurtherTheorems.SmallTensor.mem_imageClosure_of_generators`: functors with values at generators.
-/

universe w u

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat
open FoundationalLemmas.FullyFaithful (isFullyFaithful_iff_infinityCat)
open scoped Cardinal

noncomputable section

namespace FurtherTheorems.SmallTensor

/-- A fully faithful functor is an equivalence onto its essential image. -/
theorem isFullEmbedding_of_isFullyFaithful {A X : SSet.{u}} [Quasicategory A] [Quasicategory X]
    {f : A ⟶ X} (hf : SSet.Quasicategory.IsFullyFaithful f) : IsFullEmbedding f :=
  isEquivalence_of_isFullyFaithful_of_essSurj (isFullyFaithful_of_fullInclusion
    (isFullInclusion_infinityCat_fullSubcomplex _)
    (by rwa [toImageClosure_ι, ← isFullyFaithful_iff_infinityCat])) fun d => by
      obtain ⟨a, ha⟩ := (vertex_mem_fullSubcomplex_iff (X := X) _).1 d.2
      obtain ⟨m⟩ := vertexIso_fullSubcomplex (a := (toImageClosure f).app _ a) (b := d) ha
      exact ⟨a, exists_isInvertibleEdge_of_iso m⟩

/-- The values of an Ind-completion of an idempotent complete infinity-category are the compact
objects. -/
theorem mem_imageClosure_of_isCardinalCompact {D B : SSet.{u}} {k : D ⟶ B}
    (hk : IsIndCompletion.{w} k) (hD : SSet.IsIdempotentComplete D) {x : B _⦋0⦌}
    (hx : SSet.IsCardinalCompact.{w} ℵ₀ x) : x ∈ imageClosure k := by
  obtain ⟨a, ⟨r⟩⟩ := hk.exists_retract hx
  obtain ⟨_, _, -, hf, -⟩ := hk
  exact mem_of_retract ((FoundationalLemmas.exists_isColimitCocone_iff_of_isEquivalence
    (isFullEmbedding_of_isFullyFaithful hf) _).1 hD)
    (fun _ _ => mem_imageClosure_of_vertexIso) r (app_mem_imageClosure k a)

/-- **Values of exact functors to an Ind-completion.**  They lie in the idempotent complete source
of the Ind-completion as soon as those at generators do. -/
theorem mem_imageClosure_of_generators {C T D B : SSet.{w + 1}} {j : C ⟶ T} {k : D ⟶ B}
    (hj : IsIndCompletion.{w} j) (hk : IsIndCompletion.{w} k) {C₀ D₀ : SSet.{w + 1}}
    (hC₀ : ∀ n, Small.{w} (C₀.obj n)) {e : C₀ ⟶ C} (he : IsEquivalence e)
    (hD₀ : ∀ n, Small.{w} (D₀.obj n)) {e' : D₀ ⟶ D} (he' : IsEquivalence e')
    (hC : IsStableCategory C) (hD : IsStableCategory D) (hDi : SSet.IsIdempotentComplete D)
    {S : Set (C _⦋0⦌)} (hS : DetectsInvertible (j.app (op ⦋0⦌) '' S)) {G : C ⟶ B}
    (hG : SSet.IsRightExact G) (hGS : ∀ s ∈ S, G.app _ s ∈ imageClosure k) (c : C _⦋0⦌) :
    G.app _ c ∈ imageClosure k := by
  have := hj.choose
  have hTq := hj.choose_spec.choose
  have := hk.choose
  have hBq := hk.choose_spec.choose
  obtain ⟨hT, _, hTp⟩ := hj.isStableCategory_isPresentable he hC
  obtain ⟨hB, _, hBp⟩ := hk.isStableCategory_isPresentable he' hD
  obtain ⟨F, hF, hjF⟩ := hj.exists_preservesSmallColimits_extension he hC hBp.1
    (hasSmallFillers_of_locallySmall hBp.2.1) hG
  let T' : SSet.QCat.{w + 1} := ⟨T, hTq⟩
  let B' : SSet.QCat.{w + 1} := ⟨B, hBq⟩
  let F' : T' ⟶ B' := ObjectProperty.homMk F
  obtain ⟨R, ⟨adj⟩⟩ : ∃ R, Nonempty (InfinityCat.Adjunction F' R) :=
    exists_adjunction_of_overObjects F' fun d =>
      exists_isStronglyFinal_overObjects hTp (hasSmallFillers_of_locallySmall hBp.2.1) _
        ((preservesSmallColimits_iff _).1 hF) d
  have hval : ∀ c, B.VertexIso (F.app _ (j.app _ c)) (G.app _ c) :=
    vertexIso_app_of_areNaturallyEquivalent (areNaturallyEquivalent_iff_natEquiv.2 hjF)
  have hjc : ∀ c, SSet.IsCardinalCompact.{w} ℵ₀ (j.app _ c) := by
    obtain ⟨-, -, -, -, h, -⟩ := hj
    exact h
  have hkc : ∀ x ∈ imageClosure k, SSet.IsCardinalCompact.{w} ℵ₀ x := by
    rintro x ⟨d, hd⟩
    obtain ⟨-, -, -, -, h, -⟩ := hk
    exact isCardinalCompact_of_vertexIso ⟨hd.some.symm⟩ (h d)
  have hcpt : ∀ s ∈ j.app (op ⦋0⦌) '' S, SSet.IsCardinalCompact.{w} ℵ₀ (F.app _ s) := by
    rintro _ ⟨s, hs, rfl⟩
    exact isCardinalCompact_of_vertexIso (hval s) (hkc _ (hGS s hs))
  refine mem_imageClosure_of_vertexIso (hval c) (mem_imageClosure_of_isCardinalCompact hk hDi ?_)
  refine adj.isCardinalCompact_app (fun K hK p c hKf hc => ?_) (hjc c)
  exact adj.mapsToColimit_of_detectsInvertible le_rfl (by
    rintro _ ⟨s, -, rfl⟩
    exact hjc s) hcpt hS hKf hc (hTp.1 K hK _)

end FurtherTheorems.SmallTensor
