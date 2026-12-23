/-
Diffeomorphic doubly pointed diagrams have equivalent minus complexes, given equivalence along
short pieces of a deformation.
-/
import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Canon.Lemmas.FloerAnalysis.ISO.Chain
import Canon.Lemmas.FloerAnalysis.MINUS.Transport.LocalEquivalence
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Moves.Valid

/-!
# The minus complex under diffeomorphisms

An orientation preserving diffeomorphism of doubly pointed diagrams gives a deformation of the
complex structure with ends biholomorphic to the two diagrams.  If at parameters near a given one
some good path has a minus complex equivalent up to shifts to that of a given one there, the
complexes are equivalent along the deformation, as the line is connected, and the biholomorphisms
carry the equivalence to the two diagrams (Ozsváth and Szabó, Holomorphic disks, p.50).

## Main results

* `FloerAnalysis.MinusMoves.areEquivalentForGoodPaths_doublyPointedAt`: along a deformation.
* `FloerAnalysis.MinusMoves.areEquivalentForGoodPaths_of_areDiffeomorphic`: diffeomorphic diagrams.
-/

open Set Filter HeegaardFloer
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.MinusMoves

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

variable {Good : ∀ P : DoublyPointed, AnalyticData P.D → P.Path → Prop}
  (hgeneric : ∀ P : DoublyPointed, P.IsValid → ∀ A : AnalyticData P.D,
    A.HoldsForGenericPath (Good P A))
  (hgradings : ∀ P : DoublyPointed, P.IsValid → ∃ M L, P.IsRelativeGrading M L)
  (hrefl : ∀ P : DoublyPointed, P.IsValid → P.AreEquivalentForGoodPaths Good P)

include hgeneric

/-- A valid diagram has good paths for any data. -/
theorem exists_good {P : DoublyPointed} (hP : P.IsValid) (A : AnalyticData P.D) :
    ∃ J, Good P A J :=
  let ⟨J, hJ, _⟩ := A.toNearlySymmetricData.exists_of_holdsForGenericPath (hgeneric P hP A)
    (hgeneric P hP A)
  ⟨J, hJ⟩

include hgradings hrefl

/-- **Along a deformation.**  If at parameters near a given one some good path has a minus complex
equivalent to that of a given one up to shifts, the diagrams at any two parameters have equivalent
minus complexes for good paths. -/
theorem areEquivalentForGoodPaths_doublyPointedAt {P : DoublyPointed} (hP : P.IsValid)
    {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S']
    (F : Beltrami.Deformation P.D.Surface S') (A₀ : AnalyticData P.D)
    (hlocal : ∀ t₀ J₀, Good (F.doublyPointedAt t₀) (F.dataAt A₀ t₀) J₀ →
      ∀ᶠ t in 𝓝 t₀, ∃ J, Good (F.doublyPointedAt t) (F.dataAt A₀ t) J ∧
        (F.doublyPointedAt t₀).AreRelativelyEquivalent J₀ (F.doublyPointedAt t) J)
    (t t' : ℝ) :
    (F.doublyPointedAt t).AreEquivalentForGoodPaths Good (F.doublyPointedAt t') := by
  have hv : ∀ s, (F.doublyPointedAt s).IsValid := fun s =>
    hP.of_isMove (P.isMove_pushforward _ _)
  have hgood : ∀ s, ∃ J, Good (F.doublyPointedAt s) (F.dataAt A₀ s) J := fun s =>
    exists_good hgeneric (hv s) _
  let R : ℝ → ℝ → Prop := fun s s' =>
    (F.doublyPointedAt s).AreEquivalentForGoodPaths Good (F.doublyPointedAt s')
  have htrans : ∀ {s s' s''}, R s s' → R s' s'' → R s s'' := fun {s s' s''} h h' =>
    h.trans h' ⟨_, hgood s'⟩ (hgradings _ (hv s'))
  have hnear : ∀ s, ∀ᶠ s' in 𝓝 s, R s s' := fun s => by
    obtain ⟨L, hL⟩ := hgood s
    filter_upwards [hlocal s L hL] with s' ⟨L', hL', he⟩ A A' J J' hJ hJ'
    exact ((hrefl _ (hv s) A _ J L hJ hL).trans he (hgradings _ (hv s))).trans
      (hrefl _ (hv s') _ A' L' J' hL' hJ') (hgradings _ (hv s'))
  have huniv : {s | R t s} = univ := IsClopen.eq_univ ⟨⟨?_⟩, ?_⟩ ⟨t, hrefl _ (hv t)⟩
  · exact (show t' ∈ {s | R t s} from huniv ▸ mem_univ t')
  · refine isOpen_iff_mem_nhds.2 fun s hs => ?_
    filter_upwards [hnear s] with s' hs' h
    exact hs (htrans h hs'.symm)
  · exact isOpen_iff_mem_nhds.2 fun s hs => (hnear s).mono fun s' => htrans hs

/-- **Diffeomorphic doubly pointed diagrams have equivalent minus complexes** for all data and good
paths, given the biholomorphisms and the equivalence at nearby parameters of deformations. -/
theorem areEquivalentForGoodPaths_of_areDiffeomorphic
    (hbiholomorphism : ∀ (P Q : DoublyPointed) (e : P.D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ Q.D.Surface),
      range (fun i => range (e ∘ P.D.lower i)) = range (range ∘ Q.D.lower) →
      range (fun i => range (e ∘ P.D.upper i)) = range (range ∘ Q.D.upper) →
      e (P.D.w P.m) = Q.D.w Q.m → e P.z = Q.z → P.IsValid → Q.IsValid →
      P.AreEquivalentForGoodPaths Good Q)
    {P Q : DoublyPointed} (hP : P.IsValid) (hQ : Q.IsValid)
    (hlocal : ∀ (F : Beltrami.Deformation P.D.Surface Q.D.Surface) (A₀ : AnalyticData P.D) t₀ J₀,
      Good (F.doublyPointedAt t₀) (F.dataAt A₀ t₀) J₀ →
      ∀ᶠ t in 𝓝 t₀, ∃ J, Good (F.doublyPointedAt t) (F.dataAt A₀ t) J ∧
        (F.doublyPointedAt t₀).AreRelativelyEquivalent J₀ (F.doublyPointedAt t) J)
    (h : P.D.AreDiffeomorphic {P.z} Q.D {Q.z}) : P.AreEquivalentForGoodPaths Good Q := by
  obtain ⟨e, he, hz⟩ := h
  rw [image_singleton, singleton_eq_singleton_iff] at hz
  obtain ⟨A₀⟩ := Diag.nonempty_analyticData P.D
  set F := Beltrami.Deformation.ofDiffeomorph e he.1 with hF
  obtain ⟨σ₀, hσ₀, hl₀, hu₀, -⟩ := F.exists_biholomorph_diagramAt_zero
    (show F.weight 0 = 0 from Real.smoothTransition.zero)
  obtain ⟨σ₁, hσ₁, hl₁, hu₁, hw₁⟩ := Beltrami.Deformation.exists_biholomorph_diagramAt_one e he
    (show (Beltrami.Deformation.ofDiffeomorph e he.1).weight 1 = 1 from Real.smoothTransition.one)
  have hv : ∀ s, (F.doublyPointedAt s).IsValid := fun s =>
    hP.of_isMove (P.isMove_pushforward _ _)
  have hgood : ∀ s, ∃ A J, Good (F.doublyPointedAt s) A J := fun s =>
    ⟨_, exists_good hgeneric (hv s) (F.dataAt A₀ s)⟩
  have hw : σ₁ ((F.doublyPointedAt 1).D.w (F.doublyPointedAt 1).m) = Q.D.w Q.m := by
    obtain ⟨i, hi⟩ := hw₁.subset (mem_image_of_mem σ₁ (mem_range_self _))
    refine hi.symm.trans (congrArg Q.D.w (Fin.ext ?_))
    have := i.isLt
    have := Q.m.isLt
    have := Q.k_eq_one
    omega
  have h₀ := hbiholomorphism (F.doublyPointedAt 0) P σ₀ hl₀ hu₀
    ((hσ₀ _).trans ((F.toBase 0).apply_symm_apply _))
    ((hσ₀ _).trans ((F.toBase 0).apply_symm_apply _)) (hv 0) hP
  have h₁ := hbiholomorphism (F.doublyPointedAt 1) Q σ₁ hl₁ hu₁ hw
    (((hσ₁ _).trans (congrArg e ((F.toBase 1).apply_symm_apply _))).trans hz) (hv 1) hQ
  exact (h₀.symm.trans (areEquivalentForGoodPaths_doublyPointedAt hgeneric hgradings hrefl hP F A₀
    (hlocal F A₀) 0 1) (hgood 0) (hgradings _ (hv 0))).trans h₁ (hgood 1) (hgradings _ (hv 1))

end FurtherProofs.RationalSurgery.FloerAnalysis.MinusMoves

end
