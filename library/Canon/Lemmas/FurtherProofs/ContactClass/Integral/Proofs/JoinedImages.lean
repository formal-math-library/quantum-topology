/-
The image of a vertex under a diffeomorphism is joined with it over the integers.
-/
import Canon.Lemmas.FurtherTheory.Naturality.DiagramImage
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.JoinedWindows
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.SignedImages
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Windows

/-!
# Images join the families of windows

A move of two vertices that matches their generators, with the signed counts of some systems of
orientations on both sides, joins all families of matched sets of generators.  So a diffeomorphism
that is isotopic to the identity joins the generators with points in given sets to those of the
image with points in the images of the sets.

## Main results

* `FurtherProofs.ContactClass.joinsWindows_of_haveSameHatCounts`: moves that match generators.
* `FurtherProofs.ContactClass.joinsWindows_of_isImage`: images.
-/

open FarFloer.ContactIndependence FurtherTheory.Naturality FloerAnalysis HeegaardFloer Set
  StatementNotions
open scoped Manifold ContDiff Polynomial

noncomputable section

namespace FurtherProofs.ContactClass

variable {X : BasedThreeManifold} {s : X.SpinClass} {n n' : FloerVertex X Flavour.hat s}

/-- **Moves that match generators** join matched sets, if on both sides every system of orientations
has one on the other side with the same signed counts. -/
theorem joinsWindows_of_haveSameHatCounts {ι : Type*} [Preorder ι]
    {T : ι → Set (n.diagram.spinGenerators s)} {T' : ι → Set (n'.diagram.spinGenerators s)}
    {h : n.diagram.Surface → n'.diagram.Surface}
    (e : n.diagram.spinGenerators s ≃ n'.diagram.spinGenerators s)
    (he : ∀ x y, Carries h x.1.1 y.1.1 ↔ y = e x)
    {R : n.diagram.Orientations → n'.diagram.Orientations → Prop}
    (h1 : ∀ o, ∃ o', R o o') (h2 : ∀ o', ∃ o, R o o')
    (hR : ∀ o o', R o o' → HaveSameHatCounts s h n.path n'.path o o')
    (hstep : ∀ o o' (F : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o'), R o o' →
      IsInducedBySignedRelation (Carries h) 1 o o' .hat n.path n'.path (n.diagram.spinGenerators s)
        (n'.diagram.spinGenerators s) F.toLinearMap → IsSignedStepMap n n' o o' F)
    (hT : Monotone T) (hT' : Monotone T')
    (hTT : ∀ i x y, Carries h x.1.1 y.1.1 → (x ∈ T i ↔ y ∈ T' i)) : JoinsWindows T T' := by
  constructor
  · intro o
    obtain ⟨o', ho⟩ := h1 o
    obtain ⟨F, hF, hres⟩ := (hR o o' ho).exists_equiv e he
    exact ⟨o', F, .single (hstep o o' F ho hF), hres hT hT' hTT⟩
  · intro o'
    obtain ⟨o, ho⟩ := h2 o'
    obtain ⟨F, hF, hres⟩ := (hR o o' ho).exists_equiv e he
    exact ⟨o, F.symm, .single (.symm F (hstep o o' F ho hF)),
      (hres hT hT' hTT).symm⟩

/-- Tuples that correspond have points in sets that correspond at the crossings. -/
theorem mem_meeting_iff_of_forall {κ : Type*} {D D' : AnalyticDiagram X.orientation}
    {h : D.Surface → D'.Surface} {W W' : κ → Set X.carrier}
    (hW : ∀ i k p, p ∈ range (D.lower i) ∩ range (D.upper k) →
      ∀ j, D'.inclusion (h p) ∈ W' j ↔ D.inclusion p ∈ W j) {x : D.Generator} {y : D'.Generator}
    (hxy : Carries h x.1 y.1) : y ∈ meeting D' W' ↔ x ∈ meeting D W := by
  obtain ⟨p, σ, hp, hy⟩ := hxy
  have hmem : ∀ i j, D'.inclusion (h (p i)) ∈ W' j ↔ D.inclusion (p i) ∈ W j := fun i => by
    obtain ⟨⟨q, hq, hqx⟩, q', hq', hqx'⟩ := x.2
    have hi : p i ∈ SymmetricProductSpace.points (SymmetricProductSpace.mk p) :=
      SymmetricProductSpace.mem_points_mk.2 ⟨i, rfl⟩
    obtain ⟨k, hk⟩ := SymmetricProductSpace.mem_points_mk.1 ((hp.trans hqx.symm) ▸ hi)
    obtain ⟨l, hl⟩ := SymmetricProductSpace.mem_points_mk.1 ((hp.trans hqx'.symm) ▸ hi)
    exact hW k l (p i) ⟨hk ▸ hq k, hl ▸ hq' l⟩
  refine forall_congr' fun j => ?_
  rw [← hp, ← hy]
  simp only [SymmetricProductSpace.mem_points_mk]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, hi⟩
    exact ⟨_, ⟨σ i, rfl⟩, (hmem (σ i) j).1 hi⟩
  · rintro ⟨_, ⟨i, rfl⟩, hi⟩
    refine ⟨_, ⟨σ.symm i, rfl⟩, ?_⟩
    simpa using (hmem i j).2 hi

/-- **Images**: a diffeomorphism that is isotopic to the identity joins the generators with points
in given sets to those of the image with points in sets that correspond at the crossings. -/
theorem joinsWindows_of_isImage {κ : Type*} {d : BasedDiffeomorphism X X} (hd : d.IsIsotopicToId)
    (h : n.IsImage d n') {W W' : κ → Set X.carrier}
    (hW : ∀ i k p, p ∈ range (n.diagram.lower i) ∩ range (n.diagram.upper k) →
      ∀ j, d (n.diagram.inclusion p) ∈ W' j ↔ n.diagram.inclusion p ∈ W j) :
    JoinsWindows (windows W n) (windows W' n') := by
  obtain ⟨σ, ht⟩ := h
  obtain ⟨e, he⟩ := exists_equiv_spinGenerators (pushesForward_self hd s) ht.1 ht.2.1
  obtain ⟨Φ, hΦ, h1, h2⟩ := exists_isImageOrientation_of_isTransport ht n.mem_generic.1
    n'.mem_generic.1 (n.diagram.spinGenerators s)
  refine joinsWindows_of_haveSameHatCounts e (fun x y => ⟨fun hxy => ?_, ?_⟩) h1 h2
    (fun o o' ho => ho.2) (fun o o' G ho hG => .diffeomorphism d hd σ ht Φ hΦ ho.1 G hG)
    (monotone_windows W n) (monotone_windows W' n') fun J x y hxy => ?_
  · exact Subtype.ext (Subtype.ext (hxy.unique (he x)))
  · rintro rfl
    exact he x
  · refine (mem_meeting_iff_of_forall (fun i k p hp j => ?_) hxy).symm
    rw [← hW i k p hp j]
    exact (congrArg (· ∈ W' _) (congrFun ht.1.2.2.2.1 p)).to_iff

end FurtherProofs.ContactClass

end
