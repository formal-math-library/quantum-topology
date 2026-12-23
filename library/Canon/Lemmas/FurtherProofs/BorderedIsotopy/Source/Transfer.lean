/-
The homeomorphisms of the sources of nearby twisted curves.
-/
import Canon.Lemmas.BorderedFloer.Strips.Source.Transfer
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Source.Lifts

/-!
# The homeomorphisms of the sources

Lifts of the deformed projection on a closed neighbourhood of the exceptional points that carry
the punctures at east infinity to those of late twisted curves give homeomorphisms of the sources
that carry the deformed projection to their projections, respect the punctures and the boundary, and
make their values converge.

## Main results

* `BorderedFloer.Isotopy.IsApproximationOn.exists_homeomorphs`.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer Metric StripCover DiscBranchedCover EuclideanHalfSpace

noncomputable section

namespace BorderedFloer.Isotopy

open Strips

/-- A point of a simple curve that is no centre of a deformation disc is simple for its completed
projection. -/
theorem IsSimpleCurve.isSimplePoint_of_ne_centres {k : ℕ} {Z : PointedMatchedCircle k}
    {H : TwistedSequence Z} {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] {J : H.StructureFamily} {x y : H.Generator}
    {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
    {v : X → ℂ} (h : IsSimpleCurve H.1 J x y ρs Pm Pp E u v) {ι κ : Type*}
    (D : DeformationData v ι κ) {q : X} (hq : ∀ i, q ≠ (D.disc i).symm 0) :
    IsSimplePoint (completion v Pm Pp) q := by
  have := h.source.2
  have := h.source.1
  by_cases hqb : q ∈ (𝓡∂ 2).boundary X
  · obtain ⟨-, -, -, hcirc⟩ := h.exists_fibre_count
    exact hcirc q (h.isStripMap.isDiscMap.norm_boundary q hqb)
  · exact D.isSimplePoint_of_ne_centre h.isStripMap hqb fun i hi h0 =>
      hq i (by rw [← h0, (D.disc i).left_inv hi])

namespace IsApproximationOn

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedSequence Z}
  {X : Type} [TopologicalSpace X] [cs : ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {Jn : ℕ → H.StructureFamily} {x y : H.Generator}
  {ρs ρs' : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ} {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {Xn : ℕ → Type} [∀ n, TopologicalSpace (Xn n)]
  [∀ n, ChartedSpace (EuclideanHalfSpace 2) (Xn n)]
  {Pmn Ppn En : ∀ n, Set (Xn n)} {un : ∀ n, Xn n → H.Surface} {vn : ∀ n, Xn n → ℂ}
  {ι κ : Type*} [Fintype ι] [Fintype κ] {D : DeformationData v ι κ} {b : ℕ → D.Parameter}

/-- **The homeomorphisms.**  The punctures at east infinity of the late curves may be the images
of any sets in the piece, which move with the index. -/
theorem exists_homeomorphs
    (hA : IsApproximationOn H (closedBall 0 1) J Jn x y ρs x y ρs' Pm Pp E u v w Pmn Ppn En un vn)
    (hb : Tendsto b atTop (𝓝 0)) {S K : Set X} (hK : IsClosed K) (hKS : ∀ q ∈ S, K ∈ 𝓝 q)
    (hcS : ∀ i, (D.disc i).symm 0 ∈ S)
    (hsep : ∀ q ∉ S, ∀ r, completion v Pm Pp r = completion v Pm Pp q → u r = u q → r = q)
    {Ψ : ∀ n, X → Xn n} (hΨ : IsLift Pm Pp u D b Pmn Ppn un vn K Ψ) {F : ℕ → Set X}
    (hΨE : ∀ᶠ n in atTop, F n ⊆ K ∧ Ψ n '' F n = En n) :
    ∃ Φ : ∀ n, X → Xn n,
      (∀ᶠ n in atTop, IsHomeomorph (Φ n) ∧ Φ n '' Pm = Pmn n ∧ Φ n '' Pp = Ppn n ∧
        Φ n '' F n = En n ∧
        (∀ r, Φ n r ∈ (𝓡∂ 2).boundary (Xn n) ↔ r ∈ (𝓡∂ 2).boundary X) ∧
        ∀ r ∉ Pm ∪ Pp, vn n (Φ n r) = D.deform (b n) r) ∧
      ∀ r, Tendsto (fun a : ℕ × X => un a.1 (Φ a.1 a.2)) (atTop ×ˢ 𝓝 r) (𝓝 (u r)) := by
  classical
  have := hA.borderedRiemannSurface
  have := hA.compactSpace
  have := fun n => (hA.curves n).source.1
  have := fun n => (hA.curves n).source.2
  have hv := hA.isStripMap
  have hvn := fun n => (hA.curves n).isStripMap
  have hcS' : ∀ i, ∀ q ∈ (D.disc i).source, D.disc i q = 0 → q ∈ S := fun i q hq h0 => by
    rw [← (D.disc i).left_inv hq, h0]
    exact hcS i
  have hsimple : ∀ q ∉ S, IsSimplePoint (completion v Pm Pp) q := fun q hq =>
    hA.curve.isSimplePoint_of_ne_centres D fun i h => hq (h ▸ hcS i)
  obtain ⟨Φ, hΦ, hlim⟩ := hA.exists_transfer hb hK hKS hsimple hsep hcS' hΨ.lifts hΨ.tendsto
  refine ⟨Φ, ?_, hlim⟩
  filter_upwards [hΦ, hΨE, hb.eventually (D.eventually_over hv)] with n ⟨hhom, heq, hcomm⟩
    ⟨hFK, hE⟩ hover
  have hr := fun r => hover (Xn n) _ _ _ (hvn n) _ r (hcomm r)
  have himg : ∀ {A : Set X} {B : Set (Xn n)}, (∀ r, Φ n r ∈ B ↔ r ∈ A) → Φ n '' A = B :=
    fun {A B} h => by
      rw [show A = Φ n ⁻¹' B from ext fun r => (h r).symm, image_preimage_eq B hhom.surjective]
  refine ⟨hhom, himg fun r => (hr r).1, himg fun r => (hr r).2.1, ?_, fun r => (hr r).2.2.2,
    fun r h => ((hr r).2.2.1 h).2⟩
  rw [← hE]
  exact image_congr fun q hq => heq (hFK hq)

end IsApproximationOn

end BorderedFloer.Isotopy
