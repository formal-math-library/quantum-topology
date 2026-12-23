/-
Closed diagrams: isotopy, connectedness, and the unknots that are not closed.
-/
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.HandleCalculus.KirbyDiagram.Basic
import Canon.Lemmas.HandleCalculus.KirbyDiagram.BoundaryModel
import Canon.Lemmas.HandleCalculus.KirbyDiagram.HollowSphereLoop
import Canon.Lemmas.HandleCalculus.KirbyDiagram.IsotopyClosed
import Canon.Lemmas.HandleCalculus.KirbyDiagram.PresentedBoundary
import Canon.Lemmas.Kirby.DottedBasic
import Canon.Lemmas.Kirby.DottedConnected
import Canon.Lemmas.Kirby.DottedSphere
import Canon.Lemmas.Kirby.SurgeryExistence
import Canon.Lemmas.Kirby.SurgeryLensSpace
import Canon.Lemmas.Manifold3.LensSpace.Covering
import Canon.Lemmas.Trisection.TorusDiagram
import Canon.Manifold.OrientedDiffeomorphic
import Canon.Manifold3.LensSpace

/-!
# Closed diagrams and what they present

* `HandleCalculus.KirbyDiagram.Presents.of_oriented_diffeomorphic`: what is diffeomorphic to a
  presented manifold, orientations matching, is presented too.
* `HandleCalculus.KirbyDiagram.not_isClosed_unknot`,
  `HandleCalculus.KirbyDiagram.not_presents_unknot_of_boundaryless`: for `2 ≤ |f|` the unknot with
  framing `f` is not closed and presents no manifold without boundary, its boundary being a lens
  space.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace HandleCalculus.KirbyDiagram

variable {D D' : KirbyDiagram} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W]
  [ChartedSpace H W] [IsManifold I 1 W] {o : Manifold.Orientation I W}

/-- A diagram presents what is diffeomorphic to what it presents, orientations matching. -/
theorem Presents.of_oriented_diffeomorphic {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {W' : Type*}
    [TopologicalSpace W'] [ChartedSpace H' W'] [IsManifold I' ∞ W']
    {o' : Manifold.Orientation I' W'} [IsManifold I ∞ W] (h : D.Presents W o)
    (hd : o.Diffeomorphic o') : D.Presents W' o' :=
  let ⟨D₁, hi, hD₁⟩ := h
  ⟨D₁, hi, hD₁.of_diffeomorphic hd⟩

/-- A space that is homeomorphic to a result of surgery on the unknot with a framing `f`,
`2 ≤ |f|`, has at every point a fundamental group with `|f|` elements, at least two. -/
theorem card_fundamentalGroup_of_isSurgery_greatCircle {f : ℤ} (hf : 2 ≤ |f|) {E₁ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
    {J : ModelWithCorners ℝ E₁ H₁} {M : Type*} [TopologicalSpace M] [ChartedSpace H₁ M]
    [IsManifold J 1 M] {oM : Manifold.Orientation J M}
    (hM : Kirby.IsSurgery (⟨Knot.SphereTube.greatCircle, fun _ => f⟩ :
      Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) M oM)
    {X : Type*} [TopologicalSpace X] (e : M ≃ₜ X) (x : X) :
    Nat.card (FundamentalGroup X x) = f.natAbs ∧ 2 ≤ f.natAbs := by
  have hp : 2 ≤ f.natAbs := by
    rw [Int.abs_eq_natAbs] at hf
    omega
  obtain ⟨e₀⟩ := Kirby.IsSurgery.nonempty_homeomorph_lensSpace_natAbs (by omega) hM
  obtain ⟨P, rfl⟩ := (e₀.trans e).surjective x
  refine ⟨?_, hp⟩
  refine (Nat.card_congr
    (FundamentalGroup.mulEquivOfHomotopyEquiv (e₀.trans e).toHomotopyEquiv P).toEquiv).symm.trans ?_
  exact Manifold3.ComplexSphere.card_fundamentalGroup_of_cyclic
    (f := Manifold3.LensSpace.mk f.natAbs 1) isQuotientMap_quotient_mk'
    (Circle.isPrimitiveRoot_exp_two_pi_div _ (by omega)) (by omega) isCoprime_one_right
    (fun _ _ => Quotient.eq (r := Manifold3.lensSetoid f.natAbs 1)) P

/-- Such a result of surgery is no connected sum of copies of `S¹ × S²`. -/
theorem isEmpty_homeomorph_frontier_model {f : ℤ} (hf : 2 ≤ |f|) {E₁ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
    {J : ModelWithCorners ℝ E₁ H₁} {M : Type*} [TopologicalSpace M] [ChartedSpace H₁ M]
    [IsManifold J 1 M] {oM : Manifold.Orientation J M}
    (hM : Kirby.IsSurgery (⟨Knot.SphereTube.greatCircle, fun _ => f⟩ :
      Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) M oM) (k : ℕ) :
    IsEmpty (M ≃ₜ frontier (Trisection.model k)) := by
  refine ⟨fun e => ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
    let e' := e.trans (Homeomorph.setCongr Trisection.TorusDiagram.frontier_model_zero)
    obtain ⟨h1, h2⟩ := card_fundamentalGroup_of_isSurgery_greatCircle hf hM e'
      ⟨EuclideanSpace.single 0 1, by simp⟩
    rw [Nat.card_unique] at h1
    omega
  · obtain ⟨x, _⟩ := Model.infinite_fundamentalGroup_frontier hk
    obtain ⟨h1, h2⟩ := card_fundamentalGroup_of_isSurgery_greatCircle hf hM e x
    rw [Nat.card_eq_zero_of_infinite] at h1
    omega

/-- For `2 ≤ |f|` the unknot with framing `f` is not closed. -/
theorem not_isClosed_unknot {f : ℤ} (hf : 2 ≤ |f|) :
    ¬ (ofUndotted ⟨Knot.SphereTube.greatCircle, fun _ => f⟩).IsClosed := by
  rintro ⟨X, ⟨D, ⟨e, δ, hiso, hfr, hdot⟩, hD⟩, k, ⟨eB⟩⟩
  have hne : ((𝓡∂ 4).boundary X.carrier).Nonempty := by
    obtain ⟨x, hx⟩ := (Model.isPathConnected_frontier k).nonempty
    exact ⟨_, (eB.symm ⟨x, hx⟩).2⟩
  obtain ⟨M, _, _, _, oM, -, hM⟩ := Kirby.exists_isSurgery_of_intFramedLink
    (⟨Knot.SphereTube.greatCircle, fun _ => f⟩ :
      Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
  obtain ⟨eM⟩ := nonempty_homeomorph_boundary_of_isSurgery (L' := D.link) ⟨e, δ, hiso, hfr⟩
    (Set.eq_empty_of_forall_notMem fun j hj => ((hdot j).1 hj).elim) hD hne hM
  exact (isEmpty_homeomorph_frontier_model hf hM k).false (eM.trans eB)

/-- For `2 ≤ |f|` the unknot with framing `f` presents no manifold without boundary: a closing
piece would have a lens space as boundary. -/
theorem not_presents_unknot_of_boundaryless {f : ℤ} (hf : 2 ≤ |f|) [BoundarylessManifold I W] :
    ¬ (ofUndotted ⟨Knot.SphereTube.greatCircle, fun _ => f⟩).Presents W o := by
  rintro ⟨D, ⟨e, δ, hiso, hfr, hdot⟩, h⟩
  have hd : D.dotted = ∅ := Set.eq_empty_of_forall_notMem fun j hj => ((hdot j).1 hj).elim
  obtain ⟨M, _, _, _, oM, -, hM⟩ := Kirby.exists_isSurgery_of_intFramedLink
    (⟨Knot.SphereTube.greatCircle, fun _ => f⟩ :
      Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
  obtain ⟨-, T, c, ε, m, g, -, hg, -, hlk, φ, ψ₀, η, hφ, -, -, -, -, -, -, hend⟩ := h
  obtain ⟨eX⟩ := nonempty_homeomorph_hollowBoundary_of_isSurgery (L' := D.link)
    ⟨e, δ, hiso, hfr⟩ hd T c ε g hg hlk hM
  rcases hend with ⟨-, hb, -⟩ | ⟨-, S', ε', ψ, hS', hψ, -, hin₁, hin₂, -⟩
  · obtain ⟨e₀⟩ := Kirby.IsSurgery.nonempty_homeomorph_lensSpace_natAbs
      (fun h0 : f = 0 => by simp [h0] at hf) hM
    let z : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hb
    exact (Set.image_eq_empty.1 hb.symm).subset (eX (e₀ (Manifold3.LensSpace.mk _ 1 z))).2
  let Y : Set (Kirby.hollowBall S' ε') :=
    {p | (p : EuclideanSpace ℝ (Fin 4)) ∈ Kirby.hollowSphere S' ε'}
  have hY : Subtype.val '' Y = Kirby.hollowSphere S' ε' := by
    show Subtype.val '' (Subtype.val ⁻¹' Kirby.hollowSphere S' ε') = _
    rw [Subtype.image_preimage_coe]
    exact Set.inter_eq_right.2 fun p hp => hp.1
  let eS : M ≃ₜ Kirby.hollowSphere S' ε' :=
    eX.trans ((hφ.isEmbedding.homeomorphImage _).trans ((Homeomorph.setCongr
      (hin₁.symm.trans hin₂)).trans (((hψ.isEmbedding.homeomorphImage Y).symm).trans
        ((Topology.IsEmbedding.subtypeVal.homeomorphImage Y).trans (Homeomorph.setCongr hY)))))
  rcases S'.eq_empty_or_nonempty with rfl | hne
  · have := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
    obtain ⟨h1, h2⟩ := card_fundamentalGroup_of_isSurgery_greatCircle hf hM
      (eS.trans (Homeomorph.setCongr (Kirby.DottedSphere.hollowSphere_empty ε')))
      ⟨EuclideanSpace.single 0 1, by simp⟩
    rw [Nat.card_unique] at h1
    omega
  · obtain ⟨x, _⟩ := exists_infinite_fundamentalGroup_hollowSphere hS' hne
    obtain ⟨h1, h2⟩ := card_fundamentalGroup_of_isSurgery_greatCircle hf hM eS x
    rw [Nat.card_eq_zero_of_infinite] at h1
    omega

end HandleCalculus.KirbyDiagram

end
