/-
The groups of a foam lasagna algebra vanish where Khovanov cohomology does.
-/
import Canon.Braid.FramedAlexander.Proofs
import Canon.FoamCategories.Ball.Proofs.MovieMaps
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Rest.RoundedClosure
import Canon.FoamCategories.Lasagna.LasagnaAlgebra
import Canon.Lemmas.FloerLinks.Core.PictureAlgebra
import Canon.Lemmas.FloerLinks.MovieDegree.Movie
import Canon.Lemmas.FloerLinks.Picture.Existence
import Canon.Lemmas.Khovanov.Torsion.LinkTorsion
import Canon.Lemmas.KhovanovRozansky.LinkHomologyDiagrams
import Canon.Lemmas.Lasagna.SphereSquare.SupportBound.PlaneRecord
import Canon.Lemmas.Lasagna.SphereSquare.SupportBound.Transport
import Canon.Lemmas.FurtherNotions.FoamAlgebra.FieldExtension
import Canon.Lemmas.FurtherProofs.LasagnaAlgebra.DrawnWrithe
import Canon.LinkPoly.FoamEvaluation.Homology.Proofs.Comparison

/-!
# The support bound for foam homology

The homology in two colours of a diagram is, over a field of characteristic zero, zero in the
bidegrees in which the Khovanov cohomology of the mirror image of the link is.  For a closed braid
this follows from the comparison with Khovanov–Rozansky homology on the drawn closure, and every
framed link of space is one.  So the groups of a lasagna algebra of foam homology are supported
where Khovanov cohomology allows it.

## Main results

* `FurtherNotions.FoamAlgebra.subsingleton_specialHomology_two`: vanishing for diagrams.
* `FurtherNotions.FoamAlgebra.subsingleton_space_of_khovanovCohomology`: the support bound.
-/

open scoped Manifold ContDiff DirectSum
open Metric Knot GlFoam FoamCat

noncomputable section

namespace FurtherNotions.FoamAlgebra

set_option maxSynthPendingDepth 3

variable {N : ℕ} {k : Type} {n : ℕ}

/-- Where the homology of one diagram of a link vanishes, so does that of every other one. -/
theorem subsingleton_specialHomology_of_pictures [CommRing k] (hN : 2 ≤ N)
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (P Q : LinkPicture L) {i j : ℤ}
    (h : Subsingleton (P.target.diagram.specialHomology N ℤ k i j)) :
    Subsingleton (Q.target.diagram.specialHomology N ℤ k i j) := by
  classical
  have hM := FloerLinks.TwoColours.hasOneMovieMap (k := k) hN
  refine subsingleton_of_forall_eq 0 fun v => ?_
  obtain ⟨x, hx⟩ := (FloerLinks.Ball.eval_bijective hM
    (FloerLinks.Ball.hasMovieDegree N k) Q).2 (KhR.of N k _ i j v)
  let y := DirectSum.component k (ℤ × ℤ) (fun r => ↥(LinkKhR.family N k L r)) (i, j) x
  have hQ : y.1 Q = v := by
    rw [← LinkKhR.component_eval, hx, KhR.proj_of_self]
  obtain ⟨f, hf, -⟩ := hM P.target Q.target (FloerLinks.Ball.between P Q)
  have h0 := y.2 P Q _ f hf (FloerLinks.Ball.isotopicB_stack_between P Q)
  rw [Subsingleton.elim (y.1 P) 0, map_zero, map_zero, hQ] at h0
  exact KhR.of_injective i j (h0.symm.trans (map_zero _).symm)

/-- The drawn closure of a braid word is a diagram of a link isotopic to the closed braid. -/
theorem exists_draws_closure {r : ℕ} {w : List (Fin (r - 1) × Bool)} {f : Fin n → Fin r}
    {C : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hC : Braid.IsClosedBraidFrom w f C) :
    ∃ (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)),
      Draws (BraidDrawing.diagram w) K h ∧ Nonempty (C.Isotopy K) := by
  obtain ⟨P, comp, lo, hi, hL, -⟩ := FloerLinks.Sweep.exists_closureLift hC
  obtain ⟨δ, hδ, hround⟩ := hL.exists_rounded zero_lt_one
  obtain ⟨K, h, -, hd, -⟩ := hround ⟨δ / 4, δ / 2, by positivity, by linarith⟩
    (half_lt_self hδ)
  exact ⟨K, h, hd, (FloerLinks.SphereLoops.exists_isotopy_of_draws hC hd).nonempty⟩

attribute [local instance 2000] chartedSpaceSelf in
/-- In two colours the foam homology of a diagram of the mirror image of a link vanishes where the
Khovanov homology of the link does, the quantum degree being reversed. -/
theorem subsingleton_specialHomology_two [Field k] [CharZero k] {r : ℕ}
    {w : List (Fin (r - 1) × Bool)} {f : Fin n → Fin r}
    {C L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hC : Braid.IsClosedBraidFrom w f C)
    (hL : C.IsotopicB L.mirror) (P : LinkPicture C) {i j : ℤ}
    (h : Subsingleton (L.khovanovCohomology i (-j))) :
    Subsingleton (P.target.diagram.specialHomology 2 ℤ k i j) := by
  obtain ⟨K, c, hd, ⟨g⟩⟩ := exists_draws_closure hC
  let Y : DrawnLink := ⟨BraidDrawing.diagram w, fun _ => rfl,
    FloerLinks.Sweep.crossingsApart_closure, n, K, c, hd⟩
  let Q : LinkPicture C := ⟨Y, g.track (Equiv.refl _) fun _ _ => rfl, C, K, g,
    g.isTrackOf_track _ _⟩
  refine subsingleton_specialHomology_of_pictures le_rfl Q P
    (subsingleton_specialHomology_of_rat (BraidDrawing.diagram w) 2 ?_)
  have hdiag : (Braid.closureDiagram w).IsDiagramOf (Braid.closureOrientation w) L.mirror :=
    (Braid.IsClosedBraid.isDiagramOf ⟨f, hC⟩).of_isotopic hL
  obtain ⟨e⟩ := (nonempty_specialHomology_equiv_linkHomology_of_invariance 2 one_le_two
    (fun h2 {_} L D D' P P' o o' hD hD' hP hP' hL hL' =>
      ((homotopyEquivalent_of_reidemeisterMove_proved 2 h2).2.2
        L D D' P P' o o' hD hD' hP hP' hL hL').1)
    L.mirror _ _ (BraidDrawing.diagram w) hdiag (fun _ => rfl)
      (BraidDrawing.diagram_isCodedBy w)).2 i j
  obtain ⟨D', o', hD'⟩ := Diagram.PD.exists_isDiagramOf_link L
  have hLL : L.mirror.mirror = L := Link.ext fun a t => by
    show mirrorMap (mirrorMap (L a t)) = L a t
    ext b
    fin_cases b <;> simp [mirrorMap_apply]
  obtain ⟨e'⟩ := KhovanovRozansky.nonempty_linkHomology_two_linearEquiv_rat_tensor hdiag
    (hLL.symm ▸ hD') i j
  obtain ⟨e''⟩ := KhovanovB.nonempty_khovanovCohomology_addEquiv L D' o' hD' i (-j)
  have := e''.symm.toEquiv.subsingleton
  exact (e.trans e').toEquiv.subsingleton

open Lasagna Lasagna.SphereSquare in
/-- **The support bound for foam homology.**  If `K` is shown by `Lf`, of framing number `w`, then
the part of bidegree `(h, q)` of `K` vanishes wherever `Kh^{h, -q+w}` of `Lf` does. -/
theorem subsingleton_space_of_khovanovCohomology [Field k] [CharZero k] {A : Theory.{0} k 2}
    (hA : IsFoamKhRAlgebra A) {K : SphereLink} {Lf : FramedLink (EuclideanSpace ℝ (Fin 3)) n}
    (hK : IsShownBy K Lf) {w : ℤ} (hw : HasFramingNumber Lf w) {h q : ℤ}
    (hKh : Subsingleton (Lf.toLink.khovanovCohomology h (-q + w))) :
    Subsingleton (A.space K (h, q)) := by
  obtain ⟨r, β, wd, U, -, ⟨f, hf⟩, hb, hiso⟩ :=
    Braid.exists_isBlackboardClosure_proved (Lf.mapEquiv mirrorMap)
  obtain ⟨D, c, hD, hD', hdraw⟩ := FloerLinks.Picture.exists_drawnLink_of_isProjectionOf
    hf.isProjectionOf_planeDiagram
  let X : DrawnLink := ⟨D, hD, hD', n, U.toLink, c, hdraw⟩
  obtain ⟨K₁, hK₁⟩ := exists_isSphereImage U
  have hv : IsVerticalLink K₁ X.link := by
    refine ⟨?_, ?_⟩
    · simp only [toSphere_velocity]
      exact hK₁.1
    · rw [hK₁.2]
      simp only [hb _ _]
      rfl
  obtain ⟨g, K₀, hg, hgK, ht, hfr⟩ := hK
  have hK₀ : IsSphereImage K₀ (Lf.mapEquiv mirrorMap) := by
    refine ⟨?_, hfr⟩
    simp only [toSphere_velocity] at ht
    exact ht
  obtain ⟨g', hg', hgK'⟩ := hK₀.exists_preserves_isMappedTo hK₁ hiso.symm
  obtain ⟨e, -⟩ := hA
  have hP := hf.isProjectionOf_planeDiagram
  have hwr : ∑ c, X.diagram.crossingSign c = -w := by
    rw [← FurtherProofs.LasagnaAlgebra.writhe_eq_sum_crossingSign X.draws hP]
    obtain ⟨ε, h₁, h₂, h₃⟩ := (hw.and (hiso.eventually_sum_linkingIntegral_pushoff_eq.and
      hP.eventually_sum_linkingIntegral_add_vertical)).exists
    have hm : ∀ i j, linkingIntegral ((Lf.mapEquiv mirrorMap).toFun i)
        ((Lf.mapEquiv mirrorMap).pushoff j ε) =
        -linkingIntegral (Lf.toFun i) (Lf.pushoff j ε) := fun i j => by
      rw [← linkingIntegral_mirror]
      refine congrArg _ (funext fun t => ?_)
      show mirrorMap (Lf.toFun j t) + ε • mirrorMap (Lf.framing j t) = mirrorMap (Lf.pushoff j ε t)
      rw [← map_smul, ← map_add]
      rfl
    have hu : ∀ j, U.pushoff j ε = fun t => U.toLink j t + ε • Diagram.vertical := fun j =>
      funext fun t => congrArg (fun v => U.toFun j t + ε • v) (hb j t)
    simp only [hm, hu, Finset.sum_neg_distrib] at h₂
    rw [h₁] at h₂
    have h₄ := h₃.symm.trans (h₂.trans (mul_neg _ _).symm)
    exact_mod_cast mul_left_cancel₀ (by positivity : (4 * Real.pi : ℝ) ≠ 0) h₄
  have hX : Subsingleton (X.diagram.specialHomology 2 ℤ k h (q - w)) :=
    subsingleton_specialHomology_two hf hiso.toLink
      ⟨X, LinkCobordism.cylinder U.toLink, U.toLink, U.toLink, Link.Isotopy.refl _,
        Lasagna.GlTwo.isTrackOf_cylinder _⟩ (by rwa [neg_sub, sub_eq_neg_add])
  have : Subsingleton (KhR.part 2 k X.diagram (framedDegree 2 X (h, q))) := by
    have hd : framedDegree 2 X (h, q) = (h, q - w) := by
      simp [framedDegree, hwr, sub_eq_add_neg]
    rw [hd]
    refine subsingleton_of_forall_eq 0 ?_
    rintro ⟨_, v, rfl⟩
    exact Subtype.ext ((congrArg (KhR.of 2 k X.diagram h (q - w)) (hX.elim v 0)).trans (map_zero _))
  exact ((A.transport g hg K K₀ hgK (h, q)).trans ((A.transport g' hg' K₀ K₁ hgK' (h, q)).trans
    (e X K₁ hv (h, q)))).toEquiv.subsingleton

end FurtherNotions.FoamAlgebra

end
