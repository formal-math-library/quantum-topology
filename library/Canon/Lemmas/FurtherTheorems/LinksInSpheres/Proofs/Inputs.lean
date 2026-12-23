/-
What a link homology of 3-spheres needs of the gl_N homology of links in space.
-/
import Canon.FoamCategories.SweepAround.Proofs.OnePigment.Assembly
import Canon.FoamCategories.SweepAround.Proofs.OnePigment.MoveEvents
import Canon.Lemmas.FloerLinks.Ball.ChartClauses
import Canon.Lemmas.FloerLinks.Ball.ChartLoop.Independence
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.CobordismMap
import Canon.Lemmas.FurtherProofs.LasagnaAlgebra.Proofs.LinkMaps

/-!
# The inputs of a link homology of 3-spheres

The maps of link cobordisms in space exist for every number of colours and every ring of
coefficients.  They do not see the point at infinity and forget full turns, so they do not depend
on the path between two charts.

## Main results

* `FurtherTheorems.LinksInSpheres.hasOneMovieMap`: every cobordism of links has one map.
* `FurtherTheorems.LinksInSpheres.sphereBlind`: the maps do not see the point at infinity.
* `FurtherTheorems.LinksInSpheres.hasSphereInputs`: the inputs.
-/

open CategoryTheory FloerLinks FloerLinks.Ball FoamCat Knot
open AlgebraicTopology (eulerCharacteristic)
open FurtherNotions.CobordismSign (sign)
open scoped ContDiff Manifold

noncomputable section

namespace FurtherTheorems.LinksInSpheres

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {k : Type} [CommRing k]

/-- With one colour every cobordism of links has one map. -/
theorem hasOneMovieMap_one : HasOneMovieMap 1 k :=
  OnePigment.hasOneMovieMap OnePigment.hasEventValues (OnePigment.hasMovieMaps
    (ThirdMove.exists_triangleModel_of_localMaps (ThirdMove.hasLocalMaps_side 1).1))

/-- With one colour the map of a cobordism depends only on its ends and its Euler
characteristic. -/
theorem isKhRMap_one_of_eulerCharacteristic_eq {a b : ℕ}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) a} {L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) b}
    {S S' : LinkCobordism L L'}
    (h : eulerCharacteristic S.surface = eulerCharacteristic S'.surface)
    {g : LinkKhR 1 k L →ₗ[k] LinkKhR 1 k L'} (hg : IsKhRMap 1 k S g) : IsKhRMap 1 k S' g := by
  intro x P Q S₁ f hf h₁
  obtain ⟨f', hf', -⟩ := hasOneMovieMap_one (k := k) P.target Q.target (conj P S Q)
  have hχ : eulerCharacteristic S₁.surface = eulerCharacteristic (conj P S Q).surface := by
    rw [LinkCobordism.eulerCharacteristic_congr (cancel_picture_track P
      (isotopicB_trans h₁ (isotopicB_stack_conj P S' Q).symm)), eulerCharacteristic_conj, ← h,
      eulerCharacteristic_conj P S Q]
  have e := OnePigment.hasSphereValue_of_isMovieMap OnePigment.hasEventValues hf
  rw [sign, hχ] at e
  rw [smul_left_cancel _
    (e.unique (OnePigment.hasSphereValue_of_isMovieMap OnePigment.hasEventValues hf'))]
  exact hg x P Q _ f' hf' (isotopicB_stack_conj P S Q)

/-- With one colour the maps do not see the point at infinity. -/
theorem sphereBlind_one (hM : HasLinkMaps 1 k) (n : ℕ) :
    Lasagna.SphereBlind (linkFunctor hM n) := fun f g _ => by
  have hf := f.isTrackOf_track (Equiv.refl _) fun _ _ => rfl
  have hg := g.isTrackOf_track (Equiv.refl _) fun _ _ => rfl
  refine ModuleCat.hom_ext ((hM.existsUnique _).unique (isKhRMap_one_of_eulerCharacteristic_eq ?_
    (isKhRMap_linkFunctor_map hM f hf)) (isKhRMap_linkFunctor_map hM g hg))
  rw [Lasagna.GlTwo.eulerCharacteristic_track hf, Lasagna.GlTwo.eulerCharacteristic_track hg]

/-- Every cobordism of links has one map. -/
theorem hasOneMovieMap {N : ℕ} (hN : 1 ≤ N) : HasOneMovieMap N k := by
  obtain rfl | h := hN.eq_or_lt
  exacts [hasOneMovieMap_one, TwoColours.hasOneMovieMap h]

/-- The maps do not see the point at infinity. -/
theorem sphereBlind {N : ℕ} (hN : 1 ≤ N) (hM : HasLinkMaps N k) (n : ℕ) :
    Lasagna.SphereBlind (linkFunctor hM n) := by
  obtain rfl | h := hN.eq_or_lt
  exacts [sphereBlind_one hM n, FurtherProofs.LasagnaAlgebra.sphereBlind h hM n]

/-- **The inputs of a link homology of 3-spheres**, for every number of colours and every ring of
coefficients. -/
theorem hasSphereInputs {N : ℕ} (hN : 1 ≤ N) : HasSphereInputs N k := by
  have hM : HasLinkMaps N k :=
    hasLinkMaps (fun _ L => Picture.nonempty_linkPicture L) (hasOneMovieMap hN) (hasMovieDegree N k)
  have hT := forgetsTurns_linkFunctor (hasOneMovieMap hN) hM
  exact ⟨hM, hasChartPaths, isPathIndependent_of_blind hM (sphereBlind hN hM) hT,
    sphereBlind hN hM, hT⟩

end FurtherTheorems.LinksInSpheres

end
