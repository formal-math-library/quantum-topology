/-
Framed links of the sphere as tubed links of space.
-/
import Canon.FoamCategories.Kirby.ColouredHomology
import Canon.Lemmas.Kirby.TubeTrace
import Canon.Lemmas.Knot.Longitude
import Canon.Lemmas.Knot.MeridianPair
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Knot.SphereFramingLinking
import Canon.Lemmas.Knot.TubeExistence
import Canon.Lemmas.Knot.TubeTransfer
import Canon.Lemmas.Knot.TubeTwist

/-!
# Presenting framed links of the sphere

Every framed link of the 3-sphere is presented by a tubed link of space with the linking numbers
of the framing.

## Main results

* `Knot.Tube.exists_linkingNumber_corePair_eq`: tubes in space with prescribed framings.
* `FoamCat.KirbyColour.exists_tube_framing`: the presentation that coloured homology uses.
-/

open scoped Manifold ContDiff
open Metric Set

noncomputable section

namespace Knot.Tube

variable {n : ℕ}

/-- Every link of space has a tube whose parallels link their components prescribed numbers of
times. -/
theorem exists_linkingNumber_corePair_eq (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (f : Fin n → ℤ) :
    ∃ T : Tube L, ∀ i, (T.corePair i).linkingNumber 0 1 = f i := by
  obtain ⟨T⟩ := Tube.nonempty L
  have hh : ∀ i, ∃ a : ℤ, T.toSphere.HasFraming i a := fun i =>
    (T.toSphere.exists_hasFraming_natAbs_eq i).imp fun a h => h.1
  choose a ha using hh
  have key : ∀ (c : Fin n → ℤ) (i : Fin n), ((T.twist c).corePair i).linkingNumber 0 1 =
      (T.toSphere.meridianPair i).sphereLinkingNumber 0 1 * (a i + c i) := by
    intro c i
    obtain ⟨ε, -, -, hm, hε⟩ := (T.toSphere.twist c).exists_sign_frameDet_sphereLinkingNumber i
    have hpair : (T.toSphere.twist c).meridianPair i = T.toSphere.meridianPair i := by
      refine Link.ext fun j s => ?_
      show (if j = 0 then _ else _ : ℝ → _) s = (if j = 0 then _ else _ : ℝ → _) s
      split_ifs
      · rfl
      · exact T.toSphere.twist_apply_zero c i _
    rw [← hpair, hm]
    have h1 := (hε _ _ (fun _ => rfl) (fun _ => rfl) (a i + c i)).1
      ((T.toSphere.hasFraming_twist_iff c i (a i)).2 (ha i))
    rw [← Link.sphereLinkingNumber_toSphere]
    refine Eq.trans (congrArg (fun K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2 =>
      K.sphereLinkingNumber 0 1) (Link.ext fun j s => ?_)) h1
    rfl
  have hs : ∀ i, (T.toSphere.meridianPair i).sphereLinkingNumber 0 1 = 1 ∨
      (T.toSphere.meridianPair i).sphereLinkingNumber 0 1 = -1 := fun i => by
    obtain ⟨ε, hε, -, hm, -⟩ := T.toSphere.exists_sign_frameDet_sphereLinkingNumber i
    rw [hm]
    exact hε
  refine ⟨T.twist fun i => (T.toSphere.meridianPair i).sphereLinkingNumber 0 1 * f i - a i,
    fun i => ?_⟩
  rw [key]
  rcases hs i with h | h <;> rw [h] <;> ring

end Knot.Tube

namespace FoamCat.KirbyColour

/-- Every framed link of the sphere is presented by a tubed link of space. -/
theorem exists_tube_framing {n : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    ∃ (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (T : Knot.Tube K),
      K.toSphere.IsotopicB L.toLink ∧ ∀ i, (T.corePair i).linkingNumber 0 1 = L.framing i := by
  obtain ⟨K, hK⟩ := L.toLink.exists_isotopic_toSphere
  obtain ⟨T, hT⟩ := Knot.Tube.exists_linkingNumber_corePair_eq K L.framing
  exact ⟨K, T, hK.symm, hT⟩

end FoamCat.KirbyColour

end
