/-
Isotopies of Euclidean 3-space with compact support, carried to the 3-sphere.
-/
import Canon.Knot.Ambient
import Canon.Knot.Stereographic
import Canon.Lemmas.Knot.AmbientIsotopic
import Canon.Lemmas.Knot.SphereBridge

/-!
# Isotopies with compact support extend to the 3-sphere

The 3-sphere is the one-point compactification of Euclidean 3-space, through the inverse
stereographic projection `Knot.stereoInv`.  A continuous family of homeomorphisms of `ℝ³` that
starts at the identity and moves no point outside a ball extends, by the identity at the pole,
to a continuous family of homeomorphisms of the sphere.

* `Knot.eq_spherePole_or_exists_stereoInv`: the 3-sphere is the image of `ℝ³` and the pole.
* `Knot.continuous_of_forall_stereoInv_eq`: the extensions to the 3-sphere of a jointly continuous
  family of maps of `ℝ³` which move no point outside a ball are jointly continuous.
* `Knot.ambientIsotopic_stereoInv_image_of_family`: a subset of `ℝ³` and its image under the end
  of such a family have ambient isotopic images in the 3-sphere.
-/

namespace Knot

open Metric Topology

/-- Every point of the 3-sphere is the pole or a value of the inverse stereographic
projection. -/
theorem eq_spherePole_or_exists_stereoInv (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    y = spherePole ∨ ∃ x, stereoInv x = y := by
  by_cases hy : y = spherePole
  · exact Or.inl hy
  · have h : y ∈ Set.range stereoInv := by
      rw [range_stereoInv_eq_compl_pole]
      exact hy
    exact Or.inr h

/-- Let `f t` be a jointly continuous family of maps of `ℝ³`, none of which moves a point of
norm at least `R`, and let the maps `ψ t` of the 3-sphere fix the pole and act as `f t` on the
image of the inverse stereographic projection.  Then the family `ψ t` is jointly continuous. -/
theorem continuous_of_forall_stereoInv_eq {T : Type*} [TopologicalSpace T]
    {f : T → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hc : Continuous fun q : T × EuclideanSpace ℝ (Fin 3) => f q.1 q.2) {R : ℝ}
    (hR : ∀ t x, R ≤ ‖x‖ → f t x = x)
    {ψ : T → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hψ : ∀ t x, ψ t (stereoInv x) = stereoInv (f t x))
    (hpole : ∀ t, ψ t spherePole = spherePole) :
    Continuous fun p : T × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => ψ p.1 p.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, y₀⟩
  rcases eq_spherePole_or_exists_stereoInv y₀ with rfl | ⟨x₀, rfl⟩
  · -- near the pole every `ψ t` is the identity
    have hW : IsOpen (stereoInv '' closedBall (0 : EuclideanSpace ℝ (Fin 3)) R)ᶜ :=
      ((isCompact_closedBall _ _).image continuous_stereoInv).isClosed.isOpen_compl
    have hpoleW : spherePole ∈ (stereoInv '' closedBall (0 : EuclideanSpace ℝ (Fin 3)) R)ᶜ := by
      rintro ⟨x, -, hx⟩
      have h1 : spherePole ∈ Set.range stereoInv := ⟨x, hx⟩
      rw [range_stereoInv_eq_compl_pole] at h1
      exact h1 rfl
    have hmem : (Set.univ : Set T) ×ˢ (stereoInv '' closedBall (0 : EuclideanSpace ℝ (Fin 3)) R)ᶜ ∈
        𝓝 (t₀, spherePole) :=
      prod_mem_nhds Filter.univ_mem (hW.mem_nhds hpoleW)
    refine (continuous_snd.continuousAt (x := (t₀, spherePole))).congr ?_
    filter_upwards [hmem] with p hp
    obtain ⟨t, y⟩ := p
    rcases eq_spherePole_or_exists_stereoInv y with rfl | ⟨x, rfl⟩
    · exact (hpole t).symm
    · have hx : R ≤ ‖x‖ := by
        by_contra hlt
        exact hp.2 ⟨x, mem_closedBall_zero_iff.2 (not_le.1 hlt).le, rfl⟩
      show stereoInv x = ψ t (stereoInv x)
      rw [hψ, hR t x hx]
  · -- away from the pole the family is read in `ℝ³`
    have he : IsOpenEmbedding fun q : T × EuclideanSpace ℝ (Fin 3) => (q.1, stereoInv q.2) :=
      IsOpenEmbedding.id.prodMap isOpenEmbedding_stereoInv
    have hcomp : Continuous ((fun p : T × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => ψ p.1 p.2) ∘
        fun q : T × EuclideanSpace ℝ (Fin 3) => (q.1, stereoInv q.2)) := by
      have h1 : ((fun p : T × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => ψ p.1 p.2) ∘
          fun q : T × EuclideanSpace ℝ (Fin 3) => (q.1, stereoInv q.2)) =
          fun q : T × EuclideanSpace ℝ (Fin 3) => stereoInv (f q.1 q.2) := by
        funext q
        exact hψ q.1 q.2
      rw [h1]
      exact continuous_stereoInv.comp hc
    exact (he.continuousAt_iff (x := (t₀, x₀))).1 hcomp.continuousAt

/-- Let `h t`, `0 ≤ t ≤ 1`, be a jointly continuous family of homeomorphisms of `ℝ³` with
`h 0` the identity, none of which moves a point of norm at least `R`.  Then for every subset
`K` of `ℝ³` the images of `K` and of `h 1 '' K` under the inverse stereographic projection are
ambient isotopic in the 3-sphere. -/
theorem ambientIsotopic_stereoInv_image_of_family
    (h : unitInterval → EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3))
    (hc : Continuous fun q : unitInterval × EuclideanSpace ℝ (Fin 3) => h q.1 q.2)
    (h0 : h 0 = Homeomorph.refl _) (R : ℝ) (hR : ∀ t x, R ≤ ‖x‖ → h t x = x)
    (K : Set (EuclideanSpace ℝ (Fin 3))) :
    AmbientIsotopic (stereoInv '' K) (stereoInv '' (h 1 '' K)) := by
  choose ψ hψ hpole using fun t => exists_homeomorph_sphere_stereoInv (h t)
  have hψ0 : ψ 0 = Homeomorph.refl _ := by
    ext1 y
    rcases eq_spherePole_or_exists_stereoInv y with rfl | ⟨x, rfl⟩
    · exact hpole 0
    · rw [hψ, h0]
      rfl
  have key := AmbientIsotopic.of_family ψ
    (continuous_of_forall_stereoInv_eq (f := fun t => h t) hc hR (ψ := fun t => ψ t) hψ hpole)
    hψ0 (stereoInv '' K)
  have himg : ψ 1 '' (stereoInv '' K) = stereoInv '' (h 1 '' K) := by
    rw [Set.image_image, Set.image_image]
    exact Set.image_congr fun x _ => hψ 1 x
  rw [himg] at key
  exact key

end Knot
