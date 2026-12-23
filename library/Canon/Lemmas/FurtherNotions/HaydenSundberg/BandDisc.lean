/-
The discs of the band moves are properly embedded discs bounded by the knot.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.SurfaceType
import Canon.Lemmas.Knot.CarrierComponents
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.FurtherNotions.HaydenSundberg.DeathEuler
import Canon.Lemmas.FurtherNotions.HaydenSundberg.ReachBottom
import Canon.Lemmas.FurtherNotions.HaydenSundberg.SaddleEuler
import Canon.Lemmas.FurtherProofs.ExoticSurfaces.TypeEuler

/-!
# Band discs are discs

The surface of a band disc is connected, because its components reach the knot.  Its Euler
characteristic is the number of deaths less one; as the movie ends with the empty link there is a
death, so it is not negative, and the genus is zero.

## Main results

* `FurtherNotions.HaydenSundberg.isProperBallSurface_of_isBandDisc`.
-/

noncomputable section

open AlgebraicTopology Diagram Knot Knot.HaydenSundberg Metric Set
open scoped Manifold ContDiff

namespace FurtherNotions.HaydenSundberg

/-- The Euler characteristic of the surface of a band disc is not negative. -/
theorem eulerCharacteristic_nonneg_of_bandMovie {i : Fin 2} {F : Frame knotCode}
    {Z : Frame emptyCode} {J : List (Σ Y : Σ P : PD, P.Orientation, Frame Y)}
    {m : Knot.Movie (bandCode i) emptyCode} {S : LinkCobordism F.link Z.link}
    (hm : IsCappingMovie m) (h : (bandMovie i m).Represents F J Z S) (hZ : Z.n = 0) :
    0 ≤ eulerCharacteristic S.surface := by
  have still : ∀ {X Y : Σ P : PD, P.Orientation} {F : Frame X} {G : Frame Y}
      {E : LinkCobordism F.link G.link} {Φ e}, IsTrace F G E Φ e →
        eulerCharacteristic E.surface = 0 ∧ F.n = G.n := fun {_ _ _ _ E Φ e} hΦ =>
    ⟨E.eulerCharacteristic_of_traced Φ hΦ.1 hΦ.2.2.2, Fin.equiv_iff_eq.1 ⟨e⟩⟩
  -- the characteristic is `-1` only as long as there is something to cap off
  have key := represents_comp_induction (F := F) (P := fun G S =>
    -1 ≤ eulerCharacteristic S.surface ∧ (eulerCharacteristic S.surface = -1 → 0 < G.n))
    (fun hiso hT => by rwa [LinkCobordism.eulerCharacteristic_congr hiso])
    (fun {_ _ G H S E s} hs hE hS => by
      rw [LinkCobordism.eulerCharacteristic_surface_stack]
      unfold MovieStep.IsRealizedBy at hE
      rcases hs with hs | hs | hs <;> rw [hs] at hE
      · obtain ⟨Φ, e, hΦ, -⟩ := hE
        rwa [(still hΦ).1, add_zero, ← (still hΦ).2]
      · obtain ⟨Φ, e, -, -, -, -, hΦ, -⟩ := hE
        rwa [(still hΦ).1, add_zero, ← (still hΦ).2]
      · rw [eulerCharacteristic_of_isDeathStep hE]
        exact ⟨by linarith [hS.1], fun h' => by linarith [hS.1]⟩)
    (fun J G S hS => by
      obtain ⟨-, F', G', I, E, I', ⟨_, _, hI, -⟩, hE, ⟨_, _, hI', -⟩, hiso⟩ :=
        (Movie.represents_single _ F J G S).1 hS
      rw [LinkCobordism.eulerCharacteristic_congr hiso,
        LinkCobordism.eulerCharacteristic_surface_stack,
        LinkCobordism.eulerCharacteristic_surface_stack, (still hI).1, (still hI').1,
        eulerCharacteristic_of_isSaddleStep hE]
      exact ⟨by norm_num, fun _ => (Nat.zero_le _).trans_lt (G.comp ((0 : Fin 17), 0)).2⟩) hm h
  refine not_lt.1 fun h' => ?_
  have := key.2 (by linarith [key.1, Int.add_one_le_iff.2 h'])
  omega

/-- **A band disc is a disc**: it is a compact connected orientable smooth surface of genus zero,
properly embedded in the ball with the knot as its boundary. -/
theorem isProperBallSurface_of_isBandDisc {i : Fin 2}
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {F : Frame knotCode}
    (hK : K.carrier = stereoInv '' F.link.carrier) {D : Set (EuclideanSpace ℝ (Fin 4))}
    (h : IsBandDisc i F D) : IsProperBallSurface K D 0 := by
  obtain ⟨Z, J, m, S, E, C, hm, hS, hC, rfl⟩ := h
  -- the knot is one circle
  have hF : F.n = 1 := by
    rw [← F.link.toSphere.card_connectedComponents_carrier, F.link.carrier_toSphere, ← hK,
      K.card_connectedComponents_carrier]
  have hZ : Z.n = 0 := by
    obtain ⟨ε, hε, ht⟩ := S.top'
    obtain ⟨ε', hε', ht'⟩ := C.top'
    by_contra h0
    have h1 := ((ht 1 (by linarith)).1 (Z.link ⟨0, Nat.pos_of_ne_zero h0⟩ 0)).2
      (mem_iUnion.2 ⟨_, 0, rfl⟩)
    rw [← hC, (ht' 1 (by linarith)).1] at h1
    simp [Link.carrier] at h1
  have hsurf : C.surface = S.surface := by rw [LinkCobordism.surface, hC, LinkCobordism.surface]
  have hbot : ReachesBottom C := by
    have := reachesBottom_of_bandMovie hm hS
    rwa [ReachesBottom, ← hsurf] at this
  have heuler := eulerCharacteristic_nonneg_of_bandMovie hm hS hZ
  rw [← hsurf] at heuler
  have key : ∀ {n : ℕ} (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
      (C : LinkCobordism L E), n = 1 → K.carrier = stereoInv '' L.carrier → ReachesBottom C →
      0 ≤ eulerCharacteristic C.surface → IsProperBallSurface K C.ballSurface 0 := by
    rintro n L C rfl hK hbot heuler
    have := isPathConnected_iff_pathConnectedSpace.1 hbot.isPathConnected
    obtain ⟨g, hg⟩ := FarFloer.HaydenSundberg.exists_isProperBallSurface_of_connectedSpace C
    have h2 := FurtherProofs.ExoticSurfaces.eulerCharacteristic_eq_of_isOfType hg.2.2
    rw [← eulerCharacteristic_eq_of_homeomorph C.ballSurfaceHomeomorph] at h2
    obtain rfl : g = 0 := by
      push_cast at h2
      omega
    exact ⟨hg.1, by rw [hg.2.1, hK, L.carrier_toSphere], hg.2.2⟩
  exact key F.link C hF hK hbot heuler

end FurtherNotions.HaydenSundberg

end
