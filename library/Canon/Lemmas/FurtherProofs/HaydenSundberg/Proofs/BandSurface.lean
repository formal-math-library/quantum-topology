/-
The discs of the band moves are properly embedded discs bounded by the knot.
-/
import Canon.BarNatan.MovieMap.Proofs.EulerRealized
import Canon.Knot.BallSurface.Proofs.SurfaceConnected
import Canon.Lemmas.Knot.CarrierComponents
import Canon.Lemmas.FurtherProofs.ExoticSurfaces.TypeEuler
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.BandBottom

/-!
# Band discs are discs

The surface of a band disc is connected, because its components reach the knot.  Its Euler
characteristic is the number of deaths less one; as a capping movie of a diagram with crossings has
a death, it is not negative, and the genus is zero.

## Main results

* `FurtherProofs.HaydenSundberg.isProperBallSurface_of_isBandDisc`.
-/

noncomputable section

open Set Knot Knot.HaydenSundberg FarFloer.HaydenSundberg AlgebraicTopology Metric
open scoped Manifold ContDiff

namespace FurtherProofs.HaydenSundberg

variable {X Y : Σ P : Diagram.PD, P.Orientation} {F : Frame X} {G : Frame Y}
  {S E : LinkCobordism F.link G.link} {s : MovieStep X Y}
  {J : List (Σ W : Σ P : Diagram.PD, P.Orientation, Frame W)}

/-- A surface presented by a capping movie has Euler characteristic at least zero, and at least one
if the number of circles drops. -/
theorem eulerCharacteristic_of_isCappingMovie {m : Knot.Movie X Y} (hm : IsCappingMovie m)
    (h : m.Represents F J G S) :
    0 ≤ eulerCharacteristic S.surface ∧ (eulerCharacteristic S.surface = 0 → F.n ≤ G.n) :=
  induction_of_isCappingMovie
    (P := fun F G S => 0 ≤ eulerCharacteristic S.surface ∧
      (eulerCharacteristic S.surface = 0 → F.n ≤ G.n))
    (fun F => ⟨F.isPlanarIsotopy_cylinder_self.eulerCharacteristic_eq.ge, fun _ => le_rfl⟩)
    (fun {X Y F G E s} hs h => by
      have he := h.eulerCharacteristic_eq
      unfold MovieStep.IsRealizedBy at h
      rcases hs with hk | hk | hk <;> rw [hk] at h he <;> rw [he]
      · obtain ⟨Φ, e, -⟩ := h
        exact ⟨le_rfl, fun _ => (Fin.equiv_iff_eq.1 ⟨e⟩).le⟩
      · obtain ⟨Φ, e, -⟩ := h
        exact ⟨le_rfl, fun _ => (Fin.equiv_iff_eq.1 ⟨e⟩).le⟩
      · exact ⟨zero_le_one, fun h => absurd h one_ne_zero⟩)
    (fun h h' => by
      rw [LinkCobordism.eulerCharacteristic_stack]
      exact ⟨add_nonneg h.1 h'.1, fun h0 => (h.2 (by linarith [h.1, h'.1])).trans
        (h'.2 (by linarith [h.1, h'.1]))⟩)
    (fun hiso h => by rwa [LinkCobordism.eulerCharacteristic_eq_of_isotopicB hiso]) hm h

variable {i : Fin 2}

/-- The Euler characteristic of the surface of a band disc is not negative. -/
theorem eulerCharacteristic_nonneg_of_bandMovie {F : Frame knotCode} {Z : Frame emptyCode}
    {m : Knot.Movie (bandCode i) emptyCode} {S : LinkCobordism F.link Z.link}
    (hm : IsCappingMovie m) (h : (bandMovie i m).Represents F J Z S) (hZ : Z.n = 0) :
    0 ≤ eulerCharacteristic S.surface := by
  obtain ⟨J₁, J₂, G, S₁, S₂, h₁, h₂, hiso⟩ := exists_of_represents_comp m h
  have h1 := ((Movie.represents_single _ F J₁ G S₁).1 h₁).2.eulerCharacteristic_eq
    fun _ _ _ h => h.eulerCharacteristic_eq
  obtain ⟨h0, hn⟩ := eulerCharacteristic_of_isCappingMovie hm h₂
  have hG : 0 < G.n := (Nat.zero_le _).trans_lt (G.comp ((0 : Fin 17), 0)).2
  have h2 : eulerCharacteristic S₂.surface ≠ 0 := fun h => by
    have := hn h
    omega
  rw [LinkCobordism.eulerCharacteristic_eq_of_isotopicB hiso,
    LinkCobordism.eulerCharacteristic_stack, h1,
    show (bandStep i).kind.degree = -1 from rfl]
  omega

/-- **A band disc is a disc**: it is a compact connected orientable smooth surface of genus zero,
properly embedded in the ball with the knot as its boundary. -/
theorem isProperBallSurface_of_isBandDisc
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
  have hbot : ∀ p : C.surface, ∃ q ∈ connectedComponent p, q.1.2 = 0 := by
    have := exists_snd_eq_zero_of_bandMovie hm hS
    rwa [hsurf]
  have heuler := eulerCharacteristic_nonneg_of_bandMovie hm hS hZ
  rw [← hsurf] at heuler
  have key : ∀ {n : ℕ} (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
      (C : LinkCobordism L E), n = 1 → K.carrier = stereoInv '' L.carrier →
      (∀ p : C.surface, ∃ q ∈ connectedComponent p, q.1.2 = 0) →
      0 ≤ eulerCharacteristic C.surface → IsProperBallSurface K C.ballSurface 0 := by
    rintro n L C rfl hK hbot heuler
    obtain ⟨g, hg⟩ := exists_isProperBallSurface_of_meetsBottom C hbot
    have h2 := ExoticSurfaces.eulerCharacteristic_eq_of_isOfType hg.2.2
    rw [← eulerCharacteristic_eq_of_homeomorph C.ballSurfaceHomeomorph] at h2
    obtain rfl : g = 0 := by
      push_cast at h2
      omega
    exact ⟨hg.1, by rw [hg.2.1, hK, L.carrier_toSphere], hg.2.2⟩
  exact key F.link C hF hK hbot heuler

end FurtherProofs.HaydenSundberg

end
