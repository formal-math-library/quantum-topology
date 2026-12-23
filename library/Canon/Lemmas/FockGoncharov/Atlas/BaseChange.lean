/-
The chart commutes with homomorphisms of fields.
-/
import Canon.FockGoncharov.HigherTeichmuller.Chart
import Canon.Lemmas.FockGoncharov.FlagMinor

/-!
# The coordinates under a change of field

A homomorphism of fields carries frames of flags, their minors and so the vertex and edge
functions.  If it carries the transports and flags of one framed local system to those of another,
it carries the coordinates of the first to coordinates of the second.

## Main statements

* `FockGoncharov.hasCoordinates_map`: the coordinates commute with homomorphisms of fields.
-/

open Surface Filter Topology Matrix
open scoped MatrixGroups

noncomputable section

namespace FockGoncharov

universe u v w

variable {K : Type v} [Field K] {K' : Type w} [Field K'] (φ : K →+* K') {m k : ℕ}

/-- The minors of the images of frames are the images of the minors. -/
theorem wedgeMinor_map (g : Fin k → GL (Fin m) K) (a : Fin k → ℕ) :
    HigherTeichmuller.wedgeMinor
        (HigherTeichmuller.colFrames fun i => GeneralLinearGroup.map φ (g i)) a =
      φ (HigherTeichmuller.wedgeMinor (HigherTeichmuller.colFrames g) a) := by
  unfold HigherTeichmuller.wedgeMinor
  split_ifs with h
  · rw [RingHom.map_det]
    rfl
  · exact (map_zero φ).symm

/-- Frames of one flag have images with one flag. -/
theorem flag_map_congr {g g' : GL (Fin m) K} (h : (g : Flag K m) = g') :
    (GeneralLinearGroup.map φ g : Flag K' m) = GeneralLinearGroup.map φ g' := by
  rw [QuotientGroup.eq, ← map_inv, ← map_mul]
  intro i j hij
  show φ ((g⁻¹ * g' : GL (Fin m) K) i j) = 0
  rw [QuotientGroup.eq.1 h hij, map_zero]

/-- The image of three generic flags is generic. -/
theorem isGenericTriple_map {g : Fin 3 → GL (Fin m) K}
    (h : IsGenericTriple fun i => (g i : Flag K m)) :
    IsGenericTriple fun i => (GeneralLinearGroup.map φ (g i) : Flag K' m) := by
  rw [isGenericTriple_mk_iff] at h ⊢
  intro a ha
  rw [wedgeMinor_map, ne_eq, map_eq_zero]
  exact h a ha

/-- The vertex function commutes with the homomorphism. -/
theorem vertexCoordinate_map (g : Fin 3 → GL (Fin m) K) (a : Fin 3 → ℕ) :
    vertexCoordinate (fun i => (GeneralLinearGroup.map φ (g i) : Flag K' m)) a =
      φ (vertexCoordinate (fun i => (g i : Flag K m)) a) := by
  simp only [vertexCoordinate_mk, HigherTeichmuller.vertexXRatio, wedgeMinor_map, map_div₀,
    map_mul]

/-- The edge function commutes with the homomorphism. -/
theorem edgeCoordinate_map (g : Fin 4 → GL (Fin m) K) (a : ℕ) :
    edgeCoordinate (fun i => (GeneralLinearGroup.map φ (g i) : Flag K' m)) a =
      φ (edgeCoordinate (fun i => (g i : Flag K m)) a) := by
  simp only [edgeCoordinate_mk, HigherTeichmuller.edgeXRatio, wedgeMinor_map, map_div₀, map_mul]

variable {M : Type u} [TopologicalSpace M] {P : Finset M} {F E : Type*}
  {T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E} {σ : E → F × Fin 3}

/-- **The coordinates commute with homomorphisms of fields.** -/
theorem hasCoordinates_map {L : FramedLocalSystem K m P} {L' : FramedLocalSystem K' m P}
    (ht : ∀ a b (γ : Path a b), ∃ u : GL (Fin m) K,
      transport L.localSystem γ = ProjGenLinGroup.mk u ∧
        transport L'.localSystem γ = ProjGenLinGroup.mk (GeneralLinearGroup.map φ u))
    (hf : ∀ p z, ∃ u : GL (Fin m) K, L.flag p z = (u : Flag K m) ∧
      L'.flag p z = (GeneralLinearGroup.map φ u : Flag K' m))
    {x : ChartIndex F E m → K} (h : HasCoordinates T σ L x) :
    HasCoordinates T σ L' (φ ∘ x) := by
  have hcorner : ∀ {f : F} {i : Fin 3} {y : idealTriangle} {g : GL (Fin m) K},
      IsCornerFlag T L f i y (g : Flag K m) →
        IsCornerFlag T L' f i y (GeneralLinearGroup.map φ g : Flag K' m) := by
    rintro f i y g ⟨p, hp, hg⟩
    refine ⟨p, hp, hg.mono fun z hz => ?_⟩
    obtain ⟨u, hu, hu'⟩ := ht _ _ ((trianglePath z y).map (T.faceC f).continuous)
    obtain ⟨v, hv, hv'⟩ := hf p (T.faceMap f z)
    rw [hu, hv] at hz
    rw [hu', hv']
    have hz' : (g : Flag K m) = ((u * v : GL (Fin m) K) : Flag K m) := hz
    refine (flag_map_congr φ hz').trans ?_
    rw [map_mul]
    rfl
  refine ⟨fun f => ?_, fun e => ?_⟩
  · obtain ⟨G, hG, hgen, hx⟩ := h.1 f
    choose g hg using fun i => QuotientGroup.mk_surjective (G i)
    obtain rfl : G = fun i => (g i : Flag K m) := funext fun i => (hg i).symm
    exact ⟨_, fun i => hcorner (hG i), isGenericTriple_map φ hgen, fun a => by
      rw [Function.comp_apply, hx, vertexCoordinate_map φ]⟩
  · obtain ⟨hσ, f, l, hfl, hne, G, h0, h1, h2, h3, hx⟩ := h.2 e
    choose g hg using fun i => QuotientGroup.mk_surjective (G i)
    obtain rfl : G = fun i => (g i : Flag K m) := funext fun i => (hg i).symm
    exact ⟨hσ, f, l, hfl, hne, _, hcorner h0, hcorner h1, hcorner h2, hcorner h3, fun a => by
      rw [Function.comp_apply, hx, edgeCoordinate_map φ]⟩

end FockGoncharov

end
