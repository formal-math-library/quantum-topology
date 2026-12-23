/-
A cut surface is determined by the circles.
-/
import Canon.Lemmas.FurtherTheory.FRSGluing.CutPieces
import Canon.Lemmas.FurtherTheory.FRSGluing.OrientedMaps

/-!
# A cut surface is determined by the circles

Two surfaces that are the same surface cut along the same circles are diffeomorphic through the
maps of their pieces.

## Main results

* `FurtherTheory.FRSGluing.CutPieces.exists_diffeomorph`.
-/

open BordismB Manifold Set
open DefectTQFT.FRS (side)
open DefectTQFT.RoundSphere
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.FRSGluing.CutPieces

variable {M N N' : ClosedOrientedManifold 2} {ι : Type} {f : ι → S2 → M.carrier} {ε : ℝ}
  (K : CutPieces f ε N) (K' : CutPieces f ε N')

/-- There is a map that matches the pieces. -/
theorem exists_map : ∃ h : N.carrier → N'.carrier, (∀ x ∉ equators f, h (K.rest x) = K'.rest x) ∧
    ∀ i b, ∀ u ∈ polarCap ε b, h (K.cap i b u) = K'.cap i b u := by
  have key : ∀ y, ∃ y', (∀ x ∉ equators f, K.rest x = y → K'.rest x = y') ∧
      ∀ i b u, 0 ≤ side b * height u → K.cap i b u = y → K'.cap i b u = y' := fun y => by
    rcases K.rest_or_cap y with ⟨x, hx, rfl⟩ | ⟨i, b, u, hu, rfl⟩
    · exact ⟨K'.rest x, fun x' hx' e => congrArg _ (K.rest_injOn hx' hx e),
        fun i b u hu e => absurd e.symm (K.rest_ne_cap hx hu)⟩
    · refine ⟨K'.cap i b u, fun x hx e => absurd e (K.rest_ne_cap hx hu), fun j c v hv e => ?_⟩
      obtain ⟨rfl, rfl, rfl⟩ := K.cap_injective j i c b v (mem_polarCap_of_nonneg K.width.1 hv) u
        (mem_polarCap_of_nonneg K.width.1 hu) e
      rfl
  choose h h1 h2 using key
  have h3 : ∀ x ∉ equators f, h (K.rest x) = K'.rest x := fun x hx => (h1 _ x hx rfl).symm
  refine ⟨h, h3, fun i b u hu => ?_⟩
  rcases lt_or_ge (side b * height u) 0 with hneg | hpos
  · rw [K.cap_eq_rest hu hneg, K'.cap_eq_rest hu hneg]
    exact h3 _ (K.collar_notMem (abs_height_lt K.width.1 hu hneg.le) fun h0 => by simp [h0] at hneg)
  · exact (h2 _ i b u hpos rfl).symm

/-- **A cut surface is determined by the circles**, up to a diffeomorphism that preserves
orientation and matches the pieces. -/
theorem exists_diffeomorph : ∃ h : N.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ N'.carrier,
    N.orientation.Preserves N'.orientation h ∧
    (∀ x ∉ equators f, h (K.rest x) = K'.rest x) ∧
    ∀ i b, ∀ u ∈ polarCap ε b, h (K.cap i b u) = K'.cap i b u := by
  obtain ⟨h, h1, h2⟩ := exists_map K K'
  obtain ⟨h', h1', h2'⟩ := exists_map K' K
  have hl : ∀ y, h' (h y) = y := fun y => by
    rcases K.cover y with ⟨x, hx, rfl⟩ | ⟨i, b, u, hu, rfl⟩
    · rw [h1 x hx, h1' x hx]
    · rw [h2 i b u hu, h2' i b u hu]
  have hr : ∀ y, h (h' y) = y := fun y => by
    rcases K'.cover y with ⟨x, hx, rfl⟩ | ⟨i, b, u, hu, rfl⟩
    · rw [h1' x hx, h1 x hx]
    · rw [h2' i b u hu, h2 i b u hu]
  have spec : ∀ y, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ h y ∧
      N.orientation.PreservesAt N'.orientation h y := fun y => by
    rcases K.cover y with ⟨x, hx, rfl⟩ | ⟨i, b, u, hu, rfl⟩
    · have he : ∀ᶠ z in 𝓝 x, h (K.rest z) = K'.rest z :=
        (K.isClosed_equators.isOpen_compl.eventually_mem hx).mono h1
      have hd := isLocalDiffeomorphAt_of_eventually_comp_eq (K.isLocalDiffeomorphAt_rest hx)
        (K'.isLocalDiffeomorphAt_rest hx) he
      exact ⟨hd, (K.rest_oriented x hx).2.of_comp_right
        ((K'.rest_oriented x hx).2.congr_of_eventuallyEq (Filter.EventuallyEq.symm he)) (hd.mdifferentiableAt (by simp))
        (K.rest_oriented x hx).mdifferentiableAt⟩
    · have he : ∀ᶠ v in 𝓝 u, h (K.cap i b v) = K'.cap i b v :=
        ((isOpen_polarCap ε b).eventually_mem hu).mono fun v hv => h2 i b v hv
      have hd := isLocalDiffeomorphAt_of_eventually_comp_eq (K.isLocalDiffeomorphAt_cap hu)
        (K'.isLocalDiffeomorphAt_cap hu) he
      exact ⟨hd, (K.cap_oriented i b u hu).2.of_comp_right
        ((K'.cap_oriented i b u hu).2.congr_of_eventuallyEq (Filter.EventuallyEq.symm he)) (hd.mdifferentiableAt (by simp))
        (K.cap_oriented i b u hu).mdifferentiableAt⟩
  have hb : Function.Bijective h := Function.bijective_iff_has_inverse.2 ⟨h', hl, hr⟩
  exact ⟨IsLocalDiffeomorph.diffeomorphOfBijective (fun y => (spec y).1) hb, fun y => (spec y).2,
    h1, h2⟩

end FurtherTheory.FRSGluing.CutPieces

end
