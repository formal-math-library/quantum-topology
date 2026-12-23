/-
The lasagna machine over a commutative ring: image (theories of links).
-/
import Canon.Lemmas.Lasagna.GlTwo.Natural.Image
import Canon.Lemmas.KhovanovStudies.RingMachine.Theory.Natural.Square
import Canon.Lemmas.KhovanovStudies.RingMachine.Theory.SphereTheory

/-!
# Over a commutative ring: image

The statements of
`Canon.Lemmas.Lasagna.GlTwo.Natural.Image`
for theories with coefficients in a commutative ring.

Route: the proofs given there for a field, with signs written as `negOnePow` and the Künneth
maps asked to be injective, and bijective when one factor is flat.

## Main definitions and results

* `SpaceTheory.exists_tracks_square`: **A motion gives two tracks that make a square with a path
  cobordism and the moved one.**
* `SphereTheory.act`: the isomorphism of a diffeomorphism between links of space.
* `SphereTheory.act_trans`: a composite acts by the composite.
* `SphereTheory.act_eq_map_diffeos`: the last stage of a family that starts at rest acts by the
  map of its track.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

open Lasagna Lasagna.GlTwo

namespace KhovanovStudies.RingMachine

/-- **A motion gives two tracks that make a square with a path cobordism and the moved one.** -/
theorem SpaceTheory.exists_tracks_square {k : Type} [CommRing k] (A : SpaceTheory k) {Q : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] {W : LevelFamily Q}
    {G : Motion} {hA : ∀ u ∈ (univ : Set ℝ), ∀ q ∈ W.dom, ∀ y, (q, y) ∈ W.carrier →
      (u, y) ∈ G.source}
    (h0 : ∀ y, (0, y) ∈ G.source → G.toFun (0, y) = y)
    (hdet : ∀ u, ∀ q ∈ W.dom, ∀ y, (q, y) ∈ W.carrier → 0 < spaceDet (G.spaceDeriv (u, y)))
    {φ : S3 → S3}
    (hread : ∀ q ∈ W.dom, ∀ y, (q, y) ∈ W.carrier →
      Knot.stereoInv (G.toFun (1, y)) = φ (Knot.stereoInv y))
    {τ : ℝ → Q} (hτ : W.IsTransversal τ) {L M L' M' : SpaceLink} (hL : W.IsLevelLink (τ 0) L)
    (hM : W.IsLevelLink (τ 1) M) (hL' : RoundLink.IsImage φ L.round L'.round)
    (hM' : RoundLink.IsImage φ M.round M'.round) {S : Knot.LinkCobordism L.2 M.2}
    (hS : W.IsPathCobordism τ S) {S' : Knot.LinkCobordism L'.2 M'.2}
    (hS' : (LevelFamily.moved W G univ isOpen_univ hA).IsPathCobordism (fun t => (1, τ t)) S') :
    ∃ (PL : Knot.LinkCobordism L.2 L'.2) (PM : Knot.LinkCobordism M.2 M'.2),
      (LevelFamily.moved W G univ isOpen_univ hA).IsPathCobordism (fun t => (ramp t, τ 0)) PL ∧
      (LevelFamily.moved W G univ isOpen_univ hA).IsPathCobordism (fun t => (ramp t, τ 1)) PM ∧
      ∀ h x, A.map S' h (A.map PL h x) = A.map PM h (A.map S h x) := by
  obtain ⟨hr0, hr1⟩ := hτ.isRegular_ends
  have hat : ∀ {q}, W.IsRegular q → ∀ {K}, W.IsLevelLink q K → ∀ {u} {ψ : S3 → S3} {K'},
      (∀ y, (q, y) ∈ W.carrier → Knot.stereoInv (G.toFun (u, y)) = ψ (Knot.stereoInv y)) →
      RoundLink.IsImage ψ K.round K'.round →
      (LevelFamily.moved W G univ isOpen_univ hA).IsLevelLink (u, q) K' :=
    fun {q} hq {K} hK {u} {ψ} {K'} hr hi => LevelFamily.isLevelLink_moved_of_isImage
      (mem_univ _) hq.1 hK (fun y hy => hr y ((Set.ext_iff.1 hK.1 y).1 hy)) hi
      fun y hy => hdet u q hq.1 y ((Set.ext_iff.1 hK.1 y).1 hy)
  have hid : ∀ {q}, q ∈ W.dom → ∀ y, (q, y) ∈ W.carrier →
      Knot.stereoInv (G.toFun (0, y)) = id (Knot.stereoInv y) := fun hq y hy => by
    rw [h0 y (hA 0 (mem_univ _) _ hq y hy), id_eq]
  have tPL := LevelFamily.isTransversal_moved_ramp (hD := isOpen_univ) (hA := hA) hr0
    (subset_univ (Icc (0 : ℝ) 1))
  have tPM := LevelFamily.isTransversal_moved_ramp (hD := isOpen_univ) (hA := hA) hr1
    (subset_univ (Icc (0 : ℝ) 1))
  obtain ⟨PL, hPL⟩ := LevelFamily.exists_pathCobordism tPL (L := L) (M := L')
    (by simpa using hat hr0 hL (hid hr0.1) (RoundLink.isImage_id _))
    (by simpa using hat hr0 hL (hread _ hr0.1) hL')
  obtain ⟨PM, hPM⟩ := LevelFamily.exists_pathCobordism tPM (L := M) (M := M')
    (by simpa using hat hr1 hM (hid hr1.1) (RoundLink.isImage_id _))
    (by simpa using hat hr1 hM (hread _ hr1.1) hM')
  exact ⟨PL, PM, hPL, hPM, fun h x => DFunLike.congr_fun (A.map_moved_square
    (subset_univ _) h0 hτ hL (hat hr1 hM (hread _ hr1.1) hM') hS hS' hPL hPM h) x⟩

namespace SphereTheory

open Lasagna.GlTwo.SphereTheory

variable {k : Type} [CommRing k] {A : SpaceTheory k} (B : SphereTheory A)

/-- The isomorphism of a diffeomorphism between links of space. -/
def act (g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3)
    (hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g)
    (L L' : SpaceLink) (hL : RoundLink.IsImage g L.round L'.round) (h : ℤ) :
    A.space L h ≃ₗ[k] A.space L' h :=
  (B.chart L h).symm.trans ((B.transport g hg _ _ hL h).trans (B.chart L' h))

/-- A composite acts by the composite. -/
theorem act_trans {g g' : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    (hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g)
    (hg' : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g')
    (hgg' : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) (g.trans g'))
    {L L' L'' : SpaceLink} (hL : RoundLink.IsImage g L.round L'.round)
    (hL' : RoundLink.IsImage g' L'.round L''.round)
    (hL'' : RoundLink.IsImage (g.trans g') L.round L''.round) (h : ℤ) (x : A.space L h) :
    B.act (g.trans g') hgg' L L'' hL'' h x =
      B.act g' hg' L' L'' hL' h (B.act g hg L L' hL h x) := by
  simp [act, B.transport_trans' g g' hg hg' hgg' _ _ _ hL hL' hL'']

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {W : LevelFamily Q} {D : Set ℝ}
  {hD : IsOpen D} {q : Q}

/-- The last stage of a family that starts at rest acts by the map of its track. -/
theorem act_eq_map_diffeos {G : ℝ → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    {hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × S3 => G q.1 q.2}
    {hA : ∀ u ∈ D, ∀ q ∈ W.dom, ∀ y, (q, y) ∈ W.carrier → (u, y) ∈ (Motion.ofDiffeos G hG).source}
    (h0 : ∀ x, G 0 x = x) (h01 : Icc 0 1 ⊆ D) {g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} (hg1 : G 1 = g)
    (hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g)
    (hq : q ∈ W.dom) {L L' : SpaceLink} (hL : W.IsLevelLink q L)
    (himg : RoundLink.IsImage g L.round L'.round) {P : Knot.LinkCobordism L.2 L'.2}
    (hP : (LevelFamily.moved W (Motion.ofDiffeos G hG) D hD hA).IsPathCobordism
      (fun t => (ramp t, q)) P) (h : ℤ) (x : A.space L h) :
    B.act g hg L L' himg h x = A.map P h x := by
  subst hg1
  have hG' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × S3 => G (ramp p.1) p.2 :=
    hG.comp ((contDiff_ramp.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  have key := B.transport_track' (fun t => G (ramp t)) hG' (fun z => by simp [h0])
  simp only [ramp_one] at key
  have hcar : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z, (z, t) ∈ P.carrier ↔
      Knot.stereoInv z ∈ G (ramp t) '' (Knot.stereoInv '' L.2.carrier) := by
    intro t _ z
    rw [LevelFamily.track_carrier hq h01 hL hP]
    have hsrc : ∀ y ∈ L.2.carrier, (ramp t, y) ∈ (Motion.ofDiffeos G hG).source := fun y hy =>
      hA _ (h01 (ramp_mem t)) q hq y ((Set.ext_iff.1 hL.1 y).1 hy)
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨_, mem_image_of_mem _ hy, (Motion.stereoInv_ofDiffeos (hsrc y hy)).symm⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, e⟩
      exact ⟨y, hy, Knot.stereoInv_injective ((Motion.stereoInv_ofDiffeos (hsrc y hy)).trans e)⟩
  simpa [act] using key hg L L' himg P hcar h ((B.chart L h).symm x)

/-- A diffeomorphism that fixes the pole and ends a motion of space from rest acts by the map of
the track. -/
theorem act_eq_map_motion {G : SpaceMotion ℝ}
    {hA : ∀ u ∈ D, ∀ q ∈ W.dom, ∀ y, (q, y) ∈ W.carrier →
      (u, y) ∈ (Motion.ofSpaceMotion G).source}
    (h0 : ∀ y, G.toFun 0 y = y) (h01 : Icc 0 1 ⊆ D) {g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    (hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g)
    (hpole : g Pole.pole = Pole.pole)
    (h1 : ∀ y, g (Knot.stereoInv y) = Knot.stereoInv (G.toFun 1 y)) (hq : q ∈ W.dom)
    {L L' : SpaceLink} (hL : W.IsLevelLink q L)
    (himg : RoundLink.IsImage g L.round L'.round) {P : Knot.LinkCobordism L.2 L'.2}
    (hP : (LevelFamily.moved W (Motion.ofSpaceMotion G) D hD hA).IsPathCobordism
      (fun t => (ramp t, q)) P) (h : ℤ) (x : A.space L h) :
    B.act g hg L L' himg h x = A.map P h x := by
  have key := B.transport_motion' g hg hpole (G.reparam ramp contDiff_ramp)
    (fun y => by simp [SpaceMotion.reparam, h0]) (fun y => by simp [SpaceMotion.reparam, h1])
    L L' himg P (fun t _ z => LevelFamily.track_carrier hq h01 hL hP t z) h
    ((B.chart L h).symm x)
  simpa [act] using key

end SphereTheory

end KhovanovStudies.RingMachine

end
