/-
The lasagna machine over a commutative ring: straighten (theories of links).
-/
import Canon.Lemmas.Lasagna.GlTwo.Ball.Straighten
import Canon.Lemmas.KhovanovStudies.RingMachine.Theory.Natural.IsNatural

/-!
# Over a commutative ring: straighten

The statements of
`Canon.Lemmas.Lasagna.GlTwo.Ball.Straighten`
for theories with coefficients in a commutative ring.

Route: the proofs given there for a field, with signs written as `negOnePow` and the Künneth
maps asked to be injective, and bijective when one factor is flat.

## Main definitions and results

* `SphereTheory.act_natural`: naturality, on links of space.
* `SphereTheory.act_eq_map_track`: a family from rest acts by the map of every cobordism that has
  the points of its track.
* `SphereTheory.exists_track`: a family from rest has tracks, carried by the motion it gives in
  space.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

open Lasagna Lasagna.GlTwo

namespace KhovanovStudies.RingMachine

variable {L K L' K' : SpaceLink}

namespace SphereTheory

open Lasagna.GlTwo.SphereTheory

variable {k : Type} [CommRing k] {A : SpaceTheory k} (B : SphereTheory A)

/-- Naturality, on links of space. -/
theorem act_natural (g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3)
    (hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g)
    {L M L' M' : SpaceLink} (hL : RoundLink.IsImage g L.round L'.round)
    (hM : RoundLink.IsImage g M.round M'.round) {S : Knot.LinkCobordism L.2 M.2}
    {S' : Knot.LinkCobordism L'.2 M'.2} (h : IsImageCobordism g S S') (n : ℤ) (x : A.space L n) :
    A.map S' n (B.act g hg L L' hL n x) = B.act g hg M M' hM n (A.map S n x) := by
  simpa [act] using B.isNatural g hg L M L' M' hL hM S S' h n ((B.chart L n).symm x)

variable {φ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
  (hφ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) φ)

variable {hd : ∀ i j s t, L.2 i s ≠ K.2 j t}

/-- A family from rest acts by the map of every cobordism that has the points of its track. -/
theorem act_eq_map_track {G : ℝ → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × S3 => G q.1 q.2)
    (h0 : ∀ z, G 0 z = z)
    (hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) (G 1))
    {L L' : SpaceLink} (hL : RoundLink.IsImage (G 1) L.round L'.round)
    (S : Knot.LinkCobordism L.2 L'.2)
    (hS : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (x, t) ∈ S.carrier ↔
      Knot.stereoInv x ∈ G t '' (Knot.stereoInv '' L.2.carrier)) (n : ℤ) (x : A.space L n) :
    B.act (G 1) hg L L' hL n x = A.map S n x := by
  simpa [act] using B.transport_track' G hG h0 hg L L' hL S hS n ((B.chart L n).symm x)

/-- A family from rest has tracks, carried by the motion it gives in space. -/
theorem exists_track {H : ℝ → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × S3 => H q.1 q.2)
    (h0 : ∀ z, H 0 z = z)
    (hor : ∀ u, (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) (H u))
    {g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} (h1 : H 1 = g)
    (hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g)
    {X X' : SpaceLink} (hX : ∀ u, ∀ y ∈ X.2.carrier, (u, y) ∈ (Motion.ofDiffeos H hH).source)
    (hX' : RoundLink.IsImage g X.round X'.round) :
    ∃ S : Knot.LinkCobordism X.2 X'.2,
      IsCarried (sweep (Motion.ofDiffeos H hH) ramp) (Knot.LinkCobordism.cylinder X.2) S ∧
        ∀ n z, B.act g hg X X' hX' n z = A.map S n z := by
  subst h1
  obtain ⟨S, hS⟩ := exists_carried (L := X) (M := X) (Knot.LinkCobordism.cylinder X.2)
    (G := Motion.ofDiffeos H hH) contDiff_ramp ⟨1 / 3, by norm_num,
      fun t ht => by rw [ramp_of_le ht.le, ramp_zero],
      fun t ht => by rw [ramp_of_ge (by linarith), ramp_one]⟩
    (fun u p hp => hX u p.1 hp)
    (fun u p hp => Motion.spaceDet_ofDiffeos_pos (hor u) (hX u p.1 hp))
    (g₀ := id) (g₁ := H 1) (L' := X) (M' := X')
    (fun y hy => by rw [ramp_zero, Motion.stereoInv_ofDiffeos (hX 0 y hy)]; exact h0 _)
    (fun y hy => by rw [ramp_one, Motion.stereoInv_ofDiffeos (hX 1 y hy)])
    (RoundLink.isImage_id _) hX'
  refine ⟨S, hS, fun n z => ?_⟩
  have key := B.act_eq_map_track (G := fun t => H (ramp t))
    (hH.comp ((contDiff_ramp.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))
    (fun z => by simp [h0]) (by simpa using hg) (L := X) (L' := X')
    (by simpa using hX') S (fun t _ w => ?_) n z
  · simpa using key
  rw [hS.carrier]
  constructor
  · rintro ⟨⟨y, t'⟩, hy, e⟩
    obtain ⟨e', rfl : t' = t⟩ := Prod.ext_iff.1 e
    exact ⟨_, mem_image_of_mem _ hy,
      ((congrArg Knot.stereoInv e').symm.trans (Motion.stereoInv_ofDiffeos (hX _ _ hy))).symm⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, e⟩
    exact ⟨(y, t), hy, Prod.ext (Knot.stereoInv_injective
      ((Motion.stereoInv_ofDiffeos (hX _ _ hy)).trans e)) rfl⟩

end SphereTheory

end KhovanovStudies.RingMachine

end
