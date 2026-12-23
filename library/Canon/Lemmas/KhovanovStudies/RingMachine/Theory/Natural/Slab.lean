/-
The lasagna machine over a commutative ring: slab (theories of links).
-/
import Canon.Lemmas.Lasagna.GlTwo.Natural.Slab
import Canon.Lemmas.KhovanovStudies.RingMachine.Theory.Natural.Image
import Canon.Lemmas.KhovanovStudies.RingMachine.Theory.Natural.Profiles

/-!
# Over a commutative ring: slab

The statements of
`Canon.Lemmas.Lasagna.GlTwo.Natural.Slab`
for theories with coefficients in a commutative ring.

Route: the proofs given there for a field, with signs written as `negOnePow` and the Künneth
maps asked to be injective, and bijective when one factor is flat.

## Main definitions and results

* `SphereTheory.act_slab`: **A rotation commutes with the map of a slab.**
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

open Lasagna Lasagna.GlTwo

namespace KhovanovStudies.RingMachine

open LevelFamily

variable {L M : SpaceLink} (S : Knot.LinkCobordism L.2 M.2) (a : S3)

variable {S a}

variable {k : Type} [CommRing k] {A : SpaceTheory k} (B : SphereTheory A)

/-- **A rotation commutes with the map of a slab.** -/
theorem SphereTheory.act_slab (hmiss : ∀ p ∈ S.carrier, Knot.stereoInv p.1 ≠ a) {c d : ℝ}
    (hcd : c < d) (hc : (ofCobordism S).IsRegular c) (hd : (ofCobordism S).IsRegular d)
    {γ : ℝ → S3} (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ) (hγ0 : ∀ s ≤ 0, γ s = a)
    (hγ1 : ∀ s, 1 ≤ s → γ s = Pole.pole)
    (hav : ∀ s x t, (x, t) ∈ S.carrier → t ∈ Icc c d → γ s ≠ Knot.stereoInv x)
    {K N K₁ N₁ : SpaceLink} (hK : (ofCobordism S).IsLevelLink c K)
    (hN : (ofCobordism S).IsLevelLink d N)
    (hK₁ : RoundLink.IsImage (Pole.sphereTurn a) K.round K₁.round)
    (hN₁ : RoundLink.IsImage (Pole.sphereTurn a) N.round N₁.round)
    {P : Knot.LinkCobordism K.2 N.2}
    (hP : (ofCobordism S).IsPathCobordism (segmentProfile c d) P)
    {P₁ : Knot.LinkCobordism K₁.2 N₁.2}
    (hP₁ : (turnedFamily S a hmiss).IsPathCobordism (fun t => (1, segmentProfile c d t)) P₁)
    (h : ℤ) (x : A.space K h) :
    A.map P₁ h (B.act _ (Pole.preserves_sphereTurn a) K K₁ hK₁ h x) =
      B.act _ (Pole.preserves_sphereTurn a) N N₁ hN₁ h (A.map P h x) := by
  obtain ⟨O, hO, hcO, hOmiss⟩ := exists_open_missed hγ.continuous
    (fun s hs => (hγ0 s hs).trans (hγ0 0 le_rfl).symm)
    (fun s hs => (hγ1 s hs).trans (hγ1 1 le_rfl).symm) hav
  set W := (ofCobordism S).restrict O hO
  set G := Motion.ofDiffeos (pathTurns γ) (contMDiff_pathTurns hγ)
  have hA : ∀ u ∈ (univ : Set ℝ), ∀ q ∈ W.dom, ∀ y, (q, y) ∈ W.carrier → (u, y) ∈ G.source := by
    intro u _ q hq y hy
    rw [Motion.mem_source_ofDiffeos, spherePole_eq_pole, pathTurns, ne_eq,
      Pole.sphereTurn_eq_pole_iff]
    exact fun e => hOmiss _ q hq.2 y hy e.symm
  have g0 : ∀ z, pathTurns γ 0 z = z := fun z => by
    simp [pathTurns, hγ1 1 le_rfl, Pole.sphereTurn_pole]
  have g1 : pathTurns γ 1 = Pole.sphereTurn a := by simp [pathTurns, hγ0 0 le_rfl]
  have h0 : ∀ y, (0, y) ∈ G.source → G.toFun (0, y) = y := fun y _ =>
    Motion.ofDiffeos_of_eq_self g0 y
  have hσ : W.IsTransversal (segmentProfile c d) :=
    (isTransversal_segmentProfile hcd hc hd).restrict hO
      fun t => hcO (segmentProfile_mem hcd.le t)
  have hP' : (moved W G univ isOpen_univ hA).IsPathCobordism
      (fun t => (1, segmentProfile c d t)) P₁ := by
    refine hP₁.congr (isTransversal_moved_const (isTransversal_segmentProfile hcd hc hd)
      (mem_univ _)) (isTransversal_moved_const hσ (mem_univ _))
      ((isPulled_moved contDiff_const _).agreeAlong (IsPulled.congr (Ψ' := fun z =>
        ((turnMotion a).inv (1, z.1), z.2)) (isPulled_moved contDiff_const _) fun z _ => ?_)
        (isTransversal_segmentProfile hcd hc hd).1 fun z => ?_)
    · refine Eventually.of_forall fun w => ?_
      simp [Motion.inv, turnMotion, G, Motion.ofDiffeos, g1]
    · have hq := hσ.2.2.1 z.2
      exact (mem_moved_iff (hD := isOpen_univ) (hA := hA) (mem_univ _) hq).trans
        ((mem_moved_iff (hD := isOpen_univ) (mem_univ _) (mem_univ _)).trans
          (exists_congr fun y => by simp [turnMotion, G, Motion.ofDiffeos, g1, W,
              LevelFamily.restrict])).symm
  obtain ⟨PL, PM, hPL, hPM, hsq⟩ := A.exists_tracks_square (hA := hA) h0
    (fun u q hq y hy => Motion.spaceDet_ofDiffeos_pos (Pole.preserves_sphereTurn _)
      (hA u (mem_univ _) q hq y hy))
    (φ := Pole.sphereTurn a) (fun q hq y hy => by
      rw [Motion.stereoInv_ofDiffeos (hA 1 (mem_univ _) q hq y hy), g1])
    hσ (L := K) (M := N) (by rw [segmentProfile_zero]; exact hK)
    (by rw [segmentProfile_one]; exact hN) hK₁ hN₁ hP hP'
  simp only [segmentProfile_zero, segmentProfile_one] at hPL hPM
  have hWc : c ∈ W.dom := ⟨mem_univ _, hcO (left_mem_Icc.2 hcd.le)⟩
  have hWd : d ∈ W.dom := ⟨mem_univ _, hcO (right_mem_Icc.2 hcd.le)⟩
  rw [B.act_eq_map_diffeos g0 (subset_univ _) g1 _ hWc hK hK₁ hPL,
    B.act_eq_map_diffeos g0 (subset_univ _) g1 _ hWd hN hN₁ hPM]
  exact hsq h x

end KhovanovStudies.RingMachine

end
