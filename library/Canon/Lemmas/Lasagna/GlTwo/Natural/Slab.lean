/-
Turning a slab of a cobordism.
-/
import Canon.Lemmas.Lasagna.GlTwo.LevelFamily.Profile
import Canon.Lemmas.Lasagna.GlTwo.Natural.Image
import Canon.Lemmas.Lasagna.GlTwo.Natural.Profiles
import Canon.Lemmas.Lasagna.GlTwo.Natural.Pulled

/-!
# A slab and a rotation

A rotation that carries a point `a` to the pole commutes with the map of a slab of a cobordism
when a path from `a` to the pole misses the levels of the slab: the rotations of the points of the
path move the slab through space.

## Main definitions and results

* `Lasagna.GlTwo.turnMotion`, `Lasagna.GlTwo.turnedFamily`: the rotation read in space and the
  turned cobordism;
* `SphereTheory.act_slab`: the slab.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Lasagna.GlTwo

open LevelFamily

/-- The rotation that carries `a` to the pole, read in space at every time. -/
def turnMotion (a : S3) : Motion :=
  Motion.ofDiffeos (fun _ => Pole.sphereTurn a) ((Pole.sphereTurn a).contMDiff.comp contMDiff_snd)

theorem mem_source_turnMotion {a : S3} {u : ℝ} {y : R3} :
    (u, y) ∈ (turnMotion a).source ↔ Knot.stereoInv y ≠ a := by
  rw [turnMotion, Motion.mem_source_ofDiffeos, spherePole_eq_pole, ne_eq,
    Pole.sphereTurn_eq_pole_iff]

variable {L M : SpaceLink} (S : Knot.LinkCobordism L.2 M.2) (a : S3)

/-- The rotations of a path of points that ends at the pole, run backwards. -/
def pathTurns (γ : ℝ → S3) (u : ℝ) : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3 := Pole.sphereTurn (γ (1 - u))

theorem contMDiff_pathTurns {γ : ℝ → S3} (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × S3 => pathTurns γ q.1 q.2 := by
  have h1 : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun u : ℝ => γ (1 - u) :=
    hγ.comp (contDiff_const.sub contDiff_id).contMDiff
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) ((𝓡 3).prod (𝓡 3)) ∞
      fun q : ℝ × S3 => (γ (1 - q.1), q.2) :=
    (h1.comp contMDiff_fst).prodMk contMDiff_snd
  show ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
    ((fun q : S3 × S3 => Pole.sphereTurn q.1 q.2) ∘ fun q : ℝ × S3 => (γ (1 - q.1), q.2))
  exact ContMDiff.comp (g := fun q : S3 × S3 => Pole.sphereTurn q.1 q.2)
    Pole.contMDiff_sphereTurn h2

/-- The family of the cobordism turned. -/
def turnedFamily (hmiss : ∀ p ∈ S.carrier, Knot.stereoInv p.1 ≠ a) : LevelFamily (ℝ × ℝ) :=
  moved (ofCobordism S) (turnMotion a) univ isOpen_univ
    fun _ _ q _ y hy => mem_source_turnMotion.2 (hmiss (y, q) hy)

variable {S a}

/-- The profile of the times from `c` to `d`. -/
def segmentProfile (c d t : ℝ) : ℝ := c + restProfile t • (d - c)

@[simp] theorem segmentProfile_zero (c d : ℝ) : segmentProfile c d 0 = c := by
  simp [segmentProfile, restProfile_of_le (show (0 : ℝ) ≤ 1 / 8 by norm_num)]

@[simp] theorem segmentProfile_one (c d : ℝ) : segmentProfile c d 1 = d := by
  simp [segmentProfile, restProfile_of_ge (show (7 / 8 : ℝ) ≤ 1 by norm_num)]

theorem segmentProfile_mem {c d : ℝ} (h : c ≤ d) (t : ℝ) : segmentProfile c d t ∈ Icc c d := by
  obtain ⟨h₀, h₁⟩ := restProfile_mem_Icc t
  constructor <;> simp only [segmentProfile, smul_eq_mul] <;> nlinarith

theorem deriv_segmentProfile (c d t : ℝ) :
    deriv (segmentProfile c d) t = deriv restProfile t * (d - c) := by
  have h := ((contDiff_restProfile.differentiable (by simp) t).hasDerivAt.smul_const (d - c)).const_add c
  exact h.deriv.trans (smul_eq_mul ..)

theorem deriv_segmentProfile_nonneg {c d : ℝ} (h : c ≤ d) (t : ℝ) :
    0 ≤ deriv (segmentProfile c d) t := by
  rw [deriv_segmentProfile]
  exact mul_nonneg (deriv_restProfile_nonneg t) (by linarith)

/-- Between regular times the profile is transversal. -/
theorem isTransversal_segmentProfile {c d : ℝ} (hcd : c < d) (hc : (ofCobordism S).IsRegular c)
    (hd : (ofCobordism S).IsRegular d) :
    (ofCobordism S).IsTransversal (segmentProfile c d) := by
  refine isTransversal_restPath c d (fun _ _ => mem_univ _) hc hd fun r _ U g hg x hx y => ?_
  obtain ⟨v, hv⟩ := ((ofCobordism S).isEquation' U g hg).2.2.2 _ hx y
  exact ⟨(v.2, v.1 / (d - c)), by simpa [sub_ne_zero.2 hcd.ne'] using hv⟩

variable {k : Type} [Field k] {A : SpaceTheory k} (B : SphereTheory A)

/-- Over an open set of times around a slab a path of points that misses its levels misses them. -/
theorem exists_open_missed {γ : ℝ → S3} (hγ : Continuous γ) (hγ0 : ∀ s ≤ 0, γ s = γ 0)
    (hγ1 : ∀ s, 1 ≤ s → γ s = γ 1) {c d : ℝ}
    (hav : ∀ s x t, (x, t) ∈ S.carrier → t ∈ Icc c d → γ s ≠ Knot.stereoInv x) :
    ∃ O : Set ℝ, IsOpen O ∧ Icc c d ⊆ O ∧
      ∀ s, ∀ t ∈ O, ∀ x, (x, t) ∈ S.carrier → γ s ≠ Knot.stereoInv x := by
  set C := {p : ℝ × R3 | (p.2, p.1) ∈ S.carrier ∧ p.1 ∈ Icc (c - 1) (d + 1)}
  have hE : IsCompact (Icc (0 : ℝ) 1 ×ˢ C ∩
      {z : ℝ × ℝ × R3 | γ z.1 = Knot.stereoInv z.2.2}) :=
    (isCompact_Icc.prod (isCompact_carrier_inter S isCompact_Icc)).inter_right
      (isClosed_eq (hγ.comp continuous_fst)
        (Knot.contMDiff_stereoInv.continuous.comp (continuous_snd.comp continuous_snd)))
  refine ⟨Ioo (c - 1) (d + 1) \ ((fun z : ℝ × ℝ × R3 => z.2.1) '' _),
    isOpen_Ioo.sdiff (hE.image (continuous_fst.comp continuous_snd)).isClosed, fun t ht => ?_,
    fun s t ht x hx e => ?_⟩
  · refine ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    rintro ⟨⟨s, t', x⟩, ⟨⟨-, hC, -⟩, he⟩, rfl⟩
    exact hav s x t' hC ht he
  · have h1 : ∀ s ∈ Icc (0 : ℝ) 1, γ s ≠ Knot.stereoInv x := fun s hs e =>
      ht.2 ⟨(s, t, x), ⟨⟨hs, hx, ht.1.1.le, ht.1.2.le⟩, e⟩, rfl⟩
    rcases le_or_gt s 0 with hs | hs
    · exact h1 0 (left_mem_Icc.2 zero_le_one) (hγ0 s hs ▸ e)
    rcases le_or_gt 1 s with hs1 | hs1
    · exact h1 1 (right_mem_Icc.2 zero_le_one) (hγ1 s hs1 ▸ e)
    · exact h1 s ⟨hs.le, hs1.le⟩ e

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
          (exists_congr fun y => by simp [turnMotion, G, Motion.ofDiffeos, g1, W, LevelFamily.restrict])).symm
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

end Lasagna.GlTwo

end
