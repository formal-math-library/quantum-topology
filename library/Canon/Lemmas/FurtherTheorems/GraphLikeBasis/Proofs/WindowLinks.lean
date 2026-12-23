/-
Links of flat pictures and rings at one banded point.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.SectorTangles.SectorLinks
import Canon.Bridge.Proofs.GilmerMasbaum.SectorTangles.WindowSets

/-!
# Links at one banded point

Flat pictures over the only banded point of a surface, with bands of meridians beside them, are
carried through gluings of a filling, the cylinder and a test.  They give links which agree off
coordinates at the point, and in these are the framed points of the pictures and the meridians.

## Main results

* `FurtherTheorems.GraphLikeBasis.exists_windowLinks`
-/

noncomputable section

open Set Function Module Bundle BordismB GilmerMasbaum
open Canon.BHMVPlanar
open Canon.Skein (IsPositiveEmbedding)
open Canon.Skein.LineKink (Space framed)
open Canon.Skein.Encircling (planarLift meridianAt)
open Canon.Skein.BoxAlgebra (IsFieldAlong coreSet)
open Canon.Skein.BoxAlgebra.TailEnds (stripTails)
open WRT (BandedPoints PointFilling cableRow)
open scoped Manifold ContDiff

namespace FurtherTheorems.GraphLikeBasis

variable {S : ExtendedSurface} {P : BandedPoints S}

/-- **Links of pictures at one point.**  A picture consists of a set of the strip, a set of the box
and the lines of the strands, with meridians beside it. -/
theorem exists_windowLinks (hP : P.count = 1) (i : Fin P.count) {θ τ : ℝ → ℝ}
    (hθ : IsPictureLevels θ 1) {Φ : Space → (cylinder S.surface).carrier}
    (hΦ : IsPositiveEmbedding (cylinder S.surface).toOther.orientation
      ((cylinder S.surface).toOtherDiffeomorph ∘ Φ))
    (hΦI : ∀ p, (𝓡∂ (2 + 1)).IsInteriorPoint (Φ p))
    (hθτ : ∀ v ∈ Icc (-22 : ℝ) 22, θ v = τ v)
    (hflat : ∀ z ∈ Icc (3 / 2 : ℝ) (9 / 2) ×ˢ Icc (-22 : ℝ) 22,
      Φ !₂[z.1, z.2, 1 / 2] = pictureChart P θ i z)
    (hpt : ∀ z ∈ pictureWindow, ∀ p : Space, Φ p = pictureChart P θ i z →
      p 0 = z.1 ∧ p 2 = 1 / 2 ∧ θ z.2 = τ (p 1))
    {G : ℝ × ℝ → ℝ × ℝ} (hG : ContDiff ℝ ∞ G)
    (hGw : ∀ q : ℝ × ℝ, |q.1| ≤ 1 → |(G q).1| ≤ 10 ∧ |(G q).2| ≤ 10)
    {c c' : Fin P.count → ℕ} {m n : ℕ} (hm : c i = m) (hn : c' i = n)
    (F : PointFilling (P.recolour c')) (t : PointFilling.Test (P.recolour c))
    (WZ : ExtendedBordismB F.1.1 S)
    {j₁ : F.2.1.toBordismB.carrier → WZ.toBordismB.carrier}
    {j₂ : (cylinder S.surface).carrier → WZ.toBordismB.carrier}
    {X : ExtendedBordismB F.1.1 t.1.1} {g₁ : WZ.toBordismB.carrier → X.toBordismB.carrier}
    {g₂ : t.2.1.toBordismB.carrier → X.toBordismB.carrier}
    (hj : F.2.1.IsGluing (ExtendedBordismB.cylinder S.surface S.isLagrangian S.isLagrangian)
      WZ j₁ j₂) (hg : WZ.IsGluing t.2.1 X g₁ g₂)
    {γ : Type} {N M : γ → ℕ} {b : ∀ z, Fin (N z) → ℝ × ℝ → ℝ × ℝ}
    {a : ∀ z, Fin (M z) → ℝ × ℝ → ℝ × ℝ} {Y R : γ → Set (ℝ × ℝ)}
    (hpic : ∀ z, IsFlatPicture m n (sectorMap '' Y z ∪ G '' R z ∪
      (strandLines m (Icc (-24) (-2)) ∪ strandLines n (Icc 9 24))) (b z) (a z))
    (hY : ∀ z, ∀ w ∈ Y z, |w.1| ≤ 1 ∧ |w.2| ≤ 1) (hR : ∀ z, ∀ q ∈ R z, |q.1| ≤ 1)
    {s : γ → Finset ℝ} (hs : ∀ z, ∀ u ∈ s z, |u| < 3 / 4)
    {k : γ → ℕ} {b₀ : ∀ z, Fin (k z) → ℝ × ℝ → (cylinder S.surface).carrier}
    {W₀ : γ → (cylinder S.surface).carrier → Space}
    (hb₀ : ∀ z, Skein.IsBandFamily (𝓡∂ (2 + 1)) (b₀ z))
    (hi₀ : ∀ z j u v, |v| ≤ 1 → (𝓡∂ (2 + 1)).IsInteriorPoint (b₀ z j (u, v)))
    (hW₀ : ∀ z j u, IsFieldAlong (𝓡∂ (2 + 1)) (b₀ z j) u (W₀ z))
    (hcore : ∀ z,
      (fun x => (⟨x, W₀ z x⟩ : TangentBundle (𝓡∂ (2 + 1)) (cylinder S.surface).carrier)) ''
        coreSet (b₀ z) = framed (𝓡∂ (2 + 1)) (Φ ∘ slabMap G) '' ⋃ u ∈ s z, meridianAt u)
    (hd : ∀ z, Disjoint (Skein.bandSet (b₀ z))
      (pictureChart P θ i '' (Skein.bandSet (b z) ∪ Skein.arcSet (a z)))) :
    ∃ (Φ' : Space → X.toBordismB.toOther.carrier)
      (O : Set (TangentBundle (Canon.collarModel 2) X.toBordismB.toOther.carrier))
      (L : γ → Canon.FramedLink (Canon.collarModel 2) X.toBordismB.toOther.carrier),
      IsPositiveEmbedding (I := Canon.collarModel 2) X.toBordismB.toOther.orientation Φ' ∧
      Disjoint (TotalSpace.proj '' O) (range Φ') ∧
      (∀ z, (L z).support = O ∪ (framed (Canon.collarModel 2) (Φ' ∘ slabMap sectorMap) ''
          planarLift (Y z ∪ stripTails (stripRow (cableRow (3 / 2) m))
            (stripRow (cableRow (3 / 2) n))) ∪
        framed (Canon.collarModel 2) (Φ' ∘ slabMap G) ''
          (planarLift (R z) ∪ ⋃ u ∈ s z, meridianAt u))) ∧
      ∀ z, WRT.IsSwept X (L z) (g₁ '' (j₁ '' F.2.2.1 ∪ j₂ '' (Skein.bandSet (b₀ z) ∪
        pictureChart P θ i '' (Skein.bandSet (b z) ∪ Skein.arcSet (a z)))) ∪ g₂ '' t.2.2.1) := by
  subst hm hn
  have hsub : Subsingleton (Fin P.count) := hP ▸ inferInstanceAs (Subsingleton (Fin 1))
  have hU : ∀ {X : Type} (f : Fin P.count → Set X), ⋃ l, f l = f i := fun f =>
    subset_antisymm (iUnion_subset fun l => (congrArg f (Subsingleton.elim l i)).le)
      (subset_iUnion f i)
  obtain ⟨h, Γ, hh, hm, hb, hΓ, hΓ1, hΓ0, hΓv⟩ := exists_windowSqueeze
  have hrange : range h ⊆ Ioo (-24 : ℝ) 24 := range_subset_iff.2 fun v => by
    obtain ⟨l, u⟩ := abs_lt.1 (hb v)
    exact ⟨by linarith, by linarith⟩
  have hfix : ∀ z, (fun w : ℝ × ℝ => (h w.1, h w.2)) '' (G '' R z) = G '' R z := fun z => by
    rw [image_image]
    exact image_congr fun q hq => Prod.ext (hh _ (hGw q (hR z q hq)).1) (hh _ (hGw q (hR z q hq)).2)
  have hK : ∀ z, ∀ w ∈ sectorMap '' Y z ∪ G '' R z, |w.1| ≤ 10 ∧ |w.2| ≤ 10 := by
    rintro z _ (⟨w, hw, rfl⟩ | ⟨q, hq, rfl⟩)
    · obtain ⟨h1, h2⟩ := hY z w hw
      rw [abs_le] at h1 h2
      simp only [sectorMap, abs_le]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    · exact hGw q (hR z q hq)
  have hlev := fun z => inter_levels_union_lines (hK z) (c i) (c' i) hh hm hrange
  have hi : ∀ l, l = i := fun l => Subsingleton.elim l i
  obtain ⟨Φ', O, L, h1, -, h3, h4, h5⟩ := exists_sectorLinks P (θ := fun _ => θ) (fun _ => hθ)
    (Φ := fun _ => Φ) (τ := fun _ => τ) (fun _ => hΦ)
    (fun j l hjl => absurd (Subsingleton.elim j l) hjl) (fun _ => hΦI) (fun _ => hθτ)
    (fun l => by obtain rfl := hi l; exact hflat)
    (fun l l' z hz p hp => ⟨Subsingleton.elim _ _, by obtain rfl := hi l; exact hpt z hz p hp⟩)
    hh hb hΓ hΓ1 hΓ0 hΓv hG hGw c c' F t WZ hj hg (γ := fun _ => γ) (b := fun _ => b)
    (a := fun _ => a) (R := fun _ => R) (S₀ := fun _ z => sectorMap '' Y z ∪ G '' R z ∪
      (strandLines (c i) (Icc (-24) (-2)) ∪ strandLines (c' i) (Icc 9 24))) (Z := fun _ z =>
      Y z ∪ stripTails (stripRow (cableRow (3 / 2) (c i))) (stripRow (cableRow (3 / 2) (c' i))))
    (fun l z => by obtain rfl := hi l; exact hpic z)
    (fun l z => by
      obtain rfl := hi l
      rintro w (hw | ⟨hv, r, hr⟩ | ⟨hv, r, hr⟩)
      · exact Or.inl ((hK z w hw).2.trans (by norm_num))
      · rcases le_or_gt w.2 (-21) with h | h
        · exact Or.inr (Or.inl ⟨⟨hv.1, h⟩, r, hr⟩)
        · exact Or.inl (abs_le.2 ⟨by linarith, by linarith [hv.2]⟩)
      · rcases le_or_gt 21 w.2 with h | h
        · exact Or.inr (Or.inr ⟨⟨h, hv.2⟩, r, hr⟩)
        · exact Or.inl (abs_le.2 ⟨by linarith [hv.1], by linarith⟩))
    (fun _ z => by
      rw [(hlev z).1, union_right_comm, ← image_union sectorMap, image_union, hfix])
    (fun _ => hR)
    (fun l z => by obtain rfl := hi l; exact (hlev z).2)
    (s := fun _ => s) (fun _ => hs) (k := fun ς => k (ς i)) (b₀ := fun ς => b₀ (ς i))
    (W₀ := fun ς => W₀ (ς i)) (fun ς => hb₀ _) (fun ς => hi₀ _) (fun ς => hW₀ _)
    (fun ς => by rw [hU]; exact hcore _)
    (fun ς l => by obtain rfl := hi l; exact hd _)
  refine ⟨Φ' i, O, fun z => L fun _ => z, h1 i, h3 i, fun z => ?_, fun z => ?_⟩
  · rw [h4, hU]
  · have := h5 fun _ => z
    rwa [hU] at this

end FurtherTheorems.GraphLikeBasis

end
