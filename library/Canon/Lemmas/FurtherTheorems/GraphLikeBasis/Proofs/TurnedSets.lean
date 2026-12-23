/-
The sets of lollipops round a hole, turned by half.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.SectorTangles.PictureTracks
import Canon.Bridge.Proofs.GilmerMasbaum.SectorTangles.WindowSets
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.DoorDrawings
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.PlanarTangles
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.Turnback

/-!
# The sets of lollipops, turned by half

The drawings of the lollipops round a hole are turned upside down.  With left and right exchanged
they are the lollipops turned by half about the middle of the strip, and in coordinates of space
turned by half about the vertical axis they are the sets of two lollipops round one hole.

## Main definitions

* `FurtherTheorems.GraphLikeBasis.halfTurn`, `FurtherTheorems.GraphLikeBasis.spaceHalfTurn`

## Main results

* `FurtherTheorems.GraphLikeBasis.flip_lollipops`, `FurtherTheorems.GraphLikeBasis.flip_stripLines`
* `FurtherTheorems.GraphLikeBasis.sectorLinkSet_comp`, `FurtherTheorems.GraphLikeBasis.flatLinkSet_comp`
-/

noncomputable section

open Function GilmerMasbaum Set
open Canon (PlanarMatching)
open Canon.BHMVPlanar (PetalBox flatLinkSet mirror netHeight petalCentre petalRow petalStrand
  sectorInv sectorLinkSet sectorMap sectorMap_sectorInv sectorSet sidePiece slabMap stripRow)
open Canon.PlanarMatching (petalSize)
open Canon.Skein (IsPlanarTangle vertical)
open Canon.Skein.BoxAlgebra.TailEnds (stripTails)
open Canon.Skein.Encircling (meridianAt planarLift)
open Canon.Skein.LineKink (Space framed)
open WRT (cableRow)
open scoped Manifold ContDiff

namespace FurtherTheorems.GraphLikeBasis

/-- The plane turned by half about the middle of the strip round a hole. -/
def halfTurn (z : ℝ × ℝ) : ℝ × ℝ := (6 - z.1, 7 - z.2)

/-- Space turned by half about the vertical line over the middle of the strip round a hole. -/
def spaceHalfTurn (p : Space) : Space := !₂[6 - p 0, 7 - p 1, p 2]

variable {e e' m n : ℕ} (B : ∀ j, PetalBox (netHeight 1) (petalCentre j) (![e] j) (![e'] j))

/-! ### Sets of the plane -/

/-- The half turn of the strip round the hole, in the strip of levels from `-1` to `1`. -/
theorem sectorMap_neg (u : ℝ × ℝ) : sectorMap (-u) = halfTurn (sectorMap u) := by
  ext <;> simp [sectorMap, halfTurn] <;> ring

/-- A set turned by half in the strip of levels from `-1` to `1`. -/
theorem image_neg_sectorInv (T : Set (ℝ × ℝ)) :
    sectorMap '' (Neg.neg '' (sectorInv '' T)) = halfTurn '' T := by
  simp only [image_image, sectorMap_neg, sectorMap_sectorInv]

/-- Turned upside down and with left and right exchanged, a set is turned by half. -/
theorem image_image_mirror (T : Set (ℝ × ℝ)) :
    (fun z : ℝ × ℝ => (6 - z.1, z.2)) '' (mirror (netHeight 1) '' T) = halfTurn '' T := by
  have h : (netHeight 1 : ℝ) = 7 := by norm_num [netHeight]
  simp only [image_image, mirror, h]
  rfl

/-- The lines of a cable, numbered from either side. -/
theorem strandPlace_rev {c : ℕ} (r : Fin c) : strandPlace c r.rev 0 = 6 - strandPlace c r 0 := by
  simp only [strandPlace, Skein.cableStrand, Skein.cableCentre_rev]
  ring

/-- The lines of a cable with left and right exchanged. -/
theorem flip_strandLines (c : ℕ) (V : Set ℝ) :
    (fun z : ℝ × ℝ => (6 - z.1, z.2)) '' strandLines c V = strandLines c V := by
  have hs : (fun z : ℝ × ℝ => (6 - z.1, z.2)) '' strandLines c V ⊆ strandLines c V := by
    rintro _ ⟨z, ⟨hz, r, hr⟩, rfl⟩
    exact ⟨hz, r.rev, by rw [strandPlace_rev, ← hr]⟩
  exact subset_antisymm hs fun z hz => ⟨_, hs ⟨z, hz, rfl⟩, by simp⟩

/-- A cable without strands has no lines. -/
theorem strandLines_zero (V : Set ℝ) : strandLines 0 V = ∅ :=
  eq_empty_of_forall_notMem fun _ ⟨_, r, _⟩ => r.elim0

/-- **Two lollipops with left and right exchanged** are the picture of the strip, turned by half,
straight rows in the turned box and lines. -/
theorem flip_lollipops (T₁ T₂ : Set (ℝ × ℝ)) (m n : ℕ) :
    (fun z : ℝ × ℝ => (6 - z.1, z.2)) ''
        (stripLines n 0 (upperDrawing e' T₂) ∪ stripLines 0 m (lowerDrawing e T₁)) =
      sectorMap '' (Neg.neg '' sectorSet B T₁ T₂) ∪
        (halfTurn ∘ (B 0).chart) '' {p | (∃ r, p.1 = (B 0).row r) ∧ |p.2| < 1} ∪
          (strandLines n (Icc (-24) (-2)) ∪ strandLines m (Icc 9 24)) := by
  have h : upperDrawing e' T₂ ∪ lowerDrawing e T₁ = mirror (netHeight 1) ''
      (T₁ ∪ ((⋃ i, petalStrand ![e] 0 i) ∪ mirror (netHeight 1) '' ⋃ i, petalStrand ![e'] 0 i) ∪
        T₂) := by
    have hm : ∀ U, mirror (netHeight 1) '' (mirror (netHeight 1) '' U) = U := fun U => by
      simp [image_image, mirror]
    simp only [upperDrawing, lowerDrawing, image_union, hm]
    ac_rfl
  rw [sectorSet, image_neg_sectorInv, image_comp halfTurn, ← image_union]
  calc
    _ = (fun z : ℝ × ℝ => (6 - z.1, z.2)) '' ((upperDrawing e' T₂ ∪ lowerDrawing e T₁) ∪
          (strandLines n (Icc (-24) (-2)) ∪ strandLines m (Icc 9 24))) := by
      simp only [stripLines, strandLines_zero, union_empty]
      ac_rfl
    _ = _ := by
      rw [h, image_union, image_image_mirror, strands_union_eq B, image_union _ (strandLines _ _),
        flip_strandLines, flip_strandLines]
      congr 2
      ac_rfl

/-- A drawing with left and right exchanged is the tangle of the strip, turned by half, and
lines. -/
theorem flip_stripLines (T : Set (ℝ × ℝ)) (m n : ℕ) :
    (fun z : ℝ × ℝ => (6 - z.1, z.2)) '' stripLines n m T =
      sectorMap '' (Neg.neg '' (sectorInv '' (mirror (netHeight 1) '' T))) ∪
        (strandLines n (Icc (-24) (-2)) ∪ strandLines m (Icc 9 24)) := by
  have hm : mirror (netHeight 1) '' (mirror (netHeight 1) '' T) = T := by
    simp [image_image, mirror]
  rw [image_neg_sectorInv, ← image_image_mirror, hm, stripLines, image_union, image_union,
    flip_strandLines, flip_strandLines, union_assoc]

/-- The picture of the strip with two tangles lies in the strip, also when it is turned by half. -/
theorem abs_le_of_mem_neg_sectorSet {T₁ T₂ : Set (ℝ × ℝ)} {M : PlanarMatching m (petalSize ![e])}
    {R : PlanarMatching (petalSize ![e']) n} {k₁ k₂ : ℕ}
    (h₁ : IsPlanarTangle (cableRow (3 / 2) m) (petalRow ![e]) (-2) (-(4 / 5)) T₁ M k₁)
    (h₁x : ∀ z ∈ T₁, |z.1 - 3| < 2)
    (h₂ : IsPlanarTangle (petalRow ![e']) (cableRow (3 / 2) n) (netHeight 1 + 4 / 5) 9 T₂ R k₂)
    (h₂x : ∀ z ∈ T₂, |z.1 - 3| < 2) :
    ∀ w ∈ Neg.neg '' sectorSet B T₁ T₂, |w.1| ≤ 1 ∧ |w.2| ≤ 1 := by
  have hY : (netHeight 1 : ℝ) = 7 := by norm_num [netHeight]
  have hstr : ∀ {a : ℕ} {z : ℝ × ℝ}, z ∈ ⋃ i, petalStrand ![a] 0 i →
      |z.1 - 3| < 2 ∧ z.2 ∈ Icc (-2 : ℝ) 9 := fun {a z} hz => by
    obtain ⟨top, ht, h⟩ := exists_web_strands a
    obtain ⟨h3, h4⟩ := h.snd_mem (by linarith [ht.1]) hz
    exact ⟨(strands_bounds hz).1.trans (by norm_num), by linarith, by linarith [ht.2]⟩
  have key : ∀ z ∈ T₁ ∪ (⋃ s, ⋃ w, sidePiece B 0 s w) ∪ T₂,
      |z.1 - 3| < 2 ∧ z.2 ∈ Icc (-2 : ℝ) 9 := by
    rintro z ((hz | hz) | hz)
    · have h := tangle_level_mem h₁ hz
      exact ⟨h₁x z hz, h.1, by linarith [h.2]⟩
    · have hz' := (strands_union_eq B).symm.subset (.inl hz)
      rcases hz' with hz' | ⟨q, hq, rfl⟩
      · exact hstr hz'
      · obtain ⟨h3, h4, h5⟩ := hstr hq
        rw [mirror, hY]
        exact ⟨h3, by linarith, by linarith⟩
    · have h := tangle_level_mem h₂ hz
      exact ⟨h₂x z hz, by linarith [h.1], h.2⟩
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  obtain ⟨h3, h4, h5⟩ := key z hz
  obtain ⟨h6, h7⟩ := abs_lt.1 h3
  simp only [sectorInv, Prod.fst_neg, Prod.snd_neg, abs_neg, abs_le]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- The lines of two cables beside the strip, turned by half. -/
theorem image_stripTails (m n : ℕ) :
    Neg.neg '' stripTails (stripRow (cableRow (3 / 2) m)) (stripRow (cableRow (3 / 2) n)) =
      stripTails (stripRow (cableRow (3 / 2) n)) (stripRow (cableRow (3 / 2) m)) := by
  have h : ∀ {c : ℕ} (r : Fin c),
      stripRow (cableRow (3 / 2) c) r.rev = -stripRow (cableRow (3 / 2) c) r := fun r => by
    simp only [stripRow, cableRow, Skein.cableCentre_rev]
    ring
  have hs : ∀ m n, Neg.neg '' stripTails (stripRow (cableRow (3 / 2) m))
      (stripRow (cableRow (3 / 2) n)) ⊆
        stripTails (stripRow (cableRow (3 / 2) n)) (stripRow (cableRow (3 / 2) m)) := by
    rintro m n _ ⟨z, ⟨hz, r, hr⟩ | ⟨hz, r, hr⟩, rfl⟩
    · exact .inr ⟨le_neg.2 hz, r.rev, by rw [h, ← hr]; rfl⟩
    · exact .inl ⟨neg_le_neg hz, r.rev, by rw [h, ← hr]; rfl⟩
  exact subset_antisymm (hs m n) fun z hz => ⟨_, hs n m ⟨z, hz, rfl⟩, neg_neg z⟩

/-! ### Links in turned coordinates -/

section Links

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {Φ : Space → M}
  (hΦ : ContMDiff (𝓡 3) I ∞ Φ)
include hΦ

/-- Flat points over the strip, in coordinates turned by half. -/
theorem framed_comp_spaceHalfTurn (T : Set (ℝ × ℝ)) :
    framed I ((Φ ∘ spaceHalfTurn) ∘ slabMap sectorMap) '' planarLift T =
      framed I (Φ ∘ slabMap sectorMap) '' planarLift (Neg.neg '' T) := by
  let L : Space →L[ℝ] Space := LinearMap.toContinuousLinearMap
    { toFun := fun p => !₂[-p 0, -p 1, p 2]
      map_add' := fun p q => by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun c p => by ext i; fin_cases i <;> simp }
  have hL : ∀ p, L p = !₂[-p 0, -p 1, p 2] := fun p => rfl
  have hψ : ContMDiff (𝓡 3) I ∞ (Φ ∘ slabMap sectorMap) :=
    hΦ.comp Canon.BHMVPlanar.isPositiveEmbedding_slabMap_sectorMap.2.1
  have hcomp : (Φ ∘ spaceHalfTurn) ∘ slabMap sectorMap = (Φ ∘ slabMap sectorMap) ∘ L := by
    funext p
    refine congrArg Φ ?_
    ext i
    fin_cases i <;> simp [spaceHalfTurn, slabMap, sectorMap, hL] <;> ring
  have hv : L vertical = vertical := by
    ext i
    fin_cases i <;> simp [hL, vertical]
  have hfr : ∀ p, framed I ((Φ ∘ spaceHalfTurn) ∘ slabMap sectorMap) (p, vertical) =
      framed I (Φ ∘ slabMap sectorMap) (L p, vertical) := fun p => by
    rw [framed, hcomp, tangentMap_comp_at _ (hψ.mdifferentiableAt (by simp))
      (L.contMDiff.mdifferentiableAt (n := ∞) (by simp))]
    refine congrArg (tangentMap (𝓡 3) I _) (Bundle.TotalSpace.ext rfl (heq_of_eq ?_))
    show mfderiv (𝓡 3) (𝓡 3) L p vertical = vertical
    rw [mfderiv_eq_fderiv, L.fderiv]
    exact hv
  ext z
  constructor
  · rintro ⟨⟨p, _⟩, ⟨hT, h2, rfl⟩, rfl⟩
    exact ⟨(L p, vertical), ⟨⟨_, hT, rfl⟩, h2, rfl⟩, (hfr p).symm⟩
  · rintro ⟨⟨p, _⟩, ⟨⟨u, hT, hu⟩, h2, rfl⟩, rfl⟩
    have hp : L (L p) = p := by
      ext i
      fin_cases i <;> simp [hL]
    refine ⟨(L p, vertical), ⟨?_, h2, rfl⟩, (hfr _).trans (by rw [hp])⟩
    exact mem_of_eq_of_mem (neg_eq_iff_eq_neg.1 hu).symm hT

/-- **Flat sets in coordinates turned by half.** -/
theorem flatLinkSet_comp (W : Set (ℝ × ℝ)) (m n : ℕ) :
    flatLinkSet I (Φ ∘ spaceHalfTurn) (cableRow (3 / 2) m) (cableRow (3 / 2) n) W =
      framed I (Φ ∘ slabMap sectorMap) '' planarLift (Neg.neg '' W ∪
        stripTails (stripRow (cableRow (3 / 2) n)) (stripRow (cableRow (3 / 2) m))) := by
  rw [flatLinkSet, framed_comp_spaceHalfTurn hΦ, image_union, image_stripTails]

/-- **Two lollipops in coordinates turned by half.** -/
theorem sectorLinkSet_comp (T₁ T₂ : Set (ℝ × ℝ)) {σ : Finset ℝ} (hσ : ∀ t ∈ σ, |t| < 3 / 4)
    (m n : ℕ) :
    sectorLinkSet I (Φ ∘ spaceHalfTurn) B (cableRow (3 / 2) m) (cableRow (3 / 2) n) T₁ T₂ σ =
      framed I (Φ ∘ slabMap sectorMap) '' planarLift (Neg.neg '' sectorSet B T₁ T₂ ∪
        stripTails (stripRow (cableRow (3 / 2) n)) (stripRow (cableRow (3 / 2) m))) ∪
      framed I (Φ ∘ slabMap (halfTurn ∘ (B 0).chart)) ''
        (planarLift {p | (∃ r, p.1 = (B 0).row r) ∧ |p.2| < 1} ∪ ⋃ t ∈ σ, meridianAt t) := by
  have hG : (Φ ∘ spaceHalfTurn) ∘ slabMap (B 0).chart = Φ ∘ slabMap (halfTurn ∘ (B 0).chart) := rfl
  rw [sectorLinkSet, framed_comp_spaceHalfTurn hΦ, image_union, image_stripTails, hG]
  congr 2
  ext q
  constructor
  · rintro ⟨⟨hq, h2, hv⟩ | hq, hb⟩
    · obtain ⟨r, -, hr⟩ := Finset.mem_image.1 hq
      exact .inl ⟨⟨⟨r, hr.symm⟩, hb 1⟩, h2, hv⟩
    · exact .inr hq
  · rintro (⟨⟨⟨r, hr⟩, h1⟩, h2, hv⟩ | hq)
    · refine ⟨.inl ⟨Finset.mem_image.2 ⟨r, Finset.mem_univ r, hr.symm⟩, h2, hv⟩, fun i => ?_⟩
      fin_cases i
      · exact (congrArg abs hr).trans_lt (((B 0).abs_pos_lt _).trans (by norm_num))
      · exact h1
      · simp [h2]
    · refine ⟨.inr hq, fun i => ?_⟩
      obtain ⟨t, ht, s, rfl⟩ := mem_iUnion₂.1 hq
      have h : ∀ x : ℝ, |x| ≤ 1 → |3 / 4 * x| < 1 := fun x hx => by
        rw [abs_mul, abs_of_pos (by norm_num)]
        linarith
      fin_cases i
      · exact h _ (Real.abs_cos_le_one s)
      · exact (hσ t ht).trans (by norm_num)
      · exact (abs_neg _).trans_lt (h _ (Real.abs_sin_le_one s))

end Links

end FurtherTheorems.GraphLikeBasis

end
