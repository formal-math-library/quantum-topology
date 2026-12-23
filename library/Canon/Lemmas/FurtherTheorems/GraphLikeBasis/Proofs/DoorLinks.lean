/-
The links of lollipops round a hole of a cut cylinder.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.BackwardPoints
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.DoorLollipops
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.DoorRings
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.FlippedPictures
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.RingBands
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.TurnedSets
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.WindowLinks

/-!
# Links of lollipops round a hole

The cylinder over a surface with one banded point is cut round a hole below the lines over the
point.  A lower lollipop, an upper one and rings round its petals make links in the gluings of the
cylinder.  In coordinates turned by half they consist of two lollipops round one hole, and the
tangles drawn over the point are flat.

## Main results

* `FurtherTheorems.GraphLikeBasis.IsDoorChart.exists_links`
-/

noncomputable section

open BordismB hiding cylinder
open Bundle Function GilmerMasbaum Set
open Canon (PlanarMatching)
open Canon.BHMVPlanar (PetalBox flatLinkSet mirror netHeight petalCentre petalRow sectorInv
  sectorLinkSet sectorMap sectorSet slabMap)
open Canon.PlanarMatching (petalSize)
open Canon.Skein (IsPlanarTangle IsPositiveEmbedding)
open Canon.Skein.LineKink (Space framed)
open FurtherNotions.QuantumAction (cylinder)
open WRT (BandedPoints PointFilling cableRow)
open scoped Manifold ContDiff

namespace FurtherTheorems.GraphLikeBasis

variable {S T : ExtendedSurface} {P : BandedPoints S} {i : Fin P.count}

/-- A tangle drawn at the only banded point is a flat picture. -/
theorem IsDrawnTangle.exists_picture (hP : P.count = 1) {c c' : Fin P.count → ℕ}
    {Z : Fin P.count → Set (ℝ × ℝ)} {V : Set (cylinder S).toBordismB.carrier}
    (h : IsDrawnTangle P c c' Z V) (i : Fin P.count) :
    ∃ (N M : ℕ) (b : Fin N → ℝ × ℝ → ℝ × ℝ) (a : Fin M → ℝ × ℝ → ℝ × ℝ),
      IsFlatPicture (c i) (c' i) (stripLines (c i) (c' i) (Z i)) b a ∧
        V = pictureChart P stripLevel i '' (Skein.bandSet b ∪ Skein.arcSet a) := by
  have : Subsingleton (Fin P.count) := by rw [hP]; infer_instance
  obtain ⟨N, M, b, a, hp, rfl⟩ := h
  refine ⟨N i, M i, b i, a i, hp i, subset_antisymm (iUnion_subset fun l => ?_)
    (subset_iUnion_of_subset i subset_rfl)⟩
  rw [Subsingleton.elim l i]

/-- The strip over a banded point run backwards is the strip with left and right exchanged. -/
theorem pictureChart_backwardPoints (θ : ℝ → ℝ) (z : ℝ × ℝ) :
    pictureChart (backwardPoints P) θ i (6 - z.1, z.2) = pictureChart P θ i z := by
  have h : -((6 - z.1 - 3) / (3 / 2)) = (z.1 - 3) / (3 / 2) := by ring
  exact congrArg (fun t => (cylinderDiffeomorph S.surface).symm
    (projIcc 0 1 zero_le_one (θ z.2), P.interval i t)) h

/-- The coordinates round a hole at the levels of the strip, with left and right exchanged. -/
def windowTurn (p : Space) : Space := !₂[6 - p 0, p 1 - 7, 1 - p 2]

/-- The rings in the coordinates with left and right exchanged. -/
theorem windowTurn_slabMap (G : ℝ × ℝ → ℝ × ℝ) (q : Space) :
    windowTurn (slabMap (halfTurn ∘ G) q) = turnOver (slabMap G q) := by
  ext k
  fin_cases k <;> simp [windowTurn, slabMap, halfTurn, turnOver]

variable {c : Fin P.count → ℕ} {D : ExtendedBordismB S T} {C : ExtendedBordismB T S}
  {l₁ : D.toBordismB.carrier → (cylinder S).toBordismB.carrier}
  {l₂ : C.toBordismB.carrier → (cylinder S).toBordismB.carrier}
  {Φ : Space → (cylinder S).toBordismB.carrier} {τ : ℝ → ℝ} {d : ℝ}

/-- Rings at levels below three quarters. -/
theorem ringSet_subset {σ : Finset ℝ} {η : ℝ} (hσ : ∀ t ∈ σ, |t| + η < 3 / 4) :
    ringSet σ η ⊆ {q | q 0 ^ 2 + q 2 ^ 2 = 9 / 16 ∧ |q 1| ≤ 4 / 5} := by
  rintro q ⟨h, t, ht, h1⟩
  refine ⟨h, ?_⟩
  have := abs_add_le (q 1 - t) t
  rw [sub_add_cancel] at this
  linarith [hσ t ht]

/-- The rings do not meet the incoming part. -/
theorem IsDoorChart.disjoint_rings (hΦ : IsDoorChart P i (range l₁) (range l₂) Φ τ d) {a b : ℕ}
    (B : PetalBox (netHeight 1) (petalCentre (0 : Fin 1)) a b) :
    Disjoint ((Φ ∘ turnOver ∘ slabMap B.chart) '' {q | q 0 ^ 2 + q 2 ^ 2 = 9 / 16 ∧ |q 1| ≤ 4 / 5})
      (range l₁) := by
  rw [disjoint_left]
  rintro _ ⟨q, ⟨hq, -⟩, rfl⟩
  have := sq_abs (q 0)
  have := sq_abs (q 2)
  have := abs_nonneg (q 0)
  have := abs_nonneg (q 2)
  refine hΦ.ring_notMem B (by nlinarith) ?_
  by_contra! h
  nlinarith

/-- **Bands of the rings round a box.** -/
theorem IsDoorChart.exists_bands (hΦ : IsDoorChart P i (range l₁) (range l₂) Φ τ d) {a b : ℕ}
    (B : PetalBox (netHeight 1) (petalCentre (0 : Fin 1)) a b) {σ : Finset ℝ} {η : ℝ} (hη : 0 < η)
    (hσ : ∀ t ∈ σ, ∀ t' ∈ σ, t ≠ t' → 2 * η < |t - t'|) :
    ∃ (k : ℕ) (b : Fin k → ℝ × ℝ → (cylinder S).toBordismB.carrier)
      (W : (cylinder S).toBordismB.carrier → Space), Skein.IsBandFamily (𝓡∂ (2 + 1)) b ∧
      Skein.bandSet b = (Φ ∘ turnOver ∘ slabMap B.chart) '' ringSet σ η ∧
      (∀ j u, Canon.Skein.BoxAlgebra.IsFieldAlong (𝓡∂ (2 + 1)) (b j) u W) ∧
      (fun x => (⟨x, W x⟩ : TangentBundle (𝓡∂ (2 + 1)) (cylinder S).toBordismB.carrier)) ''
        Canon.Skein.BoxAlgebra.coreSet b = framed (𝓡∂ (2 + 1))
          (Φ ∘ turnOver ∘ slabMap B.chart) '' ⋃ t ∈ σ, Canon.Skein.Encircling.meridianAt t := by
  obtain ⟨e1, e2, e3⟩ := IntegralForm.isPositiveEmbedding_iff.1 (hΦ.isPositiveEmbedding_ring B)
  have hψd : IsLocalDiffeomorph (𝓡 3) (𝓡∂ (2 + 1)) ∞ (Φ ∘ turnOver ∘ slabMap B.chart) :=
      fun q => by
    have e : Φ ∘ turnOver ∘ slabMap B.chart = (cylinder S).toBordismB.toOtherDiffeomorph.symm ∘
        ((cylinder S).toBordismB.toOtherDiffeomorph ∘ Φ) ∘ turnOver ∘ slabMap B.chart :=
      funext fun y => ((cylinder S).toBordismB.toOtherDiffeomorph.symm_apply_apply _).symm
    rw [e]
    exact (IntegralForm.isLocalDiffeomorph_of_preserves e1 e3 q).comp _ _
      ((cylinder S).toBordismB.toOtherDiffeomorph.symm.isLocalDiffeomorph _)
  exact exists_ringBands (fun q => (hψd q).contMDiffAt) (Injective.of_comp (f :=
    (cylinder S).toBordismB.toOtherDiffeomorph) e2)
    (fun q => ((hψd q).mfderivToContinuousLinearEquiv (by simp)).injective)
    (fun q => isInteriorPoint_of_level (hΦ.level_mem _)) hη hσ

/-- **Links of two lollipops round a hole.**  The lower lollipop `j`, the upper one `r` and `k`
rings are the set of two lollipops with meridians, and the drawn tangle `v` is a flat set. -/
theorem IsDoorChart.exists_links (hP : P.count = 1)
    (hΦ : IsDoorChart P i (range l₁) (range l₂) Φ τ d)
    (hτ : ∀ v ∈ Icc (-22 : ℝ) 22, τ (v - 7) = stripLevel v) {a b m n : ℕ}
    (B : ∀ j, PetalBox (netHeight 1) (petalCentre j) (![a] j) (![b] j)) {ι κ ν : Type}
    {T₁ : ι → Set (ℝ × ℝ)} {M₁ : ι → PlanarMatching m (petalSize ![a])} {k₁ : ι → ℕ}
    (hT₁ : ∀ j, IsPlanarTangle (cableRow (3 / 2) m) (petalRow ![a]) (-2) (-(4 / 5)) (T₁ j) (M₁ j)
      (k₁ j)) (hT₁' : ∀ j, ∀ z ∈ T₁ j, |z.1 - 3| < 2)
    {T₂ : κ → Set (ℝ × ℝ)} {M₂ : κ → PlanarMatching (petalSize ![b]) n} {k₂ : κ → ℕ}
    (hT₂ : ∀ r, IsPlanarTangle (petalRow ![b]) (cableRow (3 / 2) n) (netHeight 1 + 4 / 5) 9 (T₂ r)
      (M₂ r) (k₂ r)) (hT₂' : ∀ r, ∀ z ∈ T₂ r, |z.1 - 3| < 2)
    {W : ι → Set D.toBordismB.carrier} (hW : ∀ j, IsLowerLollipop P i c l₁ l₂ a m (T₁ j) (W j))
    {V : κ → Set (cylinder S).toBordismB.carrier}
    (hV : ∀ r, IsDrawnTangle P (update c i n) (fun _ => 0) (fun _ => upperDrawing b (T₂ r)) (V r))
    (hV₁ : ∀ r, Disjoint (V r) (range l₁))
    (hV₂ : ∀ r, Disjoint (V r) ((Φ ∘ turnOver ∘ slabMap (B 0).chart) ''
      {q : Space | q 0 ^ 2 + q 2 ^ 2 = 9 / 16 ∧ |q 1| ≤ 4 / 5}))
    {σ : ℕ → Finset ℝ} {η : ℕ → ℝ} (hσ : ∀ k, (σ k).card = k ∧ 0 < η k ∧
      ∀ t ∈ σ k, |t| + η k < 3 / 4 ∧ ∀ t' ∈ σ k, t ≠ t' → 2 * η k < |t - t'|)
    {Z : ν → Fin P.count → Set (ℝ × ℝ)}
    (hZ : ∀ v, ∀ z ∈ Z v i, |z.1 - 3| < 3 / 2 ∧ z.2 ∈ Icc (-2 : ℝ) 9)
    {U : ν → Set (cylinder S).toBordismB.carrier}
    (hU : ∀ v, IsDrawnTangle P (update c i n) (update c i m) (Z v) (U v))
    (F : PointFilling (P.recolour (update c i m)))
    (t : PointFilling.Test (P.recolour (update c i n))) (WZ : ExtendedBordismB F.1.1 S)
    {j₁ : F.2.1.toBordismB.carrier → WZ.toBordismB.carrier}
    {j₂ : (cylinder S).toBordismB.carrier → WZ.toBordismB.carrier}
    {X : ExtendedBordismB F.1.1 t.1.1} {g₁ : WZ.toBordismB.carrier → X.toBordismB.carrier}
    {g₂ : t.2.1.toBordismB.carrier → X.toBordismB.carrier}
    (hj : F.2.1.IsGluing (cylinder S) WZ j₁ j₂) (hg : WZ.IsGluing t.2.1 X g₁ g₂) :
    ∃ (Φ' : Space → X.toBordismB.toOther.carrier)
      (O : Set (TangentBundle (Canon.collarModel 2) X.toBordismB.toOther.carrier))
      (L : ι → κ → ℕ → Canon.FramedLink (Canon.collarModel 2) X.toBordismB.toOther.carrier)
      (L' : ν → Canon.FramedLink (Canon.collarModel 2) X.toBordismB.toOther.carrier),
      IsPositiveEmbedding (I := Canon.collarModel 2) X.toBordismB.toOther.orientation Φ' ∧
      Disjoint (TotalSpace.proj '' O) (range Φ') ∧
      (∀ j r k, (L j r k).support = O ∪ sectorLinkSet (Canon.collarModel 2) Φ' B
        (cableRow (3 / 2) m) (cableRow (3 / 2) n) (T₁ j) (T₂ r) (σ k)) ∧
      (∀ v, (L' v).support = O ∪ flatLinkSet (Canon.collarModel 2) Φ' (cableRow (3 / 2) m)
        (cableRow (3 / 2) n) (sectorInv '' (mirror (netHeight 1) '' Z v i))) ∧
      (∀ j r k, WRT.IsSwept X (L j r k) (g₁ '' (j₁ '' F.2.2.1 ∪ j₂ '' (l₁ '' W j ∪ (V r ∪
        (Φ ∘ turnOver ∘ slabMap (B 0).chart) '' ringSet (σ k) (η k)))) ∪ g₂ '' t.2.2.1)) ∧
      ∀ v, WRT.IsSwept X (L' v) (g₁ '' (j₁ '' F.2.2.1 ∪ j₂ '' U v) ∪ g₂ '' t.2.2.1) := by
  classical
  set ψ := Φ ∘ turnOver ∘ slabMap (B 0).chart with hψ
  -- the pictures of the tangles
  have hlow := fun j => (hW j).isDrawnTangle.exists_picture hP i
  have hupp := fun r => (hV r).exists_picture hP i
  have hmid := fun v => (hU v).exists_picture hP i
  simp only [update_self] at hlow hupp hmid
  choose N₁ M₁' b₁ a₁ hp₁ he₁ using hlow
  choose N₂ M₂' b₂ a₂ hp₂ he₂ using hupp
  choose N₃ M₃' b₃ a₃ hp₃ he₃ using hmid
  let pic : (ι × κ × ℕ) ⊕ ν → Set (ℝ × ℝ) := Sum.elim
    (fun z => Skein.bandSet (b₂ z.2.1) ∪ Skein.arcSet (a₂ z.2.1) ∪
      (Skein.bandSet (b₁ z.1) ∪ Skein.arcSet (a₁ z.1)))
    fun v => Skein.bandSet (b₃ v) ∪ Skein.arcSet (a₃ v)
  let Y : (ι × κ × ℕ) ⊕ ν → Set (ℝ × ℝ) := Sum.elim
    (fun z => Neg.neg '' sectorSet B (T₁ z.1) (T₂ z.2.1))
    fun v => Neg.neg '' (sectorInv '' (mirror (netHeight 1) '' Z v i))
  let R : (ι × κ × ℕ) ⊕ ν → Set (ℝ × ℝ) := Sum.elim
    (fun _ => {p | (∃ r, p.1 = (B 0).row r) ∧ |p.2| < 1}) fun _ => ∅
  let s : (ι × κ × ℕ) ⊕ ν → Finset ℝ := Sum.elim (fun z => σ z.2.2) fun _ => ∅
  have hpic : ∀ z, ∃ (N M : ℕ) (b : Fin N → ℝ × ℝ → ℝ × ℝ) (a : Fin M → ℝ × ℝ → ℝ × ℝ),
      IsFlatPicture n m (sectorMap '' Y z ∪ (halfTurn ∘ (B 0).chart) '' R z ∪
        (strandLines n (Icc (-24) (-2)) ∪ strandLines m (Icc 9 24))) b a ∧
        Skein.bandSet b ∪ Skein.arcSet a = (fun z : ℝ × ℝ => (6 - z.1, z.2)) '' pic z := by
    rintro (⟨j, r, k⟩ | v)
    · obtain ⟨N, M, b, a, h, he⟩ := (hp₂ r).exists_union (hp₁ j) (disjoint_left.2 fun z hz hz' =>
        disjoint_left.1 (hV₁ r) (he₂ r ▸ mem_image_of_mem _ hz)
          (image_subset_range l₁ (W j) (he₁ j ▸ mem_image_of_mem _ hz')))
      obtain ⟨b', a', h', he'⟩ := exists_flipped_picture h
      rw [flip_lollipops B] at h'
      exact ⟨N, M, b', a', h', he'.trans (by rw [he]; rfl)⟩
    · obtain ⟨b', a', h', he'⟩ := exists_flipped_picture (hp₃ v)
      rw [flip_stripLines] at h'
      exact ⟨_, _, b', a', by simpa [Y, R] using h', he'⟩
  choose N M b a hpic hpics using hpic
  -- the bands of the rings
  have hring : ∀ z, ∃ (k : ℕ) (b : Fin k → ℝ × ℝ → (cylinder S).toBordismB.carrier)
      (W : (cylinder S).toBordismB.carrier → Space), Skein.IsBandFamily (𝓡∂ (2 + 1)) b ∧
      Skein.bandSet b = ψ '' ringSet (s z) (Sum.elim (fun z => η z.2.2) (fun _ => 1) z) ∧
      (∀ j u, Canon.Skein.BoxAlgebra.IsFieldAlong (𝓡∂ (2 + 1)) (b j) u W) ∧
      (fun x => (⟨x, W x⟩ : TangentBundle (𝓡∂ (2 + 1)) (cylinder S).toBordismB.carrier)) ''
        Canon.Skein.BoxAlgebra.coreSet b =
          framed (𝓡∂ (2 + 1)) ψ '' ⋃ t ∈ s z, Canon.Skein.Encircling.meridianAt t := by
    rintro (z | v)
    · exact hΦ.exists_bands (B 0) (hσ _).2.1 fun t ht => ((hσ _).2.2 t ht).2
    · exact hΦ.exists_bands (B 0) one_pos (by simp [s])
  choose k₀ b₀ W₀ hb₀ hb₀s hW₀ hcore using hring
  have hψe : (Φ ∘ windowTurn) ∘ slabMap (halfTurn ∘ (B 0).chart) = ψ :=
    funext fun q => congrArg Φ (windowTurn_slabMap _ q)
  -- the coordinates with left and right exchanged
  have hturn : IsPositiveEmbedding (Canon.standardOrientation 3) windowTurn :=
    isPositiveEmbedding_scale (s := ![-1, 1, -1]) (c := ![6, -7, 1]) (by simp) fun p k => by
      fin_cases k <;> simp [windowTurn] <;> ring
  have hflat : ∀ z ∈ Icc (3 / 2 : ℝ) (9 / 2) ×ˢ Icc (-22 : ℝ) 22,
      (Φ ∘ windowTurn) !₂[z.1, z.2, 1 / 2] = pictureChart (backwardPoints P) stripLevel i z := by
    intro z hz
    have h := hΦ.chart_eq hτ (z := (6 - z.1, z.2))
      ⟨⟨by linarith [hz.1.2], by linarith [hz.1.1]⟩, hz.2⟩
    rw [← pictureChart_backwardPoints, sub_sub_cancel] at h
    rw [← h]
    refine congrArg Φ ?_
    ext k
    fin_cases k <;> simp [windowTurn]
    norm_num
  have hpt : ∀ z ∈ pictureWindow, ∀ p : Space,
      (Φ ∘ windowTurn) p = pictureChart (backwardPoints P) stripLevel i z →
        p 0 = z.1 ∧ p 2 = 1 / 2 ∧ stripLevel z.2 = τ (p 1 - 7) := by
    intro z hz p hp
    have hz1 : 6 - z.1 ∈ Icc (3 / 2 : ℝ) (9 / 2) := ⟨by linarith [hz.1.2], by linarith [hz.1.1]⟩
    obtain ⟨c1, c2⟩ := pictureChart_coords (P := P) (p := (6 - z.1, z.2)) stripLevel_spec.1 i hz.2
    rw [← pictureChart_backwardPoints, sub_sub_cancel, ← hp] at c1 c2
    obtain ⟨h0, h2⟩ := hΦ.eq_of_interval _ _ (window_arg_mem hz1) c2
    obtain ⟨h1, -⟩ := hΦ.line _ (window_arg_mem hz1) (p 1 - 7)
    have h0' : 6 - p 0 = 3 + 3 / 2 * ((6 - z.1 - 3) / (3 / 2)) := h0
    have h2' : 1 - p 2 = 1 / 2 := h2
    refine ⟨by linarith, by linarith, c1.symm.trans (Eq.trans ?_ h1)⟩
    refine congrArg (fun q => ((cylinderDiffeomorph S.surface (Φ q)).1 : ℝ)) ?_
    ext k
    fin_cases k
    exacts [h0, rfl, h2]
  have hG : ContDiff ℝ ∞ (halfTurn ∘ (B 0).chart) :=
    ((contDiff_const.sub contDiff_fst).prodMk (contDiff_const.sub contDiff_snd)).comp (B 0).contDiff
  have hGw : ∀ q : ℝ × ℝ, |q.1| ≤ 1 →
      |((halfTurn ∘ (B 0).chart) q).1| ≤ 10 ∧ |((halfTurn ∘ (B 0).chart) q).2| ≤ 10 := by
    intro q hq
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := (B 0).chart_mem q hq
    simp only [netHeight, petalCentre, Nat.cast_one, Fin.val_zero, Nat.cast_zero] at h1 h2 h4
    constructor <;> refine abs_le.2 ⟨?_, ?_⟩ <;> simp only [comp_apply, halfTurn] <;> linarith
  have hY : ∀ z, ∀ w ∈ Y z, |w.1| ≤ 1 ∧ |w.2| ≤ 1 := by
    rintro (⟨j, r, k⟩ | v)
    · exact abs_le_of_mem_neg_sectorSet B (hT₁ j) (hT₁' j) (hT₂ r) (hT₂' r)
    · rintro _ ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
      obtain ⟨h1, h2, h3⟩ := hZ v z hz
      obtain ⟨h4, h5⟩ := abs_lt.1 h1
      simp only [sectorInv, mirror, netHeight, Nat.cast_one, Prod.fst_neg, Prod.snd_neg, abs_neg,
        abs_le]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have hR : ∀ z, ∀ q ∈ R z, |q.1| ≤ 1 := by
    rintro (z | v) q hq
    exacts [abs_le_of_row (B := B 0) hq.1, hq.elim]
  have hs : ∀ z, ∀ u ∈ s z, |u| < 3 / 4 := by
    rintro (⟨j, r, k⟩ | v) u hu
    · linarith [((hσ k).2.2 u hu).1, (hσ k).2.1]
    · simp [s] at hu
  have hi₀ : ∀ z j u v, |v| ≤ 1 → (𝓡∂ (2 + 1)).IsInteriorPoint (b₀ z j (u, v)) := by
    intro z j u v hv
    obtain ⟨q, -, hq⟩ := (hb₀s z).subset ⟨j, u, v, hv, rfl⟩
    exact hq ▸ isInteriorPoint_of_level (hΦ.level_mem _)
  have hchart : ∀ z, pictureChart (backwardPoints P) stripLevel i ''
      (Skein.bandSet (b z) ∪ Skein.arcSet (a z)) = pictureChart P stripLevel i '' pic z := by
    intro z
    rw [hpics, image_image]
    exact image_congr fun w _ => pictureChart_backwardPoints _ w
  have hinl : ∀ j r k, pictureChart P stripLevel i '' pic (.inl (j, r, k)) = V r ∪ l₁ '' W j :=
    fun j r k => (image_union _ _ _).trans (congrArg₂ (· ∪ ·) (he₂ r).symm (he₁ j).symm)
  have hsub : ∀ k, ψ '' ringSet (σ k) (η k) ⊆
      ψ '' {q | q 0 ^ 2 + q 2 ^ 2 = 9 / 16 ∧ |q 1| ≤ 4 / 5} := fun k =>
    image_mono (ringSet_subset fun t ht => ((hσ k).2.2 t ht).1)
  have hd : ∀ z, Disjoint (Skein.bandSet (b₀ z)) (pictureChart (backwardPoints P) stripLevel i ''
      (Skein.bandSet (b z) ∪ Skein.arcSet (a z))) := by
    rintro (⟨j, r, k⟩ | v)
    · refine cast (congrArg₂ Disjoint (hb₀s _).symm ((hchart _).trans (hinl j r k)).symm) ?_
      exact disjoint_union_right.2 ⟨(hV₂ r).symm.mono_left (hsub k),
        ((hΦ.disjoint_rings (B 0)).mono_left (hsub k)).mono_right (image_subset_range _ _)⟩
    · refine cast (congrArg₂ Disjoint (hb₀s _).symm rfl) ?_
      simp [s, ringSet]
  obtain ⟨Φ', O, L, hΦ', hO, hL, hs'⟩ := exists_windowLinks (P := backwardPoints P) hP i
    stripLevel_spec.1 (Φ := Φ ∘ windowTurn) (τ := fun v => τ (v - 7))
    (IntegralForm.isPositiveEmbedding_change hΦ.isPositiveEmbedding hturn)
    (fun q => isInteriorPoint_of_level (hΦ.level_mem _)) (fun v hv => (hτ v hv).symm) hflat hpt
    (G := halfTurn ∘ (B 0).chart) hG hGw (c := update c i n) (c' := update c i m)
    (update_self ..) (update_self ..)
    ⟨F.1, F.2.1, F.2.2.1, (isTangle_backwardPoints_iff _).2 F.2.2.2⟩
    ⟨t.1, t.2.1, t.2.2.1, (isTangle_backwardPoints_iff _).2 t.2.2.2⟩ WZ hj hg hpic hY hR
    (s := s) hs hb₀ hi₀ hW₀ (fun z => (hcore z).trans (congrArg (fun f => framed (𝓡∂ (2 + 1)) f ''
      ⋃ t ∈ s z, Canon.Skein.Encircling.meridianAt t) hψe.symm)) hd
  refine ⟨Φ' ∘ spaceHalfTurn, O, fun j r k => L (.inl (j, r, k)), fun v => L (.inr v), ?_,
    hO.mono_right (range_comp_subset_range _ _), fun j r k => ?_, fun v => ?_, fun j r k => ?_,
    fun v => ?_⟩
  · exact IntegralForm.isPositiveEmbedding_change hΦ' (isPositiveEmbedding_scale (s := ![-1, -1, 1])
      (c := ![6, 7, 0]) (by simp) fun p k => by fin_cases k <;> simp [spaceHalfTurn] <;> ring)
  · exact (hL _).trans (congrArg (O ∪ ·) (sectorLinkSet_comp B hΦ'.2.1 (T₁ j) (T₂ r)
      (hs (.inl (j, r, k))) m n).symm)
  · refine (hL _).trans (congrArg (O ∪ ·) (Eq.trans ?_ (flatLinkSet_comp hΦ'.2.1 _ m n).symm))
    simp [Y, R, s, Canon.Skein.Encircling.planarLift]
  · refine cast (congrArg (fun U => WRT.IsSwept X _ (g₁ '' (j₁ '' F.2.2.1 ∪ j₂ '' U) ∪
      g₂ '' t.2.2.1)) ((congrArg₂ (· ∪ ·) (hb₀s _) ((hchart _).trans (hinl j r k))).trans ?_))
      (hs' (.inl (j, r, k)))
    exact (union_comm _ _).trans ((congrArg (· ∪ _) (union_comm _ _)).trans (union_assoc _ _ _))
  · refine cast (congrArg (fun U => WRT.IsSwept X _ (g₁ '' (j₁ '' F.2.2.1 ∪ j₂ '' U) ∪
      g₂ '' t.2.2.1)) ((congrArg₂ (· ∪ ·) (hb₀s _)
        ((hchart (.inr v)).trans (he₃ v).symm)).trans ?_)) (hs' (.inr v))
    simp [s, ringSet]

end FurtherTheorems.GraphLikeBasis

end
