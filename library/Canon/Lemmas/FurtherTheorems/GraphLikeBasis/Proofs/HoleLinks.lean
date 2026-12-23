/-
Links of tangles drawn at one banded point with rings round a hole beside them.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.DoorLollipops
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.DoorRings
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.FlippedPictures
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.RingBands
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.TurnedSets
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.WindowLinks

/-!
# Links of drawn tangles and rings

The cylinder over a surface with one banded point is cut along a hole.  Tangles drawn at the point,
with rings in the coordinates round the hole beside them, are carried through gluings of a filling,
the cylinder and a test.  The framed points of their links are those of the drawings, read with left
and right exchanged, and the meridians.

## Main results

* `FurtherTheorems.GraphLikeBasis.IsDrawnTangle.union`: two drawings from one end each make one.
* `FurtherTheorems.GraphLikeBasis.IsDoorChart.exists_ringLinks`: the links.
-/

noncomputable section

open BordismB hiding cylinder
open Bundle Function GilmerMasbaum FurtherTheorems.IntegralForm Set
open Canon.BHMVPlanar (PetalBox netHeight petalCentre sectorMap slabMap stripRow)
open Canon.Skein (IsPositiveEmbedding)
open Canon.Skein.BoxAlgebra (IsFieldAlong coreSet)
open Canon.Skein.BoxAlgebra.TailEnds (stripTails)
open Canon.Skein.Encircling (meridianAt planarLift)
open Canon.Skein.LineKink (Space framed)
open FurtherNotions.QuantumAction (cylinder)
open WRT (BandedPoints PointFilling cableRow)
open scoped Manifold ContDiff

namespace FurtherTheorems.GraphLikeBasis

variable {S : ExtendedSurface} {P : BandedPoints S} {i : Fin P.count}

/-- The strip over a banded point, read with left and right exchanged, is the strip over the point
run backwards. -/
theorem pictureChart_backwardPoints (θ : ℝ → ℝ) (z : ℝ × ℝ) :
    pictureChart (backwardPoints P) θ i (6 - z.1, z.2) = pictureChart P θ i z := by
  show (cylinderDiffeomorph S.surface).symm (_, P.interval i (-((6 - z.1 - 3) / (3 / 2)))) = _
  rw [show -((6 - z.1 - 3) / (3 / 2)) = (z.1 - 3) / (3 / 2) by ring]
  rfl

/-- The picture of a tangle drawn at the only banded point. -/
theorem IsDrawnTangle.exists_picture (hP : P.count = 1) {c c' : Fin P.count → ℕ}
    {T : Fin P.count → Set (ℝ × ℝ)} {V : Set (BordismB.cylinder S.surface).carrier}
    (h : IsDrawnTangle P c c' T V) :
    ∃ (N M : ℕ) (b : Fin N → ℝ × ℝ → ℝ × ℝ) (a : Fin M → ℝ × ℝ → ℝ × ℝ),
      IsFlatPicture (c i) (c' i) (stripLines (c i) (c' i) (T i)) b a ∧
      V = pictureChart P stripLevel i '' (Skein.bandSet b ∪ Skein.arcSet a) := by
  obtain ⟨N, M, b, a, hp, rfl⟩ := h
  have : Subsingleton (Fin P.count) := by rw [hP]; infer_instance
  refine ⟨_, _, b i, a i, hp i, subset_antisymm (iUnion_subset fun l => ?_)
    (subset_iUnion_of_subset i subset_rfl)⟩
  rw [Subsingleton.elim l i]

/-- **Two drawings at the only banded point**, from one end of the cylinder each, make one. -/
theorem IsDrawnTangle.union (hP : P.count = 1) {c : Fin P.count → ℕ} {m n : ℕ}
    {T T' : Set (ℝ × ℝ)} {V V' : Set (BordismB.cylinder S.surface).carrier}
    (h : IsDrawnTangle P (update c i n) (fun _ => 0) (fun _ => T) V)
    (h' : IsDrawnTangle P (fun _ => 0) (update c i m) (fun _ => T') V') (hd : Disjoint V V') :
    IsDrawnTangle P (update c i n) (update c i m) (fun _ => T ∪ T') (V ∪ V') := by
  obtain ⟨N, M, b, a, hp, rfl⟩ := h.exists_picture (i := i) hP
  obtain ⟨N', M', b', a', hp', rfl⟩ := h'.exists_picture (i := i) hP
  obtain ⟨N'', M'', b'', a'', hp'', he⟩ := hp.exists_union hp' (disjoint_left.2 fun z hz hz' =>
    disjoint_left.1 hd (mem_image_of_mem _ hz) (mem_image_of_mem _ hz'))
  rw [← image_union, ← he]
  refine isDrawnTangle_picture hP (cast (congrArg (IsFlatPicture _ _ · _ _) ?_) hp'')
  simp only [stripLines, strandLines_zero, union_empty]
  ac_rfl

section Chart

variable {T : ExtendedSurface} {D : ExtendedBordismB S T} {C : ExtendedBordismB T S}
  {l₁ : D.toBordismB.carrier → (cylinder S).toBordismB.carrier}
  {l₂ : C.toBordismB.carrier → (cylinder S).toBordismB.carrier}
  {Φ : Space → (cylinder S).toBordismB.carrier} {τ : ℝ → ℝ} {d : ℝ}
  (hΦ : IsDoorChart P i (range l₁) (range l₂) Φ τ d)
  (hτ : ∀ v ∈ Icc (-22 : ℝ) 22, τ (v - 7) = stripLevel v)
include hΦ hτ

/-- Space, moved along the strip, with left and right and the two sides of the strip exchanged. -/
def flipSpace (p : Space) : Space := !₂[6 - p 0, p 1 - 7, 1 - p 2]

/-- The coordinates round the hole, flipped, are positive and read the strip over the point run
backwards. -/
theorem IsDoorChart.flipSpace_spec :
    IsPositiveEmbedding (BordismB.cylinder S.surface).toOther.orientation
        ((BordismB.cylinder S.surface).toOtherDiffeomorph ∘ Φ ∘ flipSpace) ∧
      (∀ z ∈ Icc (3 / 2 : ℝ) (9 / 2) ×ˢ Icc (-22 : ℝ) 22, (Φ ∘ flipSpace) !₂[z.1, z.2, 1 / 2] =
        pictureChart (backwardPoints P) stripLevel i z) ∧
      ∀ z ∈ pictureWindow, ∀ p : Space,
        (Φ ∘ flipSpace) p = pictureChart (backwardPoints P) stripLevel i z →
          p 0 = z.1 ∧ p 2 = 1 / 2 ∧ stripLevel z.2 = τ (p 1 - 7) := by
  have hback : ∀ z, pictureChart (backwardPoints P) stripLevel i z =
      pictureChart P stripLevel i (6 - z.1, z.2) := fun z => by
    rw [← pictureChart_backwardPoints, sub_sub_cancel]
  refine ⟨?_, fun z hz => ?_, fun z hz p hp => ?_⟩
  · exact isPositiveEmbedding_change hΦ.isPositiveEmbedding (isPositiveEmbedding_scale
      (s := ![-1, 1, -1]) (c := ![6, -7, 1]) (by simp) fun p k => by
        fin_cases k <;> simp [flipSpace] <;> ring)
  · rw [hback, ← hΦ.chart_eq hτ (z := (6 - z.1, z.2))
      ⟨⟨by linarith [hz.1.2], by linarith [hz.1.1]⟩, hz.2⟩]
    refine congrArg Φ ?_
    ext k
    fin_cases k <;> simp [flipSpace]
    norm_num
  · rw [hback] at hp
    set s : ℝ := (6 - z.1 - 3) / (3 / 2) with hs
    have hs1 : s ∈ Icc (-1 : ℝ) 1 :=
      ⟨by linarith [hz.1.2], by linarith [hz.1.1]⟩
    obtain ⟨h1, h2⟩ := pictureChart_coords (P := P) stripLevel_spec.1 i (p := (6 - z.1, z.2)) hz.2
    rw [← hp] at h1 h2
    obtain ⟨h3, h4⟩ := hΦ.eq_of_interval _ s hs1 h2
    have h5 : flipSpace p = !₂[3 + 3 / 2 * s, p 1 - 7, 1 / 2] := by
      ext k
      fin_cases k
      exacts [h3, rfl, h4]
    have h6 := (hΦ.line s hs1 (p 1 - 7)).1
    rw [← h5] at h6
    have h7 : 6 - p 0 = 3 + 3 / 2 * s := h3
    have h8 : 1 - p 2 = 1 / 2 := h4
    exact ⟨by linarith, by linarith, h1.symm.trans h6⟩

omit hτ in
/-- **Bands along the rings** round the hole, with a field which frames them as meridians. -/
theorem IsDoorChart.exists_holeBands {a b : ℕ}
    (B : PetalBox (netHeight 1) (petalCentre (0 : Fin 1)) a b) {σ : Finset ℝ} {η : ℝ} (hη : 0 < η)
    (hσ : ∀ t ∈ σ, ∀ t' ∈ σ, t ≠ t' → 2 * η < |t - t'|) :
    ∃ (k : ℕ) (b₀ : Fin k → ℝ × ℝ → (cylinder S).toBordismB.carrier)
      (W : (cylinder S).toBordismB.carrier → Space), Skein.IsBandFamily (𝓡∂ (2 + 1)) b₀ ∧
      Skein.bandSet b₀ = (Φ ∘ turnOver ∘ slabMap B.chart) '' ringSet σ η ∧
      (∀ j u, IsFieldAlong (𝓡∂ (2 + 1)) (b₀ j) u W) ∧
      (fun x => (⟨x, W x⟩ : TangentBundle (𝓡∂ (2 + 1)) (cylinder S).toBordismB.carrier)) ''
        coreSet b₀ = framed (𝓡∂ (2 + 1)) (Φ ∘ turnOver ∘ slabMap B.chart) ''
          ⋃ t ∈ σ, meridianAt t := by
  obtain ⟨h1, h2, h3⟩ := isPositiveEmbedding_iff.1 (hΦ.isPositiveEmbedding_ring B)
  have e : Φ ∘ turnOver ∘ slabMap B.chart = (cylinder S).toBordismB.toOtherDiffeomorph.symm ∘
      ((cylinder S).toBordismB.toOtherDiffeomorph ∘ Φ) ∘ turnOver ∘ slabMap B.chart :=
    funext fun y => ((cylinder S).toBordismB.toOtherDiffeomorph.symm_apply_apply _).symm
  have hloc : IsLocalDiffeomorph (𝓡 3) (𝓡∂ (2 + 1)) ∞ (Φ ∘ turnOver ∘ slabMap B.chart) :=
    fun q => by
      rw [e]
      exact (isLocalDiffeomorph_of_preserves h1 h3 q).comp _ _
        ((cylinder S).toBordismB.toOtherDiffeomorph.symm.isLocalDiffeomorph _)
  exact exists_ringBands hloc.contMDiff
    (Injective.of_comp (f := (cylinder S).toBordismB.toOtherDiffeomorph) h2)
    (fun q => ((hloc q).mfderivToContinuousLinearEquiv (by simp)).injective)
    (fun q => isInteriorPoint_of_level (hΦ.level_mem _)) hη hσ

/-- **Links of drawn tangles and rings.**  Tangles are drawn at the only banded point, with the
lines of `m` strands from the incoming end and of `n` strands from the outgoing end.  Read with left
and right exchanged, each consists of a set of the strip, a set of the turned box and these lines.
Rings in the box lie beside it. -/
theorem IsDoorChart.exists_ringLinks (hP : P.count = 1) {a b : ℕ}
    (B : PetalBox (netHeight 1) (petalCentre (0 : Fin 1)) a b) {m n : ℕ}
    (F : PointFilling (P.recolour (update P.colour i m)))
    (t : PointFilling.Test (P.recolour (update P.colour i n))) (WZ : ExtendedBordismB F.1.1 S)
    {j₁ : F.2.1.toBordismB.carrier → WZ.toBordismB.carrier}
    {j₂ : (cylinder S).toBordismB.carrier → WZ.toBordismB.carrier}
    {X : ExtendedBordismB F.1.1 t.1.1} {g₁ : WZ.toBordismB.carrier → X.toBordismB.carrier}
    {g₂ : t.2.1.toBordismB.carrier → X.toBordismB.carrier}
    (hj : F.2.1.IsGluing (cylinder S) WZ j₁ j₂) (hg : WZ.IsGluing t.2.1 X g₁ g₂)
    {γ : Type} {U Y R : γ → Set (ℝ × ℝ)} {V : γ → Set (cylinder S).toBordismB.carrier}
    (hV : ∀ z, IsDrawnTangle P (update P.colour i n) (update P.colour i m) (fun _ => U z) (V z))
    (hU : ∀ z, (fun z : ℝ × ℝ => (6 - z.1, z.2)) '' stripLines n m (U z) = sectorMap '' Y z ∪
      (halfTurn ∘ B.chart) '' R z ∪ (strandLines n (Icc (-24) (-2)) ∪ strandLines m (Icc 9 24)))
    (hY : ∀ z, ∀ w ∈ Y z, |w.1| ≤ 1 ∧ |w.2| ≤ 1) (hR : ∀ z, ∀ q ∈ R z, |q.1| ≤ 1)
    {σ : γ → Finset ℝ} {η : γ → ℝ} (hη : ∀ z, 0 < η z)
    (hσ : ∀ z, ∀ t ∈ σ z, |t| < 3 / 4 ∧ ∀ t' ∈ σ z, t ≠ t' → 2 * η z < |t - t'|)
    (hd : ∀ z, Disjoint (V z) ((Φ ∘ turnOver ∘ slabMap B.chart) '' ringSet (σ z) (η z))) :
    ∃ (Φ' : Space → X.toBordismB.toOther.carrier)
      (O : Set (TangentBundle (Canon.collarModel 2) X.toBordismB.toOther.carrier))
      (L : γ → Canon.FramedLink (Canon.collarModel 2) X.toBordismB.toOther.carrier),
      IsPositiveEmbedding (I := Canon.collarModel 2) X.toBordismB.toOther.orientation Φ' ∧
      Disjoint (TotalSpace.proj '' O) (range Φ') ∧
      (∀ z, (L z).support = O ∪ (framed (Canon.collarModel 2) (Φ' ∘ slabMap sectorMap) ''
          planarLift (Y z ∪ stripTails (stripRow (cableRow (3 / 2) n))
            (stripRow (cableRow (3 / 2) m))) ∪
        framed (Canon.collarModel 2) (Φ' ∘ slabMap (halfTurn ∘ B.chart)) ''
          (planarLift (R z) ∪ ⋃ u ∈ σ z, meridianAt u))) ∧
      ∀ z, WRT.IsSwept X (L z) (g₁ '' (j₁ '' F.2.2.1 ∪ j₂ '' (V z ∪
        (Φ ∘ turnOver ∘ slabMap B.chart) '' ringSet (σ z) (η z))) ∪ g₂ '' t.2.2.1) := by
  obtain ⟨h1, h2, h3⟩ := hΦ.flipSpace_spec hτ
  have hI : ∀ q, (𝓡∂ (2 + 1)).IsInteriorPoint (Φ q) := fun q =>
    isInteriorPoint_of_level (hΦ.level_mem q)
  -- the pictures
  have hpic := fun z => (hV z).exists_picture (i := i) hP
  simp only [update_self] at hpic
  choose N M b₁ a₁ hp₁ hV₁ using hpic
  choose b₂ a₂ hp₂ he₂ using fun z => exists_flipped_picture (hp₁ z)
  have hset : ∀ z, pictureChart (backwardPoints P) stripLevel i ''
      (Skein.bandSet (b₂ z) ∪ Skein.arcSet (a₂ z)) = V z := fun z => by
    rw [he₂, image_image, hV₁]
    exact image_congr fun w _ => pictureChart_backwardPoints _ w
  -- the rings
  have hflip : (Φ ∘ flipSpace) ∘ slabMap (halfTurn ∘ B.chart) = Φ ∘ turnOver ∘ slabMap B.chart :=
    funext fun q => congrArg Φ (by
      ext k
      fin_cases k <;> simp [flipSpace, turnOver, slabMap, halfTurn])
  choose k b₀ W₀ hb₀ hb₀' hW₀ hcore using fun z => hΦ.exists_holeBands B (hη z)
    fun u hu => (hσ z u hu).2
  have hi₀ : ∀ z j u v, |v| ≤ 1 → (𝓡∂ (2 + 1)).IsInteriorPoint (b₀ z j (u, v)) :=
    fun z j u v hv => by
      obtain ⟨q, -, hq⟩ := (hb₀' z).subset ⟨j, u, v, hv, rfl⟩
      exact hq ▸ hI _
  have hG : ContDiff ℝ ∞ (halfTurn ∘ B.chart) :=
    ((contDiff_const.sub contDiff_fst).prodMk (contDiff_const.sub contDiff_snd)).comp B.contDiff
  have hGw : ∀ q : ℝ × ℝ, |q.1| ≤ 1 → |(halfTurn (B.chart q)).1| ≤ 10 ∧
      |(halfTurn (B.chart q)).2| ≤ 10 := fun q hq => by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := B.chart_mem q hq
    simp only [petalCentre, netHeight, Fin.val_zero, Nat.cast_zero, Nat.cast_one] at h1 h2 h4
    simp only [halfTurn, abs_le]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have hd' : ∀ z, Disjoint (Skein.bandSet (b₀ z)) (pictureChart (backwardPoints P) stripLevel i ''
      (Skein.bandSet (b₂ z) ∪ Skein.arcSet (a₂ z))) := fun z =>
    (hd z).symm.mono (hb₀' z).le (hset z).le
  obtain ⟨Φ', O, L, h7, h8, h9, h10⟩ := exists_windowLinks (P := backwardPoints P) hP i
    (τ := fun v => τ (v - 7)) stripLevel_spec.1 h1 (fun p => hI _) (fun v hv => (hτ v hv).symm) h2
    h3 hG hGw (c := update P.colour i n) (c' := update P.colour i m)
    (update_self ..) (update_self ..)
    ⟨F.1, F.2.1, F.2.2.1, (isTangle_backwardPoints_iff _).2 F.2.2.2⟩
    ⟨t.1, t.2.1, t.2.2.1, (isTangle_backwardPoints_iff _).2 t.2.2.2⟩ WZ hj hg
    (fun z => cast (congrArg (IsFlatPicture _ _ · _ _) (hU z)) (hp₂ z)) hY hR
    (fun z u hu => (hσ z u hu).1) hb₀ hi₀ hW₀
    (fun z => (hcore z).trans (congrArg (fun f => framed _ f '' _) hflip.symm)) hd'
  exact ⟨Φ', O, L, h7, h8, h9, fun z => cast (congrArg (fun K => WRT.IsSwept X (L z)
    (g₁ '' (j₁ '' F.2.2.1 ∪ j₂ '' K) ∪ g₂ '' t.2.2.1))
      ((congrArg₂ (· ∪ ·) (hb₀' z) (hset z)).trans (union_comm _ _))) (h10 z)⟩

end Chart

end FurtherTheorems.GraphLikeBasis

end
