/-
Annuli born between parallels, drawn in stages.
-/
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.CableSetting
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.FingerEnds
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.FingerMovie
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.FingerSteps
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.GrowthValue
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.PairStages
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.TurnedFinger
import Canon.Lemmas.Knot.Cobordism.StepReverse
import Canon.Lemmas.Lasagna.GlTwo.LevelFamily.Return

/-!
# Annuli between parallels, drawn in stages

An annulus born between two parallels of a cable is isotopic to a movie of drawn links: the
parallels move to other places, a circle is born over the core of the component, it grows to a
finger that nearly closes up, it closes up to two parallels, and all parallels move to their places.

## Main definitions

* `FoamCat.CableSetting.IsGapped S i j x W`: two parallels of a cable have a gap in `W`.

## Main results

* `FoamCat.CableSetting.exists_birth_stages`, `FoamCat.CableSetting.exists_death_stages`.
-/

open scoped Manifold ContDiff Topology
open Canon (roundDisc)
open Diagram Set Filter
open KhRTwo
open Lasagna.GlTwo
open FurtherProofs.LasagnaAlgebra (mirrorCobordism)

noncomputable section

/-- The mirror image of a reversed cobordism. -/
theorem KhRTwo.mirrorCobordism_reverse {n n' : ℕ}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {M : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n'} (S : Knot.LinkCobordism L M) :
    mirrorCobordism S.reverse = (mirrorCobordism S).reverse :=
  Knot.LinkCobordism.ext_carrier_coframe rfl
    (funext fun _ => FurtherProofs.LasagnaAlgebra.mirrorForms_rescaleCoframe _ _)

namespace FoamCat

namespace KirbyColour

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {T : Knot.Tube L}
  {m : Fin n → ℕ} {i : Fin n} {j : ℕ}

theorem IsPairDeath.reverse
    {P : Knot.LinkCobordism (alternatingCable T (addPair m i)) (alternatingCable T m)}
    (h : IsPairDeath T m i j P) : IsPairBirth T m i j P.reverse := by
  obtain ⟨hj, γ, c, hp, hP⟩ := h
  refine ⟨hj, γ, c, hp, Set.ext fun q => ?_⟩
  show (q.1, 1 - q.2) ∈ P.carrier ↔ _
  rw [hP]
  show (q.1, 1 - (1 - q.2)) ∈ strandPart T γ ∪ arcPart T i c ↔ _
  rw [sub_sub_cancel]

theorem IsPlaceMotion.reverse {x x' : Parallel m → ℝ} {hx : ArePlaces x} {hx' : ArePlaces x'}
    {R : Knot.LinkCobordism (placedCable T hx) (placedCable T hx')} (h : IsPlaceMotion T R) :
    IsPlaceMotion T R.reverse := by
  obtain ⟨γ, h1, h2, h3⟩ := h
  exact ⟨fun a t => γ a (1 - t), fun a => (h1 a).comp (contDiff_const.sub contDiff_id),
    fun t => h2 (1 - t), fun t p => h3 (1 - t) p⟩

end KirbyColour

namespace CableSetting

open KirbyColour

variable {r : ℕ} {T : FramedTangle r [] []} (S : CableSetting T) {m : Fin r → ℕ} {i : Fin r} {j : ℕ}

/-- The drawn link `W` is the cable at the places `x`, where **the parallels `j` and `j + 1` of the
component `i` have a gap** right before its marked point. -/
def IsGapped (i : Fin r) (j : ℕ) (x : Parallel m → ℝ) (W : DrawnLink) : Prop :=
  IsTurnedPicture (mirrorDrawn W) S.diagram (fun i t => S.link i t 2) S.level S.window m
    (fun k a => -(S.width * Real.arctan (placeAt x k a))) i j (S.strands.place (S.marking.point i))

variable (hj : j ≤ m i) {y : Parallel m → ℝ} (hy : ArePlaces y)
  (hside : ∀ l : Fin (m i), if (l : ℕ) < j then y ⟨i, l⟩ < 0 else 0 < y ⟨i, l⟩)
  {Ω : Set (ℝ × ℝ)} {ρ : ℝ} (hρ : 0 < ρ)
  (hΩ : ∀ θ, Disjoint (roundDisc (planeProj (S.link i θ)) ρ) Ω)
include hside hρ hΩ

/-- **The stages of an annulus** born between parallels. -/
theorem exists_stages : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ {x : Parallel (addPair m i) → ℝ}
    (hx : ArePlaces x), (∀ a, x (newParallel i j a) = y a) →
    (∀ b, x (pairParallel hj b) = if b then Real.tan s else -Real.tan s) →
    ∃ (V W : DrawnLink) (B : Knot.LinkCobordism (S.cable hy).link V.link)
      (G : Knot.LinkCobordism V.link W.link) (C : Knot.LinkCobordism W.link (S.cable hx).link),
      S.IsGapped i j x W ∧
      (∃ s, s.kind = .birth ∧ Knot.IsBirthStep (mirrorRecord (S.cable hy)).frame
        (mirrorRecord V).frame (mirrorCobordism B) s) ∧
      (IsKeptOver Ω G ∧ IsKeptOver Ω G.reverse) ∧
      (∃ s, s.kind = .saddle ∧ Knot.IsSaddleStep (mirrorRecord W).frame
        (mirrorRecord (S.cable hx)).frame (mirrorCobordism C) s) ∧
      ∀ (P : Knot.LinkCobordism (alternatingCable S.tube m) (alternatingCable S.tube (addPair m i)))
        (R : Knot.LinkCobordism (placedCable S.tube (arePlaces_copyRadius (m := m)))
          (placedCable S.tube hy))
        (R' : Knot.LinkCobordism (placedCable S.tube hx)
          (placedCable S.tube (arePlaces_copyRadius (m := addPair m i)))),
        IsPairBirth S.tube m i j P → IsPlaceMotion S.tube R → IsPlaceMotion S.tube R' →
          P.IsotopicB ((R.stack (B.stack (G.stack C))).stack R') := by
  obtain ⟨d, hd, hdw, v, hv, hflat⟩ := S.flat i
  have hD := S.isProjectionOf.mirror
  have hg := S.isFamilyGrid.mirror
  have hT := S.isRibbon
  have hε := hT.1
  have hδ := S.isFamilyGrid.δ_pos
  set δ := S.window with hδdef
  set θ₁ := S.strands.place (S.marking.point i) with hθ₁
  have hspot : IsFlatSpot S.tube i v (θ₁ - δ / 4) d := by
    refine isFlatSpot_of_far hD hg hT S.width_le hd hv (fun s hs => ?_) fun j a b hab => ?_
    · have hv' : Knot.mirrorMap v = v := PiLp.ext fun k => by
        fin_cases k <;> simp [Knot.mirrorMap_apply, hv]
      refine (congrArg Knot.mirrorMap (hflat s hs)).trans ?_
      rw [map_add, map_smul, hv']
      rfl
    · rcases S.strands.clear_point S.marking (i := i) hab with h | h
      · exact (le_abs_self _).trans' (by linarith)
      · exact (neg_le_abs _).trans' (by linarith)
  have hy0 : ∀ l, y ⟨i, l⟩ ≠ 0 := fun l e => by
    have := hside l
    split_ifs at this <;> linarith
  obtain ⟨β, ⟨hβ0, hβ1⟩, hev⟩ := exists_keeps_growth hD hT hg S.width_le hy hy0
    (hspot.isFreeAngle hy0) hρ hΩ (β₀ := min (min 1 (d / 2)) (min S.width (δ / 8)))
    (lt_min (lt_min one_pos (half_pos hd)) (lt_min hε (by positivity)))
  simp only [lt_min_iff] at hβ1
  obtain ⟨⟨hβ1, hβd⟩, hβε, hβδ⟩ := hβ1
  filter_upwards [hev] with s ⟨h, t₁, V, W, hβs, ht₁, hend, hV, hW, hk, hk'⟩ x hx hxy hxs
  have hs0 := h.pos
  have hℓ := h.length_pos
  have hend' : fingerEnd (2 * S.width * s) t₁ ≤ 2 * Real.pi - 2 * (2 * S.width * s) := by linarith
  -- the ends of the stages
  have hY : (h.family hy S.tube (θ₁ - δ / 4)).IsLevelLink (0, 0) ⟨_, (S.cable hy).link⟩ :=
    ((h.isGrowth (θ₁ - δ / 4)).isFinger hy h.lt h.apart).isLevelLink_of_neg S.tube
      (q := ((0, 0) : ℝ × ℝ)) (by norm_num [growthDomain]) fun θ => by
        rw [growthHeight_zero]
        exact (h.isGrowth _).neg θ
  have hX : (h.family hy S.tube (θ₁ - δ / 4)).IsLevelLink (0, 1) ⟨_, (S.cable hx).link⟩ :=
    ((h.isGrowth (θ₁ - δ / 4)).isFinger hy h.lt h.apart).isLevelLink_of_pos S.tube
      (q := ((0, 1) : ℝ × ℝ)) (by norm_num [growthDomain]) hs0 (fun θ => by
        rw [growthHeight_zero]
        exact (h.isGrowth _).eq_sq 1 le_rfl θ) hj hside hx hxy hxs
  have key := fun {a b : ℝ} => h.isTransversal_stage hy S.tube (θ₀ := θ₁ - δ / 4) ht₁ hend'
    (a := a) (b := b)
  have h₀ : 1 / 3 < t₁ := by linarith [ht₁.1]
  have h₁ : t₁ ≠ 1 := by
    rintro rfl
    rw [fingerEnd_of_ge (by norm_num)] at hend
    linarith
  have hWB := key (.inl rfl) (.inr (.inl rfl)) (by norm_num)
  have hWG := key (.inr (.inl rfl)) (.inr (.inr (.inl rfl))) h₀.ne
  have hWC := key (.inr (.inr (.inl rfl))) (.inr (.inr (.inr rfl))) h₁
  obtain ⟨B, hB⟩ := LevelFamily.exists_pathCobordism hWB (L := ⟨_, (S.cable hy).link⟩)
    (M := ⟨_, V.link⟩) (by rwa [timePath_zero]) (by rwa [timePath_one])
  obtain ⟨G, hG⟩ := LevelFamily.exists_pathCobordism hWG (L := ⟨_, V.link⟩) (M := ⟨_, W.link⟩)
    (by rwa [timePath_zero]) (by rwa [timePath_one])
  obtain ⟨C, hC⟩ := LevelFamily.exists_pathCobordism hWC (L := ⟨_, W.link⟩)
    (M := ⟨_, (S.cable hx).link⟩) (by rwa [timePath_zero]) (by rwa [timePath_one])
  -- the flat spots of the birth and of the saddle
  have hspot₁ : IsFlatSpot S.tube i v (θ₁ - δ / 4 + 2 * (2 * S.width * s)) (min (d / 2) (1 / 2)) :=
    hspot.shift (lt_min (half_pos hd) (by norm_num)) (by
      rw [abs_of_pos (by positivity)]
      linarith [min_le_left (d / 2) (1 / 2)])
  have hspot₂ : IsFlatSpot S.tube i v (θ₁ - δ / 4 - β / 2) (d / 2) :=
    hspot.shift (c := -(β / 2)) (half_pos hd) (by
      rw [abs_neg, abs_of_pos (half_pos hβ0)]
      linarith)
  refine ⟨V, W, B, G, C, ?_,
    h.exists_isBirthStep hy hT hspot₁ (min_le_right _ _) (le_min ?_ ?_) hB, ⟨hk hG, hk' ?_⟩,
    h.exists_isSaddleStep hy hT hspot₂ ?_ ht₁.2 hend hβs hβ1.le ?_ hC, fun P R R' hP hR hR' => ?_⟩
  · refine h.isTurnedPicture (by linarith [ht₁.1]) hend hy S.isProjectionOf S.isFamilyGrid hT
      S.width_le hj hx hxy hxs (fun θ hθ j b c hbc => ?_) S.window_le hβs (by linarith) hW
    rcases S.strands.clear_point S.marking (i := i) hbc with h | h
    · exact (neg_le_abs _).trans_lt' (by linarith [hθ.2])
    · exact (le_abs_self _).trans_lt' (by linarith [hθ.1])
  · linarith
  · linarith
  · simpa only [timePath_one_sub] using hG.reverse (contDiff_timePath _ _)
  · linarith [ht₁.1]
  · linarith
  · have hside' : ∀ l : Fin (m i), if (l : ℕ) < j then Real.arctan (y ⟨i, l⟩) < -s
        else s < Real.arctan (y ⟨i, l⟩) := fun l => by
      have h1 := h.lt_abs_arctan l
      have h2 := hside l
      split_ifs at h2 ⊢
      · rw [abs_of_neg (Real.arctan_lt_zero.2 h2)] at h1
        linarith
      · rw [abs_of_pos (Real.arctan_pos.2 h2)] at h1
        linarith
    obtain ⟨w, hw, hw0, hw1, hwd, hP'⟩ := hP.exists_isotopicB_stages hj hy hs0
      (by linarith [h.le_half, Real.pi_gt_three]) hside' hx hxy hxs
    obtain ⟨E, hE, hmem⟩ := h.exists_isotopicB_stages hy S.tube ht₁ hend' hw hw0 hw1 hwd hB hG hC
    exact (hP' R E R' hR hR' hmem).comp ((hE.symm.stack_right R).stack_left R')

/-- **Annuli born between parallels, drawn in stages.**  The two new parallels lie at the places
`± tan s` for a small number `s`. -/
theorem exists_birth_stages : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ {x : Parallel (addPair m i) → ℝ}
    (hx : ArePlaces x), (∀ a, x (newParallel i j a) = y a) →
    (∀ b, x (pairParallel hj b) = if b then Real.tan s else -Real.tan s) →
    ∃ (V W : DrawnLink) (B : Knot.LinkCobordism (S.cable hy).link V.link)
      (G : Knot.LinkCobordism V.link W.link) (C : Knot.LinkCobordism W.link (S.cable hx).link),
      S.IsGapped i j x W ∧
      (∃ M : (mirrorDrawn (S.cable hy)).diagram.addCircle.Relabelling (mirrorDrawn V).diagram,
        IsAddedCircle (mirrorDrawn (S.cable hy)) (mirrorDrawn V) M ∧
          HasMirrorValue B (circleIn M)) ∧
      IsKeptOver Ω G ∧
      (∃ (Q : Canon.LinkDiagram) (b : Q.SaddleBand) (L L' : Canon.Link) (_ : Q.Drawing L)
        (_ : (Q.saddle b).Drawing L') (pre : (mirrorDrawn W).diagram.Relabelling Q)
        (post : (Q.saddle b).Relabelling (mirrorDrawn (S.cable hx)).diagram),
        IsSaddled pre post ∧ HasMirrorValue C (saddleMap pre post)) ∧
      ∀ (P : Knot.LinkCobordism (alternatingCable S.tube m) (alternatingCable S.tube (addPair m i)))
        (R : Knot.LinkCobordism (placedCable S.tube (arePlaces_copyRadius (m := m)))
          (placedCable S.tube hy))
        (R' : Knot.LinkCobordism (placedCable S.tube hx)
          (placedCable S.tube (arePlaces_copyRadius (m := addPair m i)))),
        IsPairBirth S.tube m i j P → IsPlaceMotion S.tube R → IsPlaceMotion S.tube R' →
          P.IsotopicB ((R.stack (B.stack (G.stack C))).stack R') := by
  filter_upwards [S.exists_stages hj hy hside hρ hΩ] with s hs x hx hxy hxs
  obtain ⟨V, W, B, G, C, h1, ⟨_, hk, h2⟩, ⟨h3, -⟩, ⟨_, hk', h4⟩, h5⟩ := hs hx hxy hxs
  exact ⟨V, W, B, G, C, h1, exists_hasMirrorValue_birth hk h2, h3,
    exists_hasMirrorValue_saddle hk' h4, h5⟩

/-- **Annuli dying between parallels, drawn in stages.** -/
theorem exists_death_stages : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ {x : Parallel (addPair m i) → ℝ}
    (hx : ArePlaces x), (∀ a, x (newParallel i j a) = y a) →
    (∀ b, x (pairParallel hj b) = if b then Real.tan s else -Real.tan s) →
    ∃ (V W : DrawnLink) (C : Knot.LinkCobordism (S.cable hx).link W.link)
      (G : Knot.LinkCobordism W.link V.link) (B : Knot.LinkCobordism V.link (S.cable hy).link),
      S.IsGapped i j x W ∧
      (∃ M : (mirrorDrawn (S.cable hy)).diagram.addCircle.Relabelling (mirrorDrawn V).diagram,
        IsAddedCircle (mirrorDrawn (S.cable hy)) (mirrorDrawn V) M ∧
          HasMirrorValue B (circleOut M)) ∧
      IsKeptOver Ω G ∧
      (∃ (Q : Canon.LinkDiagram) (b : Q.SaddleBand) (L L' : Canon.Link) (_ : Q.Drawing L)
        (_ : (Q.saddle b).Drawing L')
        (pre : (mirrorDrawn (S.cable hx)).diagram.Relabelling Q)
        (post : (Q.saddle b).Relabelling (mirrorDrawn W).diagram),
        IsSaddled pre post ∧ HasMirrorValue C (saddleMap pre post)) ∧
      ∀ (P : Knot.LinkCobordism (alternatingCable S.tube (addPair m i)) (alternatingCable S.tube m))
        (R : Knot.LinkCobordism (placedCable S.tube (arePlaces_copyRadius (m := addPair m i)))
          (placedCable S.tube hx))
        (R' : Knot.LinkCobordism (placedCable S.tube hy)
          (placedCable S.tube (arePlaces_copyRadius (m := m)))),
        IsPairDeath S.tube m i j P → IsPlaceMotion S.tube R → IsPlaceMotion S.tube R' →
          P.IsotopicB ((R.stack (C.stack (G.stack B))).stack R') := by
  filter_upwards [S.exists_stages hj hy hside hρ hΩ] with s hs x hx hxy hxs
  obtain ⟨V, W, B, G, C, h1, ⟨σ, hk, h2⟩, ⟨-, h3⟩, ⟨σ', hk', h4⟩, h5⟩ := hs hx hxy hxs
  refine ⟨V, W, C.reverse, G.reverse, B.reverse, h1,
    exists_hasMirrorValue_death (s := σ.reverse) (congrArg Knot.MoveKind.reverse hk)
      (mirrorCobordism_reverse B ▸ h2.reverse), h3,
    exists_hasMirrorValue_saddle (s := σ'.reverse) (congrArg Knot.MoveKind.reverse hk')
      (mirrorCobordism_reverse C ▸ h4.reverse), fun P R R' hP hR hR' => ?_⟩
  have h6 := (h5 P.reverse R'.reverse R.reverse hP.reverse hR'.reverse hR.reverse).reverse
  rw [Knot.LinkCobordism.reverse_reverse] at h6
  have h7 := (Knot.LinkCobordism.isotopic_reverse_stack B (G.stack C)).comp
    (((Knot.LinkCobordism.isotopic_reverse_stack G C).stack_left B.reverse).comp
      (Knot.LinkCobordism.isotopic_stack_assoc C.reverse G.reverse B.reverse))
  have h8 := (Knot.LinkCobordism.isotopic_reverse_stack R'.reverse (B.stack (G.stack C))).comp
    (h7.stack_left R'.reverse.reverse)
  have h9 := (h6.comp (Knot.LinkCobordism.isotopic_reverse_stack _ R.reverse)).comp
    (h8.stack_right R.reverse.reverse)
  rw [Knot.LinkCobordism.reverse_reverse, Knot.LinkCobordism.reverse_reverse] at h9
  exact h9.comp (Knot.LinkCobordism.isotopic_stack_assoc R _ R').symm

end CableSetting

end FoamCat

end
