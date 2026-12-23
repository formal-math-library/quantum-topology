/-
Framed links isotopic beside other links.
-/
import Canon.Lemmas.Lasagna.SphereSquare.Position.Combine
import Canon.Lemmas.Skein.BandFamilyMap
import Canon.Lemmas.Skein.BandGerm
import Canon.Lemmas.Skein.Embedding
import Canon.Lemmas.Skein.TangleStack

/-!
# Isotopies beside other framed links

A framed link `L` may be changed into `L'` by an isotopy that takes place inside `L` and a set `T`.
Then `X ∪ L` is isotopic to `X ∪ L'` for every framed link `X` that misses `L` and `T`.

## Main definitions

* `FurtherNotions.FlatCrossing.MovesIn T L L'`: this relation.

## Main results

* `FurtherNotions.FlatCrossing.movesIn_of_isBandGerm_family`: a family of germs of bands.
* `FurtherNotions.FlatCrossing.movesIn_thinBand`: thinner bands.
* `FurtherNotions.FlatCrossing.movesIn_of_isFixingIsotopy`: an ambient isotopy supported in `T`.
-/

open Set Function Skein
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.FlatCrossing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The framed link `L'` lies in the union of `L` and `T`, and is isotopic to `L` beside every
framed link that misses this union. -/
def MovesIn (T : Set M) (L L' : FramedLink I M) : Prop :=
  (L' : Set M) ⊆ (L : Set M) ∪ T ∧ ∀ X Y Y' : FramedLink I M,
    Disjoint (X : Set M) ((L : Set M) ∪ T) → (Y : Set M) = (X : Set M) ∪ (L : Set M) →
      (Y' : Set M) = (X : Set M) ∪ (L' : Set M) → Y.IsotopicB Y'

/-- Disjoint framed links make one framed link. -/
theorem exists_union {X L : FramedLink I M} (h : Disjoint (X : Set M) L) :
    ∃ Y : FramedLink I M, (Y : Set M) = (X : Set M) ∪ (L : Set M) := by
  have := X.isManifold
  have := X.t2Space
  obtain ⟨n, c, hc, hXc⟩ := X.exists_bands
  obtain ⟨m, b, hb, hLb⟩ := L.exists_bands
  have hXc : (X : Set M) = bandSet c := hXc
  have hLb : (L : Set M) = bandSet b := hLb
  refine ⟨⟨(X : Set M) ∪ (L : Set M), n + m, _,
    TangleStack.isBandFamily_append hc hb (by rwa [← hXc, ← hLb]), ?_⟩, rfl⟩
  rw [TangleStack.bandSet_append, hXc, hLb]

/-- Nothing moves. -/
theorem MovesIn.refl (T : Set M) (L : FramedLink I M) : MovesIn T L L :=
  ⟨subset_union_left, fun _ _ _ _ h h' =>
    FramedLink.ext (h.trans h'.symm) ▸ Relation.EqvGen.refl _⟩

/-- One move after another. -/
theorem MovesIn.trans {T T' : Set M} {L L' L'' : FramedLink I M} (h : MovesIn T L L')
    (h' : MovesIn T' L' L'') : MovesIn (T ∪ T') L L'' := by
  refine ⟨fun x hx => ?_, fun X Y Y'' hX hY hY'' => ?_⟩
  · rcases h'.1 hx with hx | hx
    · exact (h.1 hx).imp id Or.inl
    · exact Or.inr (Or.inr hx)
  · have h1 : Disjoint (X : Set M) ((L : Set M) ∪ T) :=
      hX.mono_right (union_subset_union_right _ subset_union_left)
    have h2 : Disjoint (X : Set M) ((L' : Set M) ∪ T') := disjoint_union_right.2
      ⟨h1.mono_right h.1, hX.mono_right fun x hx => Or.inr (Or.inr hx)⟩
    obtain ⟨Y', hY'⟩ := exists_union (h2.mono_right subset_union_left)
    exact Relation.EqvGen.trans _ _ _ (h.2 X Y Y' h1 hY hY') (h'.2 X Y' Y'' h2 hY' hY'')

/-- A move inside a set is a move inside every larger set. -/
theorem MovesIn.mono {T T' : Set M} {L L' : FramedLink I M} (h : MovesIn T L L') (hT : T ⊆ T') :
    MovesIn T' L L' :=
  ⟨h.1.trans (union_subset_union_right _ hT), fun X Y Y' hX =>
    h.2 X Y Y' (hX.mono_right (union_subset_union_right _ hT))⟩

variable [IsManifold I ∞ M] [T2Space M]

/-- **A family of germs of bands** joins two framed links beside every framed link that misses the
cores. -/
theorem movesIn_of_isBandGerm_family {n : ℕ} {Φ : ℝ → Fin n → ℝ × ℝ → M}
    (hΦ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => Φ p.1 i p.2)
    (hgerm : ∀ u ∈ Icc (0 : ℝ) 1, IsBandGerm I (Φ u)) (h0 : IsBandFamily I (Φ 0))
    (h1 : IsBandFamily I (Φ 1)) {T : Set M} {L L' : FramedLink I M}
    (hL : (L : Set M) = bandSet (Φ 0)) (hL' : (L' : Set M) = bandSet (Φ 1))
    (hsub : (L' : Set M) ⊆ (L : Set M) ∪ T)
    (hcore : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s, Φ u i (s, 0) ∈ (L : Set M) ∪ T) :
    MovesIn T L L' := by
  refine ⟨hsub, fun X Y Y' hX hY hY' => ?_⟩
  obtain ⟨m, c, hc, hXc⟩ := X.exists_bands
  have hXc : (X : Set M) = bandSet c := hXc
  have hmem : ∀ i s t, |t| ≤ 1 → c i (s, t) ∈ (X : Set M) := fun i s t ht => by
    rw [hXc]
    exact ⟨i, s, t, ht, rfl⟩
  have hcg := hc.isBandGerm
  refine FramedLink.isotopic_of_isBandGerm_family (Φ := fun u => Fin.append c (Φ u))
    (contMDiff_bands_append (F := fun _ => c) (contMDiff_bands_const hc) hΦ) (fun u hu => ?_)
    ?_ ?_ ?_ ?_
  · obtain ⟨g1, g2, g3, g4, g5⟩ := hgerm u hu
    obtain ⟨c1, c2, c3, c4, c5⟩ := hcg
    have hne : ∀ i j s s', c i (s, 0) ≠ Φ u j (s', 0) := fun i j s s' h =>
      disjoint_left.1 hX (hmem i s 0 (by simp)) (h ▸ hcore u hu j s')
    refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i j => ?_, fun i => ?_⟩
    · induction i using Fin.addCases with
      | left i => rw [Fin.append_left]; exact c1 i
      | right i => rw [Fin.append_right]; exact g1 i
    · induction i using Fin.addCases with
      | left i => rw [Fin.append_left]; exact c2 i
      | right i => rw [Fin.append_right]; exact g2 i
    · induction i using Fin.addCases with
      | left i => rw [Fin.append_left]; exact c3 i
      | right i => rw [Fin.append_right]; exact g3 i
    · induction i using Fin.addCases with
      | left i =>
        induction j using Fin.addCases with
        | left j =>
          rw [Fin.append_left, Fin.append_left]
          exact fun s s' h => (c4 i j s s' h).imp_left (congrArg _)
        | right j =>
          rw [Fin.append_left, Fin.append_right]
          exact fun s s' h => absurd h (hne i j s s')
      | right i =>
        induction j using Fin.addCases with
        | left j =>
          rw [Fin.append_left, Fin.append_right]
          exact fun s s' h => absurd h.symm (hne j i s' s)
        | right j =>
          rw [Fin.append_right, Fin.append_right]
          exact fun s s' h => (g4 i j s s' h).imp_left (congrArg _)
    · induction i using Fin.addCases with
      | left i => rw [Fin.append_left]; exact c5 i
      | right i => rw [Fin.append_right]; exact g5 i
  · exact TangleStack.isBandFamily_append hc h0 (by
      rw [← hXc, ← hL]
      exact hX.mono_right subset_union_left)
  · exact TangleStack.isBandFamily_append hc h1 (by
      rw [← hXc, ← hL']
      exact hX.mono_right hsub)
  · rw [hY, hXc, hL, TangleStack.bandSet_append]
  · rw [hY', hXc, hL', TangleStack.bandSet_append]

/-- Making the bands thinner moves nothing else. -/
theorem movesIn_thinBand {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) {w : ℝ}
    (hw : 0 < w) (hw1 : w ≤ 1) {L L' : FramedLink I M} (hL : (L : Set M) = bandSet b)
    (hL' : (L' : Set M) = bandSet (thinBand w b)) : MovesIn ∅ L L' := by
  have hpos : ∀ u ∈ Icc (0 : ℝ) 1, 0 < 1 - u + u * w ∧ 1 - u + u * w ≤ 1 := fun u hu => by
    rcases hu.1.eq_or_lt with h | h
    · simp [← h]
    · exact ⟨by linarith [hu.2, mul_pos h hw], by nlinarith⟩
  have h0 : thinBand (1 - 0 + 0 * w) b = b := by rw [sub_zero, zero_mul, add_zero, thinBand_one]
  have h1 : thinBand (1 - 1 + 1 * w) b = thinBand w b := by rw [sub_self, one_mul, zero_add]
  have hmem : ∀ i s t, |t| ≤ 1 → b i (s, t) ∈ (L : Set M) := fun i s t ht => by
    rw [hL]
    exact ⟨i, s, t, ht, rfl⟩
  refine movesIn_of_isBandGerm_family (Φ := fun u => thinBand (1 - u + u * w) b) (fun i => ?_)
    (fun u hu => (hb.thinBand (hpos u hu).1 (hpos u hu).2).isBandGerm) (h0.symm ▸ hb)
    (h1.symm ▸ hb.thinBand hw hw1) (by rw [h0, hL]) (by rw [h1, hL']) ?_ fun u _ i s => Or.inl ?_
  · have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (p.2.1, (1 - p.1 + p.1 * w) * p.2.2) := by
      fun_prop
    refine ((hb.1 i).comp h2.contMDiff).congr fun p => ?_
    rw [thinBand_apply]
    rfl
  · rw [hL']
    rintro _ ⟨i, s, t, ht, rfl⟩
    rw [thinBand_apply]
    exact Or.inl (hmem i s _ (by
      rw [abs_mul, abs_of_pos hw]
      exact mul_le_one₀ hw1 (abs_nonneg t) ht))
  · rw [thinBand_apply, mul_zero]
    exact hmem i s 0 (by simp)

omit [IsManifold I ∞ M] [T2Space M] in
/-- Bands carried by a diffeomorphism are bands. -/
theorem isBandFamily_comp_diffeomorph {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    (F : M ≃ₘ^∞⟮I, I⟯ M) : IsBandFamily I fun i p => F (b i p) := by
  have h1 : MDifferentiable I I F := F.contMDiff.mdifferentiable (by simp)
  have h2 : MDifferentiable I I F.symm := F.symm.contMDiff.mdifferentiable (by simp)
  refine hb.comp_of_injOn F.contMDiff F.injective.injOn (fun x _ =>
    injective_mfderiv_of_leftInverse (h1 x) (h2 _) F.symm_apply_apply) ?_
  rintro _ ⟨i, s, t, ht, rfl⟩
  exact isInteriorPoint_of_rightInverse h1 h2 F.symm_apply_apply F.apply_symm_apply
    (hb.2.2.2.2 i s t ht)

omit [IsManifold I ∞ M] [T2Space M] in
/-- **An ambient isotopy** supported in `T` moves a framed link beside all framed links that miss
`T`. -/
theorem movesIn_of_isFixingIsotopy {F : ℝ → M ≃ₘ^∞⟮I, I⟯ M} (hF : Lasagna.IsFixingIsotopy F)
    {T : Set M} (hT : ∀ t, ∀ x ∉ T, F t x = x) {L L' : FramedLink I M}
    (hL' : (L' : Set M) = F 1 '' (L : Set M)) : MovesIn T L L' := by
  refine ⟨?_, fun X Y Y' hX hY hY' => ?_⟩
  · rw [hL']
    rintro _ ⟨x, hx, rfl⟩
    by_cases h : F 1 x ∈ T
    · exact Or.inr h
    · have e : F 1 x = x := (F 1).injective (hT 1 _ h)
      exact Or.inl (show F 1 x ∈ (L : Set M) by rwa [e])
  · refine (FramedLink.bandIsotopic_of_inverse_families (L := Y) (fun u => F u)
      (fun u => (F u).symm) hF.contMDiff (fun u _ => (F u).symm.contMDiff)
      (fun u _ => (F u).symm_apply_apply) (fun u _ => (F u).apply_symm_apply) ?_ ?_).isotopic
    · rw [show (F 0 : M → M) = id from funext hF.apply_zero, image_id]
    · have e : F 1 '' (X : Set M) = X := by
        refine (image_congr fun x hx => ?_).trans (image_id _)
        exact hT 1 x fun h => disjoint_left.1 hX hx (Or.inr h)
      rw [hY', hY, image_union, hL', e]

end FurtherNotions.FlatCrossing
