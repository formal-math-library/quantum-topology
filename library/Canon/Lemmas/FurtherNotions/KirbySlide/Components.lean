/-
Components of framed links.
-/
import Canon.Lemmas.Skein.BandFamilyUnion
import Canon.Lemmas.Skein.BandGerm
import Canon.Lemmas.Skein.CrossingStrips

/-!
# Components of framed links

A framed link may be cut into closed pieces, and one of its components may be made thinner.

## Main results

* `FurtherNotions.KirbySlide.exists_coe_eq_of_isClosed`: closed pieces of a framed link are framed
  links.
* `FurtherNotions.KirbySlide.bandIsotopic_union_thinBand`: one component is made thinner.
-/

open Set Skein
open scoped Manifold ContDiff

namespace FurtherNotions.KirbySlide

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- If a framed link is the union of two disjoint closed sets, each of them is a framed link. -/
theorem exists_coe_eq_of_isClosed (L : FramedLink I M) {X Y : Set M} (hX : IsClosed X)
    (hY : IsClosed Y) (hXY : Disjoint X Y) (h : (L : Set M) = X ∪ Y) :
    ∃ K : FramedLink I M, (K : Set M) = X := by
  have := L.isManifold
  have := L.t2Space
  obtain ⟨n, b, hb, hLb⟩ := L.exists_bands
  have hLb : X ∪ Y = ⋃ i, band b i := h.symm.trans (hLb.trans (bandSet_eq_iUnion b))
  have hband : ∀ i, band b i ⊆ X ∨ band b i ⊆ Y := fun i =>
    isPreconnected_iff_subset_of_disjoint_closed.1 (hb.isConnected_band i).isPreconnected X Y hX hY
      (hLb ▸ subset_iUnion (band b) i) (by rw [hXY.inter_eq, inter_empty])
  obtain ⟨m, b', hb', hset⟩ := hb.exists_subfamily fun i => band b i ⊆ X
  refine ⟨⟨bandSet b', m, b', hb', rfl⟩, hset.trans (Subset.antisymm (iUnion₂_subset fun i hi => hi)
    fun x hx => ?_)⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hLb.subset (Or.inl hx))
  exact mem_biUnion ((hband i).resolve_right fun h => disjoint_left.1 hXY hx (h hi)) hi

omit [TopologicalSpace M] [ChartedSpace H M] in
/-- Thinner bands lie in the given ones. -/
theorem bandSet_thinBand_subset {n : ℕ} (b : Fin n → ℝ × ℝ → M) {w : ℝ} (hw : 0 < w)
    (hw1 : w ≤ 1) : bandSet (thinBand w b) ⊆ bandSet b := by
  rintro _ ⟨i, s, t, ht, rfl⟩
  refine ⟨i, s, w * t, ?_, by rw [thinBand_apply]⟩
  rw [abs_mul, abs_of_pos hw]
  exact mul_le_one₀ hw1 (abs_nonneg t) ht

/-- A component of a framed link is made thinner. -/
theorem bandIsotopic_union_thinBand {C : FramedLink I M} {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : IsBandFamily I b) (hC : Disjoint (C : Set M) (bandSet b)) {w : ℝ} (hw : 0 < w)
    (hw1 : w ≤ 1) {L : FramedLink I M} (hL : (L : Set M) = (C : Set M) ∪ bandSet b) :
    ∃ L' : FramedLink I M, (L' : Set M) = (C : Set M) ∪ bandSet (thinBand w b) ∧
      L.BandIsotopic L' := by
  have := L.isManifold
  have := L.t2Space
  obtain ⟨m, a, ha, hCa⟩ := C.exists_bands
  have hCa : (C : Set M) = bandSet a := hCa
  have hpos : ∀ u ∈ Icc (0 : ℝ) 1, 0 < 1 - u + u * w := fun u hu => by
    obtain h | h := hu.1.eq_or_lt
    · rw [← h]
      norm_num
    · linarith [mul_pos h hw, hu.2]
  have hle : ∀ u ∈ Icc (0 : ℝ) 1, 1 - u + u * w ≤ 1 := fun u hu => by
    linarith [mul_le_mul_of_nonneg_left hw1 hu.1]
  have hG : IsBandDeformation I fun u => thinBand (1 - u + u * w) b := by
    refine ⟨fun i => ?_, fun u hu => hb.thinBand (hpos u hu) (hle u hu)⟩
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (p.2.1, 0 + (1 - p.1 + p.1 * w) * p.2.2) := by
      fun_prop
    exact (hb.1 i).comp h1.contMDiff
  have hG' : IsBandDeformation I fun _ : ℝ => a :=
    ⟨fun i => (ha.1 i).comp contDiff_snd.contMDiff, fun _ _ => ha⟩
  have hGG := hG'.append hG fun u hu =>
    hCa ▸ hC.mono_right (bandSet_thinBand_subset b (hpos u hu) (hle u hu))
  have e : ∀ u, bandSet (Fin.append a (thinBand (1 - u + u * w) b)) =
      (C : Set M) ∪ bandSet (thinBand (1 - u + u * w) b) := fun u => by
    rw [bandSet_append, hCa]
  refine ⟨⟨_, _, _, hGG.2 1 ⟨zero_le_one, le_rfl⟩, rfl⟩, ?_, hGG.bandIsotopic ?_ rfl⟩
  · exact (e 1).trans (by simp)
  · rw [e 0, hL]
    simp [thinBand_one]

end FurtherNotions.KirbySlide
