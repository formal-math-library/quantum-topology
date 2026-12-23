/-
Webs are webs near each of their points.
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.LocalWebs
import Canon.Lemmas.FurtherTheorems.SLnInjective.StarMaps
import Canon.Lemmas.Skein.SLnCut.EdgeUpdate
import Canon.Lemmas.Skein.SLnCut.StrandSplice
import Canon.Lemmas.Skein.SLnCut.SweepLevels

/-!
# Webs are webs near each of their points

Near a point which is no end a web is a strand, and near an end it is a star of short pieces of
its edges.

## Main results

* `FurtherTheorems.SLnInjective.isWebAt_framedWeb`: a web is one near each of its points.
-/

open Set Filter Skein
open scoped Topology Manifold ContDiff

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {n nC nE : ℕ}
  {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}

/-- A short part of an arc at one of its ends does not contain the other end. -/
theorem eq_endTime_of_mem {b : Bool} {δ t : ℝ} (hδ : δ < 1)
    (ht : t ∈ Icc (endLo b δ) (endHi b δ)) (h : t = 0 ∨ t = 1) : t = endTime b := by
  have h1 := abs_sub_endTime_le ht
  rcases b with _ | _ <;> rcases h with rfl | rfl <;> simp [endTime] at h1 ⊢ <;> linarith

variable [T2Space S]

/-- The star of a web at an end. -/
def endStar (h : IsWebParam n c e) (x : Fin nE × Bool)
    (hx : ∀ y, (endFrame e y).proj = (endFrame e x).proj →
      y.2 = x.2 ∧ endFrame e y = endFrame e x) : Star (webFrames c e) (endFrame e x).proj where
  num := Nat.card {y // (endFrame e y).proj = (endFrame e x).proj}
  side k := ((Finite.equivFin _).symm k).1.2
  arm k := subArc (e ((Finite.equivFin _).symm k).1.1)
    (endLo ((Finite.equivFin _).symm k).1.2 (1 / 2)) (endHi ((Finite.equivFin _).symm k).1.2 (1 / 2))
  regular k := isRegularCurve_subArc (h.2.1 _).1 (endLo_lt_endHi (by norm_num))
    (Icc_endLo_endHi_subset (by norm_num))
  proj_end k := by
    unfold subArc
    rw [affineTime_endTime]
    exact ((Finite.equivFin _).symm k).2
  arm_end k k' := by
    unfold subArc
    rw [affineTime_endTime, affineTime_endTime]
    exact (hx _ ((Finite.equivFin _).symm k).2).2.trans (hx _ ((Finite.equivFin _).symm k').2).2.symm
  embedded k k' t ht t' ht' he := by
    set y := (Finite.equivFin _).symm k with hy
    set y' := (Finite.equivFin _).symm k' with hy'
    have hlt := fun b => endLo_lt_endHi (b := b) (show (0 : ℝ) < 1 / 2 by norm_num)
    have h1 := affineTime_mem (hlt y.1.2) ht
    have h2 := affineTime_mem (hlt y'.1.2) ht'
    have hb : y.1.2 = y'.1.2 := (hx _ y.2).1.trans (hx _ y'.2).1.symm
    rcases h.2.2.2.2.1 y.1.1 y'.1.1 _ (Icc_endLo_endHi_subset (by norm_num) h1) _
      (Icc_endLo_endHi_subset (by norm_num) h2) he with ⟨h3, h4⟩ | ⟨h3, h4, -⟩
    · have h5 : y = y' := Subtype.ext (Prod.ext h3 hb)
      rw [hb] at h4
      exact Or.inl ⟨(Finite.equivFin _).symm.injective h5, affineTime_injective (hlt _) h4⟩
    · have h5 := eq_endTime_of_mem (by norm_num) h1 h3
      have h6 := eq_endTime_of_mem (by norm_num) h2 h4
      refine Or.inr ⟨affineTime_injective (hlt y.1.2) (h5.trans (affineTime_endTime _ _).symm),
        affineTime_injective (hlt y'.1.2) (h6.trans (affineTime_endTime _ _).symm)⟩
  near := by
    have hlt := fun b => endLo_lt_endHi (b := b) (show (0 : ℝ) < 1 / 2 by norm_num)
    obtain ⟨N, hN, hxN, hc, he⟩ := h.exists_nhds_ends x (show (0 : ℝ) < 1 / 2 by norm_num)
    filter_upwards [hN.mem_nhds hxN]
    rintro _ hq z rfl
    simp only [mem_iUnion]
    have hmem := fun k => mem_framedPoints_subArc (x := z)
      (h.2.1 ((Finite.equivFin {y // (endFrame e y).proj = (endFrame e x).proj}).symm k).1.1).1
      (hlt ((Finite.equivFin {y // (endFrame e y).proj = (endFrame e x).proj}).symm k).1.2)
      (Icc_endLo_endHi_subset (by norm_num))
    simp only [hmem]
    constructor
    · rintro (hz' | hz') <;> obtain ⟨j, t, ht, a, b, r, ha, hb, rfl⟩ := mem_iUnion.1 hz'
      · exact absurd hq (hc j t)
      · obtain ⟨y, rfl, hy, hyt⟩ := he j t ht hq
        refine ⟨Finite.equivFin _ ⟨y, hy⟩, t, ?_, a, b, r, ha, hb, ?_⟩ <;>
          rw [Equiv.symm_apply_apply]
        exact mem_Icc_endLo_endHi ht hyt.le
    · rintro ⟨k, t, ht, hz'⟩
      exact Or.inr (mem_iUnion.2 ⟨_, t, Icc_endLo_endHi_subset (by norm_num) ht, hz'⟩)

/-- The star of a web at a vertex is one of a vertex. -/
theorem isVertex_endStar (h : IsWebParam n c e) (x : Fin nE × Bool)
    (hx : (endFrame e x).proj.1 ∈ I.interior S) :
    (endStar h x fun y hy => ⟨((h.2.2.2.2.2.2.2 x hx).2 y hy).1,
      ((h.2.2.2.2.2.2.2 x hx).2 y hy).2.1⟩).IsVertex n := by
  obtain ⟨h1, h2⟩ := h.2.2.2.2.2.2.2 x hx
  let φ : Fin _ ≃ {y // (endFrame e y).proj = (endFrame e x).proj} := (Finite.equivFin _).symm
  refine ⟨h1, fun k k' => (h2 _ (φ k).2).1.trans (h2 _ (φ k').2).1.symm,
    fun k k' hk a r ha he => ?_⟩
  have hv : ∀ y : Fin nE × Bool, @Eq (E × ℝ) (curveVelocity (subArc (e y.1) (endLo y.2 (1 / 2))
      (endHi y.2 (1 / 2))) (Icc 0 1) (endTime y.2)) ((1 / 2 : ℝ) • endVelocity e y) := fun y =>
    curveVelocity_subArc_endTime (h.2.1 y.1).1.1 (by norm_num) (by norm_num)
  have hf : ∀ y : Fin nE × Bool, @Eq (E × ℝ)
      (subArc (e y.1) (endLo y.2 (1 / 2)) (endHi y.2 (1 / 2)) (endTime y.2)).2
      (endFraming e y) := fun y => by
    unfold subArc
    rw [affineTime_endTime]
    rfl
  have hy : (endFrame e (φ k)).proj = (endFrame e (φ k')).proj := (φ k).2.trans (φ k').2.symm
  have hx' : (endFrame e (φ k')).proj.1 ∈ I.interior S := by
    rw [(φ k').2]
    exact hx
  rcases ((h.2.2.2.2.2.2.2 (φ k').1 hx').2 _ hy).2.2 with h3 | h3
  · exact hk (φ.injective (Subtype.ext h3))
  · refine h3 a (2 * r) ha ?_
    have key : ∀ v v' f w w' f' : E × ℝ, v = (1 / 2 : ℝ) • w → v' = (1 / 2 : ℝ) • w' → f = f' →
        v = a • v' + r • f → w = a • w' + (2 * r) • f' := by
      rintro _ _ f w w' _ rfl rfl rfl h4
      have h5 : (2 : ℝ) • (1 / 2 : ℝ) • w = w := by
        rw [smul_smul]
        norm_num
      rw [← h5, h4]
      module
    exact key _ _ _ _ _ _ (hv _) (hv _) (hf _) he

/-- A web is a strand near a point which is no end. -/
theorem isInnerWebAt_strandCurve (h : IsWebParam n c e) (κ : Fin nC ⊕ Fin nE) {t₀ : ℝ}
    (ht₀ : ∀ j, κ = Sum.inr j → t₀ ∈ Ioo (0 : ℝ) 1) :
    IsInnerWebAt (webFrames c e) n (webVertices e) (SLnCut.strandCurve c e κ t₀).proj := by
  obtain ⟨ρ, ⟨N, hN, htN, hW⟩, hρ⟩ := ((SLnCut.exists_isStrandWindow
    (I.isOpen_interior (M := S) (n := ∞) (by simp)) h κ ht₀).and self_mem_nhdsWithin).exists
  replace hρ : 0 < ρ := hρ
  have hsub : Icc (t₀ - ρ) (t₀ + ρ) ⊆ SLnCut.strandTimes κ := by
    rcases κ with i | j
    · exact subset_univ _
    · obtain ⟨h1, h2⟩ := hW.inside j rfl
      exact Icc_subset_Icc (by linarith) h2.le
  have hF : IsRegularCurve (SLnCut.strandCurve c e κ) (SLnCut.strandTimes κ) := by
    rcases κ with i | j
    · exact (h.1 i).1
    · exact (h.2.1 j).1
  refine isInnerWebAt_of_strand hρ hF hsub ?_ ?_ ?_
  · rcases κ with i | j
    · intro t ht t' ht' he
      obtain ⟨-, k, hk⟩ := h.2.2.1 i i t t' he
      have h1 := hW.lt_half
      have h2 : k = 0 := by
        have h3 : (k : ℝ) < 1 := by linarith [ht.1, ht'.2]
        have h4 : (-1 : ℝ) < k := by linarith [ht.2, ht'.1]
        have h5 : k < 1 := by exact_mod_cast h3
        have h6 : -1 < k := by exact_mod_cast h4
        omega
      rw [hk, h2]
      simp
    · exact (h.edge_injOn j).mono hsub
  · filter_upwards [hN.mem_nhds htN]
    rintro _ hq x rfl
    constructor
    · rintro (hx | hx) <;> obtain ⟨k, t, ht, hxt⟩ := mem_iUnion.1 hx
      · have h1 : x.1 = (c k t).proj := by
          obtain ⟨a, b, r, -, -, rfl⟩ := hxt
          rfl
        obtain ⟨rfl, h2⟩ := hW.only (Sum.inl k) t (mem_univ _) (h1 ▸ hq)
        set m : ℤ := round (t - t₀) with hm
        have h3 : SLnCut.strandOffset (Sum.inl k : Fin nC ⊕ Fin nE) t₀ t = t - t₀ - m := rfl
        rw [h3] at h2
        obtain ⟨h4, h5⟩ := abs_lt.1 h2
        have h6 : t = t - m + m := by ring
        refine ⟨t - m, ⟨by linarith, by linarith⟩, ?_⟩
        have h7 : framedPointsAt (c k) univ t = framedPointsAt (c k) univ (t - m) := by
          refine framedPointsAt_congr ?_ one_pos ?_
          · conv_lhs => rw [h6, h.circle_add_int]
          · conv_lhs => rw [h6]
            exact (h.curveVelocity_add_int k (t - m) m).trans (one_smul ℝ _).symm
        exact h7.subset hxt
      · have h1 : x.1 = (e k t).proj := by
          obtain ⟨a, b, r, -, -, rfl⟩ := hxt
          rfl
        obtain ⟨rfl, h2⟩ := hW.only (Sum.inr k) t ht (h1 ▸ hq)
        have h3 : SLnCut.strandOffset (Sum.inr k : Fin nC ⊕ Fin nE) t₀ t = t - t₀ := rfl
        rw [h3] at h2
        obtain ⟨h4, h5⟩ := abs_lt.1 h2
        exact ⟨t, ⟨by linarith, by linarith⟩, hxt⟩
    · rintro ⟨t, ht, hxt⟩
      rcases κ with i | j
      · exact Or.inl (mem_iUnion.2 ⟨i, t, mem_univ _, hxt⟩)
      · exact Or.inr (mem_iUnion.2 ⟨j, t, hsub ht, hxt⟩)
  · rcases κ with i | j
    · exact h.notMem_webVertices_circle i t₀
    · exact h.notMem_webVertices_edge j (ht₀ j rfl)

/-- **A web is a web near each of its points.** -/
theorem isWebAt_framedWeb (W : FramedWeb I S n) {p : S × ℝ} (hp : p ∈ W.carrier) :
    IsWebAt W.frames W.vertices W.states p := by
  obtain ⟨nC, nE, c, e, s, h, hf, hv, hs⟩ := W.exists_param
  have hdis : ∀ p : S, p ∈ I.interior S → p ∉ I.boundary S := fun p hp hp' =>
    disjoint_left.1 ModelWithCorners.disjoint_interior_boundary hp hp'
  have hinner : ∀ (κ : Fin nC ⊕ Fin nE) (t₀ : ℝ), (∀ j, κ = Sum.inr j → t₀ ∈ Ioo (0 : ℝ) 1) →
      IsWebAt W.frames W.vertices W.states (SLnCut.strandCurve c e κ t₀).proj := by
    intro κ t₀ ht₀
    have h1 : (SLnCut.strandCurve c e κ t₀).proj.1 ∈ I.interior S := by
      rcases κ with i | j
      · exact (h.1 i).2.2 t₀
      · exact (h.2.1 j).2 t₀ (ht₀ j rfl)
    refine Or.inl ⟨h1, fun k hk => ?_, ?_⟩
    · rw [hs] at hk
      exact hdis _ h1 hk.1
    · rw [hf, hv]
      exact isInnerWebAt_strandCurve h κ ht₀
  obtain ⟨x, hx, rfl⟩ := hp
  rw [hf] at hx
  rcases hx with hx | hx <;> obtain ⟨k, hx⟩ := mem_iUnion.1 hx <;>
    obtain ⟨t, ht, hxt⟩ := exists_of_mem_framedPoints hx <;> rw [hxt]
  · exact hinner (Sum.inl k) t fun j hj => absurd hj Sum.inl_ne_inr
  rcases mem_Ioo_or_eq_endTime ht with ht' | ⟨b, rfl⟩
  · exact hinner (Sum.inr k) t fun j _ => ht'
  set x : Fin nE × Bool := (k, b)
  by_cases hi : (endFrame e x).proj.1 ∈ I.interior S
  · refine Or.inl ⟨hi, fun k hk => ?_, ?_⟩
    · rw [hs] at hk
      exact hdis _ hi hk.1
    · rw [hf, hv]
      exact ⟨_, Or.inr ⟨⟨hi, x, rfl⟩, isVertex_endStar h x hi⟩⟩
  · have hb : (endFrame e x).proj.1 ∈ I.boundary S := by
      rw [← I.compl_interior]
      exact hi
    have huniq : ∀ y, (endFrame e y).proj = (endFrame e x).proj → y = x := fun y hy =>
      h.2.2.2.2.2.2.1 y x (hy ▸ hb) hb (by rw [hy]) (by rw [hy])
    refine Or.inr ⟨hb, ?_, ?_, ?_⟩
    · rw [hv]
      exact fun h1 => hdis _ h1.1 hb
    · rw [hs]
      refine ⟨s x.1 x.2, ⟨hb, x, rfl, rfl⟩, ?_⟩
      rintro k' ⟨-, y, hy, rfl⟩
      rw [huniq y hy]
    · rw [hf]
      refine ⟨endStar h x fun y hy => ⟨by rw [huniq y hy], by rw [huniq y hy]⟩, ?_, fun k => ?_⟩
      · have : Unique {y // (endFrame e y).proj = (endFrame e x).proj} :=
          ⟨⟨⟨x, rfl⟩⟩, fun y => Subtype.ext (huniq _ y.2)⟩
        exact Nat.card_unique
      · obtain ⟨r, hr, h1⟩ := h.2.2.2.2.2.1 x hb
        let y : {y // (endFrame e y).proj = (endFrame e x).proj} := (Finite.equivFin _).symm k
        refine ⟨r, hr, Eq.trans ?_ h1⟩
        show @Eq (E × ℝ)
          (subArc (e y.1.1) (endLo y.1.2 (1 / 2)) (endHi y.1.2 (1 / 2)) (endTime y.1.2)).2 _
        unfold subArc
        rw [affineTime_endTime, huniq _ y.2]
        rfl

end FurtherTheorems.SLnInjective
