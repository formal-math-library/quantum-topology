/-
Bands and framed curves next to a part of a tangle which stays where it is.
-/
import Canon.Lemmas.Links2.Proofs.StatedTangle.ToBands
import Canon.Lemmas.Skein.Wall.LoopOff

/-!
# Bands along framed curves next to a fixed part

The relations of skein algebras add a small part to a tangle, a circle or an arc at the boundary. To
compare them for framed curves and for bands, the rest of the tangle is moved in the complement of a
closed set which contains this part.

## Main results

* `Published2.Links.StatedTangle.IsBandsOf.append`: bands along disjoint framed curves.
* `Published2.Links.StatedTangle.exists_isBandsOf_rel`: a tangle of bands moves off a closed set to
  one which runs along framed curves, with every tangle inside the closed set standing by.
-/

noncomputable section

open Set Filter Function Canon Canon.Skein Skein Skein.MarkedBridge Skein.KRel
open scoped Manifold ContDiff Topology

namespace Published2.Links.StatedTangle

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {n m : ℕ}

/-- Framed curves with the properties of a tangle are a tangle when their heights lie between `0`
and `1`. -/
theorem IsTallTangle.isTangleBand {loop : Fin n → ℝ → FramedPoint F}
    {arc : Fin m → ℝ → FramedPoint F} (h : IsTallTangle loop arc)
    (hl : ∀ i t, (loop i t).height ∈ Ioo (0 : ℝ) 1)
    (ha : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (arc j t).height ∈ Ioo (0 : ℝ) 1) : IsTangleBand loop arc :=
  have h' := h.isMarkedCurves
  ⟨h'.loops, h'.smooth, h'.injective, h'.disjoint, hl, ha, h'.loop_interior, h'.arc_interior,
    h'.end_boundary, h'.transverse, h'.independent, h'.vertical, h.heights_ne⟩

/-- **Bands along disjoint framed curves** are together bands along all the curves. -/
theorem IsBandsOf.append {α β : Canon.Skein.StatedTangle F} {T U W : StatedSurfaceTangle (𝓡∂ 2) F}
    (hα : IsBandsOf α T) (hβ : IsBandsOf β U)
    (hb : IsTangleBand (Fin.append α.loop β.loop) (Fin.append α.arc β.arc))
    (hd : Disjoint T.1.1 U.1.1) (hW : W.1 = (T.1.1 ∪ U.1.1, fun l => T.1.2 l ∪ U.1.2 l)) :
    IsBandsOf ⟨⟨_, _, _, _, hb⟩, fun p => Fin.append (fun i b => α.state (i, b))
      (fun i b => β.state (i, b)) p.1 p.2⟩ W := by
  obtain ⟨c, a, hp, hT, hl, ha⟩ := hα
  obtain ⟨c', a', hp', hU, hl', ha'⟩ := hβ
  obtain ⟨k, k', b, d, σ, hq, hB, -⟩ := W.2
  refine ⟨Fin.append c c', Fin.append a a',
    TangleStack.isTangleParam_append_of_ends hp hp' (by rwa [hT, hU] at hd)
      fun p h q h' hpb hqb hpq hh => ?_, ?_, fun i t => ?_, fun j t ht => ?_⟩
  · have hT' : T.1.1 = bandSystemSet c a := congrArg Prod.fst hT
    have hU' : U.1.1 = bandSystemSet c' a' := congrArg Prod.fst hU
    have hW' : bandSystemSet b d = T.1.1 ∪ U.1.1 := hB.symm.trans (congrArg Prod.fst hW)
    obtain rfl := hq.2.2.2 p (hW' ▸ .inl (hT' ▸ h)) q (hW' ▸ .inr (hU' ▸ h')) hpb hqb hpq hh
    exact disjoint_left.1 hd (hT' ▸ h) (hU' ▸ h')
  · rw [hW, hT, hU]
    exact Prod.ext (TangleStack.bandSystemSet_append _ _ _ _).symm
      (funext fun l => (TangleStack.bandEnds_append a a' (fun j b => α.state (j, b))
        (fun j b => β.state (j, b)) l).symm)
  · induction i using Fin.addCases with
    | left i => simpa only [Fin.append_left] using hl i t
    | right i => simpa only [Fin.append_right] using hl' i t
  · induction j using Fin.addCases with
    | left j => simpa only [Fin.append_left] using ha j t ht
    | right j => simpa only [Fin.append_right] using ha' j t ht

/-- **Arcs are made transversal off a closed set.** A germ of a tangle whose core lines miss the
closed set `K` moves to one whose arcs enter the surface transversally, and the core lines miss `K`
all the time. -/
theorem exists_entersAcross_off [T2Space F] {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ}
    (h : IsTangleGerm (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a) {K : Set (F × ℝ)} (hK : IsClosed K)
    (hl : ∀ i t, c i (t, 0) ∉ K) (ha : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, a j (t, 0) ∉ K) :
    ∃ A : ℝ → Fin m → ℝ × ℝ → F × ℝ, A 0 = a ∧
      IsTangleGermFamily (𝓡∂ 2) ((𝓡∂ 2).boundary F) (fun _ => c) A ∧ EntersAcross (A 1) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, core c (A u) k s ∉ K := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨B, hB0, hB, hB1⟩ := exists_push h.isTangleGermFamily_const
  have hf := hB id (fun _ => 0) contDiff_id contDiff_const (mapsTo_id _) fun _ _ => h01
  -- the times at which a core line meets `K`
  set S : Set ℝ := ⋃ j, Prod.fst '' ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩
    (fun x : ℝ × ℝ => B x.1 0 j (x.2, 0)) ⁻¹' K) with hS
  have hSc : IsClosed S := isClosed_iUnion_of_finite fun j =>
    ((isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
      (((hf.contMDiffOn j).continuousOn.comp (f := fun x : ℝ × ℝ => (x.1, x.2, (0 : ℝ)))
        (by fun_prop) fun x hx => ⟨mem_univ _, hx.2, mem_univ _⟩).preimage_isClosed_of_isClosed
          (isClosed_Icc.prod isClosed_Icc) hK) inter_subset_left).image continuous_fst |>.isClosed
  have hS0 : (0 : ℝ) ∉ S := by
    rintro hx
    obtain ⟨j, ⟨e, t⟩, ⟨⟨-, ht⟩, hx⟩, rfl : e = 0⟩ := mem_iUnion.1 hx
    exact ha j t ht (by simpa only [mem_preimage, hB0] using hx)
  obtain ⟨ρ, hρ, hρS⟩ := Metric.isOpen_iff.1 hSc.isOpen_compl 0 hS0
  have hε : 0 < min 1 (ρ / 2) := lt_min one_pos (half_pos hρ)
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, min 1 (ρ / 2) * u ∈ Icc (0 : ℝ) (min 1 (ρ / 2)) := fun u hu =>
    ⟨mul_nonneg hε.le hu.1, mul_le_of_le_one_right hε.le hu.2⟩
  have hle : Icc (0 : ℝ) (min 1 (ρ / 2)) ⊆ Icc 0 1 := Icc_subset_Icc_right (min_le_left _ _)
  refine ⟨fun u => B (min 1 (ρ / 2) * u) 0, by simp only [mul_zero, hB0],
    hB (fun u => min 1 (ρ / 2) * u) (fun _ => 0) (contDiff_const.mul contDiff_id) contDiff_const
      (fun u hu => hle (hmem u hu)) fun _ _ => h01, ?_, ?_⟩
  · exact hB1 _ (hle (hmem 1 (right_mem_Icc.2 zero_le_one))) 0 h01 (.inl (by rwa [mul_one]))
  · rintro u hu (i | j) t ht
    · exact hl i t
    · intro hx
      have h' := hmem u hu
      have hb : min 1 (ρ / 2) * u ∈ Metric.ball 0 ρ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg h'.1]
        linarith [h'.2, min_le_right 1 (ρ / 2)]
      exact hρS hb (mem_iUnion.2 ⟨j, (_, t), ⟨⟨hle h', ht⟩, hx⟩, rfl⟩)

/-- **Framed curves for a tangle of bands next to a closed set.** A tangle of bands at heights
between `0` and `1` which misses the closed set `K` is isotopic to one which misses `K` and runs
along framed curves.  A tangle inside `K` may stand by, when `K` contains all points of the boundary
at the heights of its ends. -/
theorem exists_isBandsOf_rel [T2Space F] {T : StatedSurfaceTangle (𝓡∂ 2) F} {K : Set (F × ℝ)}
    (hK : IsClosed K) (hTK : Disjoint T.1.1 K) (hT : ∀ p ∈ T.1.1, p.2 ∈ Ioo (0 : ℝ) 1) :
    ∃ (α : Canon.Skein.StatedTangle F) (T₁ : StatedSurfaceTangle (𝓡∂ 2) F), IsBandsOf α T₁ ∧
      Disjoint T₁.1.1 K ∧
      ∀ {k k' : ℕ} (sc : Fin k → ℝ × ℝ → F × ℝ) (sa : Fin k' → ℝ × ℝ → F × ℝ)
        (τ : Fin k' → Bool → ℤˣ), IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) sc sa →
        bandSystemSet sc sa ⊆ K →
        (∀ q ∈ bandSystemSet sc sa, q.1 ∈ (𝓡∂ 2).boundary F → ∀ p : F × ℝ,
          p.1 ∈ (𝓡∂ 2).boundary F → connectedComponentIn ((𝓡∂ 2).boundary F) p.1 =
            connectedComponentIn ((𝓡∂ 2).boundary F) q.1 → p.2 = q.2 → p ∈ K) →
        ∀ T' : StatedSurfaceTangle (𝓡∂ 2) F,
          T'.1 = (T.1.1 ∪ bandSystemSet sc sa, fun l => T.1.2 l ∪ bandEnds sa τ l) →
          ∃ T₁' : StatedSurfaceTangle (𝓡∂ 2) F,
            T₁'.1 = (T₁.1.1 ∪ bandSystemSet sc sa, fun l => T₁.1.2 l ∪ bandEnds sa τ l) ∧
            StatedTangle.IsotopicB T' T₁' := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨n, m, c, a, σ, h, hB, he⟩ := T.2
  have hg := h.isTangleGerm_clampArc
  have hK' : IsClosed (K ∪ Prod.snd ⁻¹' (Ioo (0 : ℝ) 1)ᶜ) :=
    hK.union (isOpen_Ioo.isClosed_compl.preimage continuous_snd)
  have hoff : ∀ p ∈ bandSystemSet c a, p ∉ K ∪ Prod.snd ⁻¹' (Ioo (0 : ℝ) 1)ᶜ := fun p hp hp' =>
    hp'.elim (disjoint_left.1 hTK (hB ▸ hp)) fun h' => h' (hT p (hB ▸ hp))
  obtain ⟨A, hA0, hA, hent, hmiss⟩ := exists_entersAcross_off hg hK'
    (fun i t => hoff _ (.inl ⟨i, t, 0, by simp, rfl⟩)) fun j t ht => by
      rw [clampArc_zero]
      exact hoff _ (.inr (mem_iUnion.2 ⟨j, (t, 0), ⟨ht, by norm_num, zero_le_one⟩, rfl⟩))
  -- one width for all times
  obtain ⟨δ, hδ, hpar⟩ := hA.exists_pos_forall_isTangleParam_thinBand
  obtain ⟨ε, hε, hdis⟩ := hA.exists_pos_forall_disjoint_thinBand hK' hmiss
  obtain ⟨w, hw, hw2, hwδ, hwε⟩ : ∃ w : ℝ, 0 < w ∧ w ≤ 1 / 2 ∧ w ≤ δ ∧ w ≤ ε :=
    ⟨min (1 / 2) (min δ ε), lt_min (by norm_num) (lt_min hδ hε), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hw1 : w ≤ 1 := hw2.trans (by norm_num)
  have hoffK : ∀ u ∈ Icc (0 : ℝ) 1,
      Disjoint (bandSystemSet (thinBand w fun i => c i) (thinBand w (A u))) K := fun u hu =>
    (hdis u hu w hw hwε).mono_right subset_union_left
  -- the framed core lines
  have hg1 := hA.isTangleGerm h1
  have ht := isTallTangle_core hg1 hent
  have hheight : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, (core c (A 1) k s).2 ∈ Ioo (0 : ℝ) 1 :=
    fun k s hs => not_not.1 fun h' => hmiss 1 h1 k s hs (.inr h')
  let α : Canon.Skein.StatedTangle F := ⟨⟨n, m, _, _, ht.isTangleBand
    (fun i t => hheight (.inl i) t (mem_univ _)) fun j t ht' => hheight (.inr j) t ht'⟩,
    fun p => σ p.1 p.2⟩
  have hα : IsBandsOf α (StatedTangle.ofParam (hpar 1 h1 w hw hwδ) σ) :=
    isBandsOf_thinBand (α := α) hg1
      (fun i t => follows_of_smul one_pos rfl (one_smul ℝ _).symm
        (curveVelocity_core (hg1.closed.1 i) t ▸ ht.isMarkedCurves.loops.independent i t))
      (fun j t ht' => follows_of_smul one_pos rfl (one_smul ℝ _).symm
        (arcVelocity_core (contMDiffOn_bandRect hg1 j) ht' ▸ ht.isMarkedCurves.independent j t ht'))
      hw (hpar 1 h1 w hw hwδ)
  refine ⟨α, _, hα, hoffK 1 h1, fun {k k'} sc sa τ hs hsK hsE T' hT' => ?_⟩
  -- a tangle off `K` and the one inside `K` form a tangle
  have happ : ∀ {b : Fin n → ℝ × ℝ → F × ℝ} {d : Fin m → ℝ × ℝ → F × ℝ},
      IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) b d → Disjoint (bandSystemSet b d) K →
      IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) (Fin.append b sc) (Fin.append d sa) :=
    fun hbd hoff => TangleStack.isTangleParam_append_of_ends hbd hs (hoff.mono_right hsK)
      fun p hp q hq hpb hqb hpq hh => disjoint_left.1 hoff hp (hsE q hq
        (TangleStack.mem_boundary_prod_real_iff.1 hqb) p
        (TangleStack.mem_boundary_prod_real_iff.1 hpb) hpq hh)
  have hstate : ∀ d : Fin m → ℝ × ℝ → F × ℝ, bandEnds (Fin.append d sa) (Fin.append σ τ) =
      fun l => bandEnds d σ l ∪ bandEnds sa τ l := fun d =>
    funext fun l => TangleStack.bandEnds_append _ _ σ τ l
  have hconst := TangleStack.isSmoothBandDeformation_const hs.1
  have hcongr : ∀ j, ∀ p ∈ bandRect, thinBand w (clampArc a) j p = thinBand w a j p :=
    fun j p hp => thinBand_clampArc a hw hw2 j hp.2
  have hthin := fun u (_ : u ∈ Icc (0 : ℝ) 1) =>
    happ (h.thinBand (widthPath_pos hw hw1 u) (widthPath_le_one hw1 u))
      ((hB ▸ hTK).mono_left
        (bandSystemSet_thinBand_subset (widthPath_pos hw hw1 u) (widthPath_le_one hw1 u) c a))
  have hmove := fun u (hu : u ∈ Icc (0 : ℝ) 1) => happ (hpar u hu w hw hwδ) (hoffK u hu)
  refine ⟨StatedTangle.ofParam (hmove 1 h1) (Fin.append σ τ), ?_, StatedTangle.IsotopicB.trans
    (T' := StatedTangle.ofParam (hmove 0 h0) (Fin.append σ τ))
    ⟨n + k, m + k', fun u => Fin.append (thinBand (widthPath w u) c) sc,
      fun u => Fin.append (thinBand (widthPath w u) a) sa, Fin.append σ τ,
      TangleStack.isSmoothBandDeformation_append (h.isSmoothBandDeformation_widthPath hw hw1)
        hconst, hthin, ?_, ?_⟩
    ⟨n + k, m + k', fun u => Fin.append (thinBand w c) sc,
      fun u => Fin.append (thinBand w (A u)) sa, Fin.append σ τ,
      TangleStack.isSmoothBandDeformation_append
        ⟨fun i => contMDiff_thinBand_family (C := fun _ => c) (hA.contMDiff i) contDiff_const,
          fun j => contMDiffOn_thinBand_family (hA.contMDiffOn j) contDiff_const⟩ hconst,
      hmove, rfl, rfl⟩⟩
  · rw [StatedTangle.ofParam_val, TangleStack.bandSystemSet_append, hstate]
    rfl
  · simp only [widthPath_zero, thinBand_one]
    rw [hT', hB, he, TangleStack.bandSystemSet_append, hstate]
  · simp only [widthPath_one, StatedTangle.ofParam_val]
    rw [hA0, TangleStack.bandSystemSet_append, TangleStack.bandSystemSet_append, hstate, hstate,
      bandSystemSet, arcBandSet_congr hcongr, KRel.bandEnds_congr hcongr]
    rfl

end Published2.Links.StatedTangle
