/-
Lemmas only: triangles of a half slide at small switches split.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.Proofs.LeftTimes
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Exclusion.Proofs.RightIndex
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.PairTori
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.SplitTriple
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.SwitchSet
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.MapData
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.SlideBlock
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.UpperPaths

/-!
# The triangles of a half slide at small switches

In a half of a slide of lower circles the left triangles from vertices of the two families leave
the left core only at times off the closed edge of the upper circles.  For a right family that is
the complex structure at these times and scaled products with small switches, a triangle that
avoids marks reaching every region outside two places therefore splits in them, with a left factor
of at most its index.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.exists_switch_lowerTriangles`: the statement.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric Function HeegaardFloer HeegaardFloer.CurveFamily BorderedFloer
open BorderedFloer.Gluing
open FloerAnalysis hiding MultiDiagram MultiAnalyticData
open Manifold3 (circleSet)
open FarFloer.Based
open FarFloer.Based.Isotopy (IsDiagramFamily withTriple isDiagramFamily_upper)
open FloerTheory.BorderedUniqueness.Cap
open SymmetricProductSpace (points)

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W}

local instance : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {b b' : Fin (L.genus + H.genus) → Circle → GluedSurface L H} {h : IsLowerTriple b b'}
  {θ : Fin (L.genus + H.genus) → GluedSurface L H} {A : Type} {eL : A → L.Generator}
  {Y Y' : Type} {t : Y → ZMod 2} {t' : Y' → ZMod 2}
  {r : Y → Fin 2 × SymmetricProductSpace (GluedSurface L H) H.genus}
  {r' : Y' → Fin 2 × SymmetricProductSpace (GluedSurface L H) H.genus}
  {e : {p : A × Y // chosenIdem L eL p.1 = t p.2} → h.source.Generator}
  {e' : {p : A × Y' // chosenIdem L eL p.1 = t' p.2} → h.target.Generator}
  {U₀ V₀ Kl Kr : Fin 2 → Set (GluedSurface L H)}

/-- **Triangles at small switches.**  For one compact set of times off the closed upper edge, the
triangles of scaled products with small switches that avoid marks outside the places split, with
left factors of at most their index. -/
theorem exists_switch_lowerTriangles
    (hd : IsLowerMapData h θ eL t t' r r' e e' U₀ V₀ Kl Kr) :
    ∃ Ω : Set ℂ, IsCompact Ω ∧ Ω ⊆ closedBall 0 1 ∧
      Disjoint Ω {z : ℂ | ‖z‖ = 1 ∧ z.re ≤ 0 ∧ 0 ≤ z.im} ∧
    ∀ {U V : Fin 2 → Set (GluedSurface L H)}, IsLowerPlaces h U V Kl Kr →
    ∀ (i : Fin 2) {m : ℕ} {w : Fin m → GluedSurface L H}, gluedBasepoint L H ∈ range w →
      (∀ o, w o ∉ U i ∪ V i ∧ w o ∉ circleSet b ∪ circleSet b' ∪ circleSet (gluedBased L H).upper) →
      (∀ q ∉ Kl i ∪ Kr i, q ∉ circleSet b ∪ circleSet b' ∪ circleSet (gluedBased L H).upper →
        ∃ o, w o ∈ connectedComponentIn
          (circleSet b ∪ circleSet b' ∪ circleSet (gluedBased L H).upper)ᶜ q) →
    ∀ {M : Set (GluedSurface L H)} (D : AnalyticData (h.pieceSource i))
      (D' : AnalyticData (h.pieceTarget i)) (Δ : MultiAnalyticData (h.piece i))
      (J J' : EndomorphismPath 𝓘(ℝ, Fin H.genus → ℂ)
        (SymmetricProductSpace (gluedBased L H).Surface H.genus)) (T : ℝ)
      (KR : EndomorphismFamily 𝓘(ℝ, Fin H.genus → ℂ)
        (SymmetricProductSpace (gluedBased L H).Surface H.genus)),
      M.Finite → Disjoint M (circleSet b ∪ circleSet b' ∪ circleSet (gluedBased L H).upper) →
      D.IsPath J → D'.IsPath J' →
      IsFreeRegular (h.pieceSource i) J → IsFreeRegular (h.pieceTarget i) J' →
      (Δ.pairData 1 2 (by decide)).IsPath J → (Δ.pairData 1 2 (by decide)).IsPath J' →
      IsTriangleFamily (S := (cappedBased L H i).Surface) (range ∘ cappedSelect b i)
        (range ∘ cappedSelect b' i) (range ∘ (cappedBased L H i).upper) Δ.marked Δ.nearDiagonal
        Δ.metric (complexStructurePath (SymmetricProductSpace (gluedBased L H).Surface H.genus))
        J J' T KR →
      (∀ z ∈ puncturedTriangle, ∀ y : SymmetricProductSpace (gluedBased L H).Surface H.genus,
        (∃ p ∈ points y, p ∉ rightCore L H) → ∀ u : Fin H.genus → ℂ,
          KR z y u = Complex.I • u) →
      (∀ z ∈ Ω ∩ puncturedTriangle, ∀ (y : SymmetricProductSpace (gluedBased L H).Surface H.genus)
        (u : Fin H.genus → ℂ), KR z y u = Complex.I • u) →
      HasRegularTriangles (S := (gluedBased L H).Surface) (range ∘ cappedSelect b i)
        (range ∘ cappedSelect b' i) (range ∘ (cappedBased L H i).upper) 4 KR →
    ∃ Vs, IsOpen Vs ∧ switchSet L H M ⊆ Vs ∧
    ∀ χ : SymmetricProductSpace (gluedBased L H).Surface L.genus → ℝ,
      ContMDiff 𝓘(ℝ, Fin L.genus → ℂ) 𝓘(ℝ, ℝ) ∞ χ → (∀ x, χ x ∈ Icc (0 : ℝ) 1) →
      (∀ x, (∃ p ∈ points x, p ∉ leftCore L H) → χ x = 0) → (∀ x ∉ Vs, χ x = 1) →
      IsSplitTriangles h i (U i) (V i) w (fun z => blockMap (S := GluedSurface L H)
        (isOpen_leftPart L H) (isOpen_rightPart L H) (disjoint_leftPart_rightPart L H) χ
        (KR z)) := by
  classical
  have : CompactSpace (GluedSurface L H) := (isOfType_gluedSurface L H).compactSpace
  have : CompactSpace (SymmetricProductSpace (gluedBased L H).Surface L.genus) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have : SecondCountableTopology (SymmetricProductSpace (gluedBased L H).Surface L.genus) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin L.genus → ℂ) _
  obtain ⟨C, hCc, hCI, hupC, hbase⟩ := hd.left_base
  -- the times
  choose Ω hΩc hΩs hΩd hΩm using fun i => exists_compact_lastEdgeTimes
    (nonempty_multiAnalyticData (h.left i)).some (hd.admissible_left i) hupC
    (fun c hc p hp => by
      rcases hc with rfl | rfl
      exacts [hbase b (Or.inl rfl) i p hp, hbase b' (Or.inr rfl) i p hp])
  refine ⟨⋃ i, Ω i, isCompact_iUnion hΩc, iUnion_subset hΩs, disjoint_iUnion_left.2 hΩd, ?_⟩
  intro U V hP i m w hwb hwout hmeet M D D' Δ J J' T KR hM hMoff hJ hJ' hregJ hregJ' hΔJ hΔJ'
    hfam hKRK hKRΩ hregT
  refine exists_switch_of_forall_seq (isClosed_switchSet hM) fun χ hχsm hχI hχC hlim => ?_
  -- the places and the families of the block
  obtain ⟨hCU, hKW⟩ := cores_subset_parts L H
  have hU := hP.isOpen_left i
  have hV := hP.isOpen_right i
  have hUV := hP.disjoint i
  have hLU : leftCore L H ⊆ U i := (hP.leftCore_subset i).trans (hP.left_subset i)
  have hRV : rightCore L H ⊆ V i := (hP.rightCore_subset i).trans (hP.right_subset i)
  have hKUV : Kl i ∪ Kr i ⊆ U i ∪ V i := union_subset_union (hP.left_subset i) (hP.right_subset i)
  obtain ⟨hA, hB, hAB, hBC, hAC, -, -, -, hsA, hsB⟩ :=
    blockFamilies_spec i 1 h.fst h.snd h.crosses h.crosses_fst h.crosses_snd h.inter
  simp only [Equiv.Perm.coe_one, comp_id] at hBC hAC
  obtain ⟨eA, heA⟩ := exists_equiv_append_pieces i b
  obtain ⟨eB, heB⟩ := exists_equiv_append_pieces i b'
  obtain ⟨eC, heC⟩ := exists_equiv_append_upperPieces (L := L) (H := H) i 1
  simp only [Equiv.Perm.coe_one, comp_id] at heC
  set F₁ := Fin.append (cappedSelect b i) (leftSelect b i) with hF₁
  set F₂ := Fin.append (cappedSelect b' i) (leftSelect b' i) with hF₂
  set F₃ := Fin.append (cappedBased L H i).upper (leftUpper L H) with hF₃
  have hC : IsCurveFamily F₃ := by
    rw [show F₃ = (gluedBased L H).upper ∘ eC.symm from
      funext fun o => ((heC (eC.symm o)).trans (by rw [eC.apply_symm_apply])).symm]
    have hc := h.glued.isCurveFamily_curve 2
    exact ⟨fun k => hc.injective _, hc.disjoint.comp_of_injective eC.symm.injective,
      fun k => hc.contMDiff _, fun k s => hc.velocity_ne_zero _ s⟩
  have hset : (⋃ j, (range ∘ F₁) j ∪ (range ∘ F₂) j ∪ (range ∘ F₃) j) =
      circleSet b ∪ circleSet b' ∪ circleSet (gluedBased L H).upper := by
    simp only [iUnion_union_distrib]
    refine congrArg₂ (· ∪ ·) (congrArg₂ (· ∪ ·) hsA hsB) ?_
    exact ((eC.surjective.iUnion_comp fun o => range (F₃ o)).symm.trans
      (iUnion_congr fun o => (congrArg range (heC o)).symm) :)
  -- the structures
  set Jn : ℕ → ℂ → ∀ y : SymmetricProductSpace (GluedSurface L H) (H.genus + L.genus),
      TangentSpace 𝓘(ℝ, Fin (H.genus + L.genus) → ℂ) y →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin (H.genus + L.genus) → ℂ) y :=
    fun n z => castStructure (Nat.add_comm L.genus H.genus) (blockMap (S := GluedSurface L H)
      (isOpen_leftPart L H) (isOpen_rightPart L H) (disjoint_leftPart_rightPart L H) (χ n)
      (KR z)) with hJn
  have hplaces : ∀ n, ∀ z ∈ ball (0 : ℂ) 1, Jn n z =
      castStructure (Nat.add_comm L.genus H.genus)
        (blockMap (S := GluedSurface L H) hU hV hUV (χ n) (KR z)) := fun n z hz =>
    congrArg (castStructure (Nat.add_comm L.genus H.genus)) (blockMap_congr_sets
      (S := GluedSurface L H) (isOpen_leftPart L H) (isOpen_rightPart L H)
      (disjoint_leftPart_rightPart L H) hU hV hUV hCU hLU hKW hRV (hχC n)
      (hKRK z (ball_subset_puncturedTriangle hz)))
  have hstd : ∀ n, ∀ p ∉ leftCore L H ∪ rightCore L H, Stab.IsFamilyStandardNear (Jn n) p :=
    fun n p hp => isFamilyStandardNear_castStructure _
      ⟨(Stab.appendTuple '' coreBox (leftCore L H) (rightCore L H))ᶜ,
        (isClosed_image_coreBox (isOpen_leftPart L H) (isOpen_rightPart L H)
          (disjoint_leftPart_rightPart L H) (isCompact_cores L H).1 (isCompact_cores L H).2
          hCU hKW).isOpen_compl,
        fun q hq ⟨a, ha, he⟩ => by
          rw [← he, Stab.points_appendTuple, Multiset.mem_add] at hq
          exact hp (hq.imp (ha.1 p) (ha.2 p)),
        fun z hz q hq u => by
          let KG : EndomorphismFamily 𝓘(ℝ, Fin H.genus → ℂ)
            (SymmetricProductSpace (GluedSurface L H) H.genus) := KR
          exact blockPath_apply_of_notMem (S := GluedSurface L H) (isOpen_leftPart L H)
            (isOpen_rightPart L H) (disjoint_leftPart_rightPart L H) (J := fun _ => KG z)
            (χ := χ n) (fun _ _ => hKRK z (ball_subset_puncturedTriangle hz)) (hχC n) (s := 0)
            ⟨le_rfl, zero_le_one⟩ hq u⟩
  have hsplit : ∀ n, IsSplitTriple (OpenPartialHomeomorph.ofSet (V i) hV) (U i)
      (cappedSelect b i) (cappedSelect b' i) (cappedBased L H i).upper F₁ F₂ F₃
      (leftSelect b i) (leftSelect b' i) (leftUpper L H) (Jn n) := fun n =>
    { contMDiffOn := contMDiffOn_id
      contMDiffOn_symm := contMDiffOn_id
      isOpen := hU
      disjointU := hUV.symm
      familiesR := ⟨(h.piece i).isCurveFamily_curve 0, (h.piece i).isCurveFamily_curve 1,
        (h.piece i).isCurveFamily_curve 2, (h.capped_crosses i).1, (h.capped_crosses i).2.2.1,
        (h.capped_crosses i).2.1⟩
      families := ⟨hA, hB, hC, hAB, hBC, hAC⟩
      familiesL := ⟨(h.left i).isCurveFamily_curve 0, (h.left i).isCurveFamily_curve 1,
        (h.left i).isCurveFamily_curve 2, (h.left_crosses i).1, (h.left_crosses i).2.2.1,
        (h.left_crosses i).2.1⟩
      exists_lower := exists_isTorusBlock_append hA hV _
      exists_middle := exists_isTorusBlock_append hB hV _
      exists_upper := exists_isTorusBlock_append hC hV _
      triangular := fun z hz q hq => hplaces n z hz ▸ exists_isProductOn_blockMap hU hV hUV hq }
  have hupUV : circleSet (gluedBased L H).upper ⊆ U i ∪ V i :=
    ((hP.upper_subset i).trans interior_subset).trans hKUV
  have hconf : ∀ n, IsConfining (range ∘ F₁) (range ∘ F₂) (range ∘ F₃) w (V i ∪ U i) (Jn n) :=
    fun n =>
    { isOpen := hV.union hU
      standard := fun p hp => hstd n p fun hq => hp (hq.symm.imp (fun h => hRV h) fun h => hLU h)
      standard_w := fun o => hstd n _ fun hq =>
        (hwout o).1 (hq.imp (fun h => hLU h) fun h => hRV h)
      w_off := fun o j => by
        have hw : w o ∉ ⋃ j, (range ∘ F₁) j ∪ (range ∘ F₂) j ∪ (range ∘ F₃) j := hset ▸ (hwout o).2
        simpa [not_or, and_assoc] using fun hj => hw (mem_iUnion.2 ⟨j, hj⟩)
      misses := fun p hp => Or.inr (Or.inr fun j hq => hp (Or.symm (hupUV (mem_iUnion.2
        ⟨eC.symm j, (congrArg range ((heC (eC.symm j)).trans
          (congrArg F₃ (eC.apply_symm_apply j)))).symm.subset hq⟩))))
      region := fun p hp => by
        have hev : ∀ᶠ q in 𝓝 p, q ∉ Kl i ∪ Kr i :=
          ((hP.isClosed_left i).union (hP.isClosed_right i)).isOpen_compl.mem_nhds
            fun hq => hp (Or.symm (hKUV hq))
        refine hev.mono fun q hq hqc => ?_
        rw [hset] at hqc ⊢
        obtain ⟨o, ho⟩ := hmeet q hq hqc
        exact ⟨o, connectedComponentIn_eq ho ▸ mem_connectedComponentIn hqc⟩ }
  -- the switching tuples
  have hQ : ∀ {c : Fin L.genus → Circle → GluedSurface L H}, IsCurveFamily c →
      circleSet c ⊆ circleSet b ∪ circleSet b' ∪ circleSet (gluedBased L H).upper →
      ∀ y : SymmetricProductSpace (GluedSurface L H) L.genus, y ∈ torus (range ∘ c) →
        (∀ a ∈ points y, a ∈ C) → y ∉ switchSet L H M := by
    intro c hc hsub y hy hyC hm
    rcases hm with ⟨a, ha, haM | haC⟩ | hnd
    · obtain ⟨p, hp, rfl⟩ := hy
      obtain ⟨l, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 ha
      exact disjoint_left.1 hMoff haM (hsub (mem_iUnion.2 ⟨l, hp l⟩))
    · exact haC (hCI (hyC a ha))
    · exact hnd (nodup_points_of_mem_torus hc hy)
  have hsub₁ : circleSet (leftSelect b i) ⊆
      circleSet b ∪ circleSet b' ∪ circleSet (gluedBased L H).upper :=
    iUnion_subset fun l q hq => Or.inl (Or.inl (mem_iUnion.2 ⟨_, hq⟩))
  have hsub₂ : circleSet (leftSelect b' i) ⊆
      circleSet b ∪ circleSet b' ∪ circleSet (gluedBased L H).upper :=
    iUnion_subset fun l q hq => Or.inl (Or.inr (mem_iUnion.2 ⟨_, hq⟩))
  have hsub₃ : circleSet (leftUpper L H) ⊆
      circleSet b ∪ circleSet b' ∪ circleSet (gluedBased L H).upper :=
    iUnion_subset fun l q hq => Or.inr (mem_iUnion.2
      ⟨_, (congrArg range (upper_pieceUpper L H (Sum.inl l))).symm.subset hq⟩)
  have hoffL : ∀ q ∉ circleSet b ∪ circleSet b' ∪ circleSet (gluedBased L H).upper,
      q ∉ ⋃ l, familySet (h.left i).curve l := fun q hq hall => by
    obtain ⟨l, hl⟩ := mem_iUnion.1 hall
    fin_cases l
    exacts [hq (hsub₁ hl), hq (hsub₂ hl), hq (hsub₃ hl)]
  have hcfL := (hsplit 0).familiesL
  have hn : H.genus + L.genus = (gluedBased L H).d := add_comm _ _
  filter_upwards [eventually_exists_leftClass Δ (iR := 0) (jR := 1) (lR := 2) (p := 4)
    (wR := (h.piece i).w)
    (P₀ := ![complexStructurePath (SymmetricProductSpace (gluedBased L H).Surface H.genus), J, J'])
    (KR := KR) (T := T) (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (hd.admissible_piece i)
    (fun o hm => by
      obtain ⟨l, hl⟩ := mem_iUnion.1 hm
      exact (h.piece i).w_notMem o l hl)
    subset_rfl
    (fun k => by
      fin_cases k
      exacts [Δ.isNearlySymmetricPathFor_complexStructurePath, hΔJ, hΔJ'])
    hfam
    (fun y y' φ hφ u hu _ => hd.piece_index i y y' φ hφ u hu)
    (fun y y' φ hφ u hu hne => (exists_one_le_index_of_isFreeRegular D hJ hregJ
      (x := y) (y := y') hφ hu hne).imp fun ν h => ⟨zero_le_one.trans h.1, h.2⟩)
    (fun y y' φ hφ u hu hne => (exists_one_le_index_of_isFreeRegular D' hJ' hregJ'
      (x := y) (y := y') hφ hu hne).imp fun ν h => ⟨zero_le_one.trans h.1, h.2⟩)
    (Start := fun _ _ => True) (fun _ _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ _ => trivial) (fun y y' v c μ _ _ _ _ u hu => hregT _ _ _ c u hu)
    (nonempty_multiAnalyticData (h.left i)).some
    (iL := 0) (jL := 1) (lL := 2) (by decide) (by decide) (by decide) (hd.admissible_left i)
    (wN := w) hsplit
    (fun o hm => hP.basepoint i (Or.inr hm)) hconf
    (range_subset_iff.2 fun _ => hwb) hχI hχsm
    (fun n z hz q hq s _ y hy₁ hy₂ e₁ e₂ => by
      obtain rfl : y.2 = q := hy₂
      show Jn n z _ _ = _
      rw [hplaces n z hz]
      exact castStructure_blockMap hU hV hUV hy₁ hq e₁ e₂)
    (C₀ := {q | ∀ a ∈ points q, a ∈ C}) (isCompact_setOf_forall_mem_points hCc).isClosed
    (Q := switchSet L H M) (isClosed_switchSet hM)
    (fun y hy => hQ hcfL.1 hsub₁ y.1 y.2.1 hy) (fun y hy => hQ hcfL.2.1 hsub₂ y.1 y.2.1 hy)
    (fun y hy => hQ hcfL.1 hsub₁ y.1 y.2.1 hy) hM
    (fun a ha => hoffL a fun hq => disjoint_left.1 hMoff ha hq)
    (fun q hq => by
      rcases hq.2 with ⟨a, ha, haM | haI⟩ | hnd
      exacts [Or.inr ⟨a, haM, ha⟩, absurd (hCI (hq.1 a ha)) haI, Or.inl hnd])
    hlim
    (fun y y' y'' f hf hhol hout z hz hzC => by
      have hz' := ball_subset_closedBall hz
      rw [diskExtension, dif_pos hz'] at hzC
      simp only [mem_ofPred_eq, not_forall] at hzC
      obtain ⟨a, ha, haC⟩ := hzC
      exact hKRΩ z ⟨mem_iUnion.2 ⟨i, hΩm i y y' y''.1 f hf hhol (fun s hs => (hout s _ hs).2 hwb)
        ⟨z, hz'⟩ ⟨a, ha, fun haI => haC (interior_subset haI)⟩⟩,
        ball_subset_puncturedTriangle hz⟩)
    hn ⟨eA, fun o => congrArg range (heA o)⟩ ⟨eB, fun o => congrArg range (heB o)⟩
    ⟨eC, fun o => congrArg range (heC o)⟩] with n hn'
  intro xR yR xL yL x y v c hxR hyR hxL hyL hxRV hyRV hxLU hyLU hx hy hfree u hu
  have hglue : ∀ p, castTuple hn (gluePair (OpenPartialHomeomorph.ofSet (V i) hV) p) =
      pieceGlue (L := L) (H := H) p.1 p.2 := fun p => rfl
  obtain ⟨vR, vL, χL, hv, hvR, hvL, hmult, hind⟩ := hn' ⟨xR, hxR⟩ ⟨yR, hyR⟩ trivial hxRV hyRV
    ⟨xL, hxL⟩ ⟨yL, hyL⟩ hxLU hyLU x y v c (hx.trans (hglue (xR, xL)).symm)
    (hy.trans (hglue (yR, yL)).symm) hfree u
    (by
      rw [show (fun z => castStructure hn (Jn n z)) = _ from
        funext fun z => castStructure_castStructure (Nat.add_comm L.genus H.genus) _]
      exact hu)
  refine ⟨vR.1, vL.1, χL, vR.2, vL.2, hvR, hvL, hv.trans (hglue (vR.1, vL.1)), fun q hq hqc k hk =>
    hmult q hq (fun o => ?_) (hoffL q hqc) k hk, hind⟩
  exact ⟨fun hm => hqc (Or.inl (Or.inl (mem_iUnion.2 ⟨o, hm⟩))),
    fun hm => hqc (Or.inl (Or.inr (mem_iUnion.2 ⟨o, hm⟩))),
    fun hm => hqc (Or.inr (mem_iUnion.2 ⟨o, hm⟩))⟩

end FloerTheory.BorderedUniqueness.Lower

end
