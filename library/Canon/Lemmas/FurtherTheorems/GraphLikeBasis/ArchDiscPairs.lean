/-
The arcs in the disc at the ends of a loop round a new hole.
-/
import Canon.Lemmas.FurtherTheory.ColouredRelUnique.Pairing
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.ArchPicture
import Canon.Lemmas.Skein.CableCentre
import Canon.Lemmas.Topology.FiniteClosedPieces

/-!
# The arcs at a loop round a new hole

At the vertex of the loop round a new hole a tangle state with `2 c` strands on the stick and `c`
on the loop joins the left half of the strands of the stick to the left end of the loop and the
right half to the right end, without crossings.

## Main results

* `FurtherTheorems.GraphLikeBasis.component_inter_vertexPoints_eq_of_arcs`: arcs in a disc are paired
  as those of a tangle state with the same ends.
* `FurtherTheorems.GraphLikeBasis.IsArchSite.component_inter_vertexPoints`: the pairs at the loop.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [T2Space F]
  {nV nE : ℕ}

/-- **Arcs in a disc.**  Arcs between different half-edges in the disc of a vertex are paired as
those of any tangle state with the same ends. -/
theorem component_inter_vertexPoints_eq_of_arcs {G : Skein.StripGraph F nV nE}
    {colour : Fin nE → ℕ} {D : ∀ e, TemperleyLiebB.Diagram (colour e) (colour e)} {C E : Set F}
    (hC : G.IsTangleState colour D C) (hCc : IsCompact C) {v : Fin nV}
    (hv : (G.halfEdges v).card ≠ 1) (hE : IsCompact E) (hEd : E ⊆ G.disc v)
    (hEs : ∀ e, E ∩ G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1) ⊆ G.vertexPoints colour v)
    (hEv : G.vertexPoints colour v ⊆ E)
    (hpair : ∀ x ∈ E, ∃ h ∈ G.halfEdges v, ∃ h' ∈ G.halfEdges v, h ≠ h' ∧ ∃ k k',
      connectedComponentIn E x ∩ G.vertexPoints colour v =
        {G.endPoint colour h.1 h.2 k, G.endPoint colour h'.1 h'.2 k'})
    {p : F} (hp : p ∈ G.vertexPoints colour v) :
    connectedComponentIn (C ∩ G.disc v) p ∩ G.vertexPoints colour v =
      connectedComponentIn E p ∩ G.vertexPoints colour v := by
  set O : Set F := (⋃ w ∈ {w | w ≠ v}, G.disc w) ∪ ⋃ e, G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1)
    with hO
  have hstrip : ∀ e, IsCompact (G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1)) := fun e =>
    (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn (G.contMDiffOn_strip e).continuousOn
  have hdisc : ∀ w, IsCompact (G.disc w) := fun w => by
    obtain ⟨φ⟩ := G.disc_homeomorph w
    have : CompactSpace (G.disc w) := φ.symm.compactSpace
    exact isCompact_iff_compactSpace.2 this
  have hOc : IsCompact O :=
    ((toFinite _).isCompact_biUnion fun w _ => hdisc w).union (isCompact_iUnion hstrip)
  have hvC : G.vertexPoints colour v ⊆ C := by
    rintro _ ⟨h, -, k, rfl⟩
    exact FurtherTheory.ColouredRelUnique.endPoint_mem hC _ _ _
  have h1 : ∀ e, (C ∩ O ∪ E) ∩ G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1) =
      C ∩ G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1) := fun e => by
    refine Subset.antisymm ?_ fun x hx =>
      ⟨Or.inl ⟨hx.1, Or.inr (mem_iUnion.2 ⟨e, hx.2⟩)⟩, hx.2⟩
    rintro x ⟨hx | hx, hxe⟩
    · exact ⟨hx.1, hxe⟩
    · exact ⟨hvC (hEs e ⟨hx, hxe⟩), hxe⟩
  have h2 : ∀ w, w ≠ v → (C ∩ O ∪ E) ∩ G.disc w = C ∩ G.disc w := fun w hw => by
    refine Subset.antisymm ?_ fun x hx =>
      ⟨Or.inl ⟨hx.1, Or.inl (mem_iUnion₂.2 ⟨w, hw, hx.2⟩)⟩, hx.2⟩
    rintro x ⟨hx | hx, hxw⟩
    · exact ⟨hx.1, hxw⟩
    · exact (disjoint_left.1 (G.disjoint_disc w v hw) hxw (hEd hx)).elim
  have h3 : (C ∩ O ∪ E) ∩ G.disc v = E := by
    refine Subset.antisymm ?_ fun x hx => ⟨Or.inr hx, hEd hx⟩
    rintro x ⟨⟨hxC, hxO | hxO⟩ | hx, hxv⟩
    · obtain ⟨w, hw, hxw⟩ := mem_iUnion₂.1 hxO
      exact (disjoint_left.1 (G.disjoint_disc w v hw) hxw hxv).elim
    · obtain ⟨e, hxe⟩ := mem_iUnion.1 hxO
      obtain ⟨b, hb, s, hs, rfl⟩ := (G.strip_inter_disc e v).subset ⟨hxe, hxv⟩
      obtain ⟨k, hk⟩ := (hC.2.1 e b).subset ⟨hxC, s, hs, rfl⟩
      rw [← hk]
      exact hEv ⟨(e, b), by simpa [Skein.StripGraph.halfEdges] using hb, k, rfl⟩
    · exact hx
  have hseg : ∀ e (b : Bool), (fun s => G.strip e (if b then 1 else 0, s)) '' Icc (-1) 1 ⊆
      G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1) := fun e b => by
    rintro _ ⟨s, hs, rfl⟩
    exact mem_image_of_mem _ (IsArchSite.end_mem b hs)
  have h4 : G.IsTangleState colour D (C ∩ O ∪ E) := by
    refine ⟨?_, fun e b => ?_, fun e x hx => ?_, fun w hw x hx => ?_⟩
    · rintro x (hx | hx)
      · exact hC.1 hx.1
      · exact Or.inl (mem_iUnion₂.2 ⟨v, hv, hEd hx⟩)
    · rw [← hC.2.1 e b, ← inter_eq_right.2 (hseg e b), ← inter_assoc, h1, inter_assoc]
    · rw [h1] at hx ⊢
      exact hC.2.2.1 e x hx
    · by_cases h : w = v
      · subst h
        rw [h3] at hx ⊢
        exact hpair x hx
      · rw [h2 w h] at hx ⊢
        exact hC.2.2.2 w hw x hx
  rw [FurtherTheory.ColouredRelUnique.component_inter_vertexPoints_eq hC h4 hCc
    ((hCc.inter hOc).union hE) hv hp, h3]

section ArchDisc

/-- The lines of the disc at the loop round the hole, from the end `b` of the strip of the loop to
the line `y = 4`. -/
def archLine (b : Bool) (s y : ℝ) : ℝ × ℝ :=
  (3 + (if b then -1 else 1) *
    (holeHeight (3 + y) + (1 + s) / 2 * (11 / 8 + y / 32 - holeHeight (3 + y))), y)

theorem continuous_archLine (b : Bool) (s : ℝ) : Continuous (archLine b s) := by
  have := continuous_holeHeight
  unfold archLine
  fun_prop

theorem archLine_mem (b : Bool) {s y : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 4) :
    archLine b s y ∈ archDisc := by
  have h1 := holeHeight_mem (3 + y)
  have h2 := le_sq_holeHeight (3 + y)
  have h3 : 0 ≤ 11 / 8 + y / 32 - holeHeight (3 + y) := by linarith [h1.2, hy.1]
  have h4 : holeHeight (3 + y) ≤ holeHeight (3 + y) +
      (1 + s) / 2 * (11 / 8 + y / 32 - holeHeight (3 + y)) := by nlinarith [hs.1]
  have h5 : holeHeight (3 + y) + (1 + s) / 2 * (11 / 8 + y / 32 - holeHeight (3 + y)) ≤
      11 / 8 + y / 32 := by nlinarith [hs.2]
  have h6 : ((if b then -1 else 1 : ℝ)) ^ 2 = 1 := by cases b <;> norm_num
  refine ⟨hy, ?_, ?_⟩
  · show |3 + (if b then -1 else 1) * _ - 3| ≤ 11 / 8 + y / 32
    rw [add_sub_cancel_left, abs_mul, show |(if b then -1 else 1 : ℝ)| = 1 by cases b <;> simp,
      one_mul, abs_of_nonneg (h1.1.trans h4)]
    exact h5
  · show 25 / 16 ≤ (3 + (if b then -1 else 1) * _ - 3) ^ 2 + y ^ 2
    rw [add_sub_cancel_left, mul_pow, h6, one_mul]
    rw [add_sub_cancel_left] at h2
    nlinarith [h1.1]

theorem archLine_zero (b : Bool) (s : ℝ) :
    archLine b s 0 = archStrip (if b then 1 else 0, s) := by
  have h1 : holeHeight (3 + 0) = 5 / 4 := by
    rw [holeHeight, add_zero, sub_self, Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]
    norm_num
  simp only [archLine, h1, archStrip, archRadius]
  cases b <;> simp <;> ring

theorem archLine_injective {b b' : Bool} {s s' y y' : ℝ} (hs : -1 < s) (hs' : -1 < s')
    (hy : 0 ≤ y) (h : archLine b s y = archLine b' s' y') : b = b' ∧ s = s' ∧ y = y' := by
  obtain rfl : y = y' := congrArg Prod.snd h
  have h1 := holeHeight_mem (3 + y)
  have h3 : 0 < 11 / 8 + y / 32 - holeHeight (3 + y) := by linarith [h1.2]
  have h4 := congrArg Prod.fst h
  simp only [archLine, add_right_inj] at h4
  have h5 : 0 < (1 + s) / 2 * (11 / 8 + y / 32 - holeHeight (3 + y)) :=
    mul_pos (by linarith) h3
  have h6 : 0 < (1 + s') / 2 * (11 / 8 + y / 32 - holeHeight (3 + y)) :=
    mul_pos (by linarith) h3
  cases b <;> cases b' <;> simp at h4
  · exact ⟨rfl, by rcases h4 with h4 | h4 <;> linarith, rfl⟩
  · linarith [h1.1]
  · linarith [h1.1]
  · exact ⟨rfl, by rcases h4 with h4 | h4 <;> linarith, rfl⟩

variable {n c : ℕ}

/-- The strands at the line `y = 4` lie on the lines. -/
theorem archLine_four (hn : n = c + c) (k : Fin n) :
    archLine (archSide hn k).1 (Skein.cableCentre c (archSide hn k).2) 4 =
      (3 + 3 / 2 * Skein.cableCentre n k, 4) := by
  subst hn
  have h1 : holeHeight (3 + 4) = 0 := Real.sqrt_eq_zero_of_nonpos (by norm_num)
  simp only [archLine, h1]
  refine Prod.ext ?_ rfl
  induction k using Fin.addCases with
  | left i =>
    have hc : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fin.pos i).ne'
    simp only [archSide_castAdd, Skein.cableCentre, Fin.val_castAdd, Fin.val_rev, if_true]
    rw [Nat.cast_sub i.2]
    push_cast
    field_simp
    ring
  | right i =>
    have hc : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fin.pos i).ne'
    simp only [archSide_natAdd, Skein.cableCentre, Fin.val_natAdd]
    push_cast
    field_simp
    ring

end ArchDisc

variable {G : Skein.StripGraph F nV nE} {h : Fin nE × Bool} {ρ : F → ℝ} {X : ℝ × ℝ → F}

/-- **The arcs at the loop round the hole.**  In the disc of the vertex of the loop each strand of
the stick is joined to the end of the loop on its side. -/
theorem IsArchSite.component_inter_vertexPoints (hs : IsArchSite G h ρ X)
    {colour : Fin (nE + 1) → ℕ}
    (hn : colour h.1.castSucc = colour (Fin.last nE) + colour (Fin.last nE))
    {D : ∀ e, TemperleyLiebB.Diagram (colour e) (colour e)} {C : Set F}
    (hC : (archGraph hs).IsTangleState colour D C) (hCc : IsCompact C)
    (k : Fin (colour h.1.castSucc)) :
    connectedComponentIn (C ∩ X '' archDisc) (X (3 + 3 / 2 * Skein.cableCentre _ k, 4)) ∩
        (archGraph hs).vertexPoints colour (G.ends h.1 h.2) =
      {X (3 + 3 / 2 * Skein.cableCentre _ k, 4), (archGraph hs).endPoint colour (Fin.last nE)
        (archSide hn k).1 (archSide hn k).2} := by
  set G' := archGraph hs with hG'
  set u := G.ends h.1 h.2 with hu
  let q : Fin (colour h.1.castSucc) → Bool × Fin (colour (Fin.last nE)) := fun k =>
    archSide hn k
  let top : Fin (colour h.1.castSucc) → F := fun k => X (3 + 3 / 2 * Skein.cableCentre _ k, 4)
  let line : Fin (colour h.1.castSucc) → ℝ → F := fun k y =>
    X (archLine (q k).1 (Skein.cableCentre _ (q k).2) y)
  have hX := hs.isRimChart.injective
  have hXc := hs.isRimChart.isOpenEmbedding.continuous
  have hcc : ∀ {m : ℕ} (i : Fin m), Skein.cableCentre m i ∈ Ioo (-1 : ℝ) 1 :=
    Skein.cableCentre_mem_Ioo
  have hq : Bijective q := (archSide hn).bijective
  have h4 : ∀ k, line k 4 = top k := fun k => congrArg X (archLine_four hn k)
  have h0 : ∀ k, line k 0 = G'.endPoint colour (Fin.last nE) (q k).1 (q k).2 := fun k => by
    show X (archLine _ _ 0) = _
    rw [archLine_zero, Skein.StripGraph.endPoint, archGraph_strip_last]
    rfl
  -- the ends of the strands of the stick
  obtain ⟨ε, hε, hend⟩ := hs.end_eq
  obtain ⟨σ, hσ, hσε⟩ : ∃ σ : Fin (colour h.1.castSucc) → Fin (colour h.1.castSucc),
      (∀ k, σ (σ k) = k) ∧ ∀ k, Skein.cableCentre _ (σ k) = ε * Skein.cableCentre _ k := by
    rcases hε with rfl | rfl
    · exact ⟨id, fun k => rfl, fun k => (one_mul _).symm⟩
    · exact ⟨Fin.rev, Fin.rev_rev, fun k => by rw [Skein.cableCentre_rev, neg_one_mul]⟩
  have htop : ∀ k, G'.endPoint colour h.1.castSucc h.2 (σ k) = top k := fun k => by
    rw [Skein.StripGraph.endPoint, archGraph_strip_castSucc]
    refine (congrArg (fun t => G.strip h.1 (if h.2 then 1 else 0, t)) (hσε k)).trans ?_
    exact (hend _ (Ioo_subset_Icc_self (hcc k))).symm
  have hmem : ∀ (e : Fin (nE + 1)) (b : Bool), (e, b) ∈ G'.halfEdges u ↔
      e = Fin.last nE ∨ (e, b) = (h.1.castSucc, h.2) := fun e b => by
    rw [Skein.StripGraph.halfEdges, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
    induction e using Fin.lastCases with
    | last => simp [hG', hu]
    | cast e =>
      simp only [hG', archGraph_ends_castSucc, (Fin.castSucc_lt_last e).ne, false_or]
      constructor
      · intro he
        obtain rfl := hs.eq_of_ends_eq he
        rfl
      · intro he
        obtain ⟨he, rfl⟩ := Prod.ext_iff.1 he
        rw [Fin.castSucc_injective nE he]
  have hV : G'.vertexPoints colour u = range top ∪ range fun k => line k 0 := by
    ext x
    constructor
    · rintro ⟨⟨e, b⟩, he, k, rfl⟩
      rcases (hmem e b).1 he with rfl | he
      · obtain ⟨k', hk'⟩ := hq.2 (b, k)
        exact Or.inr ⟨k', by simp only [h0, hk']⟩
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
        exact Or.inl ⟨σ k, by rw [← htop, hσ]⟩
    · rintro (⟨k, rfl⟩ | ⟨k, rfl⟩)
      · exact ⟨(h.1.castSucc, h.2), (hmem _ _).2 (Or.inr rfl), σ k, htop k⟩
      · exact ⟨(Fin.last nE, (q k).1), (hmem _ _).2 (Or.inl rfl), (q k).2, (h0 k).symm⟩
  have hinj : ∀ {k k'} {y y' : ℝ}, 0 ≤ y → line k y = line k' y' → k = k' ∧ y = y' :=
    fun {k k' y y'} hy hk => by
      obtain ⟨h1, h2, h3⟩ := archLine_injective (hcc _).1 (hcc _).1 hy (hX hk)
      exact ⟨hq.1 (Prod.ext h1 ((Skein.strictMono_cableCentre _).injective h2)), h3⟩
  -- the lines as sets
  let A : Fin (colour h.1.castSucc) → Set F := fun k => line k '' Icc 0 4
  have hlc : ∀ k, Continuous (line k) := fun k => hXc.comp (continuous_archLine _ _)
  have hAc : ∀ k, IsCompact (A k) := fun k => isCompact_Icc.image (hlc k)
  have hcomp : ∀ k, ∀ x ∈ A k, connectedComponentIn (⋃₀ range A) x = A k := fun k x hx =>
    (finite_range A).connectedComponentIn_sUnion
      (by rintro _ ⟨k, rfl⟩; exact (hAc k).isClosed)
      (by rintro _ ⟨k, rfl⟩; exact isPreconnected_Icc.image _ (hlc k).continuousOn)
      (by
        rintro _ ⟨k, rfl⟩ _ ⟨k', rfl⟩ hkk
        refine disjoint_left.2 ?_
        rintro _ ⟨y, hy, rfl⟩ ⟨y', -, hyy⟩
        exact hkk (congrArg A (hinj hy.1 hyy.symm).1))
      (mem_range_self k) hx
  have hAV : ∀ k, A k ∩ G'.vertexPoints colour u = {top k, line k 0} := fun k => by
    rw [hV]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨y, hy, rfl⟩, ⟨k', hk'⟩ | ⟨k', hk'⟩⟩
      · rw [← h4] at hk'
        obtain ⟨rfl, rfl⟩ := hinj (by norm_num) hk'
        exact Or.inl (h4 _)
      · obtain ⟨rfl, rfl⟩ := hinj le_rfl hk'
        exact Or.inr rfl
    · rintro _ (rfl | rfl)
      · exact ⟨⟨4, ⟨by norm_num, le_rfl⟩, h4 k⟩, Or.inl ⟨k, rfl⟩⟩
      · exact ⟨⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩, Or.inr ⟨k, rfl⟩⟩
  have hAd : ∀ k, A k ⊆ X '' archDisc := fun k => by
    rintro _ ⟨y, hy, rfl⟩
    exact mem_image_of_mem X (archLine_mem _ (Ioo_subset_Icc_self (hcc _)) hy)
  have hcard : (G'.halfEdges u).card ≠ 1 := fun h1 => by
    obtain ⟨x, hx⟩ := Finset.card_eq_one.1 h1
    have h2 : ∀ b, (Fin.last nE, b) = x := fun b =>
      Finset.mem_singleton.1 (hx ▸ (hmem _ _).2 (Or.inl rfl))
    simpa using (h2 false).trans (h2 true).symm
  have key := component_inter_vertexPoints_eq_of_arcs hC hCc hcard (E := ⋃₀ range A)
    ((finite_range A).isCompact_sUnion (by rintro _ ⟨k, rfl⟩; exact hAc k)) (by
      rw [hG', archGraph_disc_self]
      rintro x ⟨_, ⟨k, rfl⟩, hx⟩
      exact hAd k hx) (by
      rintro e x ⟨⟨_, ⟨k, rfl⟩, hx⟩, hxe⟩
      obtain ⟨b, hb, s, hs', hsx⟩ := (G'.strip_inter_disc e u).subset
        ⟨hxe, by rw [hG', archGraph_disc_self]; exact hAd k hx⟩
      refine (?_ : x ∈ A k ∩ _).2
      rw [hAV]
      obtain ⟨y, hy, rfl⟩ := hx
      induction e using Fin.lastCases with
      | last =>
        rw [hG', archGraph_strip_last] at hsx
        have h1 : y = (archStrip (if b then 1 else 0, s)).2 := (congrArg Prod.snd (hX hsx)).symm
        have h2 : (archStrip (if b then 1 else 0, s)).2 = 0 := by cases b <;> simp [archStrip]
        rw [h1, h2]
        exact Or.inr rfl
      | cast e =>
        rw [hG', archGraph_ends_castSucc] at hb
        obtain rfl := hs.eq_of_ends_eq hb
        rw [hG', archGraph_strip_castSucc] at hsx
        obtain ⟨x', -, hx'⟩ := hs.exists_strip_eq hs'
        have h1 : y = 4 := congrArg Prod.snd (hX (hsx.symm.trans hx'))
        rw [h1]
        exact Or.inl (h4 k)) (by
      rw [hV]
      rintro _ (⟨k, rfl⟩ | ⟨k, rfl⟩)
      · exact ⟨A k, ⟨k, rfl⟩, 4, ⟨by norm_num, le_rfl⟩, h4 k⟩
      · exact ⟨A k, ⟨k, rfl⟩, 0, ⟨le_rfl, by norm_num⟩, rfl⟩) (by
      rintro x ⟨_, ⟨k, rfl⟩, hx⟩
      refine ⟨(h.1.castSucc, h.2), (hmem _ _).2 (Or.inr rfl), (Fin.last nE, (q k).1),
        (hmem _ _).2 (Or.inl rfl), fun h1 => (Fin.castSucc_lt_last h.1).ne (congrArg Prod.fst h1),
        σ k, (q k).2, ?_⟩
      rw [hcomp k x hx, hAV, htop, ← h0]) (p := top k) (hV ▸ Or.inl ⟨k, rfl⟩)
  rw [hG', archGraph_disc_self] at key
  rw [key, hcomp k _ ⟨4, ⟨by norm_num, le_rfl⟩, h4 k⟩, ← hG', hAV, h0]

end FurtherTheorems.GraphLikeBasis
