/-
Framed tangles of vertical lines and one minimum between them.
-/
import Canon.Lemmas.FurtherNotions.KirbyHandles.Placed
import Canon.Lemmas.FurtherNotions.KirbySteps.Floor
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Thin
import Canon.Lemmas.Tangle.GraphBraid.Levels
import Canon.Lemmas.Tangle.GraphBraid.Product
import Canon.Lemmas.Tangle.Ribbon.SlabSplit

/-!
# Vertical lines and a minimum

In a framed tangle of vertical lines there is room for a minimum in every narrow strip without
lines.

## Main definitions

* `FurtherNotions.KirbySteps.lineFrames`: the framing of vertical lines over given places.

## Main results

* `FurtherNotions.KirbySteps.exists_lines`: framed tangles of vertical lines.
* `FurtherNotions.KirbySteps.exists_cupSlab`: a minimum between vertical lines.
-/

open Set Filter TangleB CategoryTheory MonoidalCategory
open FurtherNotions.RelativeHandlebody
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.KirbySteps

variable {W H : ℝ} {c : List (ℝ × Bool)}

/-- The blackboard framing of the vertical lines over the places of `c`, up to the height `H`. -/
def lineFrames (H : ℝ) (c : List (ℝ × Bool)) : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :=
  {q | ∃ a ∈ c, ∃ z ∈ Icc (0 : ℝ) H, q = ((a.1, 0, z), (0, -1, 0))}

/-- The framing of the vertical lines of two lists is the union of their framings. -/
theorem lineFrames_append (L R : List (ℝ × Bool)) :
    lineFrames H (L ++ R) = lineFrames H L ∪ lineFrames H R := by
  ext q
  simp only [lineFrames, mem_union, mem_ofPred_eq, List.mem_append, or_and_right, exists_or]

/-- **Vertical lines** over given places form a framed tangle. -/
theorem exists_lines (hW : 0 < W) (hH : 0 < H) (hc : c.Pairwise fun a b => a.1 < b.1)
    (hcm : ∀ a ∈ c, 0 < a.1 ∧ a.1 < W) :
    ∃ V : FramedTangleB c.length 0, V.width = W ∧ V.height = H ∧ V.toTangleB.HasVerticalEnds ∧
      V.HasBlackboardEnds ∧ (FramedHom.strands (c.map Prod.snd)).IsClassOf V ∧
      V.framing = lineFrames H c := by
  have h : IsGraphBraid W H fun (i : Fin c.length) (_ : ℝ) => ((c.get i).1, (0 : ℝ)) := by
    refine ⟨hW, hH, fun i => contDiff_const, fun i z _ => ?_, fun _ => rfl, fun _ => rfl,
      fun i j z _ e => ?_⟩
    · exact ⟨(hcm _ (List.get_mem c i)).1, (hcm _ (List.get_mem c i)).2, by norm_num, by norm_num⟩
    · have e : (c.get i).1 = (c.get j).1 := (Prod.mk.inj e).1
      obtain h | h | h := lt_trichotomy i j
      · exact absurd e (List.pairwise_iff_get.1 hc i j h).ne
      · exact h
      · exact absurd e (List.pairwise_iff_get.1 hc j i h).ne'
  obtain ⟨V, hV⟩ : ∃ V, V = FramedTangleB.graphBraid h (isGraphFraming_zero H) fun i =>
    (c.get i).2 := ⟨_, rfl⟩
  have hVb : V.IsBlackboard := hV ▸ FramedTangleB.graphBraid_isBlackboard h _
  have hw : V.botWord = c.map Prod.snd := by
    rw [hV]
    refine (h.botWord_tangle _ (σ := List.finRange c.length) ?_ List.mem_finRange).trans ?_
    · exact (List.pairwise_lt_finRange c.length).imp fun hij => List.pairwise_iff_get.1 hc _ _ hij
    · conv_rhs => rw [← List.map_get_finRange c]
      rw [List.map_map]
      rfl
  refine ⟨V, hV ▸ rfl, hV ▸ rfl, ?_, hVb.hasBlackboardEnds, ?_, ?_⟩
  · rw [hV]
    exact h.hasVerticalEnds_tangle _ one_pos (fun _ _ _ => rfl) fun _ _ _ => rfl
  · rw [← hw]
    refine FramedHom.isClassOf_strands_of_forall_mem_orientedCarrier hVb fun q hq => ?_
    rw [hV] at hq
    obtain ⟨i, z, -, k, -, rfl⟩ := mem_iUnion.1 (h.orientedCarrier_tangle _ ▸ hq)
    split_ifs <;> simp
  · ext q
    rw [hV, FramedTangleB.framing_graphBraid, mem_iUnion]
    constructor
    · rintro ⟨i, z, hz, rfl⟩
      exact ⟨_, List.get_mem c i, z, hz, by simp⟩
    · rintro ⟨a, ha, z, hz, rfl⟩
      obtain ⟨i, rfl⟩ := List.mem_iff_get.1 ha
      exact ⟨i, z, hz, by simp⟩

/-- Framed tangles side by side with the blackboard framing near their ends. -/
theorem hasBlackboardEnds_tensor {a₁ c₁ a₂ c₂ : ℕ} {T₁ : FramedTangleB a₁ c₁}
    {T₂ : FramedTangleB a₂ c₂} (h : T₁.height = T₂.height) (h₁ : T₁.HasBlackboardEnds)
    (h₂ : T₂.HasBlackboardEnds) : (FramedTangleB.tensor T₁ T₂ h).HasBlackboardEnds := by
  intro i
  induction i using Fin.addCases with
  | left i =>
    rw [FramedTangleB.tensor_arcFrame_castAdd]
    exact h₁ i
  | right i =>
    rw [FramedTangleB.tensor_arcFrame_natAdd]
    exact h₂ i

/-- A minimum in a narrow box. -/
theorem exists_cup (s : Bool) {δ : ℝ} (hδ : 0 < δ) (hH : 0 < H) :
    ∃ (a b : ℕ) (U : FramedTangleB a b), U.width = δ ∧ U.height = H ∧
      U.toTangleB.HasVerticalEnds ∧ U.HasBlackboardEnds ∧ (FramedHom.cup s).IsClassOf U ∧
      (∀ x, (x, 0, 0) ∉ U.carrier) ∧
      ∀ x, (x, 0, H) ∈ U.carrier ↔ x = δ / 3 ∨ x = 2 * δ / 3 := by
  obtain ⟨a, b, T, hT⟩ := FramedHom.exists_isClassOf (FramedHom.cup s)
  obtain ⟨U, hTU, h1, h2, hv, hb, hbot, htop⟩ := exists_freeEndIsotopic_places T (x := [])
    (y := [δ / 3, 2 * δ / 3]) (w := δ) hH (by simpa using hδ)
    (by simp; constructorm* _ ∧ _ <;> linarith) (by rw [hT.1.1]; rfl) (by rw [hT.1.2]; rfl)
  exact ⟨a, b, U, h1, h2, hv, hb, hT.of_freeEndIsotopic hTU, fun x => by simp [hbot],
    fun x => by simp [htop]⟩

/-- The ribbon of a framed tangle lies in the box when it is thin. -/
theorem eventually_ribbon_mem {a b : ℕ} {U : FramedTangleB a b} (hU : U.HasBlackboardEnds) :
    ∀ᶠ r : ℝ in 𝓝 0, ∀ q ∈ U.framing, 0 < (q.1 + r • q.2).1 ∧ (q.1 + r • q.2).1 < U.width := by
  obtain ⟨ε, hε, h⟩ := exists_isThin hU
  refine Metric.eventually_nhds_iff.2 ⟨ε, hε, fun r hr q hq => ?_⟩
  have := (h ε hε le_rfl).mem_box !₂[(q.1 + r • q.2).1, (q.1 + r • q.2).2.1, (q.1 + r • q.2).2.2]
    ⟨q, hq, r, by simpa using hr.le, rfl⟩
  exact ⟨this.1, this.2.1⟩

/-- **A minimum between vertical lines**, in the strip between the abscissas `u` and `u + δ`. -/
theorem exists_cupSlab (s : Bool) {u δ : ℝ} (hu : 0 < u) (hδ : 0 < δ) (hW : u + δ < W) (hH : 0 < H)
    {L R : List (ℝ × Bool)} (hL : L.Pairwise fun a b => a.1 < b.1)
    (hLu : ∀ a ∈ L, 0 < a.1 ∧ a.1 < u) (hR : R.Pairwise fun a b => a.1 < b.1)
    (hRu : ∀ a ∈ R, u + δ < a.1 ∧ a.1 < W) :
    ∃ (a b : ℕ) (S : FramedTangleB a b) (G : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))),
      S.width = W ∧ S.height = H ∧ S.toTangleB.HasVerticalEnds ∧ S.HasBlackboardEnds ∧
      FT.IsMember (𝟙 (FT.of (L.map Prod.snd)) ⊗ₘ (FramedHom.cup s : FT.of [] ⟶ FT.of [s, !s]) ⊗ₘ
        𝟙 (FT.of (R.map Prod.snd))) S ∧
      (∀ x, (x, 0, 0) ∈ S.carrier ↔ ∃ a ∈ L ++ R, a.1 = x) ∧
      (∀ x, (x, 0, H) ∈ S.carrier ↔
        (∃ a ∈ L ++ R, a.1 = x) ∨ x = u + δ / 3 ∨ x = u + 2 * δ / 3) ∧
      S.framing = lineFrames H (L ++ R) ∪ G ∧
      ∀ᶠ r : ℝ in 𝓝 0, ∀ q ∈ G, u < (q.1 + r • q.2).1 ∧ (q.1 + r • q.2).1 < u + δ := by
  obtain ⟨V, rfl, hVh, hVv, hVb, hVc, hVf⟩ := exists_lines hu hH hL hLu
  obtain ⟨a, b, U, rfl, hUh, hUv, hUb, hUc, hU0, hU1⟩ := exists_cup s hδ hH
  obtain ⟨V', hV'w, hV'h, hV'v, hV'b, hV'c, hV'f⟩ := exists_lines (W := W - (V.width + U.width))
    (by linarith) hH (c := R.map fun a => (a.1 - (V.width + U.width), a.2))
    (List.pairwise_map.2 (hR.imp fun h => by simpa using h)) fun a ha => by
      obtain ⟨a, ha', rfl⟩ := List.mem_map.1 ha
      exact ⟨by simpa using (hRu a ha').1, by simpa using (hRu a ha').2⟩
  have h1 : U.height = V'.height := hUh.trans hV'h.symm
  have h2 : V.height = (FramedTangleB.tensor U V' h1).height := hVh.trans hUh.symm
  have hlines : (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (V.width, 0, 0), q.2)) ''
      ((fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (U.width, 0, 0), q.2)) '' V'.framing) =
        lineFrames H R := by
    ext q
    rw [hV'f]
    constructor
    · rintro ⟨_, ⟨_, ⟨_, ha, z, hz, rfl⟩, rfl⟩, rfl⟩
      obtain ⟨a, ha', rfl⟩ := List.mem_map.1 ha
      refine ⟨a, ha', z, hz, ?_⟩
      simp
      ring
    · rintro ⟨a, ha, z, hz, rfl⟩
      refine ⟨_, ⟨_, ⟨_, List.mem_map_of_mem ha, z, hz, rfl⟩, rfl⟩, ?_⟩
      simp
      ring
  have hfr : (FramedTangleB.tensor V (FramedTangleB.tensor U V' h1) h2).framing =
      lineFrames H (L ++ R) ∪ (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
        (q.1 + (V.width, 0, 0), q.2)) '' U.framing := by
    rw [FramedTangleB.framing_tensor, FramedTangleB.framing_tensor, image_union, hlines, hVf,
      lineFrames_append, union_assoc, union_comm (lineFrames H R)]
  have hmem : ∀ x, ∀ z ∈ Icc (0 : ℝ) H,
      ((x, 0, z) ∈ (FramedTangleB.tensor V (FramedTangleB.tensor U V' h1) h2).carrier ↔
        (∃ a ∈ L ++ R, a.1 = x) ∨ (x - V.width, 0, z) ∈ U.carrier) := by
    intro x z hz
    rw [mem_carrier_iff_exists_framing, mem_carrier_iff_exists_framing, hfr]
    constructor
    · rintro ⟨ν, ⟨a, ha, z, -, e⟩ | ⟨q, hq, e⟩⟩
      · exact Or.inl ⟨a, ha, (congrArg (fun q => q.1.1) e).symm⟩
      · refine Or.inr ⟨q.2, ?_⟩
        have e1 : q.1 = (x - V.width, 0, z) := by
          rw [eq_sub_of_add_eq (Prod.mk.inj e).1]
          simp
        rwa [← e1]
    · rintro (⟨a, ha, rfl⟩ | ⟨ν, hν⟩)
      · exact ⟨_, Or.inl ⟨a, ha, z, hz, rfl⟩⟩
      · exact ⟨ν, Or.inr ⟨_, hν, by simp⟩⟩
  refine ⟨_, _, FramedTangleB.tensor V (FramedTangleB.tensor U V' h1) h2, _, ?_, hVh,
    tensor_hasVerticalEnds h2 hVv (tensor_hasVerticalEnds h1 hUv hV'v),
    hasBlackboardEnds_tensor h2 hVb (hasBlackboardEnds_tensor h1 hUb hV'b), ?_, fun x => ?_,
    fun x => ?_, hfr, ?_⟩
  · change V.width + (U.width + V'.width) = W
    rw [hV'w]
    ring
  · have e : (R.map fun a => (a.1 - (V.width + U.width), a.2)).map Prod.snd = R.map Prod.snd := by
      rw [List.map_map]
      rfl
    rw [e] at hV'c
    exact StatementNotions.isMember_tensor hVc (StatementNotions.isMember_tensor hUc hV'c
      (FramedTangleB.isTensor_tensor U V' h1)) (FramedTangleB.isTensor_tensor V _ h2)
  · rw [hmem x 0 ⟨le_rfl, hH.le⟩]
    exact or_iff_left (hU0 _)
  · rw [hmem x H ⟨hH.le, le_rfl⟩, hU1, sub_eq_iff_eq_add', sub_eq_iff_eq_add']
  · filter_upwards [eventually_ribbon_mem hUb] with r hr
    rintro _ ⟨q, hq, rfl⟩
    have := hr q hq
    have e : (q.1 + (V.width, 0, 0) + r • q.2).1 = V.width + (q.1 + r • q.2).1 := by
      simp only [Prod.fst_add]
      ring
    exact ⟨by linarith [this.1], by linarith [this.2]⟩

end FurtherNotions.KirbySteps

end
