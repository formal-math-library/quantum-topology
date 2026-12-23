/-
The tangle with a ring away from the band of the ring.
-/
import Canon.Lemmas.Kontsevich.Combinatorial.Insertion.RingNodes
import Canon.Lemmas.Tangle.GraphDiagram

/-!
# A tangle with a ring, outside the band of the ring

At heights outside the band of a ring the points, levels, windows and places of the tangle with the
ring are those of the tangle, and the tangle has no item inside the band.

## Main results

* `Kontsevich.Insertion.IsRingPicture.isWordIn_old`: the windows outside the band.
* `Kontsevich.Insertion.IsRingPicture.isWordIn_below`, `isWordIn_above`: the windows next to it.
-/

open Set TangleB Autonomous.WordCat

noncomputable section

namespace Kontsevich.Insertion.IsRingPicture

variable {k : ℕ} {T : TangleB 0 k} {T' : TangleB 0 (k + 1)} {i : Fin k} {τ₀ a b c ρ u v : ℝ}
  {L R : List Bool} (h : IsRingPicture T T' i τ₀ a b c ρ u v L R)
include h

/-- Outside the band the points of the two tangles are the same. -/
theorem mem_jets_iff_of_notMem {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (hj : j.1.2.2 ∉ Ioo (T.circle i (τ₀ + ρ)).2.2 (T.circle i (τ₀ - ρ)).2.2) :
    j ∈ T'.jets ↔ j ∈ T.jets := by
  refine ⟨fun hj' => (h.mem_jets_iff.1 hj').resolve_right ?_, h.mem_jets_of_mem⟩
  rintro ⟨u', rfl⟩
  exact hj (h.height_ring_mem u')

/-- Outside the band the level jets of the two tangles are the same. -/
theorem levelJets_eq {x₀ x₁ z : ℝ}
    (hz : z ∉ Ioo (T.circle i (τ₀ + ρ)).2.2 (T.circle i (τ₀ - ρ)).2.2) :
    T'.levelJets x₀ x₁ z = T.levelJets x₀ x₁ z :=
  Set.ext fun _ => ⟨fun ⟨hj, hjz, hx⟩ => ⟨(h.mem_jets_iff_of_notMem (hjz ▸ hz)).1 hj, hjz, hx⟩,
    fun ⟨hj, hjz, hx⟩ => ⟨h.mem_jets_of_mem hj, hjz, hx⟩⟩

/-- Outside the band the regular levels are the same. -/
theorem isLevelWord_old {x₀ x₁ z : ℝ} {l : List Bool}
    (hz : z ∉ Ioo (T.circle i (τ₀ + ρ)).2.2 (T.circle i (τ₀ - ρ)).2.2)
    (hl : T.IsLevelWord x₀ x₁ z l) : T'.IsLevelWord x₀ x₁ z l :=
  ⟨fun j hj hjz => hl.1 j ((h.mem_jets_iff_of_notMem (hjz ▸ hz)).1 hj) hjz,
    isStrandWord_of_levelJets hl.2 (h.levelJets_eq hz)⟩

/-- Outside the band the nodes are the same. -/
theorem isNode_old {x z : ℝ} {g : Gen RibbonCat.sig}
    (hz : z ∉ Ioo (T.circle i (τ₀ + ρ)).2.2 (T.circle i (τ₀ - ρ)).2.2)
    (hn : T.IsNode (x, z) g) : T'.IsNode (x, z) g := by
  have hjets : ∀ j ∈ T'.jets, proj j.1 = (x, z) → j ∈ T.jets := fun j hj e =>
    (h.mem_jets_iff_of_notMem ((congrArg Prod.snd e : j.1.2.2 = z) ▸ hz)).1 hj
  have hturn : ∀ {top s : Bool}, T.IsTurn (x, z) top s → T'.IsTurn (x, z) top s := by
    rintro top s ⟨κ, t, -, hp⟩
    rcases κ with m | d
    · exact m.elim0
    · have e : T'.comp (Sum.inr (Fin.castSucc d)) = T.comp (Sum.inr d) := h.circle_castSucc d
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
      exact ⟨Sum.inr (Fin.castSucc d), t, trivial, by rw [e]; exact h1, by rw [e]; exact h2,
        by rw [e]; exact h3, by rw [e]; exact h4, by rw [e]; exact h5,
        fun j hj hq => by rw [e]; exact h6 j (hjets j hj hq) hq⟩
  cases g with
  | box g =>
    obtain ⟨j, hj, j', hj', h1, h2, h3, h4, h5⟩ := hn
    exact ⟨j, h.mem_jets_of_mem hj, j', h.mem_jets_of_mem hj', h1, h2, h3,
      fun j'' hj'' hq => h4 j'' (hjets j'' hj'' hq) hq, h5⟩
  | cup s => exact hturn hn
  | cap s => exact hturn hn

/-- Outside the band the windows read the same. -/
theorem isWordIn_old {a' b' : ℝ} {w : List (Slab RibbonCat.sig)}
    (hout : b' ≤ (T.circle i (τ₀ + ρ)).2.2 ∨ (T.circle i (τ₀ - ρ)).2.2 ≤ a')
    (hw : T.IsWordIn 0 T.width a' b' [] w) : T'.IsWordIn 0 T'.width a' b' [] w := by
  have hz : ∀ {z : ℝ}, a' ≤ z → z ≤ b' →
      z ∉ Ioo (T.circle i (τ₀ + ρ)).2.2 (T.circle i (τ₀ - ρ)).2.2 := fun h1 h2 hb => by
    rcases hout with ho | ho <;> linarith [hb.1, hb.2]
  obtain ⟨zs, ws, hs, hr, hf, rfl, ho⟩ := hw
  rw [h.width_eq]
  refine ⟨zs, ws, hs, hr, forall₂_imp_of_mem hf fun z hmem wz hitem => ?_, rfl,
    fun z hzI hn => ⟨(ho z hzI hn).1.imp fun l hl => h.isLevelWord_old (hz hzI.1 hzI.2) hl,
      fun m hm => absurd hm List.not_mem_nil⟩⟩
  have hzz := hz (hr z hmem).1.le (hr z hmem).2.le
  rcases hitem with ⟨-, s, ⟨hcl, x, h0, h1, hn, hL', hR'⟩, rfl⟩ | ⟨m, hm, -⟩
  · exact Or.inl ⟨fun m hm => absurd hm List.not_mem_nil, s,
      ⟨fun j hj hjz => hcl j ((h.mem_jets_iff_of_notMem (hjz ▸ hzz)).1 hj) hjz, x, h0, h1,
        h.isNode_old hzz hn, isStrandWord_of_levelJets hL' (h.levelJets_eq hzz),
        isStrandWord_of_levelJets hR' (h.levelJets_eq hzz)⟩, rfl⟩
  · exact absurd hm List.not_mem_nil

/-- In the band the tangle has one word. -/
theorem isLevelWord_band {z : ℝ}
    (hz : z ∈ Icc (T.circle i (τ₀ + ρ)).2.2 (T.circle i (τ₀ - ρ)).2.2) :
    T.IsLevelWord 0 T.width z (L ++ true :: R) := by
  have hρ : 0 < ρ := h.b_pos.trans h.b_lt
  have hc : ContinuousOn (fun s => (T.circle i (τ₀ + s)).2.2) (Icc (-ρ) ρ) :=
    (continuous_snd.comp (continuous_snd.comp ((T.circle_contDiff i).continuous.comp
      (continuous_const.add continuous_id)))).continuousOn
  obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc' (by linarith : -ρ ≤ ρ) hc
    (by simpa [sub_eq_add_neg] using hz)
  have hs' : |s| ≤ ρ := abs_le.2 hs
  obtain ⟨jL, jR, eL, eR, hpw, hjL, hjR, -, -, hT, -⟩ := h.exists_levelLists hs'
  obtain ⟨h1, h2⟩ := (h.mid_window hs' (C := 0) (by norm_num)).1
  have := hT.isLevelWord ((hpw _).2 ⟨List.pairwise_singleton _ _,
    fun j hj j' hj' => by rw [List.mem_singleton.1 hj]; linarith [(hjL j' hj').1],
    fun j hj j' hj' => by rw [List.mem_singleton.1 hj]; linarith [(hjR j' hj').1]⟩) ?_
  · simpa [jetSigns, eL, eR, h.strandJet_down hs', ← eL, ← eR] using this
  · simp only [List.mem_append, List.mem_singleton]
    rintro j ((hj | rfl) | hj)
    · exact (hjL j hj).2
    · exact (h.strandJet_down hs').ne
    · exact (hjR j hj).2

/-- Windows inside the band are empty. -/
theorem isWordIn_inside {a' b' : ℝ}
    (hab : Icc a' b' ⊆ Icc (T.circle i (τ₀ + ρ)).2.2 (T.circle i (τ₀ - ρ)).2.2) :
    T.IsWordIn 0 T.width a' b' [] [] :=
  ⟨[], [], List.Pairwise.nil, by simp, List.Forall₂.nil, rfl,
    fun _ hz _ => ⟨⟨_, h.isLevelWord_band (hab hz)⟩, fun _ hm => absurd hm List.not_mem_nil⟩⟩

/-- A window ending at a level of the band, cut at the lower end of the band. -/
theorem isWordIn_below {a' z : ℝ} {w : List (Slab RibbonCat.sig)}
    (hz : z ∈ Icc (T.circle i (τ₀ + ρ)).2.2 (T.circle i (τ₀ - ρ)).2.2)
    (ha : a' ≤ (T.circle i (τ₀ + ρ)).2.2) (hw : T.IsWordIn 0 T.width a' z [] w) :
    T'.IsWordIn 0 T'.width a' (T.circle i (τ₀ + ρ)).2.2 [] w := by
  obtain ⟨w₁, w₂, rfl, h1, h2⟩ := hw.exists_split ha hz.1
    (h.isLevelWord_band ⟨le_rfl, hz.1.trans hz.2⟩) fun _ hm => absurd hm List.not_mem_nil
  obtain rfl := h2.unique (h.isWordIn_inside (Icc_subset_Icc le_rfl hz.2))
  rw [List.append_nil]
  exact h.isWordIn_old (Or.inl le_rfl) h1

/-- A window starting at a level of the band, cut at the upper end of the band. -/
theorem isWordIn_above {b' z : ℝ} {w : List (Slab RibbonCat.sig)}
    (hz : z ∈ Icc (T.circle i (τ₀ + ρ)).2.2 (T.circle i (τ₀ - ρ)).2.2)
    (hb : (T.circle i (τ₀ - ρ)).2.2 ≤ b') (hw : T.IsWordIn 0 T.width z b' [] w) :
    T'.IsWordIn 0 T'.width (T.circle i (τ₀ - ρ)).2.2 b' [] w := by
  obtain ⟨w₁, w₂, rfl, h1, h2⟩ := hw.exists_split hz.2 hb
    (h.isLevelWord_band ⟨hz.1.trans hz.2, le_rfl⟩) fun _ hm => absurd hm List.not_mem_nil
  obtain rfl := h1.unique (h.isWordIn_inside (Icc_subset_Icc hz.1 le_rfl))
  exact h.isWordIn_old (Or.inr le_rfl) h2

/-- Outside the band the places are the same. -/
theorem exists_place_old {z : ℝ} {d : Fin k} {n : ℕ}
    (hz : z ∉ Ioo (T.circle i (τ₀ + ρ)).2.2 (T.circle i (τ₀ - ρ)).2.2)
    (hp : ∃ p ∈ range (T.circle d), p.2.2 = z ∧
      {q ∈ T.carrier | q.2.2 = z ∧ q.1 < p.1}.ncard = n) :
    ∃ p ∈ range (T'.circle (Fin.castSucc d)), p.2.2 = z ∧
      {q ∈ T'.carrier | q.2.2 = z ∧ q.1 < p.1}.ncard = n := by
  obtain ⟨p, hp, hpz, hn⟩ := hp
  refine ⟨p, by rwa [h.circle_castSucc], hpz, ?_⟩
  rw [ncard_left_eq, h.levelJets_eq hz, ← ncard_left_eq, hn]

/-- The points of the tangle with the ring are points of the tangle or lie in the band. -/
theorem carrier_height {p : ℝ × ℝ × ℝ} (hp : p ∈ T'.carrier) :
    p ∈ T.carrier ∨ p.2.2 ∈ Ioo (T.circle i (τ₀ + ρ)).2.2 (T.circle i (τ₀ - ρ)).2.2 := by
  rw [carrier_eq_image_jets] at hp
  obtain ⟨j, hj, rfl⟩ := hp
  rcases h.mem_jets_iff.1 hj with hj | ⟨u', rfl⟩
  · exact Or.inl (by rw [carrier_eq_image_jets]; exact mem_image_of_mem _ hj)
  · exact Or.inr (h.height_ring_mem u')

end Kontsevich.Insertion.IsRingPicture
