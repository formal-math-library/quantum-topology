/-
The second Reidemeister move of tangles, in a disc and in a rectangle.
-/
import Canon.Lemmas.Links2.Proofs.Tangle.CurlMove

/-!
# Tangency moves of tangles

In the proofs a tangency move changes a plane diagram of a tangle in a round disc, and officially in
a rectangle.  With the same kind of region the two notions agree.

## Main definitions and results

* `Published2.Links.TangleBox.AddsBigonOver`: the official insertion of a pair of crossings, over
  any region.
* `Published2.Links.TangleBox.isTangencyMove_iff`: a tangency move of the proofs is the official
  insertion of a pair of crossings over a round disc.
-/

open Canon Set

noncomputable section

namespace Published2.Links.TangleBox

/-- The official insertion of a pair of crossings, `TangleB.AddsBigon`, over a region `K` with inner
part `U` in place of a rectangle. -/
def AddsBigonOver (K U : Set (ℝ × ℝ)) {a c a' c' : ℕ} (T : TangleB a c) (T' : TangleB a' c') :
    Prop :=
  AgreeOver K U T T' ∧ ∃ α β α' β' : ℝ → ℝ × ℝ × ℝ,
    IsStrandOver K U α ∧ IsStrandOver K U β ∧ IsStrandOver K U α' ∧ IsStrandOver K U β' ∧
    α 0 = α' 0 ∧ α 1 = α' 1 ∧ β 0 = β' 0 ∧ β 1 = β' 1 ∧
    T.carrier ∩ TangleB.proj ⁻¹' K = α '' Icc 0 1 ∪ β '' Icc 0 1 ∧
    T'.carrier ∩ TangleB.proj ⁻¹' K = α' '' Icc 0 1 ∪ β' '' Icc 0 1 ∧
    Disjoint (α '' Icc 0 1) (β '' Icc 0 1) ∧ Disjoint (α' '' Icc 0 1) (β' '' Icc 0 1) ∧
    Disjoint T.crossings K ∧
    ∃ c₁ c₂ : ℝ × ℝ, c₁ ≠ c₂ ∧ T'.crossings ∩ K = {c₁, c₂} ∧
      ∀ c ∈ T'.crossings ∩ K, ∃ p ∈ α' '' Icc 0 1, ∃ q ∈ β' '' Icc 0 1,
        TangleB.proj p = c ∧ TangleB.InFront p q

theorem addsBigon_iff {a c : ℕ} {T T' : TangleB a c} : TangleB.AddsBigon T T' ↔
    ∃ p q, AddsBigonOver (TangleB.rect p q) (TangleB.openRect p q) T T' :=
  exists₂_congr fun _ _ => and_congr_left' agreeOutside_iff

variable {n m : ℕ} {T T' : Tangle n m} {s w b : ℝ} {z : ℝ × ℝ} {r : ℝ} {k : ℕ}

theorem strandCrossings_swap {σ : Fin k → T.Strand} {i j : Fin k} (hij : i ≠ j) {t u : ℝ} :
    (t, u) ∈ T.strandCrossings σ i j ↔ (u, t) ∈ T.strandCrossings σ j i :=
  ⟨fun ⟨h₁, h₂, h₃, _⟩ => ⟨h₂, h₁, h₃.symm, fun h => absurd h.symm hij⟩,
    fun ⟨h₁, h₂, h₃, _⟩ => ⟨h₂, h₁, h₃.symm, fun h => absurd h hij⟩⟩

theorem ncard_strandCrossings_comm {σ : Fin k → T.Strand} {i j : Fin k} (hij : i ≠ j) :
    (T.strandCrossings σ i j).ncard = (T.strandCrossings σ j i).ncard := by
  rw [← ncard_image_of_injective _ Prod.swap_injective]
  congr 1
  ext ⟨t, u⟩
  constructor
  · rintro ⟨⟨u, t⟩, h, e⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
    exact (strandCrossings_swap hij).1 h
  · exact fun h => ⟨(u, t), (strandCrossings_swap hij.symm).1 h, rfl⟩

theorem site_swap {σ : Fin k → T.Strand} {i j : Fin k} {t u : ℝ}
    (h : (t, u) ∈ T.strandCrossings σ i j) : site T s σ i (t, u) = site T s σ j (u, t) := by
  have := h.2.2.1
  simp only [Tangle.Meets] at this
  simp only [site, this]

/-- If no strand crosses itself, the crossings over the disc are those of two different strands. -/
theorem crossings_inter_eq_image (h : Fits T s w b) {σ : Fin 2 → T.Strand}
    (hσ : T.IsStrandSystem z r σ) (hself : ∀ i, T.strandCrossings σ i i = ∅) {i j : Fin 2}
    (hij : i ≠ j) : (box T h).crossings ∩ disc (z.1 + s, z.2) r =
      site T s σ i '' T.strandCrossings σ i j := by
  ext c
  rw [mem_crossings_inter_iff h hσ]
  constructor
  · rintro ⟨i', j', ⟨t, u⟩, hp, rfl⟩
    have hij' : i' ≠ j' := by
      rintro rfl
      rw [hself] at hp
      exact hp
    by_cases hi : i' = i
    · obtain rfl := hi
      obtain rfl : j' = j := by omega
      exact mem_image_of_mem _ hp
    · obtain rfl : i' = j := by omega
      obtain rfl : j' = i := by omega
      rw [site_swap hp]
      exact mem_image_of_mem _ ((strandCrossings_swap hij').1 hp)
  · rintro ⟨p, hp, rfl⟩
    exact ⟨i, j, p, hp, rfl⟩

theorem inFront_toBox_iff (hb : 0 < b) {p q : EuclideanSpace ℝ (Fin 3)} :
    TangleB.InFront (toBox s b p) (toBox s b q) ↔ (p 0, p 2) = (q 0, q 2) ∧ p 1 < q 1 := by
  rw [TangleB.InFront, proj_toBox_eq_iff]
  simp only [toBox, div_lt_div_iff_of_pos_right hb]

/-- A tangency move of the proofs is the official insertion of a pair of crossings in a round
disc. -/
theorem isTangencyMove_iff : T.IsTangencyMove T' ↔ ∃ (s w b : ℝ) (h : Fits T s w b)
    (h' : Fits T' s w b) (z : ℝ × ℝ) (r : ℝ), 0 < r ∧
      AddsBigonOver (disc z r) (openDisc z r) (box T h) (box T' h') := by
  constructor
  · rintro ⟨hT, hT', σ, σ', hσσ', hno, hself, hcard, hover⟩
    obtain ⟨s, w, b, h, h', z, r, α, α', hr, hσ, hσ', hα, hrun, hrun'⟩ :=
      exists_strandsOver hT hT' hσσ'
    obtain ⟨i, j, hij, hover⟩ : ∃ i j, i ≠ j ∧ T'.StrandOver σ' i j :=
      hover.elim (fun h => ⟨0, 1, by simp, h⟩) fun h => ⟨1, 0, by simp, h⟩
    have hU {β : Fin 2 → ℝ → ℝ × ℝ × ℝ} :
        ⋃ j, β j '' Icc (0 : ℝ) 1 = β i '' Icc 0 1 ∪ β j '' Icc 0 1 := by
      ext p
      rw [mem_iUnion, mem_union]
      refine ⟨fun ⟨l, hl⟩ => ?_, fun h => h.elim (fun h => ⟨i, h⟩) fun h => ⟨j, h⟩⟩
      obtain rfl | rfl : l = i ∨ l = j := by omega
      exacts [Or.inl hl, Or.inr hl]
    have himg := crossings_inter_eq_image h' hσ' hself hij
    refine ⟨s, w, b, h, h', (z.1 + s, z.2), r, hr, hα.agree, α i, α j, α' i, α' j, hα.strand i,
      hα.strand j, hα.strand' i, hα.strand' j, (hα.ends i).1, (hα.ends i).2, (hα.ends j).1,
      (hα.ends j).2, hα.carrier.trans hU, hα.carrier'.trans hU, hα.disjoint hij, hα.disjoint' hij,
      ?_, ?_⟩
    · rw [disjoint_iff_inter_eq_empty, eq_empty_iff_forall_notMem]
      intro c hc
      obtain ⟨i, j, q, hq, -⟩ := (mem_crossings_inter_iff h hσ).1 hc
      rw [hno] at hq
      exact hq
    · have hcard' : (T'.strandCrossings σ' i j).ncard = 2 := by
        by_cases hi : i = 0
        · obtain rfl := hi
          obtain rfl : j = 1 := by omega
          exact hcard
        · obtain rfl : i = 1 := by omega
          obtain rfl : j = 0 := by omega
          exact (ncard_strandCrossings_comm hij).trans hcard
      obtain ⟨p, q, hpq, hS⟩ := ncard_eq_two.1 hcard'
      refine ⟨site T' s σ' i p, site T' s σ' i q, fun e => hpq (injOn_site h' hT' hσ' i j
        (hS.symm.subset (by simp)) (hS.symm.subset (by simp)) e), ?_, ?_⟩
      · rw [himg, hS, image_pair]
      · rw [himg]
        rintro _ ⟨⟨t, u⟩, hp, rfl⟩
        refine ⟨toBox s b (T'.curve (σ' i).1 t), ?_, toBox s b (T'.curve (σ' j).1 u), ?_, rfl,
          (inFront_toBox_iff h.depth_pos).2 ⟨hp.2.2.1, hover _ hp⟩⟩
        · rw [← (hrun' i).image_eq]
          exact mem_image_of_mem _ (mem_image_of_mem _ hp.1)
        · rw [← (hrun' j).image_eq]
          exact mem_image_of_mem _ (mem_image_of_mem _ hp.2.1)
  · rintro ⟨s, w, b, h, h', z, r, hr, hag, α, β, α', β', hα, hβ, hα', hβ', h₀, h₁, h₂, h₃, hcar,
      hcar', hd, hd', hno, c₁, c₂, hne, hc, hover⟩
    obtain ⟨z, rfl⟩ : ∃ z₀ : ℝ × ℝ, z = (z₀.1 + s, z₀.2) := ⟨(z.1 - s, z.2), by simp⟩
    have hU {α β : ℝ → ℝ × ℝ × ℝ} :
        α '' Icc 0 1 ∪ β '' Icc 0 1 = ⋃ j, (![α, β] j) '' Icc (0 : ℝ) 1 := by
      ext p
      simp [Fin.exists_fin_two]
    have hD {α β : ℝ → ℝ × ℝ × ℝ} (h : Disjoint (α '' Icc 0 1) (β '' Icc 0 1)) :
        Pairwise fun i j => Disjoint (![α, β] i '' Icc (0 : ℝ) 1) (![α, β] j '' Icc 0 1) := by
      intro i j hij
      fin_cases i <;> fin_cases j
      exacts [absurd rfl hij, h, h.symm, absurd rfl hij]
    have hα : StrandsOver (disc (z.1 + s, z.2) r) (openDisc (z.1 + s, z.2) r) (box T h) (box T' h')
        ![α, β] ![α', β'] :=
      ⟨hag, Fin.forall_fin_two.2 ⟨hα, hβ⟩, Fin.forall_fin_two.2 ⟨hα', hβ'⟩,
        Fin.forall_fin_two.2 ⟨⟨h₀, h₁⟩, h₂, h₃⟩, hcar.trans hU, hcar'.trans hU, hD hd, hD hd'⟩
    obtain ⟨σ, σ', hσ, hσ', hσσ', hrun, hrun'⟩ :=
      exists_agreeOutsideDisc h h' hr hα (hα.injective_ends hno)
    obtain ⟨hT, hT', -, -⟩ := (agreeOver_iff h h' hr).1 hag
    have hover' {i j : Fin 2} {p : ℝ × ℝ} (hp : p ∈ T'.strandCrossings σ' i j) :
        ∃ q ∈ T'.strandCrossings σ' 0 1, site T' s σ' 0 q = site T' s σ' i p ∧
          T'.IsOver ((σ' 0).1, q.1) ((σ' 1).1, q.2) := by
      obtain ⟨x, hx, y, hy, hxy, hf⟩ :=
        hover _ ((mem_crossings_inter_iff h' hσ').2 ⟨i, j, p, hp, rfl⟩)
      rw [show α' '' Icc 0 1 = toBox s b '' _ from (hrun' 0).image_eq.symm] at hx
      rw [show β' '' Icc 0 1 = toBox s b '' _ from (hrun' 1).image_eq.symm] at hy
      obtain ⟨_, ⟨t, ht, rfl⟩, rfl⟩ := hx
      obtain ⟨_, ⟨u, hu, rfl⟩, rfl⟩ := hy
      obtain ⟨hm, hlt⟩ := (inFront_toBox_iff h.depth_pos).1 hf
      exact ⟨(t, u), ⟨ht, hu, hm, by simp⟩, hxy, hlt⟩
    have hself (i : Fin 2) : T'.strandCrossings σ' i i = ∅ := by
      refine eq_empty_iff_forall_notMem.2 fun p hp => ?_
      obtain ⟨q, hq, e, -⟩ := hover' hp
      rcases eq_or_eq_of_site_eq h' hT' hσ' hq hp e with h | h
      · exact absurd (h.1.1.trans h.2.1.symm) (by simp)
      · exact absurd (h.1.1.trans h.2.1.symm) (by simp)
    refine ⟨hT, hT', σ, σ', hσσ', fun i j => ?_, hself, ?_, Or.inl fun p hp => ?_⟩
    · exact eq_empty_iff_forall_notMem.2 fun p hp =>
        hno.le_bot ((mem_crossings_inter_iff h hσ).2 ⟨i, j, p, hp, rfl⟩)
    · rw [← (injOn_site h' hT' hσ' 0 1).ncard_image,
        ← crossings_inter_eq_image h' hσ' hself (by simp), hc, ncard_pair hne]
    · obtain ⟨q, hq, e, ho⟩ := hover' hp
      rwa [injOn_site h' hT' hσ' 0 1 hq hp e] at ho

end Published2.Links.TangleBox
