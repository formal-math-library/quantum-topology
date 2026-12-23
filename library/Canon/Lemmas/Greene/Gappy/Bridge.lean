/-
From a standard basis without tight vectors to its pairing graph.
-/
import Canon.Lemmas.Greene.IntersectionGraph.Cycle
import Canon.Lemmas.Greene.Gappy.Graph

/-!
# The pairing graph of a standard basis without tight vectors

If the lattice orthogonal to a changemaker without tight index is isometric to a sum of linear
lattices, the supports of its standard vectors form a graph in the sense of
`Gappy.IsUnbreakableGraph`.

## Main definitions

* `Greene.Gappy.supports σ`: the supports below the diagonal, as sets of natural numbers.

## Main statements

* `Greene.Gappy.isUnbreakableGraph`: the graph properties.
-/

open Finset

namespace Greene.Gappy

variable {n : ℕ} {σ : Fin (n + 1) → ℤ}

/-- The largest subsets as sets of natural numbers. -/
def supports (σ : Fin (n + 1) → ℤ) (j : ℕ) : Finset ℕ :=
  if hj : j < n + 1 then (maxSet σ ⟨j, hj⟩).map Fin.valEmbedding else ∅

/-- Membership in a support. -/
theorem mem_supports {i j : Fin (n + 1)} : (i : ℕ) ∈ supports σ (j : ℕ) ↔ i ∈ maxSet σ j := by
  rw [supports, dif_pos j.isLt]
  exact mem_map' Fin.valEmbedding

/-- The index `j` as an index of the standard basis. -/
def idx (j : ℕ) (hj : 1 ≤ j ∧ j ≤ n) : Idx n :=
  ⟨⟨j, by omega⟩, fun e => by simp [Fin.ext_iff] at e; omega⟩

/-- Indices of different values are different. -/
theorem idx_ne {i j : ℕ} (hi : 1 ≤ i ∧ i ≤ n) (hj : 1 ≤ j ∧ j ≤ n) (hij : i ≠ j) :
    idx i hi ≠ idx j hj :=
  fun e => hij (congrArg (fun x : Idx n => ((x : Fin (n + 1)) : ℕ)) e)

/-- The size of a support gives the norm. -/
theorem dotProduct_self_eq_card (hnt : ∀ j : Idx n, ¬ IsTightAt σ j) {j : ℕ}
    (hj : 1 ≤ j ∧ j ≤ n) :
    standardVector σ (idx j hj) ⬝ᵥ standardVector σ (idx j hj) = (supports σ j).card + 1 := by
  rw [IsChangemaker.dotProduct_self_of_not_isTightAt (hnt _), supports, dif_pos (by omega),
    card_map]
  rfl

/-- The pairing of supports is the pairing of standard vectors. -/
theorem dotProduct_eq_pairing (hnt : ∀ j : Idx n, ¬ IsTightAt σ j) {i j : ℕ}
    (hi : 1 ≤ i ∧ i ≤ n) (hj : 1 ≤ j ∧ j ≤ n) (hij : i < j) :
    standardVector σ (idx i hi) ⬝ᵥ standardVector σ (idx j hj) = pairing (supports σ) i j := by
  rw [IsChangemaker.dotProduct_standardVector_eq_card (hnt _) (hnt _)
    (by simpa [idx, Fin.lt_def] using hij), pairing, supports, supports, dif_pos (by omega),
    dif_pos (by omega), ← map_inter, card_map]
  have e : (idx i hi : Fin (n + 1)) ∈ maxSet σ (idx j hj) ↔
      i ∈ (maxSet σ ⟨j, by omega⟩).map Fin.valEmbedding :=
    ⟨fun hm => mem_map.2 ⟨_, hm, rfl⟩, fun hm => by
      obtain ⟨x, hx, hxi⟩ := mem_map.1 hm
      rwa [show (idx i hi : Fin (n + 1)) = x from Fin.ext hxi.symm]⟩
  rw [if_congr e rfl rfl]
  rfl

variable (M : LinearModel σ) (h : IsChangemaker σ)

/-- Adjacency of supports is adjacency in the intersection graph. -/
theorem adj_iff (hnt : ∀ j : Idx n, ¬ IsTightAt σ j) {i j : ℕ} (hi : 1 ≤ i ∧ i ≤ n)
    (hj : 1 ≤ j ∧ j ≤ n) :
    (M.graph h).Adj (idx i hi) (idx j hj) ↔ Adj (supports σ) i j := by
  have hu : ∀ x : Idx n, h.Unbreakable x := fun x => h.unbreakable_of_not_isTightAt (hnt x)
  rcases Nat.lt_trichotomy i j with hlt | rfl | hgt
  · rw [M.adj_iff h (idx_ne hi hj hlt.ne) (hu _) (hu _), dotProduct_eq_pairing hnt hi hj hlt,
      adj_iff_of_lt hlt]
  · exact ⟨fun e => absurd rfl e.ne, fun e => absurd rfl e.ne⟩
  · rw [(M.graph h).adj_comm, M.adj_iff h (idx_ne hj hi hgt.ne) (hu _) (hu _),
      dotProduct_eq_pairing hnt hj hi hgt, ← adj_iff_of_lt hgt]
    exact ⟨Adj.symm, Adj.symm⟩

/-- Connection below `l` is a chain avoiding `l`. -/
theorem connects_of_reach (hnt : ∀ j : Idx n, ¬ IsTightAt σ j) {l : ℕ} (hl : 1 ≤ l ∧ l ≤ n)
    {a b : ℕ} (hr : Reach (supports σ) (l - 1) a b) (ha : 1 ≤ a ∧ a ≤ n) (hb : 1 ≤ b ∧ b ≤ n) :
    M.Connects h (fun z => z ≠ idx l hl) (idx a ha) (idx b hb) := by
  induction hr with
  | refl => exact .refl
  | @tail c d _ e ih =>
    obtain ⟨hc1, hcl, hd1, hdl, hcd⟩ := e
    have hc : 1 ≤ c ∧ c ≤ n := ⟨hc1, by omega⟩
    exact .tail (ih hc) ⟨(adj_iff M h hnt hc hb).2 hcd, idx_ne hc hl (by omega),
      idx_ne hb hl (by omega)⟩

include M h in
/-- A run of vectors of norm two is a chain avoiding every vector of norm at least three. -/
theorem connects_run (hnt : ∀ j : Idx n, ¬ IsTightAt σ j) {p q : ℕ}
    (hrun : ∀ x, p ≤ x → x ≤ q → (supports σ x).card = 1) {b : ℕ} (hb : 1 ≤ b ∧ b ≤ n)
    (hbig : Heavy (supports σ) b) {x y : ℕ} (hx : 1 ≤ x ∧ x ≤ n) (hy : 1 ≤ y ∧ y ≤ n)
    (hpx : p ≤ x) (hxq : x ≤ q) (hpy : p ≤ y) (hyq : y ≤ q) :
    M.Connects h (fun z => h.Unbreakable z ∧ z ≠ idx b hb) (idx x hx) (idx y hy) := by
  wlog hle : x ≤ y generalizing x y with H
  · exact (H hy hx hpy hyq hpx hxq (le_of_not_ge hle)).symm M h
  have hP : ∀ z, (hz : 1 ≤ z ∧ z ≤ n) → p ≤ z → z ≤ q →
      h.Unbreakable (idx z hz) ∧ idx z hz ≠ idx b hb := fun z hz h1 h2 =>
    ⟨h.unbreakable_of_not_isTightAt (hnt _), idx_ne hz hb fun e => by
      have := hrun z h1 h2
      rw [Heavy, ← e] at hbig
      omega⟩
  refine M.connects_of_run h (l := idx x hx) (i := idx y hy) hle
    (h.unbreakable_of_not_isTightAt (hnt _)) (fun z hz1 hz2 => ?_) (fun z hz1 hz2 => ?_)
  all_goals simp only [idx] at hz1 hz2
  all_goals obtain ⟨⟨v, hv⟩, hv0⟩ := z
  all_goals simp only at hz1 hz2
  all_goals have hv1 : 1 ≤ v ∧ v ≤ n := ⟨by omega, by omega⟩
  · exact hP v hv1 (by omega) (by omega)
  · have := dotProduct_self_eq_card (σ := σ) hnt hv1
    rw [hrun v (by omega) (by omega)] at this
    exact this

include M h in
/-- **The supports of a standard basis without tight vectors form a pairing graph** (Greene,
Section 4). -/
theorem isUnbreakableGraph (hnt : ∀ j : Idx n, ¬ IsTightAt σ j) :
    IsUnbreakableGraph (supports σ) n where
  lt_of_mem j hj hjn i hi := by
    simp only [supports, dif_pos (show j < n + 1 by omega), mem_map] at hi
    obtain ⟨x, hx, rfl⟩ := hi
    exact lt_of_mem_maxSet hx
  pred_mem j hj hjn := by
    have := h.mem_maxSet_of_succ (i := ⟨j - 1, by omega⟩) (j := ⟨j, by omega⟩) (by simp; omega)
      (hnt (idx j ⟨hj, hjn⟩))
    exact mem_supports.2 this
  heavy_of_gap j i hjn hi hij hgap := by
    have hj : 1 ≤ j ∧ j ≤ n := ⟨by omega, hjn⟩
    have := h.three_le_dotProduct_self_of_gappy (j := ⟨j, by omega⟩) (k := ⟨i, by omega⟩)
      (l := ⟨i + 1, by omega⟩) (hnt (idx j hj)) (mem_supports.1 hi) rfl
      (by simpa [Fin.lt_def] using hij) (fun hm => hgap (mem_supports.2 hm))
    have e := dotProduct_self_eq_card hnt (j := i + 1) ⟨by omega, by omega⟩
    simp only [idx] at e
    rw [e] at this
    rw [Heavy]
    omega
  pairing_le i j hi hij hjn _ _ := by
    have := (M.abuts_iff_dotProduct_ne_zero h
      (idx_ne (n := n) ⟨hi, by omega⟩ ⟨by omega, hjn⟩ hij.ne)
      (h.unbreakable_of_not_isTightAt (hnt _)) (h.unbreakable_of_not_isTightAt (hnt _))).2
    rw [dotProduct_eq_pairing hnt _ _ hij, abs_le] at this
    exact this.2
  no_claw c a b d hc ha hb hd hab had hbd h1 h2 h3 := by
    have := M.not_claw h (idx_ne ha hb hab) (idx_ne ha hd had) (idx_ne hb hd hbd)
      ((adj_iff M h hnt hc ha).2 h1) ((adj_iff M h hnt hc hb).2 h2) ((adj_iff M h hnt hc hd).2 h3)
    rwa [adj_iff M h hnt, adj_iff M h hnt, adj_iff M h hnt] at this
  no_heavy_triangle a b c ha hb hc h1 h2 h3 e1 e2 e3 := by
    have three : ∀ x (hx : 1 ≤ x ∧ x ≤ n), Heavy (supports σ) x →
        3 ≤ standardVector σ (idx x hx) ⬝ᵥ standardVector σ (idx x hx) := fun x hx hh => by
      rw [dotProduct_self_eq_card hnt hx]
      rw [Heavy] at hh
      omega
    exact M.not_heavy_triangle h (h.unbreakable_of_not_isTightAt (hnt _))
      (h.unbreakable_of_not_isTightAt (hnt _)) (h.unbreakable_of_not_isTightAt (hnt _))
      (three a ha h1) (three b hb h2) (three c hc h3) ((adj_iff M h hnt _ _).2 e1)
      ((adj_iff M h hnt _ _).2 e2) ((adj_iff M h hnt _ _).2 e3)
  no_heavy_run p q b₁ b₂ b₃ hp hpq hqn hrun h12 h13 h23 k₁ k₂ k₃ := by
    obtain ⟨u₁, v₁, g₁, x₁, p₁, q₁, a₁⟩ := k₁
    obtain ⟨u₂, v₂, g₂, x₂, p₂, q₂, a₂⟩ := k₂
    obtain ⟨u₃, v₃, g₃, x₃, p₃, q₃, a₃⟩ := k₃
    have hu : ∀ x : Idx n, h.Unbreakable x := fun x => h.unbreakable_of_not_isTightAt (hnt x)
    have three : ∀ x (hx : 1 ≤ x ∧ x ≤ n), Heavy (supports σ) x →
        3 ≤ standardVector σ (idx x hx) ⬝ᵥ standardVector σ (idx x hx) := fun x hx hh => by
      rw [dotProduct_self_eq_card hnt hx]
      rw [Heavy] at hh
      omega
    have step : ∀ {a b c x y} (ha : 1 ≤ a ∧ a ≤ n) (hb : 1 ≤ b ∧ b ≤ n) (hc : 1 ≤ c ∧ c ≤ n),
        a ≠ c → b ≠ c → Heavy (supports σ) c → p ≤ x → x ≤ q → p ≤ y → y ≤ q →
        Adj (supports σ) x a → Adj (supports σ) y b →
        M.Connects h (fun z => h.Unbreakable z ∧ z ≠ idx c hc) (idx a ha) (idx b hb) := by
      intro a b c x y ha hb hc hac hbc hg hx1 hx2 hy1 hy2 hxa hyb
      have hx : 1 ≤ x ∧ x ≤ n := ⟨by omega, by omega⟩
      have hy : 1 ≤ y ∧ y ≤ n := ⟨by omega, by omega⟩
      have ne : ∀ z (hz : 1 ≤ z ∧ z ≤ n), p ≤ z → z ≤ q → idx z hz ≠ idx c hc :=
        fun z hz h1 h2 => idx_ne hz hc fun e => by
          have := hrun z h1 h2
          rw [Heavy, ← e] at hg
          omega
      exact .head ⟨((adj_iff M h hnt hx ha).2 hxa).symm, ⟨hu _, idx_ne ha hc hac⟩,
          hu _, ne x hx hx1 hx2⟩
        (.tail (connects_run M h hnt hrun hc hg hx hy hx1 hx2 hy1 hy2)
          ⟨(adj_iff M h hnt hy hb).2 hyb, ⟨hu _, ne y hy hy1 hy2⟩, hu _, idx_ne hb hc hbc⟩)
    exact M.not_heavyTriple h (idx_ne ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h12) (idx_ne ⟨u₁, v₁⟩ ⟨u₃, v₃⟩ h13)
      (idx_ne ⟨u₂, v₂⟩ ⟨u₃, v₃⟩ h23) (hu _) (hu _) (hu _)
      (three b₁ ⟨u₁, v₁⟩ g₁) (three b₂ ⟨u₂, v₂⟩ g₂) (three b₃ ⟨u₃, v₃⟩ g₃)
      (step _ _ ⟨u₃, v₃⟩ h13 h23 g₃ p₁ q₁ p₂ q₂ a₁ a₂)
      (step _ _ ⟨u₂, v₂⟩ h12 h23.symm g₂ p₁ q₁ p₃ q₃ a₁ a₃)
      (step _ _ ⟨u₁, v₁⟩ h12.symm h13.symm g₁ p₂ q₂ p₃ q₃ a₂ a₃)
  adj_of_reach l a b hln ha hal hb hbl hab h1 h2 hr := by
    have hl : 1 ≤ l ∧ l ≤ n := ⟨by omega, hln⟩
    have ha' : 1 ≤ a ∧ a ≤ n := ⟨ha, by omega⟩
    have hb' : 1 ≤ b ∧ b ≤ n := ⟨hb, by omega⟩
    exact (adj_iff M h hnt ha' hb').1 (M.adj_of_connects h (m := idx l hl) (fun _ hx => hx)
      ((adj_iff M h hnt hl ha').2 h1) ((adj_iff M h hnt hl hb').2 h2) (idx_ne ha' hb' hab)
      (connects_of_reach M h hnt hl hr ha' hb'))

end Greene.Gappy
