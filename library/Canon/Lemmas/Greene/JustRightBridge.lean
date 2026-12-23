/-
Initial segments of a standard basis whose vectors are just right.
-/
import Canon.Lemmas.Greene.IntersectionGraph.Graph
import Canon.Lemmas.Greene.JustRightGraph

/-!
# Just right segments of a standard basis

If the standard vectors of index `1, …, m` of a changemaker `σ` are just right, their pairings are
given by the first indices of their supports, and if `perp σ` is isometric to a sum of linear
lattices these first indices form an intersection graph in the sense of
`Greene.JustRight.IsIntersectionGraph`.

## Main definitions

* `Greene.IsJustRightUpTo σ low m`: the vectors of index `j ≤ m` are
  `-e_j + e_{j-1} + ⋯ + e_{low j}`.

## Main statements

* `Greene.IsJustRightUpTo.dotProduct_eq`: the pairing of two such vectors.
* `Greene.IsJustRightUpTo.adj_iff`: `JustRight.Adj` is non-zero pairing.
* `Greene.IsJustRightUpTo.isIntersectionGraph`: the graph properties.
-/

open Finset

namespace Greene

variable {n : ℕ} {σ : Fin (n + 1) → ℤ}

/-- The standard vectors of index `1, …, m` are just right, with supports beginning at `low`. -/
def IsJustRightUpTo (σ : Fin (n + 1) → ℤ) (low : ℕ → ℕ) (m : ℕ) : Prop :=
  m ≤ n ∧ ∀ j : Fin (n + 1), j ≠ 0 → (j : ℕ) ≤ m →
    ¬ IsTightAt σ j ∧ low j < j ∧ ∀ i, i ∈ maxSet σ j ↔ low j ≤ (i : ℕ) ∧ (i : ℕ) < j

namespace IsJustRightUpTo

variable {low : ℕ → ℕ} {m : ℕ}

/-- The largest subset of a just right vector is the interval below its index. -/
theorem maxSet_eq (hR : IsJustRightUpTo σ low m) {j : Fin (n + 1)} (hj : j ≠ 0)
    (hjm : (j : ℕ) ≤ m) :
    maxSet σ j = Ico ⟨low j, ((hR.2 j hj hjm).2.1).trans j.isLt⟩ j := by
  ext i
  rw [(hR.2 j hj hjm).2.2 i, mem_Ico, Fin.le_def, Fin.lt_def]

/-- The norm of a just right vector. -/
theorem dotProduct_self (hR : IsJustRightUpTo σ low m) {j : Fin (n + 1)} (hj : j ≠ 0)
    (hjm : (j : ℕ) ≤ m) :
    standardVector σ j ⬝ᵥ standardVector σ j = ((j : ℕ) - low j : ℕ) + 1 := by
  rw [IsChangemaker.dotProduct_self_of_not_isTightAt (hR.2 j hj hjm).1, hR.maxSet_eq hj hjm,
    Fin.card_Ico]

/-- The pairing of two just right vectors. -/
theorem dotProduct_eq (hR : IsJustRightUpTo σ low m) {i j : Fin (n + 1)} (hi : i ≠ 0)
    (hij : i < j) (hjm : (j : ℕ) ≤ m) :
    standardVector σ i ⬝ᵥ standardVector σ j =
      ((i : ℕ) - max (low i) (low j) : ℕ) - (if low j ≤ (i : ℕ) then 1 else 0) := by
  have hlt := Fin.lt_def.1 hij
  have hj : j ≠ 0 := ((Fin.zero_le i).trans_lt hij).ne'
  obtain ⟨hti, hli, hmi⟩ := hR.2 i hi (by omega)
  obtain ⟨htj, hlj, hmj⟩ := hR.2 j hj hjm
  rw [IsChangemaker.dotProduct_standardVector_eq_card hti htj hij]
  congr 1
  · have hset : maxSet σ i ∩ maxSet σ j =
        Ico (⟨max (low i) (low j), by omega⟩ : Fin (n + 1)) i := by
      ext x
      simp only [mem_inter, hmi, hmj, mem_Ico, Fin.le_def, Fin.lt_def]
      omega
    rw [hset, Fin.card_Ico]
  · exact if_congr (by rw [hmj]; omega) rfl rfl

/-- The index `j` as an index of the standard basis. -/
def idx (hR : IsJustRightUpTo σ low m) (j : ℕ) (hj : 1 ≤ j ∧ j ≤ m) : Idx n :=
  ⟨⟨j, by have := hR.1; omega⟩, fun e => by simp [Fin.ext_iff] at e; omega⟩

/-- Two indices of the segment agree if their values do. -/
theorem idx_ne (hR : IsJustRightUpTo σ low m) {i j : ℕ} (hi : 1 ≤ i ∧ i ≤ m)
    (hj : 1 ≤ j ∧ j ≤ m) (hij : i ≠ j) : hR.idx i hi ≠ hR.idx j hj :=
  fun e => hij (congrArg (fun x : Idx n => ((x : Fin (n + 1)) : ℕ)) e)

variable (M : LinearModel σ) (h : IsChangemaker σ)

/-- The vectors of the segment are unbreakable. -/
theorem unbreakable (hR : IsJustRightUpTo σ low m) {j : ℕ} (hj : 1 ≤ j ∧ j ≤ m) :
    h.Unbreakable (hR.idx j hj) :=
  h.unbreakable_of_not_isTightAt (hR.2 _ (hR.idx j hj).2 hj.2).1

/-- The vectors of norm at least three are those with `low j + 2 ≤ j`. -/
theorem three_le_iff (hR : IsJustRightUpTo σ low m) {j : ℕ} (hj : 1 ≤ j ∧ j ≤ m) :
    3 ≤ standardVector σ (hR.idx j hj) ⬝ᵥ standardVector σ (hR.idx j hj) ↔
      JustRight.Big low j := by
  rw [hR.dotProduct_self (hR.idx j hj).2 hj.2, JustRight.Big]
  simp only [idx]
  omega

include M h in
/-- **`JustRight.Adj` is adjacency in the intersection graph**, that is, non-zero pairing. -/
theorem adj_iff (hR : IsJustRightUpTo σ low m) {i j : ℕ} (hi : 1 ≤ i ∧ i ≤ m)
    (hj : 1 ≤ j ∧ j ≤ m) :
    (M.graph h).Adj (hR.idx i hi) (hR.idx j hj) ↔ JustRight.Adj low i j := by
  have key : ∀ a b (ha : 1 ≤ a ∧ a ≤ m) (hb : 1 ≤ b ∧ b ≤ m), a < b →
      ((M.graph h).Adj (hR.idx a ha) (hR.idx b hb) ↔ JustRight.AdjLt low a b) := by
    intro a b ha hb hab
    rw [M.adj_iff h (hR.idx_ne ha hb hab.ne) (hR.unbreakable h ha) (hR.unbreakable h hb),
      hR.dotProduct_eq (hR.idx a ha).2 (by simpa [idx, Fin.lt_def] using hab) hb.2]
    have hla := (hR.2 _ (hR.idx a ha).2 ha.2).2.1
    simp only [JustRight.AdjLt, idx] at hla ⊢
    split_ifs <;> omega
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · rw [key i j hi hj hlt, JustRight.Adj]
    exact ⟨Or.inl, fun e => e.resolve_right fun e' => absurd e'.1 (by omega)⟩
  · exact ⟨fun e => absurd rfl e.ne, fun e => e.elim (fun e => absurd e.1 (by omega))
      fun e => absurd e.1 (by omega)⟩
  · rw [(M.graph h).adj_comm, key j i hj hi hgt, JustRight.Adj]
    exact ⟨Or.inr, fun e => e.resolve_left fun e' => absurd e'.1 (by omega)⟩

include M h in
/-- A run of vectors of norm two is a chain avoiding every vector of norm at least three. -/
theorem connects_run (hR : IsJustRightUpTo σ low m) {p q : ℕ}
    (hrun : ∀ x, p ≤ x → x ≤ q → low x + 1 = x) {b : ℕ}
    (hb : 1 ≤ b ∧ b ≤ m) (hbig : JustRight.Big low b) :
    ∀ {x y : ℕ} (hx : 1 ≤ x ∧ x ≤ m) (hy : 1 ≤ y ∧ y ≤ m), p ≤ x → x ≤ q → p ≤ y → y ≤ q →
      M.Connects h (fun z => h.Unbreakable z ∧ z ≠ hR.idx b hb) (hR.idx x hx) (hR.idx y hy) := by
  have hP : ∀ z (hz : 1 ≤ z ∧ z ≤ m), p ≤ z → z ≤ q →
      h.Unbreakable (hR.idx z hz) ∧ hR.idx z hz ≠ hR.idx b hb := fun z hz h1 h2 =>
    ⟨hR.unbreakable h hz, hR.idx_ne hz hb fun e => by
      have := hrun z h1 h2
      simp only [JustRight.Big] at hbig
      rw [e] at this
      omega⟩
  have up : ∀ d x (hx : 1 ≤ x ∧ x ≤ m) (hxd : 1 ≤ x + d ∧ x + d ≤ m), p ≤ x → x + d ≤ q →
      M.Connects h (fun z => h.Unbreakable z ∧ z ≠ hR.idx b hb) (hR.idx x hx)
        (hR.idx (x + d) hxd) := by
    intro d
    induction d with
    | zero => intros; exact .refl
    | succ d ih =>
      intro x hx hxd hpx hxq
      refine .head ⟨(hR.adj_iff M h hx ⟨by omega, by omega⟩).2 ?_, hP x hx hpx (by omega),
        hP (x + 1) ⟨by omega, by omega⟩ (by omega) (by omega)⟩ ?_
      · exact JustRight.adj_of_lt (Nat.lt_succ_self x) (Or.inl (by
          have := hrun (x + 1) (by omega) (by omega)
          omega))
      · have := ih (x + 1) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega) (by omega)
        simp only [Nat.add_assoc, Nat.add_comm 1 d] at this
        exact this
  intro x y hx hy h1 h2 h3 h4
  rcases le_total x y with hle | hle
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    exact up d x hx hy h1 h4
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    exact (up d y hy hx h3 h2).symm M h

include M h in
/-- Connection below `l` is a chain avoiding `l`. -/
theorem connects_of_reach (hR : IsJustRightUpTo σ low m) {l : ℕ} (hl : 1 ≤ l ∧ l ≤ m) {a b : ℕ}
    (hr : JustRight.Reach low (l - 1) a b) (ha : 1 ≤ a ∧ a ≤ m) (hb : 1 ≤ b ∧ b ≤ m) :
    M.Connects h (fun z => z ≠ hR.idx l hl) (hR.idx a ha) (hR.idx b hb) := by
  induction hr with
  | refl => exact .refl
  | @tail c d _ e ih =>
    obtain ⟨hc1, hcl, hd1, hdl, hcd⟩ := e
    have hc : 1 ≤ c ∧ c ≤ m := ⟨hc1, by omega⟩
    exact .tail (ih hc) ⟨(hR.adj_iff M h hc hb).2 hcd, hR.idx_ne hc hl (by omega),
      hR.idx_ne hb hl (by omega)⟩

include M h in
/-- **A just right segment of the standard basis of a lattice isometric to a sum of linear
lattices has an intersection graph.** -/
theorem isIntersectionGraph (hR : IsJustRightUpTo σ low m) :
    JustRight.IsIntersectionGraph low m where
  low_lt j hj hjm := (hR.2 _ (hR.idx j ⟨hj, hjm⟩).2 hjm).2.1
  pairing i j hi hij hjm h1 h2 := by
    have hi' : 1 ≤ i ∧ i ≤ m := ⟨hi, by omega⟩
    have hj' : 1 ≤ j ∧ j ≤ m := ⟨by omega, hjm⟩
    have hd := (M.abuts_iff_dotProduct_ne_zero h (hR.idx_ne hi' hj' hij.ne)
      (hR.unbreakable h hi') (hR.unbreakable h hj')).2
    rw [hR.dotProduct_eq (hR.idx i hi').2 (by simpa [idx, Fin.lt_def] using hij) hjm,
      abs_le] at hd
    simp only [idx] at hd
    split_ifs at hd <;> omega
  no_claw c a b d hc ha hb hd hab had hbd h1 h2 h3 := by
    have := M.not_claw h (hR.idx_ne ha hb hab) (hR.idx_ne ha hd had) (hR.idx_ne hb hd hbd)
      ((hR.adj_iff M h hc ha).2 h1) ((hR.adj_iff M h hc hb).2 h2) ((hR.adj_iff M h hc hd).2 h3)
    rwa [hR.adj_iff M h, hR.adj_iff M h, hR.adj_iff M h] at this
  no_heavy_triangle a b c ha hab hbc hcm h1 h2 h3 e1 e2 e3 :=
    M.not_heavy_triangle h (hR.unbreakable h ⟨ha, by omega⟩) (hR.unbreakable h ⟨by omega, by omega⟩)
      (hR.unbreakable h ⟨by omega, hcm⟩) ((hR.three_le_iff _).2 h1) ((hR.three_le_iff _).2 h2)
      ((hR.three_le_iff _).2 h3) ((hR.adj_iff M h _ _).2 e1) ((hR.adj_iff M h _ _).2 e2)
      ((hR.adj_iff M h _ _).2 e3)
  no_heavy_run p q b₁ b₂ b₃ hp hpq hqm hrun h12 h13 h23 k₁ k₂ k₃ := by
    obtain ⟨hb₁, g₁, x₁, p₁, q₁, a₁⟩ := k₁
    obtain ⟨hb₂, g₂, x₂, p₂, q₂, a₂⟩ := k₂
    obtain ⟨hb₃, g₃, x₃, p₃, q₃, a₃⟩ := k₃
    have one : ∀ {b}, JustRight.Big low b → 1 ≤ b := fun hb => by
      simp only [JustRight.Big] at hb
      omega
    have step : ∀ {a b c x y} (ha : 1 ≤ a ∧ a ≤ m) (hb : 1 ≤ b ∧ b ≤ m) (hc : 1 ≤ c ∧ c ≤ m),
        a ≠ c → b ≠ c → JustRight.Big low c → p ≤ x → x ≤ q → p ≤ y → y ≤ q →
        JustRight.Adj low x a → JustRight.Adj low y b →
        M.Connects h (fun z => h.Unbreakable z ∧ z ≠ hR.idx c hc) (hR.idx a ha) (hR.idx b hb) := by
      intro a b c x y ha hb hc hac hbc hg hx1 hx2 hy1 hy2 hxa hyb
      have hx : 1 ≤ x ∧ x ≤ m := ⟨by omega, by omega⟩
      have hy : 1 ≤ y ∧ y ≤ m := ⟨by omega, by omega⟩
      have ne : ∀ z (hz : 1 ≤ z ∧ z ≤ m), p ≤ z → z ≤ q → hR.idx z hz ≠ hR.idx c hc :=
        fun z hz h1 h2 => hR.idx_ne hz hc fun e => by
          have := hrun z h1 h2
          simp only [JustRight.Big] at hg
          rw [e] at this
          omega
      exact .head ⟨((hR.adj_iff M h hx ha).2 hxa).symm, ⟨hR.unbreakable h ha, hR.idx_ne ha hc hac⟩,
          hR.unbreakable h hx, ne x hx hx1 hx2⟩
        (.tail (hR.connects_run M h hrun hc hg hx hy hx1 hx2 hy1 hy2)
          ⟨(hR.adj_iff M h hy hb).2 hyb, ⟨hR.unbreakable h hy, ne y hy hy1 hy2⟩,
            hR.unbreakable h hb, hR.idx_ne hb hc hbc⟩)
    have w₁ : 1 ≤ b₁ ∧ b₁ ≤ m := ⟨one g₁, hb₁⟩
    have w₂ : 1 ≤ b₂ ∧ b₂ ≤ m := ⟨one g₂, hb₂⟩
    have w₃ : 1 ≤ b₃ ∧ b₃ ≤ m := ⟨one g₃, hb₃⟩
    exact M.not_heavyTriple h (hR.idx_ne w₁ w₂ h12) (hR.idx_ne w₁ w₃ h13) (hR.idx_ne w₂ w₃ h23)
      (hR.unbreakable h w₁) (hR.unbreakable h w₂) (hR.unbreakable h w₃)
      ((hR.three_le_iff w₁).2 g₁) ((hR.three_le_iff w₂).2 g₂) ((hR.three_le_iff w₃).2 g₃)
      (step w₁ w₂ w₃ h13 h23 g₃ p₁ q₁ p₂ q₂ a₁ a₂)
      (step w₁ w₃ w₂ h12 h23.symm g₂ p₁ q₁ p₃ q₃ a₁ a₃)
      (step w₂ w₃ w₁ h12.symm h13.symm g₁ p₂ q₂ p₃ q₃ a₂ a₃)
  adj_of_reach l a b hlm ha hal hb hbl hab h1 h2 hr := by
    have hl : 1 ≤ l ∧ l ≤ m := ⟨by omega, hlm⟩
    have ha' : 1 ≤ a ∧ a ≤ m := ⟨ha, by omega⟩
    have hb' : 1 ≤ b ∧ b ≤ m := ⟨hb, by omega⟩
    exact (hR.adj_iff M h ha' hb').1 (M.adj_of_connects h (m := hR.idx l hl) (fun _ hx => hx)
      ((hR.adj_iff M h hl ha').2 h1) ((hR.adj_iff M h hl hb').2 h2) (hR.idx_ne ha' hb' hab)
      (hR.connects_of_reach M h hl hr ha' hb'))

end IsJustRightUpTo

end Greene
