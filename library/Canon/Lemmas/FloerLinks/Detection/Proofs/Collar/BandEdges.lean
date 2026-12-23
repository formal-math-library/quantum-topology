/-
Lemmas only, with the straight indices they use: shared edges and the axes of columns.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.CollarCorners
import Canon.Lemmas.FloerLinks.Detection.Proofs.Collar.FaceClimb

/-!
# Shared edges and columns

Two squares through a point inside a unit segment of an axis share that segment alone, so it is
the only edge at which both have boundary.  A column of subsquares runs along one axis of its
square from an end of it; it is at a straight index if it is next to an end of its interval that
is not a multiple of three.

## Main results

* `FloerLinks.Lattice.IsStraightIndex`
* `FloerLinks.Lattice.edge_eq_of_mem`
* `FloerLinks.Lattice.exists_column_axes`
-/

noncomputable section

open Set Grid.Cubical
open FloerLinks.Detection (exists_edgeSquare exists_axis_of_adjacent
  adjacent_of_boundary_ne_zero boundary_swap edgeSquare sidePlane backStep)

namespace FloerLinks.Lattice

variable {M : ℕ} {s t f : Square} {m : ℝ × ℝ × ℝ} {r : Plane} {n : ℤ}

/-- A column `k` over a coarse interval from `n`, at a distance between an eighth and three
sixteenths from an end of it that is not a multiple of three. -/
def IsStraightIndex (M : ℕ) (n : ℤ) (k : ℕ) : Prop :=
  (¬(3 : ℤ) ∣ n ∧ M ≤ 8 * k ∧ 16 * (k + 1) ≤ 3 * M) ∨
    (¬(3 : ℤ) ∣ n + 1 ∧ k < M ∧ M ≤ 8 * (M - (k + 1)) ∧ 16 * (M - k) ≤ 3 * M)

/-- Every coarse interval has a straight index. -/
theorem exists_isStraightIndex (hM : 32 ≤ M) (n : ℤ) : ∃ k, IsStraightIndex M n k := by
  by_cases hn : (3 : ℤ) ∣ n
  · exact ⟨M - 1 - (M + 7) / 8, .inr ⟨by omega, by omega, by omega, by omega⟩⟩
  · exact ⟨(M + 7) / 8, .inl ⟨hn, by omega, by omega⟩⟩

/-- A straight index is away from both ends. -/
theorem IsStraightIndex.isDeep {w k : ℕ} (h : IsStraightIndex M n k) (hw : 8 * w ≤ M) :
    IsDeep M w k := by
  rcases h with ⟨-, h₁, h₂⟩ | ⟨-, h₀, h₁, h₂⟩ <;> constructor <;> omega

/-- The middle of a straight column is next to the straight end. -/
theorem IsStraightIndex.exists_end {k : ℕ} (h : IsStraightIndex M n k) :
    k < M ∧ ∃ hi : Bool, ¬(3 : ℤ) ∣ n + (if hi then 1 else 0) ∧
      |((k : ℝ) + 1 / 2) / M - (if hi then 1 else 0)| ∈ Icc (1 / 8 : ℝ) (3 / 16) := by
  rcases h with ⟨hn, h₁, h₂⟩ | ⟨hn, h₀, h₁, h₂⟩
  · have hM : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
    have a₁ : (M : ℝ) ≤ 8 * k := by exact_mod_cast h₁
    have a₂ : 16 * ((k : ℝ) + 1) ≤ 3 * M := by exact_mod_cast h₂
    refine ⟨by omega, false, by simpa using hn, ?_⟩
    rw [if_neg (by simp), sub_zero, abs_of_nonneg (by positivity), mem_Icc, le_div_iff₀ hM,
      div_le_iff₀ hM]
    constructor <;> linarith
  · have hM : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
    obtain ⟨j, rfl⟩ : ∃ j, M = k + 1 + j := ⟨M - (k + 1), by omega⟩
    rw [Nat.add_sub_cancel_left] at h₁
    rw [show k + 1 + j - k = j + 1 by omega] at h₂
    have a₁ : ((k + 1 + j : ℕ) : ℝ) ≤ 8 * j := by exact_mod_cast h₁
    have a₂ : 16 * ((j : ℝ) + 1) ≤ 3 * ((k + 1 + j : ℕ) : ℝ) := by exact_mod_cast h₂
    refine ⟨h₀, true, by simpa using hn, ?_⟩
    rw [if_pos rfl, div_sub_one hM.ne', abs_div, abs_of_pos hM, mem_Icc, le_div_iff₀ hM,
      div_le_iff₀ hM]
    push_cast at a₁ a₂ ⊢
    rw [abs_of_neg (by linarith)]
    constructor <;> linarith

/-- The middle of an edge of a square is on it. -/
theorem midpoint_mem_carrier {a : Vertex} {P : Plane}
    (h : s.boundary a (P.normal.translate a) ≠ 0) :
    ofCoord (fun q => (normalCoord q a : ℝ) + if q = P then 1 / 2 else 0) ∈ s.carrier := by
  obtain ⟨q, b, rfl⟩ := exists_edgeSquare h
  refine mem_carrier_of_pointCoord fun t => ?_
  obtain ⟨x, y, z⟩ := a
  cases P <;> cases q <;> cases b <;> cases t <;>
    simp [edgeSquare, sidePlane, backStep, normalCoord, Plane.normal] <;> norm_num

/-- A point of a subsquare, in coarse coordinates, is on the square. -/
theorem smul_inv_mem_carrier (hM : 0 < M) (hf : IsSubsquare M s f) (hm : m ∈ f.carrier) :
    (M : ℝ)⁻¹ • m ∈ s.carrier := by
  refine mem_carrier_of_pointCoord fun q => ?_
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hc : pointCoord q ((M : ℝ)⁻¹ • m) = pointCoord q m / M := by
    cases q <;> simp [pointCoord, div_eq_inv_mul]
  have h := pointCoord_mem_of_mem_carrier hm q
  obtain ⟨hp, hn, -⟩ := isSubsquare_iff_coords.1 hf
  rw [hp] at h
  rw [hc]
  by_cases hq : q = s.plane
  · subst hq
    rw [if_pos rfl] at h ⊢
    rw [h, hn]
    push_cast
    field_simp
  · rw [if_neg hq] at h ⊢
    obtain ⟨k₁, k₂⟩ := hf.coord_mem hM hq
    have k₁' : (M : ℝ) * normalCoord q s.base ≤ normalCoord q f.base := by exact_mod_cast k₁
    have k₂' : (normalCoord q f.base : ℝ) + 1 ≤ M * normalCoord q s.base + M := by
      exact_mod_cast k₂
    rw [le_div_iff₀ hM', div_le_iff₀ hM']
    constructor <;> nlinarith [h.1, h.2]

/-- Two squares through a point inside a segment of an axis share that segment alone. -/
theorem pointCoord_eq_of_mem_inter (hne : s ≠ t) (hs : m ∈ s.carrier) (ht : m ∈ t.carrier)
    (h₁ : (n : ℝ) < pointCoord r m) (h₂ : pointCoord r m < n + 1) {y : ℝ × ℝ × ℝ}
    (hys : y ∈ s.carrier) (hyt : y ∈ t.carrier) :
    (∀ q, q ≠ r → ∃ i : ℤ, pointCoord q m = i ∧ pointCoord q y = i) ∧
      pointCoord r y ∈ Icc (n : ℝ) (n + 1) := by
  have key : ∀ x : Square, m ∈ x.carrier → x.plane ≠ r ∧ normalCoord r x.base = n := fun x hx => by
    have hr := pointCoord_mem_of_mem_carrier hx r
    by_cases hp : r = x.plane
    · rw [if_pos hp] at hr
      rw [hr] at h₁ h₂
      have : n < normalCoord r x.base := by exact_mod_cast h₁
      have : normalCoord r x.base < n + 1 := by exact_mod_cast h₂
      omega
    · rw [if_neg hp] at hr
      refine ⟨Ne.symm hp, le_antisymm ?_ ?_⟩
      · have : (normalCoord r x.base : ℝ) < (n + 1 : ℤ) := by push_cast; linarith [hr.1]
        have : normalCoord r x.base < n + 1 := by exact_mod_cast this
        omega
      · have : (n : ℝ) < (normalCoord r x.base + 1 : ℤ) := by push_cast; linarith [hr.2]
        have : n < normalCoord r x.base + 1 := by exact_mod_cast this
        omega
  obtain ⟨hsr, hsn⟩ := key s hs
  obtain ⟨htr, htn⟩ := key t ht
  refine ⟨fun q hq => ?_, ?_⟩
  · have ms := pointCoord_mem_of_mem_carrier hs q
    have mt := pointCoord_mem_of_mem_carrier ht q
    have ys := pointCoord_mem_of_mem_carrier hys q
    have yt := pointCoord_mem_of_mem_carrier hyt q
    by_cases hqs : q = s.plane
    · rw [if_pos hqs] at ms ys
      exact ⟨_, ms, ys⟩
    by_cases hqt : q = t.plane
    · rw [if_pos hqt] at mt yt
      exact ⟨_, mt, yt⟩
    rw [if_neg hqs] at ms ys
    rw [if_neg hqt] at mt yt
    -- then the planes agree, and the squares differ along the axis
    have hplane : t.plane = s.plane := by
      cases hp : s.plane <;> cases hp' : t.plane <;> cases r <;> cases q <;> simp_all
    have hbase : normalCoord q s.base ≠ normalCoord q t.base := fun e => hne <| by
      refine Square.ext (ext_normalCoord fun x => ?_) hplane.symm
      rcases eq_or_ne x r with rfl | hxr
      · rw [hsn, htn]
      rcases eq_or_ne x q with rfl | hxq
      · exact e
      have hxp : x = s.plane := by
        cases hp : s.plane <;> cases r <;> cases q <;> cases x <;> simp_all
      have a₁ := pointCoord_mem_of_mem_carrier hs x
      have a₂ := pointCoord_mem_of_mem_carrier ht x
      rw [if_pos hxp] at a₁
      rw [if_pos (hxp.trans hplane.symm)] at a₂
      exact_mod_cast a₁.symm.trans a₂
    rcases lt_or_gt_of_ne hbase with hlt | hgt
    · have : (normalCoord q s.base : ℝ) + 1 ≤ normalCoord q t.base := by exact_mod_cast hlt
      exact ⟨normalCoord q t.base, le_antisymm (by linarith [ms.2]) mt.1,
        le_antisymm (by linarith [ys.2]) yt.1⟩
    · have : (normalCoord q t.base : ℝ) + 1 ≤ normalCoord q s.base := by exact_mod_cast hgt
      exact ⟨normalCoord q s.base, le_antisymm (by linarith [mt.2]) ms.1,
        le_antisymm (by linarith [yt.2]) ys.1⟩
  · have h := pointCoord_mem_of_mem_carrier hys r
    rw [if_neg (Ne.symm hsr), hsn] at h
    exact h

/-- **The only edge** at which two squares through a point inside a segment have boundary is
that segment. -/
theorem edge_eq_of_mem (hne : s ≠ t) {u w : Vertex} (hs : s.boundary u w ≠ 0)
    (ht : t.boundary u w ≠ 0) (hms : m ∈ s.carrier) (hmt : m ∈ t.carrier)
    (h₁ : (n : ℝ) < pointCoord r m) (h₂ : pointCoord r m < n + 1) :
    ∃ a : Vertex, (∀ q, (normalCoord q a : ℝ) = if q = r then (n : ℝ) else pointCoord q m) ∧
      ((u = a ∧ w = r.normal.translate a) ∨ (w = a ∧ u = r.normal.translate a)) := by
  have key : ∀ (P : Plane) (a : Vertex), s.boundary a (P.normal.translate a) ≠ 0 →
      t.boundary a (P.normal.translate a) ≠ 0 →
        P = r ∧ ∀ q, (normalCoord q a : ℝ) = if q = r then (n : ℝ) else pointCoord q m := by
    intro P a hsP htP
    obtain ⟨hint, hr⟩ := pointCoord_eq_of_mem_inter hne hms hmt h₁ h₂ (midpoint_mem_carrier hsP)
      (midpoint_mem_carrier htP)
    obtain rfl : P = r := by
      by_contra hP
      obtain ⟨i, -, hi⟩ := hint P hP
      rw [pointCoord_ofCoord, if_pos rfl] at hi
      have : ((2 * normalCoord P a + 1 : ℤ) : ℝ) = (2 * i : ℤ) := by push_cast; linarith
      have : 2 * normalCoord P a + 1 = 2 * i := by exact_mod_cast this
      omega
    refine ⟨rfl, fun q => ?_⟩
    by_cases hq : q = P
    · subst hq
      rw [pointCoord_ofCoord, if_pos rfl] at hr
      rw [if_pos rfl]
      have a₁ : (n : ℝ) < (normalCoord q a + 1 : ℤ) := by push_cast; linarith [hr.1]
      have a₂ : (normalCoord q a : ℝ) < (n + 1 : ℤ) := by push_cast; linarith [hr.2]
      have b₁ : n < normalCoord q a + 1 := by exact_mod_cast a₁
      have b₂ : normalCoord q a < n + 1 := by exact_mod_cast a₂
      exact_mod_cast (show normalCoord q a = n by omega)
    · obtain ⟨i, hi, hi'⟩ := hint q hq
      rw [pointCoord_ofCoord, if_neg hq, add_zero] at hi'
      rw [if_neg hq, hi, hi']
  obtain ⟨P, rfl | rfl⟩ := exists_axis_of_adjacent (adjacent_of_boundary_ne_zero hs)
  · obtain ⟨rfl, ha⟩ := key P u hs ht
    exact ⟨u, ha, .inl ⟨rfl, rfl⟩⟩
  · rw [boundary_swap, neg_ne_zero] at hs ht
    obtain ⟨rfl, ha⟩ := key P w hs ht
    exact ⟨w, ha, .inr ⟨rfl, rfl⟩⟩

/-- A column runs along an axis of its square from one of its ends. -/
theorem exists_column_axes (s : Square) (σ : Bool × Bool) :
    ∃ (r q : Plane) (ι : Bool), r ≠ s.plane ∧ q ≠ s.plane ∧ r ≠ q ∧ ∀ M k d : ℕ,
      normalCoord r (columnAt M s σ k d).base = M * normalCoord r s.base + k ∧
      (d < M → normalCoord q (columnAt M s σ k d).base =
        M * normalCoord q s.base + if ι then (d : ℤ) else M - 1 - d) := by
  obtain ⟨b, p⟩ := s
  obtain ⟨σ₁, σ₂⟩ := σ
  let first : Plane := match p with | .xy => .yz | .xz => .yz | .yz => .xz
  let second : Plane := match p with | .xy => .xz | .xz => .xy | .yz => .xy
  refine ⟨if σ₁ then first else second, if σ₁ then second else first, !σ₂, ?_, ?_, ?_,
    fun M k d => ⟨?_, fun hd => ?_⟩⟩
  all_goals
    cases p <;> cases σ₁ <;> cases σ₂ <;>
      simp [first, second, columnAt, subsquareAt, normalCoord]
  all_goals omega

end FloerLinks.Lattice

end
