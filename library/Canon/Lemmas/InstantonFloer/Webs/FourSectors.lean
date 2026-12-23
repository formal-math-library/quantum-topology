/-
Cones on the sectors between four vectors of space are all alike up to isotopy.
-/
import Canon.Lemmas.Analysis.ConeMotion
import Canon.Lemmas.Supplements.FoamVertices.Inside

/-!
# Four sectors

Let the six sectors between two of four vectors of space meet only in common rays.  Then there is
one linear relation between the vectors, up to a factor, and three of its coefficients are positive.
When the three vectors are moved away from the fourth, the last coefficient grows and the sectors
never meet.  So an isotopy near the origin moves the cone on the sectors to that on the edges of a
tetrahedron about the origin.

## Main results

* `InstantonWeb.StandardPosition.exists_relation`: the relation.
* `InstantonWeb.StandardPosition.exists_path_tetrahedron`: the path.
* `InstantonWeb.StandardPosition.exists_isMovable_tetrahedron`: the motion.
-/

open Set Function InstantonWeb ConeMotion

noncomputable section

namespace InstantonWeb.StandardPosition

/-- The edges of a tetrahedron. -/
def edges : Set (Set (Fin 4)) := range fun p : Fin 4 × Fin 4 => {p.1, p.2}

variable {w : Fin 4 → Space}

/-- Two corners of a tetrahedron are an edge. -/
theorem mem_edges (i j : Fin 4) : {i, j} ∈ edges := ⟨(i, j), rfl⟩

/-- Of the coefficients of a relation between the four vectors three are positive or three are
negative, if the sectors between two of them meet only in common rays. -/
theorem three_signs (hw : IsEmbedded edges w) {d : Fin 4 → ℝ} (hd : ∑ i, d i • w i = 0)
    (h0 : d ≠ 0) : (∃ i, ∀ j ≠ i, 0 < d j) ∨ ∃ i, ∀ j ≠ i, d j < 0 := by
  by_contra! h
  refine h0 ?_
  have key {e : Fin 4 → ℝ} (h : ∀ i, ∃ j ≠ i, e j ≤ 0) : e⁺ ∈ coords edges := by
    obtain ⟨i, -, hi⟩ := h 0
    obtain ⟨j, hj, hj'⟩ := h i
    obtain ⟨k, l, hkl⟩ := (by decide : ∀ i j : Fin 4, j ≠ i → ∃ k l, ∀ m, m = i ∨ m = j ∨
      m = k ∨ m = l) i j hj
    refine ⟨posPart_nonneg _, _, mem_edges k l, fun m hm => ?_⟩
    obtain rfl | rfl | h := hkl m
    · exact (hm (sup_eq_right.2 hi)).elim
    · exact (hm (sup_eq_right.2 hj')).elim
    · exact h
  have h1 : d⁺ ∈ coords edges := key h.1
  have h2 : d⁻ ∈ coords edges := by
    have := key (e := -d) fun i => (h.2 i).imp fun j hj => ⟨hj.1, neg_nonpos.2 hj.2⟩
    rwa [posPart_neg] at this
  have h3 : ∑ i, d⁺ i • w i = ∑ i, d⁻ i • w i := by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← hd]
    exact Finset.sum_congr rfl fun i _ => by
      rw [← sub_smul]
      exact congrArg (fun e : Fin 4 → ℝ => e i • w i) (posPart_sub_negPart d)
  rw [← posPart_sub_negPart d, hw h1 h2 h3, sub_self]

/-- A relation without one of the vectors and with a negative coefficient has three. -/
theorem neg_of_neg (hw : IsEmbedded edges w) {d : Fin 4 → ℝ} (hd : ∑ i, d i • w i = 0) {j k : Fin 4}
    (hj : d j = 0) (hk : d k < 0) {m : Fin 4} (hm : m ≠ j) : d m < 0 := by
  have hkj : k ≠ j := fun e => hk.ne (e ▸ hj)
  obtain ⟨i, hi⟩ | ⟨i, hi⟩ := three_signs hw hd fun e => hk.ne (congrFun e k)
  · obtain rfl | h := eq_or_ne j i
    · exact (hk.not_gt (hi k hkj)).elim
    · exact ((hi j h).ne' hj).elim
  · obtain rfl | h := eq_or_ne j i
    · exact hi m hm
    · exact ((hi j h).ne hj).elim

/-- If the sectors between two of four vectors of space meet only in common rays, then there is one
relation between the vectors, up to a factor, and three of its coefficients are positive. -/
theorem exists_relation (hw : IsEmbedded edges w) :
    ∃ (c : Fin 4 → ℝ) (i : Fin 4), (∀ j ≠ i, 0 < c j) ∧ ∑ j, c j • w j = 0 ∧
      ∀ d : Fin 4 → ℝ, ∑ j, d j • w j = 0 → ∃ r : ℝ, d = r • c := by
  obtain ⟨c, i, hc, hc0⟩ : ∃ (c : Fin 4 → ℝ) (i : Fin 4), (∀ j ≠ i, 0 < c j) ∧
      ∑ j, c j • w j = 0 := by
    have h1 : LinearMap.ker (Fintype.linearCombination ℝ w) ≠ ⊥ :=
      LinearMap.ker_ne_bot_of_finrank_lt (by simp)
    obtain ⟨d, hd, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h1
    rw [LinearMap.mem_ker, Fintype.linearCombination_apply] at hd
    obtain ⟨i, hi⟩ | ⟨i, hi⟩ := three_signs hw hd h0
    · exact ⟨d, i, hi, hd⟩
    · exact ⟨-d, i, fun j hj => neg_pos.2 (hi j hj), by simp [hd]⟩
  refine ⟨c, i, hc, hc0, fun d hd => ?_⟩
  obtain ⟨j, k, l, hj, hk, hl, hjk, hjl, hkl⟩ := (by decide : ∀ i : Fin 4, ∃ j k l, j ≠ i ∧ k ≠ i ∧
    l ≠ i ∧ k ≠ j ∧ l ≠ j ∧ k ≠ l) i
  have hsub (d : Fin 4 → ℝ) (hd : ∑ j, d j • w j = 0) (r : ℝ) : ∑ j, (d - r • c) j • w j = 0 := by
    simp [sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, hd, hc0]
  have hneg (d : Fin 4 → ℝ) (hd : ∑ j, d j • w j = 0) : ∑ j, (-d) j • w j = 0 := by simpa using hd
  -- a relation without the first vector
  have key {e : Fin 4 → ℝ} (he : ∑ j, e j • w j = 0) (hej : e j = 0) (hk0 : e k < 0)
      {k l : Fin 4} (hk : k ≠ i) (hl : l ≠ i) (hkj : k ≠ j) (hkl : k ≠ l) :
      e k / c k < e l / c l := by
    have h1 : e k < 0 := neg_of_neg hw he hej hk0 hkj
    have h2 := neg_of_neg hw (d := -(e - (e k / c k) • c)) (hneg _ (hsub e he (e k / c k)))
      (j := k) (k := j) (by simp [(hc k hk).ne']) (by
        have := mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos h1 (hc k hk)) (hc j hj)
        simpa [hej] using this) hkl.symm
    rw [Pi.neg_apply, neg_neg_iff_pos, Pi.sub_apply, sub_pos] at h2
    rwa [lt_div_iff₀ (hc l hl)]
  have key' {e : Fin 4 → ℝ} (he : ∑ j, e j • w j = 0) (hej : e j = 0) : ¬ e k < 0 := fun h0 =>
    (key he hej h0 hk hl hjk hkl).not_gt (key he hej h0 hl hk hjl hkl.symm)
  refine ⟨d j / c j, sub_eq_zero.1 ?_⟩
  by_contra h0
  have h1 := hsub d hd (d j / c j)
  have h2 : (d - (d j / c j) • c) j = 0 := by simp [(hc j hj).ne']
  obtain ⟨m, hm⟩ | ⟨m, hm⟩ := three_signs hw h1 h0
  · obtain rfl | h := eq_or_ne j m
    · exact key' (e := -(d - (d j / c j) • c)) (hneg _ h1) (neg_eq_zero.2 h2)
        (neg_neg_of_pos (hm k hjk))
    · exact (hm j h).ne' h2
  · obtain rfl | h := eq_or_ne j m
    · exact key' h1 h2 (hm k hjk)
    · exact (hm j h).ne h2

/-- If there is one relation between four vectors, up to a factor, and three of its coefficients are
positive, then the sectors between two of them meet only in common rays. -/
theorem isEmbedded_of_relation {c : Fin 4 → ℝ} {i : Fin 4} (hc : ∀ j ≠ i, 0 < c j)
    (h : ∀ d : Fin 4 → ℝ, ∑ j, d j • w j = 0 → ∃ r : ℝ, d = r • c) : IsEmbedded edges w := by
  intro a ha b hb hab
  obtain ⟨r, hr⟩ := h (a - b) (by simpa [sub_smul, Finset.sum_sub_distrib, sub_eq_zero] using hab)
  have key {a b : Fin 4 → ℝ} (ha : a ∈ coords edges) (hb : b ∈ coords edges) {r : ℝ}
      (h : a - b = r • c) : ¬ 0 < r := by
    intro hr
    obtain ⟨-, _, ⟨⟨j, k⟩, rfl⟩, hs⟩ := ha
    obtain ⟨l, hl, hlj, hlk⟩ := (by decide : ∀ i j k : Fin 4, ∃ l, l ≠ i ∧ l ≠ j ∧ l ≠ k) i j k
    have h1 := congrFun h l
    have h2 : a l = 0 := by
      by_contra h0
      exact (hs h0).elim hlj hlk
    have h3 := mul_pos hr (hc l hl)
    have h4 := hb.1 l
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h2, Pi.zero_apply] at h1 h4
    linarith
  have h1 := key ha hb hr
  have h2 := key hb ha (r := -r) (by rw [neg_smul, ← hr, neg_sub])
  have h3 : r = 0 := by linarith
  rwa [h3, zero_smul, sub_eq_zero] at hr

/-- A combination of two vectors of a family. -/
theorem sum_single {ι E : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup E] [Module ℝ E]
    (w : ι → E) (i k : ι) (s t : ℝ) :
    ∑ p, (Pi.single i s + Pi.single k t : ι → ℝ) p • w p = s • w i + t • w k := by
  have h (i : ι) (s : ℝ) : ∑ p, (Pi.single i s : ι → ℝ) p • w p = s • w i := by
    rw [Fintype.sum_eq_single i fun l hl => by rw [Pi.single_eq_of_ne hl, zero_smul],
      Pi.single_eq_same]
  simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, h]

/-- A cone with its corners in space, as a set of space-time. -/
theorem isEmbedded_space {ι : Type*} [Fintype ι] {F : Set (Set ι)} {w : ι → Space}
    (hw : IsEmbedded F w) : IsEmbedded F fun i => ((0 : ℝ), w i) := fun a ha b hb h =>
  hw ha hb (by simpa [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum] using h)

/-- The cone on the sectors between four vectors in space-time. -/
theorem cone_edges : cone edges (fun j => ((0 : ℝ), w j)) = {z | z.1 = 0 ∧
    ∃ (j k : Fin 4) (s t : ℝ), 0 ≤ s ∧ 0 ≤ t ∧ z.2 = s • w j + t • w k} := by
  ext z
  constructor
  · rintro ⟨a, ⟨ha, _, ⟨⟨j, k⟩, rfl⟩, hs⟩, rfl⟩
    refine ⟨by simp [Prod.fst_sum], j, k, a j, if j = k then 0 else a k, ha j, ?_, ?_⟩
    · split_ifs
      exacts [le_rfl, ha k]
    · have h1 (i) (hi : i ≠ j ∧ i ≠ k) : a i • ((0 : ℝ), w i) = 0 := by
        have : a i = 0 := by
          by_contra h0
          exact (hs h0).elim hi.1 hi.2
        rw [this, zero_smul]
      change (∑ i, a i • ((0 : ℝ), w i)).2 = _
      split_ifs with hjk
      · subst hjk
        rw [Fintype.sum_eq_single j fun i hi => h1 i ⟨hi, hi⟩]
        simp
      · rw [Fintype.sum_eq_add j k hjk h1]
        rfl
  · rintro ⟨h0, j, k, s, t, hs, ht, h⟩
    refine ⟨Pi.single j s + Pi.single k t, ⟨?_, _, ⟨(j, k), rfl⟩, ?_⟩, ?_⟩
    · exact add_nonneg (Pi.single_nonneg.2 hs) (Pi.single_nonneg.2 ht)
    · refine (support_add _ _).trans (union_subset ?_ ?_)
      · exact Pi.support_single_subset.trans (by simp)
      · exact Pi.support_single_subset.trans (by simp)
    · simp only [sum_single]
      exact Prod.ext (by simp [h0]) h.symm

/-- If the sectors between two of four vectors of space meet only in common rays, then they do so
along a path from these vectors to the corners of a tetrahedron about the origin. -/
theorem exists_path_tetrahedron (hw : IsEmbedded edges w) : ∃ W : ℝ → Fin 4 → Space,
    Continuous W ∧ W 0 = w ∧ (∀ s, IsEmbedded edges (W s)) ∧
      ∃ s, 0 ∈ interior (convexHull ℝ (range (W s))) := by
  obtain ⟨c, i, hc, hc0, hr⟩ := exists_relation hw
  -- the other three are moved away from the last
  let δ : Fin 4 → ℝ := fun j => if j = i then 0 else 1
  let e (r : ℝ) : Fin 4 → ℝ := Pi.single i r
  let W : ℝ → Fin 4 → Space := fun s j => w j - (s * δ j) • w i
  let C : ℝ → Fin 4 → ℝ := fun s => c + e (s * ∑ j, δ j * c j)
  have hδ : δ i = 0 := if_pos rfl
  have he (r : ℝ) : ∑ j, e r j • w j = r • w i := by
    rw [Fintype.sum_eq_single i fun l hl => by simp [e, hl]]
    simp [e]
  have hW (s : ℝ) (d : Fin 4 → ℝ) :
      ∑ j, d j • W s j = ∑ j, (d - e (s * ∑ j, δ j * d j)) j • w j := by
    simp only [W, smul_sub, Finset.sum_sub_distrib, Pi.sub_apply, sub_smul, he, smul_smul,
      ← Finset.sum_smul, Finset.mul_sum]
    congr! 3 with j
    ring
  have hC (s : ℝ) (d : Fin 4 → ℝ) (hd : ∑ j, d j • W s j = 0) : ∃ r : ℝ, d = r • C s := by
    obtain ⟨r, h⟩ := hr _ ((hW s d).symm.trans hd)
    refine ⟨r, ?_⟩
    have h1 : ∑ j, δ j * d j = r * ∑ j, δ j * c j := by
      have h2 (j) : δ j * d j = r * (δ j * c j) := by
        obtain rfl | hj := eq_or_ne j i
        · rw [hδ, zero_mul, zero_mul, mul_zero]
        · have := congrFun h j
          simp only [Pi.sub_apply, e, Pi.single_eq_of_ne hj, sub_zero] at this
          rw [this, Pi.smul_apply, smul_eq_mul]
          ring
      rw [Finset.sum_congr rfl fun j _ => h2 j, Finset.mul_sum]
    rw [sub_eq_iff_eq_add.1 h, h1, smul_add, ← Pi.single_smul]
    congr 2
    rw [smul_eq_mul]
    ring
  have hC' (s : ℝ) {j : Fin 4} (hj : j ≠ i) : 0 < C s j := by
    simpa [C, e, hj] using hc j hj
  have hsum : 0 < ∑ j, δ j * c j := by
    obtain ⟨j, hj⟩ := exists_ne i
    refine Finset.sum_pos' (fun k _ => ?_) ⟨j, Finset.mem_univ j, ?_⟩
    · obtain rfl | hk := eq_or_ne k i
      · rw [hδ, zero_mul]
      · exact mul_nonneg (by simp [δ, hk]) (hc k hk).le
    · simpa [δ, hj] using hc j hj
  let s := (1 - c i) / ∑ j, δ j * c j
  have hCi : C s i = 1 := by
    simp [C, e, s, div_mul_cancel₀ _ hsum.ne']
  refine ⟨W, by fun_prop, funext fun j => by simp [W], fun s => isEmbedded_of_relation
    (fun j hj => hC' s hj) (hC s), s, Supplements.FoamVertices.zero_mem_interior_of_relation
      (a := C s) (fun j => ?_) ?_ fun d hd => ?_⟩
  · obtain rfl | hj := eq_or_ne j i
    · exact hCi ▸ one_pos
    · exact hC' s hj
  · have h1 (j) : δ j * C s j = δ j * c j := by
      obtain rfl | hj := eq_or_ne j i
      · rw [hδ, zero_mul, zero_mul]
      · simp [C, e, hj]
    rw [hW, Finset.sum_congr rfl fun j _ => h1 j, add_sub_cancel_right, hc0]
  · obtain ⟨r, h⟩ := hC s d hd
    exact ⟨r, fun j => congrFun h j⟩

/-- **Four vectors about the origin:** if the sectors between two of four vectors of space meet only
in common rays, then the cone they form may be moved to that on the edges of a tetrahedron about the
origin. -/
theorem exists_isMovable_tetrahedron (hw : IsEmbedded edges w) :
    ∃ w' : Fin 4 → Space, 0 ∈ interior (convexHull ℝ (range w')) ∧
      IsMovable (cone edges fun j => ((0 : ℝ), w j)) (cone edges fun j => ((0 : ℝ), w' j)) := by
  obtain ⟨W, hc, rfl, hW, s, hs⟩ := exists_path_tetrahedron hw
  exact ⟨W s, hs, isMovable_of_path (F := edges) ⟨_, mem_edges 0 0⟩ (E := SpaceTime)
    (w := fun s j => (0, W s j)) (by fun_prop) (fun s => isEmbedded_space (hW s)) 0 s⟩

end InstantonWeb.StandardPosition
