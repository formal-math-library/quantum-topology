/-
The factors of a reflected fan as powers along the level cycle.
-/
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.CycleGeneric
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.FanReflection
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.PunctureCycle

/-!
# The factors of a fan and the potentials

In a fan of `N` triangles with `w` steps of the level `j + 1` to a triangle, the factor by which
a reflection of the centre changes the function at a vertex is a product over the arrows of the
level cycle: each arrow gives the inverse of its quotient to its two ends and the quotient to the
apexes of the small triangles on it.  So the factors are the powers of the quotients given by the
potentials of the cycle.

## Main statements

* `GarsideBaxter.DonaldsonThomas.fanFactor_eq_prod`: the factor by the arrows of one triangle.
* `GarsideBaxter.DonaldsonThomas.IsPunctureFan.prod_fanFactor_eq`: the factors by the arrows of
  the level cycle.
* `GarsideBaxter.DonaldsonThomas.IsPunctureFan.exists_isCycleWeight_prod_fanFactor`: the factors
  as powers given by a potential.
-/

open Cluster Finset Surface

noncomputable section

namespace GarsideBaxter.DonaldsonThomas

variable {K : Type*} [Field K]

/-- The factor as a product over the arrows of its triangle. -/
theorem fanFactor_eq_prod (r : ℕ → K) {j w s a b c : ℕ} (h : a + b + c = j + w + 1) :
    fanFactor r j w s a b c = ∏ l ∈ range w,
      ((if a = j + 1 ∧ b = w - l ∧ c = l then (r (s * w + l) / r (s * w + l + 1))⁻¹ else 1) *
        (if a = j + 1 ∧ b = w - (l + 1) ∧ c = l + 1 then
          (r (s * w + l) / r (s * w + l + 1))⁻¹ else 1) *
        ((if a = j + 2 ∧ b = w - 1 - l ∧ c = l then r (s * w + l) / r (s * w + l + 1) else 1) *
          if a = j ∧ b = w - l ∧ c = l + 1 then r (s * w + l) / r (s * w + l + 1) else 1)) := by
  have single : ∀ (P : ℕ → Prop) [DecidablePred P] (f : ℕ → K) (k : ℕ),
      (∀ l < w, P l → l = k) → ∏ l ∈ range w, (if P l then f l else 1) =
        if k < w ∧ P k then f k else 1 := by
    intro P _ f k hP
    by_cases hk : k < w ∧ P k
    · rw [if_pos hk, prod_eq_single k (fun l hl hne => if_neg fun h => hne
        (hP l (mem_range.1 hl) h)) (fun h => absurd (mem_range.2 hk.1) h), if_pos hk.2]
    · rw [if_neg hk]
      exact prod_eq_one fun l hl => if_neg fun h =>
        hk (hP l (mem_range.1 hl) h ▸ ⟨mem_range.1 hl, h⟩)
  simp only [prod_mul_distrib]
  rw [single _ _ c fun l _ h => by omega, single _ _ (c - 1) fun l _ h => by omega,
    single _ _ c fun l _ h => by omega, single _ _ (c - 1) fun l _ h => by omega, fanFactor]
  by_cases h2 : a = j + 2
  · rw [if_pos h2, if_neg (fun h => by omega), if_neg (fun h => by omega),
      if_pos (show c < w ∧ a = j + 2 ∧ b = w - 1 - c ∧ c = c from ⟨by omega, h2, by omega, rfl⟩),
      if_neg (fun h => by omega), one_mul, one_mul, mul_one]
  rw [if_neg h2, if_neg (fun h : c < w ∧ a = j + 2 ∧ _ => h2 h.2.1), one_mul]
  by_cases h1 : a = j + 1
  · rw [if_pos h1, if_neg (fun h : c - 1 < w ∧ a = j ∧ _ => by omega), mul_one, mul_comm]
    congr 1
    · by_cases hb : b = 0
      · rw [if_pos hb, if_neg (fun h => by omega)]
      · rw [if_neg hb, if_pos ⟨by omega, h1, by omega, rfl⟩, inv_div]
    · by_cases hc : c = 0
      · rw [if_pos hc, if_neg (fun h => by omega)]
      · rw [if_neg hc, if_pos ⟨by omega, h1, by omega, by omega⟩, inv_div,
          show s * w + (c - 1) = s * w + c - 1 by omega, Nat.sub_add_cancel (by omega)]
  rw [if_neg h1, if_neg (fun h : c < w ∧ a = j + 1 ∧ _ => h1 h.2.1),
    if_neg (fun h : c - 1 < w ∧ a = j + 1 ∧ _ => h1 h.2.1), one_mul, one_mul]
  by_cases h0 : a = j ∧ b ≠ 0 ∧ c ≠ 0
  · rw [if_pos h0, if_pos ⟨by omega, h0.1, by omega, by omega⟩,
      show s * w + (c - 1) = s * w + c - 1 by omega, Nat.sub_add_cancel (by omega)]
  · rw [if_neg h0, if_neg fun h => h0 ⟨h.2.1, by omega, by omega⟩]

variable {S F E : Type*} [TopologicalSpace S] {T : IdealTriangulation S F E} {m : ℕ}

open Classical in
/-- A product over the vertices of a face with given weights and a given class. -/
theorem prod_ite_isAtCorner (x : Quot (VertexGlued T.side m)) (q : F × Fin 3) (a b c : ℕ) (f : K) :
    ∏ p : TriangleVertex m, (if Quot.mk _ (q.1, p) = x ∧ faceWeight p q.2 = a ∧
        faceWeight p (q.2 + 1) = b ∧ faceWeight p (q.2 + 2) = c then f else 1) =
      if IsAtCorner x q a b c then f else 1 := by
  by_cases h : IsAtCorner x q a b c
  · obtain ⟨p, ha, hb, hc, hx⟩ := h
    rw [if_pos ⟨p, ha, hb, hc, hx⟩, prod_eq_single p
      (fun r _ hr => if_neg fun ⟨_, ha', hb', hc'⟩ => hr (ext_cornerWeight q.2 (ha'.trans ha.symm)
        (hb'.trans hb.symm) (hc'.trans hc.symm))) (by simp), if_pos ⟨hx, ha, hb, hc⟩]
  · rw [if_neg h]
    exact prod_eq_one fun p _ => if_neg fun ⟨hx, ha, hb, hc⟩ => h ⟨p, ha, hb, hc, hx⟩

namespace IsPunctureFan

variable {corner : ℕ → F × Fin 3} {N j w : ℕ}

open Classical in
/-- The factors of the fan at a vertex, arrow by arrow of the level cycle. -/
theorem prod_fanFactor_eq (hfan : IsPunctureFan T corner N) (hi : 0 < j + 1) (him : j + 1 < m)
    (x : InnerVertex T.side m) (r : ℕ → K) :
    ∏ s ∈ range N, ∏ p : TriangleVertex m, (if x.1 = Quot.mk _ ((corner s).1, p) then
      fanFactor r j (m - (j + 1)) s (faceWeight p (corner s).2) (faceWeight p ((corner s).2 + 1))
        (faceWeight p ((corner s).2 + 2)) else 1) =
    (∏ u ∈ range (N * (m - (j + 1))),
        if x = hfan.levelVertex hi him u then (r u / r (u + 1))⁻¹ else 1) *
      (∏ u ∈ range (N * (m - (j + 1))),
        if x = hfan.levelVertex hi him (u + 1) then (r u / r (u + 1))⁻¹ else 1) *
      ∏ u ∈ range (N * (m - (j + 1))), (r u / r (u + 1)) ^ apexCount corner (j + 1) x.1 u := by
  set w := m - (j + 1) with hwdef
  have hw0 : 0 < w := by omega
  set v := hfan.levelVertex hi him
  have hsplit : ∀ (n : ℕ) (f : ℕ → K),
      ∏ u ∈ range (n * w), f u = ∏ s ∈ range n, ∏ l ∈ range w, f (s * w + l) := by
    intro n f
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.succ_mul, prod_range_add, prod_range_succ, ih]
  rw [← prod_mul_distrib, ← prod_mul_distrib, hsplit]
  refine prod_congr rfl fun s _ => ?_
  have hs : ∀ l < w, (s * w + l) / w = s ∧ (s * w + l) % w = l := fun l hl =>
    (Nat.div_mod_unique hw0).2 ⟨by rw [mul_comm w s, add_comm], hl⟩
  have hsplit_p : ∀ p : TriangleVertex m, (if x.1 = Quot.mk _ ((corner s).1, p) then
      fanFactor r j w s (faceWeight p (corner s).2) (faceWeight p ((corner s).2 + 1))
        (faceWeight p ((corner s).2 + 2)) else 1) = _ := fun p => by
    rw [fanFactor_eq_prod r (show _ + _ + _ = j + w + 1 by
      rw [sum_faceWeight p (corner s).2]; omega)]
  simp only [hsplit_p]
  have pull : ∀ (p : TriangleVertex m) (g : ℕ → K),
      (if x.1 = Quot.mk _ ((corner s).1, p) then ∏ l ∈ range w, g l else 1) =
        ∏ l ∈ range w, if x.1 = Quot.mk _ ((corner s).1, p) then g l else 1 := fun p g => by
    split_ifs <;> simp
  have ite_mul' : ∀ (P : Prop) [Decidable P] (a b : K),
      (if P then a * b else 1) = (if P then a else 1) * if P then b else 1 := fun P _ a b => by
    split_ifs <;> simp
  simp only [pull, ite_mul']
  rw [prod_comm]
  refine prod_congr rfl fun l hl => ?_
  have hl := mem_range.1 hl
  obtain ⟨e1, e2⟩ := hs l hl
  simp only [prod_mul_distrib, ← ite_and, eq_comm (a := x.1), prod_ite_isAtCorner]
  have k₀ : _ ↔ x = v (s * w + l) :=
    (hfan.isAtCorner_iff_eq_levelVertex hi him x.1 (s * w + l)).trans Subtype.ext_iff.symm
  have k₁ : _ ↔ x = v (s * w + l + 1) :=
    (hfan.isAtCorner_iff_eq_levelVertex_succ hi him x.1 (s * w + l)).trans Subtype.ext_iff.symm
  simp only [← hwdef, e1, e2] at k₀ k₁
  rw [if_congr k₀ rfl rfl, if_congr k₁ rfl rfl, apexCount]
  simp only [← hwdef, e1, e2, show j + 1 + 1 = j + 2 from rfl, Nat.add_sub_cancel]
  congr 1
  split_ifs <;> simp [sq]

open Classical in
/-- **The factors of the reflected fan are powers given by a potential of the level cycle.** -/
theorem exists_isCycleWeight_prod_fanFactor [Fintype F] (hfan : IsPunctureFan T corner N)
    (hw : j + w + 1 = m) (hi : 0 < j + 1) (him : j + 1 < m)
    (hexc : ¬(m = 2 ∧ N = 2 ∧
      T.IsMate ((corner 0).1, (corner 0).2 + 1) ((corner 1).1, (corner 1).2 + 1)))
    (x : InnerVertex T.side m) :
    ∃ d : ℕ → ℤ, IsCycleWeight (mTriangulationExchange T m) (hfan.levelVertex hi him)
        (N * (m - (j + 1))) x d ∧
      ∀ (K : Type) [Field K] (r : ℕ → K),
        ∏ u ∈ range (N * (m - (j + 1))),
          (r u / r (u + 1)) ^ d (cycleNext (N * (m - (j + 1))) u) =
        ∏ s ∈ range N, ∏ p : TriangleVertex m,
          if x.1 = Quot.mk _ ((corner s).1, p) then fanFactor r j w s
            (faceWeight p (corner s).2) (faceWeight p ((corner s).2 + 1))
            (faceWeight p ((corner s).2 + 2)) else 1 := by
  obtain rfl : w = m - (j + 1) := by omega
  set w := m - (j + 1) with hwdef
  have hw0 : 0 < w := by omega
  set v := hfan.levelVertex hi him
  have hL : 0 < N * w := Nat.mul_pos (by have := hfan.two_le; omega) hw0
  by_cases hx : ∃ k < N * w, x = v k
  · obtain ⟨k, hk, rfl⟩ := hx
    refine ⟨cycleWeight (N * w) k, hfan.isCycleWeight_levelVertex hi him hk, fun K _ r => ?_⟩
    obtain ⟨p, hp, hpk⟩ : ∃ p < N * w, cycleNext (N * w) p = k := by
      rcases Nat.eq_zero_or_pos k with rfl | h0
      · exact ⟨N * w - 1, by omega, if_pos (by omega)⟩
      · exact ⟨k - 1, by omega, (if_neg (by omega)).trans (by omega)⟩
    rw [prod_fanFactor_eq hfan hi him, prod_zpow_cycleWeight (fun u => r u / r (u + 1)) hp hpk,
      prod_eq_one (s := range (N * w)) (f := fun u => (r u / r (u + 1)) ^
        apexCount corner (j + 1) (v k).1 u) fun u _ => by
        rw [hfan.apexCount_levelVertex hi him, zpow_zero],
      mul_one, mul_inv, mul_comm (r p / r (p + 1))⁻¹]
    have hinj := hfan.injOn_levelVertex hi him
    congr 1
    · rw [prod_eq_single k (fun u hu hne => if_neg fun e => hne (hinj (mem_range.1 hu) hk e.symm))
        (fun h => absurd (mem_range.2 hk) h), if_pos rfl]
    · have hnext : ∀ u < N * w, v (u + 1) = v (cycleNext (N * w) u) := fun u hu => by
        unfold cycleNext
        split_ifs with h
        · rw [h]
          exact (hfan.periodic_levelVertex hi him).eq
        · rfl
      rw [prod_eq_single p (fun u hu hne => if_neg fun e => hne ?_)
        (fun h => absurd (mem_range.2 hp) h),
        if_pos ((congrArg v hpk).symm.trans (hnext p hp).symm)]
      have hu := mem_range.1 hu
      replace e : v k = v (cycleNext (N * w) u) := e.trans (hnext u hu)
      have h : cycleNext (N * w) u = cycleNext (N * w) p :=
        hpk ▸ hinj (cycleNext_lt hu) hk e.symm
      unfold cycleNext at h
      split_ifs at h <;> omega
  · have hoff : ∀ u, x ≠ v u := fun u e => hx ⟨u % (N * w), Nat.mod_lt _ hL, by
      rw [e]; exact (hfan.levelVertex_mod hi him u).symm⟩
    refine ⟨_, hfan.isCycleWeight hi him hoff hexc, fun K _ r => ?_⟩
    rw [prod_fanFactor_eq hfan hi him, prod_eq_one fun u _ => if_neg (hoff u),
      prod_eq_one fun u _ => if_neg (hoff (u + 1)), one_mul, one_mul]
    refine prod_congr rfl fun u hu => congrArg _ ?_
    have hu := mem_range.1 hu
    have hper := hfan.periodic_apexCount (i := j + 1) x.1 him
    unfold cycleNext
    rw [← hwdef]
    split_ifs with h
    · rw [show 0 + N * w - 1 = u by omega]
    · rw [show u + 1 + N * w - 1 = u + N * w by omega]
      exact hper u

end IsPunctureFan

end GarsideBaxter.DonaldsonThomas
