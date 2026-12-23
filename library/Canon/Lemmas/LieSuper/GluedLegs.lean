import Canon.Lemmas.LieSuper.StateSum

/-!
# The weight of a matching in which two neighbouring points are glued

In a matching of the points of a row the last two points are removed and the edges at them are
joined into one edge. If the two points have the labels `i` and `j` of one degree, the weight of the
matching is, up to a factor that does not depend on `i` and `j`, the product of the coefficients of
the two edges, and with the same factor the weight of the glued matching is the coefficient of the
new edge.

## Main results

* `Jacobi.Diagram.exists_edgeWeight_eq_mul`: the two weights with their common factor.
* `Jacobi.Diagram.edgeWeight_circle`: the case in which the two points are matched.
-/

namespace Jacobi

namespace Diagram

open Function

variable {R : Type*} [CommRing R] {ι : Type*} {H : Type*} [Fintype H]

/-- The Koszul sign depends only on the two orders. -/
theorem koszul_congr {s s' t t' : H → ℕ} (hs : ∀ u v, s u < s v ↔ s' u < s' v)
    (ht : ∀ u v, t u < t v ↔ t' u < t' v) (q : H → ZMod 2) : koszul R s t q = koszul R s' t' q := by
  unfold koszul
  simp only [hs, ht]

/-- Two neighbouring points of one degree do not change the Koszul sign. -/
theorem koszul_sum_fin_two {s t : H ⊕ Fin 2 → ℕ} (hs : Injective s) (ht : Injective t)
    (hs' : s (.inr 1) = s (.inr 0) + 1) (ht' : t (.inr 1) = t (.inr 0) + 1)
    {q : H ⊕ Fin 2 → ZMod 2} (hq : q (.inr 0) = q (.inr 1)) :
    koszul R s t q = koszul R (s ∘ .inl) (t ∘ .inl) (q ∘ .inl) := by
  have hs0 (u : H) : s (.inl u) ≠ s (.inr 0) := fun e => by simpa using hs e
  have hs1 (u : H) : s (.inl u) ≠ s (.inr 1) := fun e => by simpa using hs e
  have ht0 (u : H) : t (.inl u) ≠ t (.inr 0) := fun e => by simpa using ht e
  have ht1 (u : H) : t (.inl u) ≠ t (.inr 1) := fun e => by simpa using ht e
  unfold koszul
  simp only [Fintype.prod_sum_type, Fin.prod_univ_two, comp_apply]
  have key (A B : Prop) [Decidable A] [Decidable B] (h : A ↔ B) :
      (if A then (-1 : R) else 1) * (if B then -1 else 1) = 1 := by
    by_cases hA : A
    · simp [hA, h.1 hA]
    · simp [hA, show ¬ B from fun hB => hA (h.2 hB)]
  have h1 (u : H) : (if s (.inl u) < s (.inr 0) ∧ t (.inr 0) < t (.inl u) ∧ q (.inl u) = 1 ∧
        q (.inr 0) = 1 then (-1 : R) else 1) *
      (if s (.inl u) < s (.inr 1) ∧ t (.inr 1) < t (.inl u) ∧ q (.inl u) = 1 ∧
        q (.inr 1) = 1 then -1 else 1) = 1 := by
    refine key _ _ ?_
    have := hs0 u
    have := hs1 u
    have := ht0 u
    have := ht1 u
    rw [hq]
    constructor <;> rintro ⟨a, b, c, d⟩ <;> exact ⟨by omega, by omega, c, d⟩
  have h2 (u : H) : (if s (.inr 0) < s (.inl u) ∧ t (.inl u) < t (.inr 0) ∧ q (.inr 0) = 1 ∧
        q (.inl u) = 1 then (-1 : R) else 1) *
      (if s (.inr 1) < s (.inl u) ∧ t (.inl u) < t (.inr 1) ∧ q (.inr 1) = 1 ∧
        q (.inl u) = 1 then -1 else 1) = 1 := by
    refine key _ _ ?_
    have := hs0 u
    have := hs1 u
    have := ht0 u
    have := ht1 u
    rw [hq]
    constructor <;> rintro ⟨a, b, c, d⟩ <;> exact ⟨by omega, by omega, c, d⟩
  simp_rw [h1, mul_one]
  have h3 : (∏ u : H, if s (.inr 0) < s (.inl u) ∧ t (.inl u) < t (.inr 0) ∧ q (.inr 0) = 1 ∧
        q (.inl u) = 1 then (-1 : R) else 1) *
      (∏ u : H, if s (.inr 1) < s (.inl u) ∧ t (.inl u) < t (.inr 1) ∧ q (.inr 1) = 1 ∧
        q (.inl u) = 1 then (-1 : R) else 1) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun u _ => h2 u
  have h4 : ¬ (s (.inr 0) < s (.inr 1) ∧ t (.inr 1) < t (.inr 0) ∧ q (.inr 0) = 1 ∧
      q (.inr 1) = 1) := by omega
  have h5 : ¬ (s (.inr 1) < s (.inr 0) ∧ t (.inr 0) < t (.inr 1) ∧ q (.inr 1) = 1 ∧
      q (.inr 0) = 1) := by omega
  simp only [h4, h5, lt_irrefl, false_and, if_false, mul_one]
  rw [h3, mul_one]

variable [DecidableEq H] (p : ι → ZMod 2) (Ω : ι → ι → R)

/-- The weight of a labelling by any list of the edges, which are those of a row `s`. -/
theorem edgeWeight_eq_koszul_mul {r s : H → ℕ} (hr : Injective r) (hs : Injective s)
    (π : Equiv.Perm H) (hπ : ∀ x, π (π x) = x) (hπ' : ∀ x, π x ≠ x)
    (hΩ0 : ∀ i j, p i ≠ p j → Ω i j = 0) (hΩ : ∀ i j, Ω j i = ksgn R (p i) (p j) * Ω i j)
    (l : H → ι) :
    edgeWeight p Ω r π l = koszul R (edgeRank s π) r (fun x => p (l x)) *
      ∏ x, if s x < s (π x) then Ω (l x) (l (π x)) else 1 := by
  rw [edgeWeight_reorder hs hr π hπ hπ' p Ω hΩ0 hΩ l, edgeWeight, ← mul_assoc,
    mul_comm (koszul R s r _), koszul_mul (edgeRank_injective hs hπ) hs hr]

/-- The row in which the first end `x` of the new edge, the two glued points and the second end `y`
come first. -/
def gluedRow (r : H → ℕ) (x y : H) : H ⊕ Fin 2 → ℕ
  | .inl u => if u = x then 0 else if u = y then 3 else r u + 4
  | .inr 0 => 2
  | .inr 1 => 1

/-- The row in which the two ends of the new edge come first. -/
def joinedRow (r : H → ℕ) (x y u : H) : ℕ := if u = x then 0 else if u = y then 1 else r u + 4

omit [Fintype H] in
theorem gluedRow_injective {r : H → ℕ} (hr : Injective r) (x y : H) :
    Injective (gluedRow r x y) := by
  rintro (u | i) (v | j) h
  · simp only [gluedRow] at h
    split_ifs at h <;> first | omega | grind
  · fin_cases j <;> simp only [gluedRow] at h <;> split_ifs at h <;> omega
  · fin_cases i <;> simp only [gluedRow] at h <;> split_ifs at h <;> omega
  · fin_cases i <;> fin_cases j <;> simp [gluedRow] at h ⊢

omit [Fintype H] in
theorem joinedRow_injective {r : H → ℕ} (hr : Injective r) (x y : H) :
    Injective (joinedRow r x y) := by
  intro u v h
  simp only [joinedRow] at h
  split_ifs at h <;> first | omega | grind

section Glued

variable {π : Equiv.Perm (H ⊕ Fin 2)} {π' : Equiv.Perm H} {x y : H}
  (hπ : ∀ z, π (π z) = z) (hπ' : ∀ u, π' (π' u) = u) (h0 : π (.inr 0) = .inl x)
  (h1 : π (.inr 1) = .inl y) (hxy : π' x = y)
  (h : ∀ u, u ≠ x → u ≠ y → π (.inl u) = .inl (π' u))

include hπ' hxy in
omit [Fintype H] [DecidableEq H] in
theorem pair_ne_ends {u : H} (hx : u ≠ x) (hy : u ≠ y) : π' u ≠ x ∧ π' u ≠ y :=
  ⟨fun e => hy (by rw [← hπ' u, e, hxy]), fun e => hx (π'.injective (e.trans hxy.symm))⟩

include hπ' hxy in
omit [Fintype H] in
theorem edgeRank_joinedRow (hne : x ≠ y) (r : H → ℕ) :
    edgeRank (joinedRow r x y) π' x = 0 ∧ edgeRank (joinedRow r x y) π' y = 1 ∧
      ∀ u, u ≠ x → u ≠ y → 8 ≤ edgeRank (joinedRow r x y) π' u := by
  have hyx : π' y = x := by rw [← hxy, hπ']
  refine ⟨by simp [edgeRank, joinedRow, hxy, hne.symm],
    by simp [edgeRank, joinedRow, hyx, hne.symm], fun u hu hv => ?_⟩
  obtain ⟨a, b⟩ := pair_ne_ends hπ' hxy hu hv
  simp only [edgeRank, joinedRow, hu, hv, a, b, if_false]
  split_ifs <;> omega

include hπ hπ' h0 h1 hxy h in
omit [Fintype H] in
theorem edgeRank_gluedRow (hne : x ≠ y) (r : H → ℕ) :
    edgeRank (gluedRow r x y) π (.inr 0) = 1 ∧ edgeRank (gluedRow r x y) π (.inr 1) = 2 ∧
      ∀ u, edgeRank (gluedRow r x y) π (.inl u) =
        if u = y then 3 else edgeRank (joinedRow r x y) π' u := by
  have hx0 : π (.inl x) = .inr 0 := by rw [← h0, hπ]
  have hy1 : π (.inl y) = .inr 1 := by rw [← h1, hπ]
  refine ⟨by simp [edgeRank, gluedRow, h0], by simp [edgeRank, gluedRow, h1, hne.symm],
    fun u => ?_⟩
  by_cases hu : u = x
  · subst hu
    rw [if_neg hne, (edgeRank_joinedRow hπ' hxy hne r).1]
    simp [edgeRank, gluedRow, hx0]
  by_cases hv : u = y
  · subst hv
    simp [edgeRank, gluedRow, hy1, hu]
  obtain ⟨a, b⟩ := pair_ne_ends hπ' hxy hu hv
  simp [edgeRank, gluedRow, joinedRow, h u hu hv, hu, hv, a, b]

include hπ hπ' h0 h1 hxy h in
/-- **The weight of a glued matching.** If the last two points have the labels `i` and `j` of one
degree, the weight of the matching is `C` times the product of the coefficients `Ω (l x) i` and
`Ω j (l y)` of their edges, and the weight of the glued matching is `C` times the coefficient
`Ω (l x) (l y)` of the new edge. -/
theorem exists_edgeWeight_eq_mul {r : H → ℕ} (hr : Injective r) {N : ℕ} (hN : ∀ u, r u < N)
    (hne : ∀ z, π z ≠ z) (hne' : ∀ u, π' u ≠ u) (hΩ0 : ∀ i j, p i ≠ p j → Ω i j = 0)
    (hΩ : ∀ i j, Ω j i = ksgn R (p i) (p j) * Ω i j) (l : H → ι) :
    ∃ C : R, (∀ i j, p i = p j →
      edgeWeight p Ω (Sum.elim r fun i : Fin 2 => N + (i : ℕ)) π (Sum.elim l ![i, j]) =
        C * (Ω (l x) i * Ω j (l y))) ∧
      edgeWeight p Ω r π' l = C * Ω (l x) (l y) := by
  have hxy' : x ≠ y := fun e => hne' x (hxy.trans e.symm)
  have hyx : π' y = x := by rw [← hxy, hπ']
  have hx0 : π (.inl x) = .inr 0 := by rw [← h0, hπ]
  have hy1 : π (.inl y) = .inr 1 := by rw [← h1, hπ]
  have hr2 : Injective (Sum.elim r fun i : Fin 2 => N + (i : ℕ)) := by
    refine hr.sumElim (fun i j e => Fin.ext (by simpa using e)) fun u i e => ?_
    have := hN u
    omega
  obtain ⟨g0, g1, g2⟩ := edgeRank_gluedRow hπ hπ' h0 h1 hxy h hxy' r
  obtain ⟨j0, j1, j2⟩ := edgeRank_joinedRow hπ' hxy hxy' r
  refine ⟨koszul R (edgeRank (joinedRow r x y) π') r (fun u => p (l u)) *
    ∏ u ∈ (Finset.univ.erase x).erase y, if joinedRow r x y u < joinedRow r x y (π' u) then
      Ω (l u) (l (π' u)) else 1, fun i j hij => ?_, ?_⟩
  · rw [edgeWeight_eq_koszul_mul p Ω hr2 (gluedRow_injective hr x y) π hπ hne hΩ0 hΩ,
      koszul_sum_fin_two (edgeRank_injective (gluedRow_injective hr x y) hπ) hr2 (by rw [g0, g1])
        (by simp) (by simpa using hij)]
    have e : koszul R (edgeRank (gluedRow r x y) π ∘ .inl)
        ((Sum.elim r fun i : Fin 2 => N + (i : ℕ)) ∘ .inl)
        ((fun z => p (Sum.elim l ![i, j] z)) ∘ .inl) =
        koszul R (edgeRank (joinedRow r x y) π') r fun u => p (l u) := by
      refine koszul_congr (fun u v => ?_) (fun u v => Iff.rfl) _
      have key (w : H) (hw : w ≠ y) : edgeRank (joinedRow r x y) π' w = 0 ∨
          8 ≤ edgeRank (joinedRow r x y) π' w := by
        by_cases e : w = x
        · exact Or.inl (by rw [e, j0])
        · exact Or.inr (j2 w e hw)
      simp only [comp_apply, g2]
      by_cases hu : u = y <;> by_cases hv : v = y
      · simp [hu, hv]
      · rw [if_pos hu, if_neg hv, hu, j1]
        have := key v hv
        omega
      · rw [if_neg hu, if_pos hv, hv, j1]
        have := key u hu
        omega
      · rw [if_neg hu, if_neg hv]
    rw [e, mul_assoc]
    congr 1
    rw [Fintype.prod_sum_type, ← Finset.mul_prod_erase _ _ (Finset.mem_univ x),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hxy'.symm, Finset.mem_univ y⟩),
      Fin.prod_univ_two]
    have e' : ∏ u ∈ (Finset.univ.erase x).erase y,
        (if gluedRow r x y (.inl u) < gluedRow r x y (π (.inl u)) then
          Ω (Sum.elim l ![i, j] (.inl u)) (Sum.elim l ![i, j] (π (.inl u))) else 1) =
        ∏ u ∈ (Finset.univ.erase x).erase y,
          if joinedRow r x y u < joinedRow r x y (π' u) then Ω (l u) (l (π' u)) else 1 := by
      refine Finset.prod_congr rfl fun u hu => ?_
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hu
      obtain ⟨a, b⟩ := pair_ne_ends hπ' hxy hu.2 hu.1
      simp [gluedRow, joinedRow, h u hu.2 hu.1, hu.1, hu.2, a, b]
    rw [e']
    simp [gluedRow, h0, h1, hx0, hy1, hxy'.symm]
    ring
  · rw [edgeWeight_eq_koszul_mul p Ω hr (joinedRow_injective hr x y) π' hπ' hne' hΩ0 hΩ, mul_assoc]
    congr 1
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ x),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hxy'.symm, Finset.mem_univ y⟩)]
    simp [joinedRow, hxy, hyx, hxy'.symm, mul_comm]

end Glued

omit [DecidableEq H] in
/-- The weight of a matching in which the last two points are matched. -/
theorem edgeWeight_circle {π : Equiv.Perm (H ⊕ Fin 2)} {π' : Equiv.Perm H}
    (hπ : ∀ z, π (π z) = z) (h0 : π (.inr 0) = .inr 1) (h : ∀ u, π (.inl u) = .inl (π' u))
    {r : H → ℕ} (hr : Injective r) {N : ℕ} (hN : ∀ u, r u < N)
    (hΩ0 : ∀ i j, p i ≠ p j → Ω i j = 0) (l : H → ι) (i j : ι) :
    edgeWeight p Ω (Sum.elim r fun i : Fin 2 => N + (i : ℕ)) π (Sum.elim l ![i, j]) =
      edgeWeight p Ω r π' l * Ω i j := by
  have h1 : π (.inr 1) = .inr 0 := by rw [← h0, hπ]
  have hr2 : Injective (Sum.elim r fun i : Fin 2 => N + (i : ℕ)) := by
    refine hr.sumElim (fun i j e => Fin.ext (by simpa using e)) fun u i e => ?_
    have := hN u
    omega
  unfold edgeWeight
  rw [Fintype.prod_sum_type, Fin.prod_univ_two]
  simp only [h0, h1, h, Sum.elim_inl, Sum.elim_inr]
  by_cases hij : p i = p j
  · rw [koszul_sum_fin_two (edgeRank_injective hr2 hπ) hr2 (by simp [edgeRank, h0, h1]) (by simp)
      (by simpa using hij)]
    have e : edgeRank (Sum.elim r fun i : Fin 2 => N + (i : ℕ)) π ∘ .inl = edgeRank r π' :=
      funext fun u => by simp [edgeRank, h]
    rw [e]
    simp [mul_assoc]
    rfl
  · simp [hΩ0 i j hij]

end Diagram

end Jacobi
