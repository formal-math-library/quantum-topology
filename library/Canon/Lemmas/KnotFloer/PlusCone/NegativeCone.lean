/-
The tower of the surgery cone with a negative step.
-/
import Canon.Lemmas.KnotFloer.PlusCone.PositiveCone

/-!
# The tower of a cone with a negative step

Let the shifts of the copies with consecutive labels be bounded above.  Then the tower lies in odd
degrees at least one below every shift, and not in the degree one below the shift of a label whose
`A⁺` has a cycle that `v` sends to the class of the sphere and `h` to a boundary.

## Main results

* `KnotFloer.PlusCone.coneShift_le_add_one_of_mem_towerDegrees`.
* `KnotFloer.PlusCone.exists_mem_towerDegrees_of_coneShift_le`: there is a tower.
-/

noncomputable section

open Finsupp

namespace KnotFloer.PlusCone

open SurgeryFormula

variable {G : Type*} {C : KnotComplex G} {hC : HasFlipEquivalence C} {s : ℤ → ℤ}
  {b : ℤ → (bComplex C).Chain}

/-- Two copies of `B⁺` next to each other carry homologous classes in the cone. -/
theorem inclB_mem_range_iff_succ (hb : (columnTower C).IsSphereSeq b) {σ : ℤ → ℤ}
    (hσs : ∀ n, σ (n + 1) = σ n + s n) (r n : ℤ) :
    coneInclB C s n (b (r - σ n)) ∈ LinearMap.range (coneDifferential C hC s 1) ↔
      coneInclB C s (n + 1) (b (r - σ (n + 1))) ∈ LinearMap.range (coneDifferential C hC s 1) := by
  obtain ⟨t, ht⟩ := exists_towerLift hb (s n)
  have h1 : coneInclB C s n (b (r - σ n)) +
      coneInclB C s (n + 1) ((horizontalMap C (s n) hC).1 (t (r - σ n))) ∈
        LinearMap.range (coneDifferential C hC s 1) := by
    refine ⟨coneInclA C s n (t (r - σ n)), ?_⟩
    rw [coneDifferential_inclA, ht.map_v,
      show (aComplex C (s n)).differential (t (r - σ n)) = 0 from ht.d_eq _, map_zero, zero_add]
  have h2 := inclB_mem_range (s := s) hC (n + 1) (ht.horizontal hb hC (r - σ n))
  rw [show r - σ n - s n = r - σ (n + 1) by rw [hσs]; ring, map_sub] at h2
  have h3 := sub_mem h1 h2
  rw [show ∀ x y z : ConeBasis C s →₀ ZMod 2, x + y - (y - z) = x + z from
    fun x y z => by abel] at h3
  exact ⟨fun h => by simpa using sub_mem h3 h, fun h => by simpa using sub_mem h3 h⟩

/-- A label whose class is a boundary makes those of all labels boundaries. -/
theorem inclB_mem_range_of_one (hb : (columnTower C).IsSphereSeq b) {σ : ℤ → ℤ}
    (hσs : ∀ n, σ (n + 1) = σ n + s n) (r n₁ : ℤ)
    (h₁ : coneInclB C s n₁ (b (r - σ n₁)) ∈ LinearMap.range (coneDifferential C hC s 1)) (n : ℤ) :
    coneInclB C s n (b (r - σ n)) ∈ LinearMap.range (coneDifferential C hC s 1) := by
  induction n using Int.inductionOn' (b := n₁) with
  | zero => exact h₁
  | succ k _ ih => exact (inclB_mem_range_iff_succ hb hσs r k).1 ih
  | pred k _ ih =>
    refine (inclB_mem_range_iff_succ hb hσs r (k - 1)).2 ?_
    rwa [sub_add_cancel]

/-- In high degree the components in two copies of `A⁺` next to each other are boundaries
together, when the component of the boundary in the copy of `B⁺` between them is one. -/
theorem readA_mem_range_iff_succ (hb : (columnTower C).IsSphereSeq b) {K D : ℤ}
    (hK : IsDegreeBound C K) {f : ConeBasis C s →₀ ZMod 2} (hf : f ∈ coneDeg C s D) {m : ℤ}
    (hcyc : ∀ n, (aTower C (s n)).d (readA C s n f) = 0)
    (hhigh : ∀ n, K + 2 * max 0 (s n) ≤ D - coneShift s 1 n)
    (hrel : readB C s (m + 1) (coneDifferential C hC s 1 f) ∈ LinearMap.range (columnTower C).d) :
    readA C s m f ∈ LinearMap.range (aTower C (s m)).d ↔
      readA C s (m + 1) f ∈ LinearMap.range (aTower C (s (m + 1))).d := by
  choose t ht using fun n => exists_towerLift hb (s n)
  have hdich := fun n => (ht n).span_high hb hK (hhigh n) (readA_mem_deg n hf) (hcyc n)
  replace hrel : (verticalMap C (s (m + 1))).1 (readA C s (m + 1) f) +
      (horizontalMap C (s m) hC).1 (readA C s m f) ∈ LinearMap.range (columnTower C).d := by
    have h := sub_mem hrel (LinearMap.mem_range_self (columnTower C).d (readB C s (m + 1) f))
    rwa [readB_differential, add_assoc, add_sub_cancel_left] at h
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases hdich (m + 1) with h' | ⟨k, hk, h'⟩
    · exact h'
    have hv : (verticalMap C (s (m + 1))).1 (readA C s (m + 1) f) ∈
        LinearMap.range (columnTower C).d := by
      obtain ⟨u, hu⟩ := h
      have := sub_mem hrel (LinearMap.mem_range_self (columnTower C).d
        ((horizontalMap C (s m) hC).1 u))
      rwa [← (isChainMap_horizontal hC).map_d, hu, add_sub_cancel_right] at this
    obtain ⟨u, hu⟩ := h'
    have hv' := sub_mem hv (LinearMap.mem_range_self (columnTower C).d
      ((verticalMap C (s (m + 1))).1 u))
    rw [← isChainMap_vertical.map_d, hu, map_sub, (ht (m + 1)).map_v, sub_sub_cancel] at hv'
    refine absurd hv' (hb.notMem_range k ?_)
    have := hhigh (m + 1)
    have := hK.1
    omega
  · rcases hdich m with h' | ⟨k, hk, h'⟩
    · exact h'
    have hv : (horizontalMap C (s m) hC).1 (readA C s m f) ∈
        LinearMap.range (columnTower C).d := by
      obtain ⟨u, hu⟩ := h
      have := sub_mem hrel (LinearMap.mem_range_self (columnTower C).d
        ((verticalMap C (s (m + 1))).1 u))
      rwa [← isChainMap_vertical.map_d, hu, add_sub_cancel_left] at this
    obtain ⟨u, hu⟩ := h'
    have hv' := sub_mem (sub_mem hv (LinearMap.mem_range_self (columnTower C).d
      ((horizontalMap C (s m) hC).1 u))) ((ht m).horizontal hb hC k)
    rw [← (isChainMap_horizontal hC).map_d, hu, map_sub, sub_sub_cancel, sub_sub_cancel] at hv'
    refine absurd hv' (hb.notMem_range _ ?_)
    have := hhigh m
    have := hK.1
    omega

/-- Where the shifts are at most `G₀`, a degree at least `K + G₀` is high in every copy. -/
theorem add_max_le_sub_coneShift {K D G₀ : ℤ} (hG : ∀ n, coneShift s 1 n ≤ G₀) (hD : K + G₀ ≤ D)
    (n : ℤ) : K + 2 * max 0 (s n) ≤ D - coneShift s 1 n := by
  have h1 := hG n
  have h2 := hG (n + 1)
  rw [coneShift_succ] at h2
  omega

/-- In high enough degree a cycle of the cone has boundaries as components in all the `A⁺`. -/
theorem readA_mem_range_of_cycle (hb : (columnTower C).IsSphereSeq b)
    {K D G₀ : ℤ} (hK : IsDegreeBound C K) (hG : ∀ n, coneShift s 1 n ≤ G₀) (hD : K + G₀ ≤ D)
    {f : ConeBasis C s →₀ ZMod 2} (hf : f ∈ coneDeg C s D)
    (hd : coneDifferential C hC s 1 f = 0) (n : ℤ) :
    readA C s n f ∈ LinearMap.range (aTower C (s n)).d := by
  have hcyc : ∀ n, (aTower C (s n)).d (readA C s n f) = 0 := fun n => by
    rw [← readA_differential hC, hd, map_zero]
  have hiff : ∀ m, readA C s m f ∈ LinearMap.range (aTower C (s m)).d ↔
      readA C s (m + 1) f ∈ LinearMap.range (aTower C (s (m + 1))).d := fun m =>
    readA_mem_range_iff_succ hb hK hf hcyc (add_max_le_sub_coneShift hG hD)
      (by rw [hd, map_zero]; exact zero_mem _)
  obtain ⟨S, hS, -⟩ := exists_labels f
  obtain ⟨n₀, hn₀⟩ := Infinite.exists_notMem_finset S
  induction n using Int.inductionOn' (b := n₀) with
  | zero => rw [(hS n₀ hn₀).1]; exact zero_mem _
  | succ k _ ih => exact (hiff k).1 ih
  | pred k _ ih =>
    refine (hiff (k - 1)).2 ?_
    rwa [sub_add_cancel]

/-- **A cone with a negative step has a tower.**  The class of one copy of `B⁺` in high degree is
no boundary and is carried to the lower ones by `U`. -/
theorem exists_mem_towerDegrees_of_coneShift_le (hcol : HasSphereColumn C) (hC : HasFlipEquivalence C)
    {G₀ : ℤ} (hG : ∀ n, coneShift s 1 n ≤ G₀) :
    ∃ k, k ∈ towerDegrees (ZMod 2) (coneHomologyDegree C hC s 1) := by
  obtain ⟨c, hc⟩ := hcol
  obtain ⟨b, hb, -⟩ := hc.exists_sphereSeq
  obtain ⟨K, hK⟩ := exists_degreeBound C
  set r := max 0 (K + G₀) with hr
  have h0 : coneShift s 1 0 = 0 := by simp [coneShift]
  refine ⟨2 * r - 1, (mem_towerDegrees_cone hC).2 fun N =>
    ⟨coneInclB C s 0 (b (r + N)), inclB_mem_deg 0 (hb.mem_deg _) (by rw [h0]; ring), ?_, ?_⟩⟩
  · rw [coneDifferential_inclB,
      show (bComplex C).differential (b (r + N)) = 0 from hb.d_eq _, map_zero]
  rw [pow_U_inclB, Tower.pow_U_seq hb.U_eq]
  rintro ⟨u₀, hu₀⟩
  set u := u₀.filter (coneGrading C s 1 · = 2 * r) with hu'
  have hudeg : u ∈ coneDeg C s (2 * r) := fun x hx => by
    rw [hu', Finset.mem_coe, support_filter] at hx
    exact (Finset.mem_filter.1 hx).2
  have hu : coneDifferential C hC s 1 u = coneInclB C s 0 (b r) := by
    rw [hu', ← filter_apply (isHomogeneous_coneDifferential hC s), hu₀]
    refine (filter_eq_self_iff (fun x => coneGrading C s 1 x = 2 * r + -1) _).2 fun x hx => ?_
    exact inclB_mem_deg 0 (hb.mem_deg r) (by rw [h0]; ring) (mem_support_iff.2 hx)
  have hcyc : ∀ n, (aTower C (s n)).d (readA C s n u) = 0 := fun n => by
    rw [← readA_differential hC, hu, readA_inclB]
  have hiff : ∀ m, m + 1 ≠ 0 → (readA C s m u ∈ LinearMap.range (aTower C (s m)).d ↔
      readA C s (m + 1) u ∈ LinearMap.range (aTower C (s (m + 1))).d) := fun m hm =>
    readA_mem_range_iff_succ hb hK hudeg hcyc (add_max_le_sub_coneShift hG (by omega))
      (by rw [hu, readB_inclB_ne hm.symm]; exact zero_mem _)
  obtain ⟨S, hS, -⟩ := exists_labels u
  obtain ⟨hi, hhi⟩ := S.bddAbove
  obtain ⟨lo, hlo⟩ := S.bddBelow
  have hout : ∀ n, n < lo ∨ hi < n → readA C s n u ∈ LinearMap.range (aTower C (s n)).d := by
    intro n hn
    rw [(hS n fun h => by
      have := hhi h
      have := hlo h
      omega).1]
    exact zero_mem _
  have hup : ∀ j : ℕ, readA C s (max 0 (hi + 1) - j) u ∈
      LinearMap.range (aTower C (s (max 0 (hi + 1) - j))).d ∨ max 0 (hi + 1) < j := fun j => by
    induction j with
    | zero => exact Or.inl (hout _ (Or.inr (by omega)))
    | succ j ih =>
      rcases lt_or_ge (max 0 (hi + 1)) ((j + 1 : ℕ) : ℤ) with h | h
      · exact Or.inr h
      · refine Or.inl ((hiff _ (by omega)).2 ?_)
        rw [show max 0 (hi + 1) - ((j + 1 : ℕ) : ℤ) + 1 = max 0 (hi + 1) - j by push_cast; ring]
        exact ih.resolve_right (by omega)
  have hdown : ∀ j : ℕ, readA C s (min (-1) (lo - 1) + j) u ∈
      LinearMap.range (aTower C (s (min (-1) (lo - 1) + j))).d ∨
        -1 < min (-1) (lo - 1) + j := fun j => by
    induction j with
    | zero => exact Or.inl (hout _ (Or.inl (by omega)))
    | succ j ih =>
      rcases lt_or_ge (-1) (min (-1) (lo - 1) + ((j + 1 : ℕ) : ℤ)) with h | h
      · exact Or.inr h
      · rw [show min (-1) (lo - 1) + ((j + 1 : ℕ) : ℤ) = min (-1) (lo - 1) + j + 1 by
          push_cast; ring]
        exact Or.inl ((hiff _ (by omega)).1 (ih.resolve_right (by omega)))
  have hA0 := (hup (max 0 (hi + 1)).toNat).resolve_right (by omega)
  rw [show max 0 (hi + 1) - ((max 0 (hi + 1)).toNat : ℤ) = 0 by omega] at hA0
  have hA1 := (hdown (-1 - min (-1) (lo - 1)).toNat).resolve_right (by omega)
  rw [show min (-1) (lo - 1) + ((-1 - min (-1) (lo - 1)).toNat : ℤ) = -1 by omega] at hA1
  refine hb.notMem_range r (le_max_left _ _) ?_
  have h := readB_differential hC (-1) u
  rw [show (-1 : ℤ) + 1 = 0 by norm_num, hu, readB_inclB] at h
  rw [h]
  refine add_mem (add_mem (LinearMap.mem_range_self _ _) ?_) ?_
  · obtain ⟨w, hw⟩ := hA0
    rw [← hw, isChainMap_vertical.map_d]
    exact LinearMap.mem_range_self _ _
  · obtain ⟨w, hw⟩ := hA1
    rw [← hw, (isChainMap_horizontal hC).map_d]
    exact LinearMap.mem_range_self _ _

/-- **The tower of a cone with a negative step.**  If the shifts are bounded above and `k` is a
degree of the tower, then `k + 1` is at least every shift, and is not the shift of a label whose
`A⁺` has a cycle that `v` sends to the class of the sphere and `h` to a boundary. -/
theorem coneShift_le_add_one_of_mem_towerDegrees (hb : (columnTower C).IsSphereSeq b) {G₀ k : ℤ}
    (hG : ∀ n, coneShift s 1 n ≤ G₀) (hk : k ∈ towerDegrees (ZMod 2) (coneHomologyDegree C hC s 1))
    (n₁ : ℤ) :
    coneShift s 1 n₁ ≤ k + 1 ∧
      ∀ z, (aTower C (s n₁)).d z = 0 →
        (verticalMap C (s n₁)).1 z - b 0 ∈ LinearMap.range (columnTower C).d →
        (horizontalMap C (s n₁) hC).1 z ∈ LinearMap.range (columnTower C).d →
        coneShift s 1 n₁ ≠ k + 1 := by
  classical
  obtain ⟨σ, hσ, hσs, -⟩ := exists_halfShift s
  by_contra hcon
  have hkill : ∀ r, k + 1 = 2 * r → ∀ n,
      coneInclB C s n (b (r - σ n)) ∈ LinearMap.range (coneDifferential C hC s 1) := by
    intro r hr
    rcases lt_or_ge (k + 1) (coneShift s 1 n₁) with h | h
    · refine inclB_mem_range_of_one hb hσs r n₁ ?_
      rw [hσ] at h
      rw [hb.eq_zero _ (by omega), map_zero]
      exact zero_mem _
    · simp only [h, true_and, ne_eq, not_forall, not_not] at hcon
      obtain ⟨z, hz, hv, hh, heq⟩ := hcon
      refine inclB_mem_range_of_one hb hσs r n₁ ?_
      rw [hσ] at heq
      rw [show r - σ n₁ = 0 by omega]
      have h1 : coneInclB C s n₁ ((verticalMap C (s n₁)).1 z) +
          coneInclB C s (n₁ + 1) ((horizontalMap C (s n₁) hC).1 z) ∈
            LinearMap.range (coneDifferential C hC s 1) := by
        refine ⟨coneInclA C s n₁ z, ?_⟩
        rw [coneDifferential_inclA, show (aComplex C (s n₁)).differential z = 0 from hz,
          map_zero, zero_add]
      have h2 := sub_mem (sub_mem h1 (inclB_mem_range hC (n₁ + 1) hh))
        (inclB_mem_range hC n₁ hv)
      rwa [add_sub_cancel_right, map_sub, sub_sub_cancel] at h2
  obtain ⟨K, hK⟩ := exists_degreeBound C
  set N := (K + G₀ - k).toNat with hN
  obtain ⟨f, hf, hd, hne⟩ := (mem_towerDegrees_cone hC).1 hk N
  obtain ⟨f', hf', hff', hA⟩ := exists_homologous_readA_eq_zero hC hf
    (readA_mem_range_of_cycle hb hK hG (by omega) hf hd)
  have hd' : coneDifferential C hC s 1 f' = 0 := by
    obtain ⟨u, hu⟩ := hff'
    rw [show f' = f - (f - f') by abel, ← hu, map_sub, hd, coneDifferential_coneDifferential,
      sub_zero]
  refine hne ?_
  have hsub : (coneU C s ^ N) (f - f') ∈ LinearMap.range (coneDifferential C hC s 1) := by
    obtain ⟨u, hu⟩ := hff'
    refine ⟨(coneU C s ^ N) u, ?_⟩
    rw [← hu]
    exact (LinearMap.congr_fun ((commute_coneU_coneDifferential C hC s 1).pow_left N).eq u).symm
  rw [show f = f - f' + f' by abel, map_add]
  refine add_mem hsub ?_
  obtain ⟨S, -, hSf⟩ := exists_labels f'
  rw [hSf, map_sum]
  refine sum_mem fun n _ => ?_
  rw [hA n, map_zero, zero_add, pow_U_inclB]
  have hB : (columnTower C).d (readB C s n f') = 0 := by
    have h := readB_differential hC (n - 1) f'
    rw [hd', map_zero, hA, hA, map_zero, map_zero, add_zero, add_zero, sub_add_cancel] at h
    exact h.symm
  rcases hb.span _ _ (readB_mem_deg n hf') hB with h | ⟨j, hj, h⟩
  · exact inclB_mem_range hC n ((columnTower C).pow_U_mem_range N h)
  · rw [hσ] at hj
    have h' := inclB_mem_range (s := s) hC n ((columnTower C).pow_U_mem_range N h)
    rw [map_sub, map_sub] at h'
    have hkill' := hkill (j - N + σ n) (by omega) n
    rw [show j - N + σ n - σ n = j - N by ring, ← Tower.pow_U_seq hb.U_eq N (j - N),
      sub_add_cancel] at hkill'
    simpa using add_mem h' hkill'

end KnotFloer.PlusCone
