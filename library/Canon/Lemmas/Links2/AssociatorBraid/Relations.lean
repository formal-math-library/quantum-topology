/-
The elements that a Drinfeld associator assigns to the crossings satisfy the relations of the braid
group.
-/
import Canon.Lemmas.StrandChord.BraidRep
import Canon.Published2.AssociatorBraid.Crossing

/-!
# The braid relations of the crossings

The values of a Drinfeld associator at the sums of the chords between sets of strands satisfy the
pentagon and the hexagon relation.  It follows that the elements `crossing hΦ n i` satisfy the
relations of the braid group (`crossing_comm`, `crossing_braid`).
-/

namespace Published2.AssociatorBraid

open ChordDiagram ChordDiagram.HorizontalAlgebra

section Crossings

open SemidirectProduct StrandChord Braid.BraidGroup

variable {k : Type*} [CommRing k] {n : ℕ}

variable [Algebra ℚ k] {Φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))}

/-- Permuting the strands permutes the arguments of a value of an associator. -/
theorem relabelUnits_value {μ : k} (hΦ : Associator.IsDrinfeldAssociator μ Φ)
    (π : Equiv.Perm (Fin n)) {a b a' b' : gradedPart k n 1}
    (ha : permute k π (a : HorizontalAlgebra k n) = a')
    (hb : permute k π (b : HorizontalAlgebra k n) = b') :
    relabelUnits k n π (value hΦ a b) = value hΦ a' b' :=
  Units.ext (map_permute_value hΦ π ha hb)

/-- Permuting the strands of the exponential of a combination of chords. -/
theorem relabelUnits_expHalf (π : Equiv.Perm (Fin n)) {a a' : gradedPart k n 1}
    (ha : permute k π (a : HorizontalAlgebra k n) = a') :
    relabelUnits k n π (expHalf a) = expHalf a' :=
  Units.ext (map_permute_expHalf π ha)

/-- The element of the crossing of the first two strands is `exp(t / 2)`, for the chord `t` between
them, with their transposition. -/
theorem crossing_first (hΦ : Associator.IsDrinfeldAssociator (1 : k) Φ) (n : ℕ) :
    crossing hΦ (n + 2) ⟨0, by omega⟩ = ⟨expHalf (chordSum k {0} {1}), Equiv.swap 0 1⟩ := by
  refine SemidirectProduct.ext ?_ rfl
  have h : value hΦ (chordSum k (Finset.Iio (0 : Fin (n + 2))) {0}) (chordSum k {0} {1}) = 1 := by
    rw [show Finset.Iio (0 : Fin (n + 2)) = ∅ by ext; simp, chordSum, Finset.sum_empty,
      value_zero_left]
  rw [crossing, associatorUnit_cab hΦ (by simp) (by simp), blockBraiding_pair (by simp) (by simp)]
  change (value hΦ (chordSum k (Finset.Iio (0 : Fin (n + 2))) {0}) (chordSum k {0} {1}))⁻¹ *
    expHalf (chordSum k {(0 : Fin (n + 2))} {1}) * relabelUnits k (n + 2) _ (value hΦ
      (chordSum k (Finset.Iio (0 : Fin (n + 2))) {0}) (chordSum k {0} {1})) = _
  rw [h, map_one, inv_one, one_mul, mul_one]

/-- The value of a crossing is a conjugate: with `Φ_i` the value of the associator at the sum of the
chords from the strands before `i` to `i` and the chord `t` between `i` and `i + 1`, it is
`Φ_i⁻¹ (exp(t / 2) s_i) Φ_i`. -/
theorem crossing_eq (hΦ : Associator.IsDrinfeldAssociator (1 : k) Φ) (i : Fin (n - 1))
    (h0 : i.val < n) (h1 : i.val + 1 < n) :
    crossing hΦ n i =
      (inl (value hΦ (chordSum k (Finset.Iio ⟨i.val, h0⟩) {⟨i.val, h0⟩})
          (chordSum k {⟨i.val, h0⟩} {⟨i.val + 1, h1⟩})))⁻¹ *
        (inl (expHalf (chordSum k {⟨i.val, h0⟩} {⟨i.val + 1, h1⟩})) * inr (adjSwap n i)) *
        inl (value hΦ (chordSum k (Finset.Iio ⟨i.val, h0⟩) {⟨i.val, h0⟩})
          (chordSum k {⟨i.val, h0⟩} {⟨i.val + 1, h1⟩})) := by
  rw [mul_assoc, mul_assoc, inr_mul_inl, ← mul_assoc, ← mul_assoc, ← map_inv, ← map_mul,
    ← map_mul, ← mk_eq_inl_mul_inr, crossing, blockBraiding_pair h0 h1,
    associatorUnit_cab hΦ h0 h1]

/-- The braid relation for the elements that an associator assigns to the exchanges of the sets `B`
and `C` and of the sets `C` and `D` among four pairwise disjoint sets of strands. -/
theorem braid_of_blocks (hΦ : Associator.IsDrinfeldAssociator (1 : k) Φ)
    {A B C D : Finset (Fin n)} (hAB : Disjoint A B) (hAC : Disjoint A C) (hAD : Disjoint A D)
    (hBC : Disjoint B C) (hBD : Disjoint B D) (hCD : Disjoint C D) {s t : Equiv.Perm (Fin n)}
    (sA : A.map s.toEmbedding = A) (sB : B.map s.toEmbedding = C) (sC : C.map s.toEmbedding = B)
    (sD : D.map s.toEmbedding = D) (tA : A.map t.toEmbedding = A) (tB : B.map t.toEmbedding = B)
    (tC : C.map t.toEmbedding = D) (tD : D.map t.toEmbedding = C) (hst : t * s * t = s * t * s)
    {a b x y : (GradedCompletion (gradedPart k n))ˣ ⋊[relabelUnits k n] Equiv.Perm (Fin n)}
    (ha : a = inl (value hΦ (chordSum k A B) (chordSum k B C)))
    (hb : b = inl (value hΦ (chordSum k (A ∪ B) C) (chordSum k C D)))
    (hx : x = inl (expHalf (chordSum k B C)) * inr s)
    (hy : y = inl (expHalf (chordSum k C D)) * inr t) :
    (a⁻¹ * x * a) * (b⁻¹ * y * b) * (a⁻¹ * x * a) =
      (b⁻¹ * y * b) * (a⁻¹ * x * a) * (b⁻¹ * y * b) := by
  have sBC : (B ∪ C).map s.toEmbedding = B ∪ C := by
    rw [Finset.map_union, sB, sC, Finset.union_comm]
  have tCD : (C ∪ D).map t.toEmbedding = C ∪ D := by
    rw [Finset.map_union, tC, tD, Finset.union_comm]
  have hts : ∀ E : Finset (Fin n), E.map (t * s).toEmbedding =
      (E.map s.toEmbedding).map t.toEmbedding := fun E => by
    rw [Finset.map_map]
    rfl
  have uB : B.map (t * s).toEmbedding = D := by rw [hts, sB, tC]
  have uC : C.map (t * s).toEmbedding = B := by rw [hts, sC, tB]
  have uD : D.map (t * s).toEmbedding = C := by rw [hts, sD, tD]
  have uCD : (C ∪ D).map (t * s).toEmbedding = B ∪ C := by rw [Finset.map_union, uC, uD]
  refine braid_of_pentagon_hexagon
    (w₁ := inl (value hΦ (chordSum k A (B ∪ C)) (chordSum k (B ∪ C) D)))
    (w₂ := inl (value hΦ (chordSum k A B) (chordSum k B (C ∪ D))))
    (u := inl (value hΦ (chordSum k B C) (chordSum k C D)))
    (c := inr (t * s) * inl (expHalf (chordSum k B (C ∪ D)))) ?_ ?_ ?_ ?_ ?_
  · -- the pentagon relation
    rw [ha, hb, ← map_mul, ← map_mul, ← map_mul, value_pentagon hΦ hAB hAC hAD hBC hBD hCD]
  · -- the associator with `B` and `C` put together commutes with their exchange
    rw [hx]
    refine commute_inl_mul_inr (commute_value_expHalf hΦ ?_ ?_)
      (relabelUnits_value hΦ s (permute_chordSum s sA sBC) (permute_chordSum s sBC sD))
    · rw [chordSum_comm A]
      exact (commute_chordSum_of_subset Finset.subset_union_left Finset.subset_union_right
        (Finset.disjoint_union_left.mpr ⟨hAB.symm, hAC.symm⟩)).symm
    · exact (commute_chordSum_of_subset Finset.subset_union_left Finset.subset_union_right
        (Finset.disjoint_union_left.mpr ⟨hBD, hCD⟩)).symm
  · -- the associator with `C` and `D` put together commutes with their exchange
    rw [hy]
    refine commute_inl_mul_inr (commute_value_expHalf hΦ ?_ ?_)
      (relabelUnits_value hΦ t (permute_chordSum t tA tB) (permute_chordSum t tB tCD))
    · exact commute_chordSum_of_disjoint hAC hAD hBC hBD
    · rw [chordSum_comm B]
      exact (commute_chordSum_of_subset Finset.subset_union_left Finset.subset_union_right
        (Finset.disjoint_union_left.mpr ⟨hBC.symm, hBD.symm⟩)).symm
  · -- the hexagon relation
    have e1 := relabelUnits_value hΦ t (permute_chordSum (k := k) t tB tC)
      (permute_chordSum (k := k) t tC tD)
    have e2 := relabelUnits_expHalf t (permute_chordSum (k := k) t tB tC)
    have e3 := relabelUnits_expHalf (t * s) (permute_chordSum (k := k) (t * s) uB uCD)
    have e4 := relabelUnits_value hΦ (t * s) (permute_chordSum (k := k) (t * s) uB uC)
      (permute_chordSum (k := k) (t * s) uC uD)
    rw [chordSum_comm D C] at e1
    rw [chordSum_comm D (B ∪ C)] at e3
    rw [chordSum_comm D B] at e4
    rw [hx, hy, ← map_inv]
    calc inl (value hΦ (chordSum k B C) (chordSum k C D))⁻¹ *
            (inl (expHalf (chordSum k C D)) * inr t) *
            inl (value hΦ (chordSum k B C) (chordSum k C D)) *
            (inl (expHalf (chordSum k B C)) * inr s)
        = inl (value hΦ (chordSum k B C) (chordSum k C D))⁻¹ *
            inl (expHalf (chordSum k C D)) *
            (inr t * inl (value hΦ (chordSum k B C) (chordSum k C D))) *
            inl (expHalf (chordSum k B C)) * inr s := by simp only [mul_assoc]
      _ = inl (value hΦ (chordSum k B C) (chordSum k C D))⁻¹ *
            inl (expHalf (chordSum k C D)) *
            inl (value hΦ (chordSum k B D) (chordSum k C D)) *
            (inr t * inl (expHalf (chordSum k B C))) * inr s := by
          rw [inr_mul_inl t (value hΦ _ _), e1]
          simp only [mul_assoc]
      _ = inl ((value hΦ (chordSum k B C) (chordSum k C D))⁻¹ *
            (expHalf (chordSum k C D) * value hΦ (chordSum k B D) (chordSum k C D) *
            expHalf (chordSum k B D))) * inr (t * s) := by
          rw [inr_mul_inl t (expHalf _), e2]
          simp only [map_mul, mul_assoc]
      _ = inl (expHalf (chordSum k (B ∪ C) D) * value hΦ (chordSum k B D) (chordSum k B C)) *
            inr (t * s) := by
          rw [← value_hexagon hΦ hBC hBD hCD, mul_assoc (value hΦ _ _), inv_mul_cancel_left]
      _ = inr (t * s) * inl (expHalf (chordSum k B (C ∪ D))) *
            inl (value hΦ (chordSum k B C) (chordSum k C D)) := by
          rw [inr_mul_inl, e3, mul_assoc, inr_mul_inl, e4, map_mul, mul_assoc]
  · -- the exchange of `B` with `C` and `D` put together
    have e1 := relabelUnits_expHalf (t * s) (permute_chordSum (k := k) (t * s) uB uCD)
    have e2 := relabelUnits_expHalf (t * s) (permute_chordSum (k := k) (t * s) uC uD)
    have e3 := relabelUnits_expHalf s (permute_chordSum (k := k) s sD sBC)
    have hc : Commute (expHalf (chordSum k D (B ∪ C))) (expHalf (chordSum k B C)) := by
      rw [chordSum_comm D]
      exact (commute_expHalf_expHalf (commute_chordSum_of_subset Finset.subset_union_left
        Finset.subset_union_right (Finset.disjoint_union_left.mpr ⟨hBD, hCD⟩))).symm
    rw [hx, hy]
    calc inr (t * s) * inl (expHalf (chordSum k B (C ∪ D))) *
            (inl (expHalf (chordSum k C D)) * inr t)
        = inl (expHalf (chordSum k D (B ∪ C)) * expHalf (chordSum k B C)) *
            inr (t * s * t) := by
          rw [inr_mul_inl, e1, mul_assoc, ← mul_assoc (inr (t * s)), inr_mul_inl, e2]
          simp only [map_mul, mul_assoc]
      _ = inl (expHalf (chordSum k B C)) * (inl (expHalf (chordSum k D (B ∪ C))) *
            inr (s * (t * s))) := by
          rw [hc.eq, hst, map_mul, mul_assoc, mul_assoc s]
      _ = inl (expHalf (chordSum k B C)) * inr s *
            (inr (t * s) * inl (expHalf (chordSum k B (C ∪ D)))) := by
          rw [inr_mul_inl, e1, mul_assoc, ← mul_assoc (inr s), inr_mul_inl, e3, mul_assoc (inl _),
            ← map_mul]

/-- The image of a set of strands under the transposition of two neighbouring strands that both
lie in the set or both do not. -/
theorem map_adjSwap_of_iff (i : Fin (n - 1)) {E : Finset (Fin n)}
    (h : (⟨i.val, by omega⟩ : Fin n) ∈ E ↔ (⟨i.val + 1, by omega⟩ : Fin n) ∈ E) :
    E.map (adjSwap n i).toEmbedding = E := by
  refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) (Finset.card_map _).ge
  obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
  rw [Equiv.coe_toEmbedding, adjSwap, Equiv.swap_apply_def]
  split_ifs with h1 h2
  · exact h.mp (h1 ▸ hy)
  · exact h.mpr (h2 ▸ hy)
  · exact hy

/-- The values of two neighbouring crossings satisfy the braid relation. -/
theorem crossing_braid (hΦ : Associator.IsDrinfeldAssociator (1 : k) Φ) (i j : Fin (n - 1))
    (hij : i.val + 1 = j.val) :
    crossing hΦ n i * crossing hΦ n j * crossing hΦ n i =
      crossing hΦ n j * crossing hΦ n i * crossing hΦ n j := by
  have h0 : i.val < n := by omega
  have h1 : i.val + 1 < n := by omega
  have h2 : j.val + 1 < n := by omega
  have hj : (⟨j.val, by omega⟩ : Fin n) = ⟨i.val + 1, h1⟩ := Fin.ext hij.symm
  have hA : Finset.Iio (⟨i.val + 1, h1⟩ : Fin n) =
      Finset.Iio ⟨i.val, h0⟩ ∪ {⟨i.val, h0⟩} := by
    ext a
    simp only [Finset.mem_Iio, Finset.mem_union, Finset.mem_singleton, Fin.lt_def, Fin.ext_iff]
    omega
  have h01 : (⟨i.val, h0⟩ : Fin n) ≠ ⟨i.val + 1, h1⟩ := fun h => by
    simp at h
  have h02 : (⟨i.val, h0⟩ : Fin n) ≠ ⟨j.val + 1, h2⟩ := fun h => by
    have := congrArg Fin.val h
    dsimp only at this
    omega
  have h12 : (⟨i.val + 1, h1⟩ : Fin n) ≠ ⟨j.val + 1, h2⟩ := fun h => by
    have := congrArg Fin.val h
    dsimp only at this
    omega
  rw [crossing_eq hΦ i h0 h1, crossing_eq hΦ j (by omega) h2]
  refine braid_of_blocks hΦ (A := Finset.Iio ⟨i.val, h0⟩)
    (B := {⟨i.val, h0⟩}) (C := {⟨i.val + 1, h1⟩}) (D := {⟨j.val + 1, h2⟩})
    (by simp) (by simp) (by simp; omega) (Finset.disjoint_singleton.mpr h01)
    (Finset.disjoint_singleton.mpr h02) (Finset.disjoint_singleton.mpr h12)
    (map_adjSwap_of_iff i (by simp))
    (by rw [Finset.map_singleton, Equiv.coe_toEmbedding, adjSwap, Equiv.swap_apply_left])
    (by rw [Finset.map_singleton, Equiv.coe_toEmbedding, adjSwap, Equiv.swap_apply_right])
    (map_adjSwap_of_iff i (by simp [h02, h12]))
    (map_adjSwap_of_iff j (by simp [← hij]; omega))
    (map_adjSwap_of_iff j (by simp [← hij]; omega))
    (by rw [Finset.map_singleton, ← hj, Equiv.coe_toEmbedding, adjSwap, Equiv.swap_apply_left])
    (by rw [Finset.map_singleton, ← hj, Equiv.coe_toEmbedding, adjSwap, Equiv.swap_apply_right])
    (adjSwap_braid n i j hij).symm ?_ ?_ ?_ ?_
  · rfl
  · rw [hj, hA]
  · rfl
  · rw [hj]

/-- The values of two crossings without a common strand commute. -/
theorem crossing_comm (hΦ : Associator.IsDrinfeldAssociator (1 : k) Φ) (i j : Fin (n - 1))
    (hij : i.val + 2 ≤ j.val) :
    crossing hΦ n i * crossing hΦ n j = crossing hΦ n j * crossing hΦ n i := by
  have h0 : i.val < n := by omega
  have h1 : i.val + 1 < n := by omega
  have h2 : j.val < n := by omega
  have h3 : j.val + 1 < n := by omega
  obtain ⟨A, hA⟩ : ∃ A : Finset (Fin n), A = Finset.Iio ⟨i.val, h0⟩ := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Finset (Fin n), B = {⟨i.val, h0⟩} := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : Finset (Fin n), C = {⟨i.val + 1, h1⟩} := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : Finset (Fin n), E = Finset.Iio ⟨j.val, h2⟩ := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : Finset (Fin n), F = {⟨j.val, h2⟩} := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : Finset (Fin n), G = {⟨j.val + 1, h3⟩} := ⟨_, rfl⟩
  have hAE : A ⊆ E := fun x hx => by
    simp only [hA, hE, Finset.mem_Iio, Fin.lt_def] at hx ⊢
    omega
  have hBE : B ⊆ E := by simp [hB, hE]; omega
  have hCE : C ⊆ E := by simp [hC, hE]; omega
  have hEF : Disjoint E F := by simp [hE, hF]
  have hEG : Disjoint E G := by simp [hE, hG]
  have sE : E.map (adjSwap n i).toEmbedding = E := map_adjSwap_of_iff i (by simp [hE]; omega)
  have sF : F.map (adjSwap n i).toEmbedding = F := map_adjSwap_of_iff i (by simp [hF]; omega)
  have sG : G.map (adjSwap n i).toEmbedding = G := map_adjSwap_of_iff i (by simp [hG]; omega)
  have tA : A.map (adjSwap n j).toEmbedding = A := map_adjSwap_of_iff j (by simp [hA]; omega)
  have tB : B.map (adjSwap n j).toEmbedding = B := map_adjSwap_of_iff j (by simp [hB]; omega)
  have tC : C.map (adjSwap n j).toEmbedding = C := map_adjSwap_of_iff j (by simp [hC]; omega)
  have hAB := commute_chordSum_of_subset (k := k) hAE hBE hEF
  have hBC := commute_chordSum_of_subset (k := k) hBE hCE hEF
  have hAB' := commute_chordSum_of_disjoint (k := k) (hEF.mono_left hAE) (hEG.mono_left hAE)
    (hEF.mono_left hBE) (hEG.mono_left hBE)
  have hBC' := commute_chordSum_of_disjoint (k := k) (hEF.mono_left hBE) (hEG.mono_left hBE)
    (hEF.mono_left hCE) (hEG.mono_left hCE)
  rw [crossing_eq hΦ i h0 h1, crossing_eq hΦ j h2 h3, ← hA, ← hB, ← hC, ← hE, ← hF, ← hG]
  have hXX' : Commute (inl (φ := relabelUnits k n) (value hΦ (chordSum k A B) (chordSum k B C)))
      (inl (value hΦ (chordSum k E F) (chordSum k F G))) :=
    (commute_value_value hΦ hAB hAB' hBC hBC').map inl
  have hXY' : Commute (inl (φ := relabelUnits k n) (value hΦ (chordSum k A B) (chordSum k B C)))
      (inl (expHalf (chordSum k F G)) * inr (adjSwap n j)) :=
    commute_inl_mul_inr (commute_value_expHalf hΦ hAB' hBC')
      (relabelUnits_value hΦ _ (permute_chordSum _ tA tB) (permute_chordSum _ tB tC))
  have hYX' : Commute (inl (φ := relabelUnits k n) (expHalf (chordSum k B C)) * inr (adjSwap n i))
      (inl (value hΦ (chordSum k E F) (chordSum k F G))) :=
    (commute_inl_mul_inr (commute_value_expHalf hΦ hBC.symm hBC'.symm)
      (relabelUnits_value hΦ _ (permute_chordSum _ sE sF) (permute_chordSum _ sF sG))).symm
  have hYY' : Commute (inl (φ := relabelUnits k n) (expHalf (chordSum k B C)) * inr (adjSwap n i))
      (inl (expHalf (chordSum k F G)) * inr (adjSwap n j)) := by
    apply SemidirectProduct.ext
    · simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right,
        SemidirectProduct.left_inl, SemidirectProduct.right_inl, SemidirectProduct.left_inr,
        SemidirectProduct.right_inr, map_one, one_mul, mul_one]
      rw [relabelUnits_expHalf _ (permute_chordSum _ sF sG),
        relabelUnits_expHalf _ (permute_chordSum _ tB tC), (commute_expHalf_expHalf hBC').eq]
    · simp only [SemidirectProduct.mul_right, SemidirectProduct.right_inl,
        SemidirectProduct.right_inr, one_mul]
      exact adjSwap_comm n i j hij
  have h1 := (hXX'.inv_left.mul_left hYX').mul_left hXX'
  have h2 := (hXY'.inv_left.mul_left hYY').mul_left hXY'
  exact (h1.inv_right.mul_right h2).mul_right h1

end Crossings

end Published2.AssociatorBraid
