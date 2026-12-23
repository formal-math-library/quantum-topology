import Canon.Lemmas.FurtherTheorems.CanonicalBasis.Folding.Blocks
import Canon.Lemmas.FurtherTheorems.CanonicalBasis.Folding.Copies
import Canon.Lemmas.FurtherTheorems.CanonicalBasis.Folding.WordTwist

/-!
# Divided powers of fibres

The word of fibres of a word with repeated letters is a sum of shifted copies of one twisted piece,
which the rotation permutes. The shifts of all copies, and of those that do not move, are counted by
quantum factorials.

* `FurtherTheorems.CanonicalBasis.exists_dividedPiece`.
-/

open MvPolynomial

namespace FurtherTheorems.CanonicalBasis

open QuantumGroup QuantumGroup.PositivityRoute

/-- The letters of a word with repeated letters. -/
theorem getElem?_flatMap_replicate {I : Type*} (L : List (I × ℕ)) (k : Fin L.length)
    (a : Fin L[k].2) :
    (L.flatMap fun p => List.replicate p.2 p.1)[((L.take k).map Prod.snd).sum + a]? =
      some L[k].1 := by
  induction L with
  | nil => exact k.elim0
  | cons p L ih =>
    obtain ⟨k, hk⟩ := k
    rcases k with _ | k
    · have ha : (a : ℕ) < (List.replicate p.2 p.1).length := by
        rw [List.length_replicate]
        exact a.2
      simp only [List.take_zero, List.map_nil, List.sum_nil, zero_add, List.flatMap_cons]
      rw [List.getElem?_append_left ha, List.getElem?_eq_getElem ha, List.getElem_replicate]
      rfl
    · have h := ih ⟨k, Nat.lt_of_succ_lt_succ hk⟩ a
      rw [List.flatMap_cons, List.getElem?_append_right (by simp; omega)]
      simpa [add_assoc] using h

variable {I : Type} [LinearOrder I] [Fintype I] (C : CartanDatum I) {ν : I → ℕ}

/-- Every letter of a word is the letter of a variable. -/
theorem exists_place_eq (w : Word ν) {n : ℕ} {i : I} (h : w.1[n]? = some i) :
    ∃ r : Fin (ν i), (place w ⟨i, r⟩ : ℕ) = n := by
  obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.1 h
  obtain ⟨⟨j, r⟩, hr⟩ := (place_bijective w).2 ⟨n, length_word w ▸ hlt⟩
  obtain rfl : j = i := (letter_place w ⟨j, r⟩).symm.trans (by rw [hr]; exact he)
  exact ⟨r, congrArg Fin.val hr⟩

/-- The places of the letters of a list of repetitions. -/
theorem sum_take_add_lt {M : List ℕ} {p q : ℕ} (hp : p < M.length) (h : p < q) {a : ℕ}
    (ha : a < M[p]) : (M.take p).sum + a < (M.take q).sum := by
  have h1 : (M.take (p + 1)).sum = (M.take p).sum + M[p] := by
    rw [List.take_succ_eq_append_getElem hp, List.sum_append, List.sum_singleton]
  have h2 : (M.take (p + 1)).sum ≤ (M.take q).sum :=
    List.Sublist.sum_le_sum (List.take_prefix_take_left (l := M) (show p + 1 ≤ q from h)).sublist
      fun _ _ => Nat.zero_le _
  omega

/-- The roots of a word of fibres do not change when two variables of the same vertex and
neighbouring letters are exchanged. -/
theorem rename_swap_entryRoots_foldWord (w : Word ν) {i : I} (t : Fin (C.d i)) {r r' : Fin (ν i)}
    (h : (place w ⟨i, r'⟩ : ℕ) = place w ⟨i, r⟩ + 1) :
    rename (Equiv.swap (⟨⟨i, t⟩, r⟩ : Var (foldWeight C ν)) ⟨⟨i, t⟩, r'⟩)
      (entryRoots (unfold C) _ (foldWord C w)) = entryRoots (unfold C) _ (foldWord C w) := by
  set π := Equiv.swap (⟨⟨i, t⟩, r⟩ : Var (foldWeight C ν)) ⟨⟨i, t⟩, r'⟩ with hπ
  have hfst : ∀ x, (π x).1 = x.1 := fun x => by
    rw [hπ, Equiv.swap_apply_def]
    split_ifs with h1 h2
    · rw [h1]
    · rw [h2]
    · rfl
  -- the letter of a moved variable, compared with other letters
  have hplace : ∀ x y : Var (foldWeight C ν), x.1.vertex ≠ y.1.vertex → ∀ p : Var ν,
      p.1 = y.1.vertex →
        (place w p < place w ⟨(π x).1.vertex, (π x).2⟩ ↔ place w p < place w ⟨x.1.vertex, x.2⟩) ∧
          (place w ⟨(π x).1.vertex, (π x).2⟩ < place w p ↔
            place w ⟨x.1.vertex, x.2⟩ < place w p) := by
    intro x y hxy p hp
    have hne : ∀ r, x.1.vertex = i → place w p ≠ place w ⟨i, r⟩ := fun r hx hr =>
      hxy (hx.trans ((congrArg Sigma.fst ((place_bijective w).1 hr)).symm.trans hp))
    simp only [Fin.lt_def]
    by_cases hx : x = ⟨⟨i, t⟩, r⟩
    · have h1 := Fin.val_ne_of_ne (hne r (by rw [hx]))
      have h2 := Fin.val_ne_of_ne (hne r' (by rw [hx]))
      rw [hx, hπ, Equiv.swap_apply_left]
      dsimp only
      omega
    by_cases hx' : x = ⟨⟨i, t⟩, r'⟩
    · have h1 := Fin.val_ne_of_ne (hne r (by rw [hx']))
      have h2 := Fin.val_ne_of_ne (hne r' (by rw [hx']))
      rw [hx', hπ, Equiv.swap_apply_right]
      dsimp only
      omega
    · rw [hπ, Equiv.swap_apply_of_ne_of_ne hx hx']
      exact ⟨Iff.rfl, Iff.rfl⟩
  have h1 := map_rename_entryProduct_perm (unfold C) (π := π) (u := foldWord C w)
    (v := foldWord C w) (fun x y => by rw [hfst, hfst]) fun x y hxy => by
      have hne : x.1.vertex ≠ y.1.vertex := fun he => by
        have h2 := pairing_ne_zero_of_arrows_ne_zero C hxy
        by_cases h3 : x.1 = y.1
        · exact hxy (by rw [h3, arrows, if_neg (lt_irrefl _)])
        · exact h2 (pairing_unfold_of_vertex_eq C he h3)
      have hv : ∀ x y : Var (foldWeight C ν), x.1.vertex ≠ y.1.vertex →
          (place (foldWord C w) x < place (foldWord C w) y ↔
            place w ⟨x.1.vertex, x.2⟩ < place w ⟨y.1.vertex, y.2⟩) := fun x y h =>
        place_foldWord_lt_iff C w fun h' => h (congrArg Sigma.fst h')
      have hx : (π x).1.vertex = x.1.vertex := by rw [hfst]
      have hy : (π y).1.vertex = y.1.vertex := by rw [hfst]
      rw [hv _ _ (by rw [hx, hy]; exact hne.symm), hv _ _ hne.symm,
        (hplace x (π y) (by rw [hy]; exact hne) _ rfl).1, (hplace y x hne.symm _ rfl).2]
  rw [entryRoots]
  conv_rhs => rw [← h1, Polynomial.coeff_map]
  rfl

/-- **Divided powers of fibres.** -/
theorem exists_dividedPiece {L : List (I × ℕ)} {w : Word ν}
    (hw : w.1 = L.flatMap fun p => List.replicate p.2 p.1) :
    ∃ (R : TwistedPiece (wordTwist C ν)) (d : Decomposition (fun _ : Unit => R.toSummand)
      (fibrePiece C w).toSummand) (F : Finset d.Index),
      ∑ k, (RatFunc.X : RatFunc ℚ) ^ d.shift k = (L.map fun p =>
        qFactorial (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) p.2 ^ C.d p.1).prod ∧
      ∑ k ∈ F, (RatFunc.X : RatFunc ℚ) ^ d.shift k = (L.map fun p =>
        qFactorial (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d p.1) p.2).prod ∧
      ∀ (S : TwistedPiece (wordTwist C ν)) (N : ℤ),
        S.twistTrace (fibrePiece C w) N = ∑ k ∈ F, S.twistTrace R (N - d.shift k) ∧
          (fibrePiece C w).twistTrace S N = ∑ k ∈ F, R.twistTrace S (N + d.shift k) := by
  classical
  have hlet := fun k (a : Fin L[k].2) =>
    exists_place_eq w (hw ▸ getElem?_flatMap_replicate L k a)
  choose h hh using hlet
  have hinj : ∀ k a k' a', (⟨L[k].1, h k a⟩ : Var ν) = ⟨L[k'].1, h k' a'⟩ →
      k = k' ∧ (a : ℕ) = a' := by
    intro k a k' a' he
    have h1 := (hh k a).symm.trans ((congrArg (fun v => (place w v : ℕ)) he).trans (hh k' a'))
    have hlt : ∀ {k k' : Fin L.length}, k < k' → ∀ a : Fin L[k].2,
        ((L.take k).map Prod.snd).sum + a < ((L.take k').map Prod.snd).sum := fun {k k'} hk a => by
      rw [List.map_take, List.map_take]
      exact sum_take_add_lt (by simp) hk (by simp)
    rcases lt_trichotomy k k' with hk | rfl | hk
    · have := hlt hk a
      omega
    · exact ⟨rfl, by omega⟩
    · have := hlt hk a'
      omega
  let g : ∀ k : Fin L.length, Fin (C.d L[k].1) → Fin L[k].2 ↪ Var (foldWeight C ν) := fun k t =>
    ⟨fun a => ⟨⟨L[k].1, t⟩, h k a⟩, fun a b hab => Fin.ext (hinj k a k b
      (congrArg (fun v : Var (foldWeight C ν) => (⟨v.1.vertex, v.2⟩ : Var ν)) hab)).2⟩
  obtain ⟨ι, _, _, U, e, c, κ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
    exists_rotated_basis (fun k => C.d_pos _) g (fun x y a b hab => by
      obtain ⟨k, t⟩ := x
      obtain ⟨k', t'⟩ := y
      obtain rfl := (hinj k a k' b
        (congrArg (fun v : Var (foldWeight C ν) => (⟨v.1.vertex, v.2⟩ : Var ν)) hab)).1
      have h1 : (⟨L[k].1, t⟩ : FoldVertex C) = ⟨L[k].1, t'⟩ := congrArg Sigma.fst hab
      rw [show t = t' by simpa using h1]) (π := rotateVar C ν) fun k s a => rfl
  obtain ⟨j₀, hj₀⟩ : ∃ j, κ j = j := by
    by_contra! hκ
    have h11 := h10 ℕ 1
    rw [Finset.sum_filter, Finset.sum_eq_zero fun j _ => if_neg (hκ j)] at h11
    refine (Finset.prod_pos fun k _ => Finset.prod_pos fun a _ => ?_).ne h11
    simp
  have hsymm : ∀ s ∈ symmetricPart (foldWeight C ν), ∀ k t, IsBlockSymmetric (g k t) s := by
    intro s hs k t a ha
    obtain ⟨σ, hσ⟩ := exists_levelPerm (foldWeight C ν)
      (u := Equiv.swap (g k t ⟨a, by omega⟩) (g k t ⟨a + 1, ha⟩)) fun x => by
        rw [Equiv.swap_apply_def]
        split_ifs with h1 h2
        · rw [h1]
          rfl
        · rw [h2]
          rfl
        · rfl
    rw [hσ]
    exact hs σ
  have hroots : ∀ k t, IsBlockSymmetric (g k t) (entryRoots (unfold C) _ (foldWord C w)) :=
    fun k t a ha => rename_swap_entryRoots_foldWord C w t (by
      rw [hh, hh]
      rfl)
  obtain ⟨M, hM⟩ : ∃ M : ι → ι → Module.End ℝ (Pol (foldWeight C ν)),
      ∀ j j' f, M j j' f = U j * c j' f :=
    ⟨fun j j' => LinearMap.mulLeft ℝ (U j) * c j', fun _ _ _ => rfl⟩
  have hcU : ∀ j j' k f, c j (U k * c j' f) = if j = k then c j' f else 0 := fun j j' k f => by
    rw [mul_comm, h4 j _ _ (h3 j' f), h2]; split_ifs <;> simp
  have hMM : ∀ j j' k k', M j j' * M k k' = if j' = k then M j k' else 0 := fun j j' k k' =>
    LinearMap.ext fun f => by
      rw [Module.End.mul_apply, hM, hM, hcU]
      split_ifs <;> simp [hM]
  have hop : ∀ j j', M j j' ∈ gradedOperators (unfold C) _ (foldWord C w) (foldWord C w)
      (2 * ((e j : ℤ) - e j')) := fun j j' => by
    refine ⟨(mem_operators_iff _ (pairing_unfold_self C)).2 ⟨fun s hs p => ?_, fun p => ?_⟩, ?_⟩
    · rw [hM, hM, h4 j' s p (hsymm s hs), mul_left_comm]
    · rw [hM, h4 j' _ p hroots, mul_left_comm]
      exact dvd_mul_right _ _
    · rw [show 2 * ((e j : ℤ) - e j') = operatorDegree (unfold C) _ (foldWord C w) (foldWord C w)
        ((e j : ℤ) - e j') by rw [operatorDegree]; ring]
      refine mem_shiftMaps_of_shiftsDegree (unfold C) _ _ fun k f hf => ?_
      have := (h5 j).mul (h6 j' f k (isWeightedHomogeneous_of_isHomogeneous hf))
      rw [← hM] at this
      rcases eq_zero_or_isHomogeneous this with h | ⟨l, hl, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨l, by rw [hl]; ring, h⟩
  have hrot : ∀ j j', rotate C ν (M j j') = M (κ j) (κ j') := fun j j' => LinearMap.ext fun f => by
    rw [permOperators_apply, hM, map_mul, h7, h8, rename_rename, Equiv.self_comp_symm,
      rename_id_apply, hM]
  have hrot₀ : rotate C ν (M j₀ j₀) = M j₀ j₀ := by rw [hrot, hj₀]
  have hM₀ : M j₀ j₀ * M j₀ j₀ = M j₀ j₀ := by rw [hMM, if_pos rfl]
  have hop₀ : M j₀ j₀ ∈ (foldHoms C ν).hom (foldWord C w) (foldWord C w) 0 :=
    GradedHoms.mem_of_eq _ (hop j₀ j₀) (by ring)
  have hop₁ : M j₀ j₀ ∈ (foldHoms C ν).hom (foldWord C w) (rotateWord C (foldWord C w)) 0 ∧
      M j₀ j₀ ∈ (foldHoms C ν).hom (rotateWord C (foldWord C w)) (foldWord C w) 0 := by
    have h1 := (foldHoms C ν).mul_mem hop₀ (one_mem_rotateWord C w).1
    have h2 := (foldHoms C ν).mul_mem (one_mem_rotateWord C w).2 hop₀
    rw [one_mul] at h1
    rw [mul_one] at h2
    exact ⟨h1, h2⟩
  set D : ℤ := ∑ k : Fin L.length, (C.d L[k].1 : ℤ) * (L[k].2.choose 2 : ℕ) with hD
  let R : TwistedPiece (wordTwist C ν) :=
    { obj := foldWord C w
      shift := D - 2 * e j₀
      idem := M j₀ j₀
      idem_mem := hop₀
      idem_mul_idem := hM₀
      iso := M j₀ j₀
      inv := M j₀ j₀
      iso_mem := ⟨GradedHoms.mem_of_eq _ hop₁.1 (by simp),
        (congrArg (· * M j₀ j₀) hrot₀).trans hM₀, hM₀⟩
      inv_mem := ⟨GradedHoms.mem_of_eq _ hop₁.2 (by simp), hM₀,
        (congrArg (M j₀ j₀ * ·) hrot₀).trans hM₀⟩
      inv_mul_iso := hM₀
      iso_mul_inv := hM₀.trans hrot₀.symm
      exists_iterate := ⟨1, one_pos, (congrArg (· * M j₀ j₀) hrot₀).trans hM₀⟩ }
  have ha : ∀ i, M i j₀ ∈ R.homs (fibrePiece C w).toPiece (2 * e i - D) := fun i =>
    ⟨GradedHoms.mem_of_eq (foldHoms C ν) (hop i j₀)
      (show _ = 2 * (e i : ℤ) - D + (D - 2 * e j₀) - 0 by ring), one_mul _,
      (hMM i j₀ j₀ j₀).trans (if_pos rfl)⟩
  have hb : ∀ i, M j₀ i ∈ (fibrePiece C w).homs R.toPiece (-(2 * e i - D)) := fun i =>
    ⟨GradedHoms.mem_of_eq (foldHoms C ν) (hop j₀ i)
      (show _ = -(2 * (e i : ℤ) - D) + 0 - (D - 2 * e j₀) by ring),
      (hMM j₀ j₀ j₀ i).trans (if_pos rfl), mul_one _⟩
  have hba : ∀ i j, M j₀ i * M j j₀ = if i = j then R.idem else 0 := fun i j => hMM j₀ i j j₀
  have hab : ∑ i, M i j₀ * M j₀ i = (fibrePiece C w).idem := LinearMap.ext fun f => by
    simp only [hMM, if_pos, LinearMap.sum_apply, hM, h1]
    rfl
  let d : Decomposition (fun _ : Unit => R.toSummand) (fibrePiece C w).toSummand :=
    { Index := ι
      index := fun _ => ()
      shift := fun i => 2 * e i - D
      incl := fun i => Piece.toMatrix (M i j₀)
      proj := fun i => Piece.toMatrix (M j₀ i)
      incl_mem := fun i => Piece.toMatrix_mem_corner_iff.2 (ha i)
      proj_mem := fun i => Piece.toMatrix_mem_corner_iff.2 (hb i)
      proj_mul_incl_self := fun i => by rw [Piece.toMatrix_mul, hba, if_pos rfl]
      proj_mul_incl := fun i j h => by
        rw [Piece.toMatrix_mul, hba, if_neg h]
        rfl
      sum_incl_mul_proj := Matrix.ext fun _ _ => by
        simp [Matrix.sum_apply, Piece.toMatrix_mul, hab] }
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have hsum : ∀ F : Finset ι, ∑ i ∈ F, (RatFunc.X : RatFunc ℚ) ^ (2 * (e i : ℤ) - D) =
      RatFunc.X ^ (-D) * ∑ i ∈ F, ((RatFunc.X : RatFunc ℚ) ^ 2) ^ e i := fun F => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← pow_mul, ← zpow_natCast, ← zpow_add₀ hX]
    push_cast
    ring_nf
  have hpow : (RatFunc.X : RatFunc ℚ) ^ D =
      ∏ k : Fin L.length, (RatFunc.X ^ L[k].2.choose 2) ^ C.d L[k].1 := by
    simp only [← pow_mul, Finset.prod_pow_eq_pow_sum]
    rw [← zpow_natCast, hD]
    push_cast
    simp only [mul_comm]
  refine ⟨R, d, Finset.univ.filter fun i => κ i = i, ?_, ?_, fun S N =>
    TwistedPiece.twistTrace_eq_sum_of_copies ha hb hba hab (fun i => ?_) (fun i => ?_) S N⟩
  · rw [← Fin.prod_univ_fun_getElem]
    refine (hsum _).trans ?_
    rw [zpow_neg, inv_mul_eq_iff_eq_mul₀ (zpow_ne_zero _ hX), h9, hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    exact (congrArg (· ^ C.d L[k].1) (prod_geom_sum_eq_qFactorial
      (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) _)).trans (mul_pow _ _ _)
  · rw [← Fin.prod_univ_fun_getElem]
    refine (hsum _).trans ?_
    rw [zpow_neg, inv_mul_eq_iff_eq_mul₀ (zpow_ne_zero _ hX), h10, hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    have h11 := prod_geom_sum_eq_qFactorial
      (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d L[k].1) L[k].2
    rw [Units.val_pow_eq_pow_val, Units.val_mk0] at h11
    refine Eq.trans ?_ (h11.trans (by rw [← pow_mul, ← pow_mul, mul_comm (C.d L[k].1)]; rfl))
    refine Finset.prod_congr rfl fun a _ => Finset.sum_congr rfl fun t _ => ?_
    rw [← pow_mul, ← pow_mul, ← pow_mul]
    ring_nf
  · change 1 * rotate C ν (M i j₀) * M j₀ j₀ = M (κ i) j₀
    rw [one_mul, hrot, hj₀, hMM, if_pos rfl]
  · change M j₀ j₀ * rotate C ν (M j₀ i) * 1 = M j₀ (κ i)
    rw [mul_one, hrot, hj₀, hMM, if_pos rfl]

end FurtherTheorems.CanonicalBasis
