import Canon.Lemmas.Links3.Proofs.Lisca.Pairs

/-!
# The first type of standard subsets with invariant `-2`

The first of the two types of standard subsets with Lisca's invariant `-2` is the first shape of the
proof, where both parameters are positive.  The shape also records the places of the three basis
vectors that occur in exactly two of the vectors.

## Main results

* `Published3.Links.LiscaSubset.isShapeOne_iff`: the two descriptions agree for rows in a given
  order.
* `Published3.Links.LiscaSubset.exists_isShapeOne_iff`: they agree up to the order of the rows.
-/

namespace Published3.Links.LiscaSubset

open Finset Matrix Knot.SliceRibbon

variable {n : ℕ} {v : ℕ → ℕ → ℤ} {R C : Finset ℕ} (ρ : Fin n ≃ R) (γ : Fin n ≃ C)

/-- The string of the vectors lists the squares of the rows. -/
theorem string_vectors :
    Published3.Lisca.string (vectors v ρ γ) = Lisca.wts v C (List.ofFn fun i => (ρ i : ℕ)) := by
  rw [Published3.Lisca.string, Lisca.wts, List.map_ofFn]
  congr 1
  funext i
  exact (γ.sum_comp fun k => v (ρ i) k * v (ρ i) k).trans
    (Finset.sum_coe_sort C fun k => v (ρ i) k * v (ρ i) k)

/-- The string of the first shape gives the squares of the rows. -/
theorem wts_shapeOne_iff {L M : List ℕ} {A B Cc D : ℕ} :
    Lisca.wts v C (L ++ A :: B :: Cc :: D :: M) =
        List.replicate L.length 2 ++ [3, (M.length + 2 : ℤ), L.length + 2, 3] ++
          List.replicate M.length 2 ↔
      (∀ x ∈ L ++ M, Lisca.ip v C x x = 2) ∧ Lisca.ip v C A A = 3 ∧
        Lisca.ip v C B B = M.length + 2 ∧ Lisca.ip v C Cc Cc = L.length + 2 ∧
          Lisca.ip v C D D = 3 := by
  have hrep : ∀ l : List ℕ, Lisca.wts v C l = List.replicate l.length 2 ↔
      ∀ x ∈ l, Lisca.ip v C x x = 2 := fun l => by
    rw [List.eq_replicate_iff, Lisca.wts, List.length_map]
    simp
  rw [Lisca.wts_append, List.append_assoc]
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := List.append_inj h (by simp [Lisca.wts])
    simp only [Lisca.wts_cons, List.cons_append, List.nil_append, List.cons.injEq] at h2
    obtain ⟨hA, hB, hC, hD, h2⟩ := h2
    refine ⟨fun x hx => ?_, hA, hB, hC, hD⟩
    exact (List.mem_append.1 hx).elim ((hrep L).1 h1 x) ((hrep M).1 h2 x)
  · rintro ⟨h2, hA, hB, hC, hD⟩
    rw [(hrep L).2 fun x hx => h2 x (List.mem_append_left _ hx)]
    simp [hA, hB, hC, hD, (hrep M).2 fun x hx => h2 x (List.mem_append_right _ hx)]

/-- **The first type with invariant `-2`.**  The rows in a given order, with at least one row before
the four middle ones and one after them, have the first shape exactly when the vectors in this order
are of the first type and the basis vectors that occur in exactly two of them are at the places that
Lisca finds. -/
theorem isShapeOne_iff (h : Lisca.IsConfig v R C) {L M : List ℕ} {A B Cc D : ℕ}
    (hZ : (List.ofFn fun i => (ρ i : ℕ)) = L ++ A :: B :: Cc :: D :: M) (hL : L ≠ [])
    (hM : M ≠ []) :
    (∃ ca cb cm, Lisca.IsShapeOne v R C L M A B Cc D ca cb cm) ↔
      Published3.Lisca.IsMinusTwoType 0 M.length L.length (vectors v ρ γ) ∧
        pairs (vectors v ρ γ) = {{1, L.length + 3}, {L.length + 1, L.length + 4},
          {L.length + 2, M.length + L.length + 4}} := by
  have hn : n = M.length + L.length + 4 := by
    have := congrArg List.length hZ
    simp at this
    omega
  subst hn
  have hget : ∀ (i : Fin (M.length + L.length + 4)),
      (L ++ A :: B :: Cc :: D :: M)[(i : ℕ)]? = some (ρ i : ℕ) := fun i => by
    rw [← hZ, List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact i.2), List.getElem_ofFn]
  let i1 : Fin (M.length + L.length + 4) := ⟨0, by omega⟩
  let iA : Fin (M.length + L.length + 4) := ⟨L.length, by omega⟩
  let iB : Fin (M.length + L.length + 4) := ⟨L.length + 1, by omega⟩
  let iC : Fin (M.length + L.length + 4) := ⟨L.length + 2, by omega⟩
  let iD : Fin (M.length + L.length + 4) := ⟨L.length + 3, by omega⟩
  let iN : Fin (M.length + L.length + 4) := ⟨M.length + L.length + 3, by omega⟩
  have hA : A = ρ iA := Option.some_inj.1 (by rw [← hget]; simp [iA])
  have hB : B = ρ iB := Option.some_inj.1 (by rw [← hget]; simp [iB])
  have hC : Cc = ρ iC := Option.some_inj.1 (by rw [← hget]; simp [iC])
  have hD : D = ρ iD := Option.some_inj.1 (by rw [← hget]; simp [iD])
  have h1 : (L ++ [A]).head? = some (ρ i1 : ℕ) := by
    rw [← Lisca.head?_append_cons L A (B :: Cc :: D :: M), List.head?_eq_getElem?]
    exact hget i1
  have hN : (D :: M).getLast? = some (ρ iN : ℕ) := by
    rw [← hget, ← Lisca.getLast?_append_cons (L ++ [A, B, Cc]) D M, List.getLast?_eq_getElem?,
      List.append_assoc]
    refine congrArg (fun i => (L ++ A :: B :: Cc :: D :: M)[i]?) ?_
    simp [iN]
    omega
  have hLp := List.length_pos_of_ne_nil hL
  have hMp := List.length_pos_of_ne_nil hM
  rw [Published3.Lisca.IsMinusTwoType, ← isStd_iff ρ γ h, string_vectors, hZ, and_assoc]
  change _ ↔ _ ∧ _ = List.replicate L.length 2 ++ [3, (M.length + 2 : ℤ), L.length + 2, 3] ++
    List.replicate M.length 2 ∧ _ = univ.val.map fun a : Fin 3 =>
      ({((![i1, iA, iB] a : Fin _) : ℕ) + 1, ((![iC, iD, iN] a : Fin _) : ℕ) + 1} : Finset ℕ)
  have hij : ∀ a : Fin 3, (![i1, iA, iB] a : Fin (M.length + L.length + 4)) ≠ ![iC, iD, iN] a := by
    intro a
    fin_cases a <;> simp [i1, iA, iB, iC, iD, iN, Fin.ext_iff]
    omega
  have hS : Function.Injective fun a : Fin 3 =>
      ({((![i1, iA, iB] a : Fin (M.length + L.length + 4)) : ℕ) + 1,
        ((![iC, iD, iN] a : Fin (M.length + L.length + 4)) : ℕ) + 1} : Finset ℕ) := by
    intro a b hab
    have hne : ∀ a : Fin 3, ((![i1, iA, iB] a : Fin (M.length + L.length + 4)) : ℕ) + 1 ≠
        ((![iC, iD, iN] a : Fin (M.length + L.length + 4)) : ℕ) + 1 := fun a h =>
      hij a (Fin.ext (Nat.succ_injective h))
    have hsum := congrArg (fun s : Finset ℕ => ∑ x ∈ s, x) hab
    simp only [sum_pair (hne _)] at hsum
    fin_cases a <;> fin_cases b <;> simp [i1, iA, iB, iC, iD, iN] at hsum ⊢ <;> omega
  have hI : Lisca.IsStd v R C (L ++ A :: B :: Cc :: D :: M) →
      Lisca.wts v C (L ++ A :: B :: Cc :: D :: M) =
        List.replicate L.length 2 ++ [3, (M.length + 2 : ℤ), L.length + 2, 3] ++
          List.replicate M.length 2 → Lisca.configExcess v R C = 1 - ((3 : ℕ) : ℤ) := by
    intro hstd hW
    have hrep : ∀ k : ℕ, Knot.SliceRibbon.Lisca.excess (List.replicate k 2) = -k := fun k => by
      rw [Knot.SliceRibbon.Lisca.excess, List.map_replicate, List.sum_replicate]
      simp
    rw [Lisca.configExcess_eq_excess hstd.nodup hstd.rows, hW]
    simp only [Lisca.excess_append, Lisca.excess_cons, Lisca.excess_nil, hrep]
    push_cast
    ring
  have key := fun hstd hW => pairs_eq_iff_isPairCol ρ γ h (hZ.symm ▸ hstd) (hI hstd hW)
    (by norm_num) hij hS
  constructor
  · rintro ⟨ca, cb, cm, hS'⟩
    have hW := wts_shapeOne_iff.2 ⟨hS'.twos, hS'.wtA, hS'.wtB, hS'.wtC, hS'.wtD⟩
    refine ⟨hS'.isStd, hW, (key hS'.isStd hW).2 ⟨![ca, cm, cb], fun a => ?_, fun k x y hp => ?_⟩⟩
    · fin_cases a
      · exact hC ▸ hS'.pairA _ h1
      · exact hA ▸ hD ▸ hS'.pairM
      · exact hB ▸ hS'.pairB _ hN
    · rcases hS'.only k x y hp with rfl | rfl | rfl
      exacts [⟨0, rfl⟩, ⟨2, rfl⟩, ⟨1, rfl⟩]
  · rintro ⟨hstd, hW, hP⟩
    obtain ⟨h2, hwA, hwB, hwC, hwD⟩ := wts_shapeOne_iff.1 hW
    obtain ⟨c, hc, hall⟩ := (key hstd hW).1 hP
    refine ⟨c 0, c 2, c 1, hstd, h2, hwA, hwB, hwC, hwD, hL, hM, fun x hx => ?_, fun x hx => ?_, ?_,
      fun k a b hp => ?_⟩
    · obtain rfl : (ρ i1 : ℕ) = x := Option.some_inj.1 (h1.symm.trans hx)
      exact hC ▸ hc 0
    · obtain rfl : (ρ iN : ℕ) = x := Option.some_inj.1 (hN.symm.trans hx)
      exact hB ▸ hc 2
    · exact hA ▸ hD ▸ hc 1
    · obtain ⟨a, rfl⟩ := hall k a b hp
      fin_cases a
      exacts [Or.inl rfl, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)]

/-- A configuration has the first shape exactly when its rows, in a suitable order, form a standard
subset of the first type with invariant `-2` and positive parameters, with the basis vectors that
occur in exactly two of them at the places that Lisca finds. -/
theorem exists_isShapeOne_iff (h : Lisca.IsConfig v R C) :
    (∃ L M A B Cc D ca cb cm, Lisca.IsShapeOne v R C L M A B Cc D ca cb cm) ↔
      ∃ (ρ : Fin n ≃ R) (s t : ℕ), 0 < s ∧ 0 < t ∧
        Published3.Lisca.IsMinusTwoType 0 s t (vectors v ρ γ) ∧
          pairs (vectors v ρ γ) = {{1, t + 3}, {t + 1, t + 4}, {t + 2, s + t + 4}} := by
  constructor
  · rintro ⟨L, M, A, B, Cc, D, ca, cb, cm, hS⟩
    have hn : n = (L ++ A :: B :: Cc :: D :: M).length := by
      rw [← List.toFinset_card_of_nodup hS.isStd.nodup, hS.isStd.rows, h.card_eq,
        ← Fintype.card_coe, ← Fintype.card_congr γ, Fintype.card_fin]
    subst hn
    let ρ : Fin (L ++ A :: B :: Cc :: D :: M).length ≃ R :=
      (hS.isStd.nodup.getEquiv _).trans
        (Equiv.subtypeEquivRight fun x => by rw [← hS.isStd.rows, List.mem_toFinset])
    exact ⟨ρ, M.length, L.length, List.length_pos_of_ne_nil hS.right_ne,
      List.length_pos_of_ne_nil hS.left_ne, (isShapeOne_iff ρ γ h
        (List.ofFn_get (L ++ A :: B :: Cc :: D :: M)) hS.left_ne hS.right_ne).1 ⟨_, _, _, hS⟩⟩
  · rintro ⟨ρ, s, t, hs, ht, hT⟩
    have hlen : (List.ofFn fun i => (ρ i : ℕ)).length = t + (s + 4) := by
      have := congrArg List.length hT.1.2
      rw [Published3.Lisca.string, List.length_ofFn] at this
      rw [List.length_ofFn, this]
      simp
    generalize hZ : (List.ofFn fun i => (ρ i : ℕ)) = Z at hlen
    have h0 : (Z.drop t).length = s + 3 + 1 := by rw [List.length_drop, hlen]; omega
    obtain ⟨A, N, h1⟩ := List.exists_of_length_succ _ h0
    rw [h1, List.length_cons, Nat.add_right_cancel_iff] at h0
    obtain ⟨B, N, rfl⟩ := List.exists_of_length_succ _ h0
    rw [List.length_cons, Nat.add_right_cancel_iff] at h0
    obtain ⟨Cc, N, rfl⟩ := List.exists_of_length_succ _ h0
    rw [List.length_cons, Nat.add_right_cancel_iff] at h0
    obtain ⟨D, M, rfl⟩ := List.exists_of_length_succ _ h0
    rw [List.length_cons, Nat.add_right_cancel_iff] at h0
    have hL : (Z.take t).length = t := by rw [List.length_take, hlen]; omega
    rw [← List.take_append_drop t Z, h1] at hZ
    rw [← h0, ← hL] at hT
    obtain ⟨ca, cb, cm, hS⟩ := (isShapeOne_iff ρ γ h hZ (List.ne_nil_of_length_pos (by omega))
      (List.ne_nil_of_length_pos (by omega))).2 hT
    exact ⟨_, _, _, _, _, _, _, _, _, hS⟩

end Published3.Links.LiscaSubset
