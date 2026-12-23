import Canon.Algebra.Lie.BelavinDrinfeld.Constant
import Canon.Lemmas.Lie.BelavinDrinfeldMaps
import Canon.Lemmas.Lie.StandardParabolic

/-!
# The action of a Belavin-Drinfeld triple on roots

The additive extension of a triple is single valued and injective on the integer span of the first
set of simple roots, a positive root in this span is built from it, and long iterates vanish.

## Main results

* `LieAlgebra.BelavinDrinfeldTriple.isPos_iff_of_maps`: the domain among positive roots.
* `LieAlgebra.BelavinDrinfeldTriple.exists_mapsPow_bound`: long iterates are zero.
-/

noncomputable section

open Module LieModule
open LieAlgebra.IsKilling LieAlgebra.BelavinDrinfeld

namespace LieAlgebra.BelavinDrinfeldTriple

variable {K g : Type*} [Field K] [CharZero K] [LieRing g] [LieAlgebra K g] [FiniteDimensional K g]
  [IsKilling K g] {H : LieSubalgebra K g} [H.IsCartanSubalgebra]
  [IsTriangularizable K H g] {base : (rootSystem H).Base}
  {Φ : LinearMap.BilinForm K (Dual K H)} (T : BelavinDrinfeldTriple Φ (simpleRoot base))

/-- The coordinates of an integer combination of simple roots. -/
theorem repr_sum {κ : Type*} [Fintype κ] [DecidableEq κ] {u : κ → base.support}
    (hu : Function.Injective u) (c : κ → ℤ) :
    (∀ i, base.toWeightBasis.repr (∑ j, c j • simpleRoot base (u j)) (u i) = (c i : K)) ∧
      ∀ γ ∉ Set.range u, base.toWeightBasis.repr (∑ j, c j • simpleRoot base (u j)) γ = 0 := by
  classical
  have h : ∀ γ, base.toWeightBasis.repr (∑ j, c j • simpleRoot base (u j)) γ =
      ∑ j, if u j = γ then (c j : K) else 0 := by
    intro γ
    rw [map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Int.cast_smul_eq_zsmul K (c j), map_smul, simpleRoot, base.toWeightBasis_repr_root,
      Finsupp.smul_apply,
      Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  refine ⟨fun i ↦ ?_, fun γ hγ ↦ ?_⟩
  · rw [h, Finset.sum_eq_single i (fun j _ hj ↦ if_neg (hu.ne hj)) (by simp), if_pos rfl]
  · rw [h]
    exact Finset.sum_eq_zero fun j _ ↦ if_neg fun e ↦ hγ ⟨j, e⟩

theorem coe_map_injective : Function.Injective fun γ : T.source ↦ ((T.map γ : base.support)) :=
  fun _ _ h ↦ T.map.injective (Subtype.ext h)

/-- The coefficients of `Maps` are the coordinates. -/
theorem maps_repr {x y : Dual K H} (h : T.Maps x y) :
    ∃ c : T.source → ℤ, x = ∑ γ, c γ • simpleRoot base γ ∧
      y = ∑ γ, c γ • simpleRoot base (T.map γ) ∧
      (∀ γ : T.source, base.toWeightBasis.repr x γ = (c γ : K)) ∧
      (∀ γ : T.source, base.toWeightBasis.repr y (T.map γ) = (c γ : K)) ∧
      (∀ γ : base.support, γ ∉ T.source → base.toWeightBasis.repr x γ = 0) ∧
      ∀ γ : base.support, γ ∉ T.target → base.toWeightBasis.repr y γ = 0 := by
  classical
  obtain ⟨c, rfl, rfl⟩ := h
  obtain ⟨h1, h2⟩ := repr_sum (u := fun γ : T.source ↦ (γ : base.support)) Subtype.val_injective c
  obtain ⟨h3, h4⟩ := repr_sum T.coe_map_injective c
  refine ⟨c, rfl, rfl, h1, h3, fun γ hγ ↦ h2 γ (by simpa using hγ), fun γ hγ ↦ h4 γ ?_⟩
  rintro ⟨i, rfl⟩
  exact hγ (T.map i).2

theorem maps_right_unique {x y y' : Dual K H} (h : T.Maps x y) (h' : T.Maps x y') : y = y' := by
  obtain ⟨c, -, rfl, hc, -⟩ := T.maps_repr h
  obtain ⟨d, -, rfl, hd, -⟩ := T.maps_repr h'
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [Int.cast_injective ((hc γ).symm.trans (hd γ))]

theorem maps_left_unique {x x' y : Dual K H} (h : T.Maps x y) (h' : T.Maps x' y) : x = x' := by
  obtain ⟨c, rfl, -, -, hc, -⟩ := T.maps_repr h
  obtain ⟨d, rfl, -, -, hd, -⟩ := T.maps_repr h'
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [Int.cast_injective ((hc γ).symm.trans (hd γ))]

theorem maps_simple (γ : T.source) : T.Maps (simpleRoot base γ) (simpleRoot base (T.map γ)) :=
  T.maps_map γ

/-- The coordinates of a positive root are natural numbers. -/
theorem exists_nat_repr {i : H.root} (hi : base.IsPos i) (γ : base.support) :
    ∃ n : ℕ, base.toWeightBasis.repr ((rootSystem H).root i) γ = n := by
  obtain ⟨n, hn, -⟩ := base.exists_nat_repr_of_mem_closure (Θ := base.support) subset_rfl
    ((base.isPos_iff_mem_closure i).1 hi) γ
  exact ⟨n, hn⟩

/-- The coordinates of a root are integers. -/
theorem exists_int_repr (i : H.root) (γ : base.support) :
    ∃ n : ℤ, base.toWeightBasis.repr ((rootSystem H).root i) γ = n := by
  classical
  obtain ⟨f, -, -, hf⟩ := base.exists_root_eq_sum_int i
  refine ⟨f γ, ?_⟩
  have h := (repr_sum (base := base) (u := id) Function.injective_id (fun j ↦ f j)).1 γ
  rw [hf, ← Finset.sum_coe_sort]
  exact h

theorem root_neg (i : H.root) :
    letI := (rootSystem H).indexNeg
    (rootSystem H).root (-i) = -(rootSystem H).root i := by
  let := (rootSystem H).indexNeg
  rw [RootPairing.indexNeg_neg, RootPairing.root_reflectionPerm,
    RootPairing.reflection_apply_self]

/-- A root is in the domain of the extension when its coordinates off the first set vanish. -/
theorem exists_maps_of_repr (i : H.root)
    (h : ∀ γ : base.support, γ ∉ T.source →
      base.toWeightBasis.repr ((rootSystem H).root i) γ = 0) :
    ∃ y, T.Maps ((rootSystem H).root i) y := by
  classical
  choose n hn using exists_int_repr (base := base) i
  refine ⟨_, fun γ ↦ n γ, ?_, rfl⟩
  obtain ⟨h1, h2⟩ := repr_sum (u := fun γ : T.source ↦ (γ : base.support)) Subtype.val_injective
    (fun γ ↦ n γ)
  refine base.toWeightBasis.ext_elem fun γ ↦ ?_
  by_cases hγ : γ ∈ T.source
  · rw [hn]; exact (h1 ⟨γ, hγ⟩).symm
  · rw [h γ hγ, h2 γ (by simpa using hγ)]

/-- A root is in the range of the extension when its coordinates off the second set vanish. -/
theorem exists_maps_to_of_repr (i : H.root)
    (h : ∀ γ : base.support, γ ∉ T.target →
      base.toWeightBasis.repr ((rootSystem H).root i) γ = 0) :
    ∃ x, T.Maps x ((rootSystem H).root i) := by
  classical
  choose n hn using exists_int_repr (base := base) i
  refine ⟨_, fun γ ↦ n (T.map γ), rfl, ?_⟩
  obtain ⟨h1, h2⟩ := repr_sum T.coe_map_injective (fun γ ↦ n (T.map γ))
  refine base.toWeightBasis.ext_elem fun γ ↦ ?_
  by_cases hγ : γ ∈ T.target
  · obtain ⟨j, hj⟩ := T.map.surjective ⟨γ, hγ⟩
    obtain rfl : (T.map j : base.support) = γ := congrArg Subtype.val hj
    rw [hn]; exact (h1 j).symm
  · rw [h γ hγ, h2 γ]
    rintro ⟨j, rfl⟩
    exact hγ (T.map j).2

/-- The image of a positive root that is a root is positive. -/
theorem isPos_of_maps {i j : H.root} (hi : base.IsPos i)
    (h : T.Maps ((rootSystem H).root i) ((rootSystem H).root j)) : base.IsPos j := by
  obtain ⟨c, -, -, hc, hd, -, htgt⟩ := T.maps_repr h
  refine (base.isPos_iff_mem_closure j).2 (base.mem_closure_of_repr fun γ ↦ ?_)
  by_cases hγ : γ ∈ T.target
  · obtain ⟨γ', hγ'⟩ := T.map.surjective ⟨γ, hγ⟩
    obtain rfl : (T.map γ' : base.support) = γ := congrArg Subtype.val hγ'
    obtain ⟨n, hn⟩ := exists_nat_repr hi (γ' : base.support)
    exact ⟨n, by rw [hd γ', ← hc γ', hn], fun hm ↦ absurd (T.map γ' : base.support).2 hm⟩
  · exact ⟨0, by rw [htgt γ hγ, Nat.cast_zero], fun _ ↦ rfl⟩

/-- The image of a negative root that is a root is negative. -/
theorem isPos_iff_of_maps {i j : H.root}
    (h : T.Maps ((rootSystem H).root i) ((rootSystem H).root j)) :
    base.IsPos i ↔ base.IsPos j := by
  let := (rootSystem H).indexNeg
  refine ⟨fun hi ↦ T.isPos_of_maps hi h, fun hj ↦ by_contra fun hi ↦ ?_⟩
  have hi' := (RootPairing.Base.IsPos.neg_iff_not base i).mpr hi
  refine (RootPairing.Base.IsPos.neg_iff_not base j).mp (T.isPos_of_maps hi' ?_) hj
  rw [root_neg, root_neg]
  exact T.maps_neg h

/-- Peeling a simple root off a positive root in the domain. -/
theorem maps_split {i j k : H.root} (hk : (rootSystem H).root k =
      (rootSystem H).root i + (rootSystem H).root j)
    (hi : base.IsPos i) (hj : j ∈ base.support) {y : Dual K H}
    (h : T.Maps ((rootSystem H).root k) y) :
    ∃ hjs : (⟨j, hj⟩ : base.support) ∈ T.source,
      T.Maps ((rootSystem H).root i) (y - simpleRoot base (T.map ⟨_, hjs⟩)) := by
  obtain ⟨c, -, -, -, -, hoff, -⟩ := T.maps_repr h
  have hjs : (⟨j, hj⟩ : base.support) ∈ T.source := by
    by_contra hjs
    obtain ⟨n, hn⟩ := exists_nat_repr hi (⟨j, hj⟩ : base.support)
    have h0 := hoff _ hjs
    rw [hk, map_add, Finsupp.add_apply, hn,
      show (rootSystem H).root j = (rootSystem H).root ((⟨j, hj⟩ : base.support) : H.root) from rfl,
      base.toWeightBasis_repr_root, Finsupp.single_eq_same] at h0
    exact Nat.cast_add_one_ne_zero n h0
  refine ⟨hjs, ?_⟩
  have := T.maps_add h (T.maps_neg (T.maps_simple ⟨_, hjs⟩))
  rwa [← sub_eq_add_neg, ← sub_eq_add_neg,
    show (rootSystem H).root k - simpleRoot base ⟨j, hj⟩ = (rootSystem H).root i by
      rw [hk]; exact add_sub_cancel_right _ _] at this

/-- Peeling a simple root off a positive root in the range. -/
theorem maps_split_to {i j k : H.root} (hk : (rootSystem H).root k =
      (rootSystem H).root i + (rootSystem H).root j)
    (hi : base.IsPos i) (hj : j ∈ base.support) {x : Dual K H}
    (h : T.Maps x ((rootSystem H).root k)) :
    ∃ γ : T.source, (T.map γ : base.support) = ⟨j, hj⟩ ∧
      T.Maps (x - simpleRoot base γ) ((rootSystem H).root i) := by
  obtain ⟨c, -, -, -, -, -, hoff⟩ := T.maps_repr h
  have hjt : (⟨j, hj⟩ : base.support) ∈ T.target := by
    by_contra hjt
    obtain ⟨n, hn⟩ := exists_nat_repr hi (⟨j, hj⟩ : base.support)
    have h0 := hoff _ hjt
    rw [hk, map_add, Finsupp.add_apply, hn,
      show (rootSystem H).root j = (rootSystem H).root ((⟨j, hj⟩ : base.support) : H.root) from rfl,
      base.toWeightBasis_repr_root, Finsupp.single_eq_same] at h0
    exact Nat.cast_add_one_ne_zero n h0
  obtain ⟨γ, hγ⟩ := T.map.surjective ⟨_, hjt⟩
  refine ⟨γ, congrArg Subtype.val hγ, ?_⟩
  have := T.maps_add h (T.maps_neg (T.maps_simple γ))
  rwa [← sub_eq_add_neg, ← sub_eq_add_neg, hγ,
    show (rootSystem H).root k - simpleRoot base ⟨j, hj⟩ = (rootSystem H).root i by
      rw [hk]; exact add_sub_cancel_right _ _] at this

/-- The iterates split at the left end. -/
theorem mapsPow_succ_iff {k : ℕ} {x y : Dual K H} :
    T.MapsPow (k + 1) x y ↔ ∃ z, T.Maps x z ∧ T.MapsPow k z y := by
  induction k generalizing y with
  | zero =>
    refine ⟨?_, ?_⟩
    · rintro ⟨z, (rfl : x = z), h⟩; exact ⟨y, h, rfl⟩
    · rintro ⟨z, h, (rfl : z = y)⟩; exact ⟨x, rfl, h⟩
  | succ k ih =>
    refine ⟨?_, ?_⟩
    · rintro ⟨w, hw, h⟩
      obtain ⟨z, hz, hzw⟩ := ih.1 hw
      exact ⟨z, hz, w, hzw, h⟩
    · rintro ⟨z, hz, w, hzw, h⟩
      exact ⟨w, ih.2 ⟨z, hz, hzw⟩, h⟩

/-- An iterate starts from orbits of simple roots of the same length. -/
theorem exists_orbit {k : ℕ} {x y : Dual K H} (h : T.MapsPow k x y) {δ : base.support}
    (hδ : base.toWeightBasis.repr y δ ≠ 0) :
    ∃ c : ℕ → base.support, c k = δ ∧
      ∀ i < k, ∃ hi : c i ∈ T.source, (T.map ⟨c i, hi⟩ : base.support) = c (i + 1) := by
  induction k generalizing y δ with
  | zero => exact ⟨fun _ ↦ δ, rfl, fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩
  | succ k ih =>
    obtain ⟨z, hz, hzy⟩ := h
    obtain ⟨d, -, -, hd, hd', -, htgt⟩ := T.maps_repr hzy
    have hδt : δ ∈ T.target := by_contra fun hn ↦ hδ (htgt δ hn)
    obtain ⟨γ, hγ⟩ := T.map.surjective ⟨δ, hδt⟩
    obtain rfl : (T.map γ : base.support) = δ := congrArg Subtype.val hγ
    obtain ⟨c, hck, hc⟩ := ih hz (δ := γ) (by rw [hd, ← hd']; exact hδ)
    refine ⟨fun i ↦ if i ≤ k then c i else T.map γ, by simp, fun i hi ↦ ?_⟩
    rcases (Nat.le_of_lt_succ hi).lt_or_eq with h1 | rfl
    · simp only [h1.le, Nat.succ_le_of_lt h1, if_true]
      exact hc i h1
    · simp only [le_refl, Nat.not_succ_le_self, if_true, if_false, hck]
      exact ⟨γ.2, trivial⟩

/-- Long iterates vanish. -/
theorem exists_mapsPow_bound : ∃ N : ℕ, ∀ k x y, T.MapsPow k x y → N ≤ k → y = 0 := by
  classical
  choose len ch hch0 hstep hout using T.nilpotent
  refine ⟨Finset.univ.sup len + 2, fun k x y h hk ↦ by_contra fun hy ↦ ?_⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, base.toWeightBasis.repr y δ ≠ 0 := by
    by_contra! hn
    exact hy (base.toWeightBasis.ext_elem fun δ ↦ by simp [hn δ])
  obtain ⟨c, -, hc⟩ := T.exists_orbit h hδ
  obtain ⟨h0, -⟩ := hc 0 (by omega)
  set γ : T.source := ⟨c 0, h0⟩
  have hlen : len γ ≤ Finset.univ.sup len := Finset.le_sup (Finset.mem_univ γ)
  have key : ∀ i (hi : i < len γ + 1), (ch γ ⟨i, hi⟩ : base.support) = c i := by
    intro i
    induction i with
    | zero => intro hi; exact congrArg Subtype.val (hch0 γ)
    | succ i ih =>
      intro hi
      obtain ⟨hci, hnext⟩ := hc i (by omega)
      have h1 := hstep γ ⟨i, by omega⟩
      rw [show (⟨i + 1, hi⟩ : Fin (len γ + 1)) = (⟨i, by omega⟩ : Fin (len γ)).succ from rfl,
        ← h1, ← hnext]
      exact congrArg (fun j ↦ (T.map j : base.support)) (Subtype.ext (ih (by omega)))
  obtain ⟨hl, hnext⟩ := hc (len γ) (by omega)
  obtain ⟨hl', -⟩ := hc (len γ + 1) (by omega)
  refine hout γ ?_
  rw [show ch γ (Fin.last (len γ)) = ⟨c (len γ), hl⟩ from
    Subtype.ext (key (len γ) (Nat.lt_succ_self _)), hnext]
  exact hl'

end LieAlgebra.BelavinDrinfeldTriple
