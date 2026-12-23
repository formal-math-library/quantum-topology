import Canon.Lemmas.QuantumGroup.DCK.PositiveCoordinates

/-!
# Strings of root vectors at the identity of the `l`-centre

The cotangent space at the identity of the `l`-centre `Z₀` of a quantum group at a root of unity is
a Lie algebra.  The vectors of a simple root and of its opposite act on it like the generators of
`sl₂`, so a root that is not simple is reached from a lower root by the vector of a simple root.

## Main statements

* `exists_linBracket_ne_zero`: the vector of a root that is not simple occurs in the bracket of the
  vector of a simple root with that of a lower root.
-/

noncomputable section

open QuantumGroup QuantumGroup.Uq

namespace FurtherTheorems.PointedHopf

variable {I k : Type*} [Field k] {C : CartanDatum I} {w : List I}

/-- A root has a positive product with a simple root. -/
theorem exists_latticeForm_pos (hw : C.IsReducedWord w) (r : Fin w.length) :
    ∃ i, 0 < C.latticeForm (C.wordRoot w r) (Finsupp.single i 1) := by
  by_contra! h
  have h1 : C.latticeForm (C.wordRoot w r) (C.wordRoot w r) = 2 * C.d (w.get r) := by
    rw [CartanDatum.wordRoot, C.latticeForm_wordProd, C.latticeForm_single_single, C.cartan_diag]
    ring
  have h2 : C.latticeForm (C.wordRoot w r) (C.wordRoot w r) =
      (C.wordRoot w r).sum fun i n => n * C.latticeForm (C.wordRoot w r) (Finsupp.single i 1) := by
    conv_lhs => rw [← Finsupp.sum_single (C.wordRoot w r), map_finsuppSum]
    refine Finsupp.sum_congr fun i _ => ?_
    rw [Finsupp.sum_single, C.latticeForm_single_right, C.latticeForm_single_right, one_mul]
  have h3 : (C.wordRoot w r).sum (fun i n =>
      n * C.latticeForm (C.wordRoot w r) (Finsupp.single i 1)) ≤ 0 :=
    Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hw.wordRoot_nonneg C r i) (h i)
  have := C.d_pos (w.get r)
  omega

/-- An operator on the string of a vector that it kills. -/
theorem apply_pow_succ {V : Type*} [AddCommGroup V] [Module k V] {e f : V →ₗ[k] V} {v : V}
    {c : ℕ → k} (h0 : e v = 0)
    (h : ∀ j, e (f ((f ^ j) v)) = f (e ((f ^ j) v)) + c j • (f ^ j) v) (j : ℕ) :
    e ((f ^ (j + 1)) v) = (∑ t ∈ Finset.range (j + 1), c t) • (f ^ j) v := by
  induction j with
  | zero => simpa [h0] using h 0
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, h, ih, map_smul, Finset.sum_range_succ _ (j + 1), add_smul,
      ← Module.End.mul_apply f, ← pow_succ']

/-- Two nonzero nonnegative elements of the root lattice do not add up to a simple root. -/
theorem add_ne_single {a b : I →₀ ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ha0 : a ≠ 0) (hb0 : b ≠ 0) (i : I) :
    a + b ≠ Finsupp.single i 1 := fun h => by
  have h0 : ∀ j, j ≠ i → a j = 0 ∧ b j = 0 := fun j hj => by
    have h1 := DFunLike.congr_fun h j
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hj] at h1
    exact (add_eq_zero_iff_of_nonneg (ha j) (hb j)).1 h1
  have h1 := DFunLike.congr_fun h i
  rw [Finsupp.add_apply, Finsupp.single_eq_same] at h1
  have h2 : a i ≠ 0 := fun h2 => ha0 (Finsupp.ext fun j => by
    rcases eq_or_ne j i with rfl | hj
    exacts [h2, (h0 j hj).1])
  have h3 : b i ≠ 0 := fun h3 => hb0 (Finsupp.ext fun j => by
    rcases eq_or_ne j i with rfl | hj
    exacts [h3, (h0 j hj).2])
  have h4 : 0 ≤ a i := ha i
  have h5 : 0 ≤ b i := hb i
  omega

/-- The vector of a root is not zero. -/
theorem rootVec_ne_zero (r : Fin w.length) : rootVec k w (.inl r) ≠ 0 := fun h => by
  rw [rootVec_inl] at h
  exact one_ne_zero ((Pi.single_eq_same (M := fun _ => k) r 1).symm.trans
    (congrFun (congrArg (fun u => u.2.2) h) r))

variable [Fintype I] [DecidableEq I] [CharZero k] {ζ : kˣ} {l : ℕ} (hC : C.IsFiniteType)
  (hl : 1 < l) (hodd : Odd l) (hd : ∀ i, l.Coprime (C.d i))
  (hζ : IsPrimitiveRoot (ζ : k) l) (hw : C.IsLongestWord w)
include hC hl hodd hd hζ hw

/-- A vector of the degree of a root is a multiple of its root vector. -/
theorem exists_eq_smul_rootVec {s : Fin w.length}
    {u : (Fin w.length → k) × (I → k) × (Fin w.length → k)}
    (hu : ∀ ν, linBracket hC hl hodd hd hζ hw u (torusVector k w ν) =
      torusEigenvalue k C ζ l (C.wordRoot w s) ν • u) : ∃ a : k, u = a • rootVec k w (.inl s) := by
  have key : ∀ (δ : I →₀ ℤ) (a : k), δ ≠ C.wordRoot w s →
      (∀ ν, torusEigenvalue k C ζ l δ ν * a = torusEigenvalue k C ζ l (C.wordRoot w s) ν * a) →
      a = 0 := fun δ a hδ h => by
    obtain ⟨ν, hν⟩ := exists_torusEigenvalue_ne_zero (k := k) (ζ := ζ) (l := l) hw (by omega)
      (sub_ne_zero.2 hδ)
    refine (mul_eq_zero.1 (?_ : torusEigenvalue k C ζ l (δ - C.wordRoot w s) ν * a =
      0)).resolve_left hν
    have h1 := torusEigenvalue_add (C := C) ζ l (δ - C.wordRoot w s) (C.wordRoot w s) ν
    rw [sub_add_cancel] at h1
    linear_combination h ν - a * h1
  simp only [linBracket_torusVector, Prod.ext_iff, funext_iff] at hu
  have hpos := hw.1.wordRoot_nonneg C
  rw [rootVec_inl]
  refine ⟨u.2.2 s, Prod.ext (funext fun r => ?_) (Prod.ext (funext fun i => ?_)
    (funext fun r => ?_))⟩
  · rw [Prod.smul_fst, smul_zero]
    refine key (-C.wordRoot w r) _ (fun h => ?_) fun ν => (hu ν).1 r
    exact C.wordRoot_ne_zero w s (le_antisymm (h ▸ neg_nonpos.2 (hpos r)) (hpos s))
  · rw [Prod.smul_snd, Prod.smul_fst, smul_zero]
    refine key 0 _ (C.wordRoot_ne_zero w s).symm fun ν => ?_
    have h := (hu ν).2.1 i
    simpa [torusEigenvalue] using h
  · change u.2.2 r = u.2.2 s * Pi.single (M := fun _ => k) s 1 r
    rcases eq_or_ne r s with rfl | hrs
    · rw [Pi.single_eq_same, mul_one]
    · rw [Pi.single_eq_of_ne hrs, mul_zero]
      exact key _ _ (fun h => hrs (hw.1.wordRoot_injective C h)) fun ν => (hu ν).2.2 r

/-- **A root that is not simple is reached from a lower one by a simple root vector.** -/
theorem exists_linBracket_ne_zero {r : Fin w.length}
    (hr : ∀ i, C.wordRoot w r ≠ Finsupp.single i 1) :
    ∃ (i : I) (p s : Fin w.length), C.wordRoot w p = Finsupp.single i 1 ∧
      C.wordRoot w p + C.wordRoot w s = C.wordRoot w r ∧
      (linBracket hC hl hodd hd hζ hw (rootVec k w (.inl p)) (rootVec k w (.inl s))).2.2 r ≠ 0 := by
  obtain ⟨i, hi⟩ := exists_latticeForm_pos hw.1 r
  obtain ⟨p, hp⟩ := hw.exists_wordRoot_eq_single C i
  obtain ⟨c, hc, hxy⟩ := exists_linBracket_rootVec_neg hC hl hodd hd hζ hw p
  set B := linBracket hC hl hodd hd hζ hw
  set α : I →₀ ℤ := Finsupp.single i 1
  set γ := C.wordRoot w r
  set e := B (rootVec k w (.inl p))
  set f := B (rootVec k w (.inr p))
  -- the degrees
  have he : ∀ (δ : I →₀ ℤ) u, (∀ ν, B u (torusVector k w ν) = torusEigenvalue k C ζ l δ ν • u) →
      ∀ ν, B (e u) (torusVector k w ν) = torusEigenvalue k C ζ l (α + δ) ν • e u := fun δ u hu =>
    hp ▸ linBracket_weight hC hl hodd hd hζ hw
      (linBracket_rootVec_torusVector hC hl hodd hd hζ hw (.inl p)) hu
  have hf : ∀ (δ : I →₀ ℤ) u, (∀ ν, B u (torusVector k w ν) = torusEigenvalue k C ζ l δ ν • u) →
      ∀ ν, B (f u) (torusVector k w ν) = torusEigenvalue k C ζ l (-α + δ) ν • f u := fun δ u hu =>
    hp ▸ linBracket_weight hC hl hodd hd hζ hw
      (linBracket_rootVec_torusVector hC hl hodd hd hζ hw (.inr p)) hu
  -- the commutator
  set κ : k := c * ((l : k) * l * ((ζ⁻¹ : kˣ) : k)) with hκ
  have hcomm : ∀ (δ : I →₀ ℤ) u,
      (∀ ν, B u (torusVector k w ν) = torusEigenvalue k C ζ l δ ν • u) →
      e (f u) = f (e u) + (κ * (C.latticeForm δ α : ℤ)) • u := fun δ u hu => by
    have h := linBracket_jacobi hC hl hodd hd hζ hw (rootVec k w (.inl p)) (rootVec k w (.inr p)) u
    rw [hxy, map_smul, LinearMap.smul_apply,
      linBracket_swap hC hl hodd hd hζ hw u (torusVector k w _), hu, hp, add_comm] at h
    rw [show e (f u) = _ from h, smul_neg, smul_smul, ← neg_smul]
    congr 2
    rw [torusEigenvalue, hκ]
    push_cast
    ring
  -- the top of the string
  have hE : ∀ j : ℕ, ∀ ν, B ((e ^ j) (rootVec k w (.inl r))) (torusVector k w ν) =
      torusEigenvalue k C ζ l (j • α + γ) ν • (e ^ j) (rootVec k w (.inl r)) := fun j => by
    induction j with
    | zero =>
      rw [zero_smul, zero_add]
      exact linBracket_rootVec_torusVector hC hl hodd hd hζ hw (.inl r)
    | succ j ih =>
      rw [pow_succ', Module.End.mul_apply, succ_nsmul', add_assoc]
      exact he _ _ ih
  have hγ := hw.1.wordRoot_nonneg C r
  have hα : 0 ≤ α := Finsupp.single_nonneg.2 zero_le_one
  obtain ⟨J, hv0, hev⟩ : ∃ J, (e ^ J) (rootVec k w (.inl r)) ≠ 0 ∧
      (e ^ (J + 1)) (rootVec k w (.inl r)) = 0 := by
    by_contra! h
    have hne : ∀ n, (e ^ n) (rootVec k w (.inl r)) ≠ 0 := fun n => by
      induction n with
      | zero => exact rootVec_ne_zero r
      | succ n ih => exact h n ih
    have hroot : ∀ n : ℕ, ∃ q, rootCoordinateWeight C w q = n • α + γ := fun n => by
      by_contra! h'
      refine hne n (eq_zero_of_weight hC hl hodd hd hζ hw (hE n) (fun h0 => ?_) h')
      exact C.wordRoot_ne_zero w r (le_antisymm (h0 ▸ le_add_of_nonneg_left (nsmul_nonneg hα n)) hγ)
    choose q hq using hroot
    refine not_injective_infinite_finite q fun m n hmn => ?_
    have h1 := DFunLike.congr_fun (add_right_cancel ((hq m).symm.trans ((congrArg _ hmn).trans
      (hq n)))) i
    simpa [α] using h1
  set v := (e ^ J) (rootVec k w (.inl r)) with hv
  rw [pow_succ', Module.End.mul_apply, ← hv] at hev
  -- the way down
  have hF : ∀ j : ℕ, ∀ ν, B ((f ^ j) v) (torusVector k w ν) =
      torusEigenvalue k C ζ l (j • -α + (J • α + γ)) ν • (f ^ j) v := fun j => by
    induction j with
    | zero =>
      rw [zero_smul, zero_add]
      exact hE J
    | succ j ih =>
      rw [pow_succ', Module.End.mul_apply, succ_nsmul', add_assoc]
      exact hf _ _ ih
  have hstring := apply_pow_succ hev fun j => hcomm _ _ (hF j)
  have hsum : ∀ j ≤ J, ∑ t ∈ Finset.range (j + 1),
      κ * (C.latticeForm (t • -α + (J • α + γ)) α : ℤ) ≠ 0 := fun j hj => by
    rw [← Finset.mul_sum, ← Int.cast_sum]
    refine mul_ne_zero (mul_ne_zero hc (mul_ne_zero ?_ (Units.ne_zero _)))
      (Int.cast_ne_zero.2 (Finset.sum_pos (fun t ht => ?_) (by simp)).ne')
    · have : (l : k) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      exact mul_ne_zero this this
    · have h1 : C.latticeForm α α = 2 * C.d i := by
        rw [C.latticeForm_single_single, C.cartan_diag]
        ring
      have h2 : 0 ≤ ((J : ℤ) - t) * C.d i :=
        mul_nonneg (by have := Finset.mem_range.1 ht; omega) (Int.natCast_nonneg _)
      simp only [map_add, map_nsmul, map_neg, AddMonoidHom.add_apply, AddMonoidHom.nsmul_apply,
        AddMonoidHom.neg_apply, h1, nsmul_eq_mul]
      linarith
  have hne : ∀ j ≤ J + 1, (f ^ j) v ≠ 0 := fun j => by
    induction j with
    | zero => exact fun _ => hv0
    | succ j ih =>
      intro hj h0
      have h1 := hstring j
      rw [h0, map_zero] at h1
      exact smul_ne_zero (hsum j (Nat.le_of_succ_le_succ hj)) (ih (Nat.le_of_succ_le hj)) h1.symm
  have hdeg : (J + 1) • -α + (J • α + γ) = γ - α := by
    rw [succ_nsmul, smul_neg]
    abel
  obtain ⟨q, hq⟩ : ∃ q, rootCoordinateWeight C w q = γ - α := by
    by_contra! h
    exact hne (J + 1) le_rfl (eq_zero_of_weight hC hl hodd hd hζ hw (hdeg ▸ hF (J + 1))
      (sub_ne_zero.2 (hr i)) h)
  rcases q with s | s
  · refine ⟨i, p, s, hp, ?_, fun h0 => ?_⟩
    · rw [hp, show C.wordRoot w s = γ - α from hq, add_sub_cancel]
    obtain ⟨a, ha⟩ := exists_eq_smul_rootVec hC hl hodd hd hζ hw (s := s)
      (u := (f ^ (J + 1)) v) (by
        rw [show C.wordRoot w s = γ - α from hq, ← hdeg]
        exact hF (J + 1))
    obtain ⟨b, hb⟩ := exists_eq_smul_rootVec hC hl hodd hd hζ hw (s := r) (u := (f ^ J) v) (by
        have h1 := hF J
        rwa [smul_neg, neg_add_cancel_left] at h1)
    have h1 := hstring J
    rw [ha, hb, map_smul, smul_smul] at h1
    have h2 := congrFun (congrArg (fun u => u.2.2) h1) r
    rw [rootVec_inl r] at h2
    change a * (e (rootVec k w (.inl s))).2.2 r = _ * Pi.single (M := fun _ => k) r 1 r at h2
    rw [h0, mul_zero, Pi.single_eq_same, mul_one] at h2
    refine mul_ne_zero (hsum J le_rfl) (fun hb0 => hne J (Nat.le_succ J) ?_) h2.symm
    rw [hb, hb0, zero_smul]
  · exact absurd (show C.wordRoot w s + γ = α by
      rw [← neg_neg (C.wordRoot w s), show -C.wordRoot w s = γ - α from hq]
      abel) (add_ne_single (hw.1.wordRoot_nonneg C s) hγ (C.wordRoot_ne_zero w s)
        (C.wordRoot_ne_zero w r) i)

end FurtherTheorems.PointedHopf

end
