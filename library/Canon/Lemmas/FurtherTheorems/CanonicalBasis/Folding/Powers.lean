import Canon.Lemmas.FurtherTheorems.CanonicalBasis.Folding.Monomials
import Canon.Lemmas.FurtherTheorems.CanonicalBasis.Folding.Words

/-!
# Words and monomials in divided powers

A word with repeated letters is a multiple of a monomial in divided powers by quantum factorials.
The same holds for the word of the fibres.

* `FurtherTheorems.CanonicalBasis.powerWord`: the word.
* `FurtherTheorems.CanonicalBasis.mk_word_powerWord`
* `FurtherTheorems.CanonicalBasis.mk_word_foldList_powerWord`
-/

namespace FurtherTheorems.CanonicalBasis

open QuantumGroup LusztigAlgebraB

variable {I : Type*}

/-- The word in which the letters of a list are repeated. -/
def powerWord (l : List I) (s : List ℕ) : List I :=
  (l.zip s).flatMap fun p => List.replicate p.2 p.1

variable (C : CartanDatum I)

/-- The letters of the fibre of a vertex. -/
def fibre (i : I) : List (FoldVertex C) := List.ofFn fun s => ⟨i, s⟩

/-- The letters of a fibre are orthogonal. -/
theorem pairwise_fibre (i : I) :
    (fibre C i).Pairwise fun u v => u ≠ v ∧ (unfold C).pairing u v = 0 := by
  refine List.pairwise_ofFn.2 fun s t hst => ?_
  have hne : (⟨i, s⟩ : FoldVertex C) ≠ ⟨i, t⟩ := fun h => hst.ne (by simpa using h)
  exact ⟨hne, pairing_unfold_of_vertex_eq C rfl hne⟩

/-- The rotation permutes the letters of a fibre. -/
theorem map_rotation_fibre_perm (i : I) : ((fibre C i).map (rotation C)).Perm (fibre C i) := by
  rw [fibre, List.map_ofFn]
  exact (finRotate (C.d i)).ofFn_comp_perm fun s => (⟨i, s⟩ : FoldVertex C)

/-- The powers of the rotation act transitively on a fibre. -/
theorem exists_rotation_pow_eq [Fintype I] {i : I} {x y : FoldVertex C} (hx : x ∈ fibre C i)
    (hy : y ∈ fibre C i) : ∃ k : ℕ, (rotation C ^ k) x = y := by
  obtain ⟨s, rfl⟩ := List.mem_ofFn.1 hx
  obtain ⟨t, rfl⟩ := List.mem_ofFn.1 hy
  have h := eq_of_finRotate (f := fun t => (rotation C).SameCycle ⟨i, s⟩ ⟨i, t⟩)
    (fun t => propext (Equiv.Perm.sameCycle_apply_right (f := rotation C) (y := ⟨i, t⟩))) s t
  obtain ⟨k, -, hk⟩ := (h.mp (Equiv.Perm.SameCycle.refl _ _)).exists_pow_eq'
  exact ⟨k, hk⟩

variable {C} in
/-- A composite of words is a multiple of a product, if its parts are multiples of the factors. -/
theorem mk_word_flatMap {α : Type*} {g : α → List I} {c : α → RatFunc ℚ} {y : α → LusztigAlgebraB C}
    (h : ∀ a, mk C (LusztigFree.word (g a)) = c a • y a) (l : List α) :
    mk C (LusztigFree.word (l.flatMap g)) = (l.map c).prod • (l.map y).prod := by
  induction l with
  | nil => rw [List.flatMap_nil, LusztigFree.word_nil, map_one, List.map_nil, List.map_nil,
      List.prod_nil, List.prod_nil, one_smul]
  | cons a l ih => rw [List.flatMap_cons, LusztigFree.word_append, map_mul, ih, h, List.map_cons,
      List.map_cons, List.prod_cons, List.prod_cons, smul_mul_smul_comm]

/-- A power of a word of orthogonal letters is a multiple of the product of the divided powers. -/
theorem mk_word_pow {w : List I} (hw : w.Pairwise fun u v => u ≠ v ∧ C.pairing u v = 0) (n : ℕ) :
    mk C (LusztigFree.word w) ^ n = (w.map fun i => qFactorial
      (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) n).prod • wordPower C w n := by
  rw [mk_word_eq_prod]
  induction w with
  | nil => simp [wordPower]
  | cons i w ih =>
    obtain ⟨hi, hw⟩ := List.pairwise_cons.1 hw
    have hc : Commute (theta C i) (w.map (theta C)).prod :=
      Commute.list_prod_right _ _ fun x hx => by
        obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
        exact commute_theta (hi v hv).1 (hi v hv).2
    rw [List.map_cons, List.prod_cons, hc.mul_pow, ih hw, theta_pow_eq_smul_dividedPower,
      smul_mul_smul_comm, List.map_cons, List.prod_cons, wordPower, wordPower, List.map_cons,
      List.prod_cons]
    rfl

/-- The factor of a word with repeated letters is not zero. -/
theorem prod_qFactorial_ne_zero (L : List (I × ℕ)) :
    (L.map fun p => qFactorial (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d p.1)
      p.2).prod ≠ 0 := fun h => by
  obtain ⟨p, -, hp⟩ := List.mem_map.1 (List.prod_eq_zero_iff.1 h)
  exact qFactorial_ne_zero _ (pow_zpow_eq_one _ ratFuncX_zpow_eq_one (C.d_pos p.1).ne') _ hp

/-- The factor of a word of fibres with repeated letters is not zero. -/
theorem prod_qFactorial_pow_ne_zero (L : List (I × ℕ)) :
    (L.map fun p => qFactorial (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) p.2 ^
      C.d p.1).prod ≠ 0 := fun h => by
  obtain ⟨p, -, hp⟩ := List.mem_map.1 (List.prod_eq_zero_iff.1 h)
  exact pow_ne_zero _ (qFactorial_ne_zero _ ratFuncX_zpow_eq_one _) hp

/-- A word with repeated letters is a multiple of a monomial in divided powers. -/
theorem mk_word_powerWord (l : List I) (s : List ℕ) :
    mk C (LusztigFree.word (powerWord l s)) = ((l.zip s).map fun p =>
      qFactorial (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d p.1) p.2).prod •
        monomial C (fun i => [i]) l s := by
  refine mk_word_flatMap (fun p => ?_) _
  have h := mk_word_pow C (List.pairwise_singleton (fun u v => u ≠ v ∧ C.pairing u v = 0) p.1) p.2
  rw [List.map_singleton, List.prod_singleton] at h
  rw [← h, mk_word_eq_prod, mk_word_eq_prod, List.map_replicate, List.prod_replicate,
    List.map_singleton, List.prod_singleton]

/-- A word of fibres with repeated letters is a multiple of a monomial in divided powers. -/
theorem mk_word_foldList_powerWord (l : List I) (s : List ℕ) :
    mk (unfold C) (LusztigFree.word (foldList C (powerWord l s))) = ((l.zip s).map fun p =>
      qFactorial (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) p.2 ^ C.d p.1).prod •
        monomial (unfold C) (fibre C) l s := by
  rw [powerWord, foldList, List.flatMap_assoc]
  refine mk_word_flatMap (fun p => ?_) _
  have h1 := mk_word_flatMap (C := unfold C) (g := fibre C) (c := fun _ => 1)
    (fun i => (one_smul _ _).symm) (List.replicate p.2 p.1)
  rw [List.map_replicate, List.map_replicate, List.prod_replicate, List.prod_replicate, one_pow,
    one_smul, mk_word_pow] at h1
  · refine h1.trans (congrArg (· • _) ?_)
    rw [List.prod_eq_pow_card _ (qFactorial (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      p.2), List.length_map, fibre, List.length_ofFn]
    intro x hx
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 hx
    exact congrArg (qFactorial · p.2) (pow_one _)
  · exact pairwise_fibre C p.1

end FurtherTheorems.CanonicalBasis
