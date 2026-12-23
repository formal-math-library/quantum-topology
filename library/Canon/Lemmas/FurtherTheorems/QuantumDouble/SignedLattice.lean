import Canon.Lemmas.FurtherTheorems.QuantumDouble.MutationRelations

/-!
# The lattice maps of a quantum mutation for both signs

For a feed with multipliers `1` the monomial part of the quantum mutation of the double in a
direction `k` may be taken with either sign: the map for the opposite matrix differs from the one
for the matrix by the transvections of `X k` and of `X̃ k`.

## Main definitions and results

* `FurtherTheorems.QuantumDouble.tVec`: the vector of a monomial in the elements `X̃ k`.
* `FurtherTheorems.QuantumDouble.latticeMap_neg`: the lattice map for the opposite matrix.
* `FurtherTheorems.QuantumDouble.form_latticeMap_sign`: the lattice map for either sign is an
  isometry.
-/

noncomputable section

namespace FurtherTheorems.QuantumDouble

open Cluster Cluster.Feed Cluster.Feed.QuantumTorus Cluster.IsQuantumDouble

variable {I : Type*} [Fintype I] [DecidableEq I] {f g : Feed I}

omit [DecidableEq I] in
/-- The scales `N / d` of a feed with multipliers `1` are `1`. -/
theorem scale_eq_one (hf : ∀ k, f.d k = 1) (k : I) : lcmD f / f.d k = 1 := by
  have h : lcmD f ∣ 1 := by
    unfold lcmD
    refine Finset.lcm_dvd fun n hn => ?_
    obtain ⟨j, rfl⟩ := (Set.Finite.mem_toFinset _).1 hn
    rw [hf]
    exact dvd_rfl
  rw [hf, Nat.dvd_one.1 h]

/-- The form against `X k`. -/
theorem form_inr (hf : ∀ k, f.d k = 1) (k : I) (x : I ⊕ I → ℤ) :
    (doubleFeed f).torusForm x (Pi.single (Sum.inr k) 1) =
      ∑ i, f.ε i k * x (Sum.inr i) - x (Sum.inl k) := by
  rw [form_single_inr, scale_eq_one hf, Nat.cast_one, one_mul, expX_apply]

/-- The form against `X̃ k`. -/
theorem form_tilde (hf : ∀ k, f.d k = 1) (k : I) (x : I ⊕ I → ℤ) :
    (doubleFeed f).torusForm x (tildeVec f k) = -x (Sum.inl k) := by
  rw [form_tildeVec, scale_eq_one hf, Nat.cast_one, one_mul, expT_apply]

/-- The vector of the monomial in the elements `X̃ k` with the exponents `c k`. -/
def tVec (f : Feed I) (c : I → ℤ) : I ⊕ I → ℤ :=
  ∑ k, c k • tildeVec f k

/-- The entries of the vector of a monomial in the elements `X̃ k` at the generators `X`. -/
theorem tVec_inr (f : Feed I) (c : I → ℤ) (j : I) : tVec f c (Sum.inr j) = c j := by
  simp [tVec, tildeVec, Pi.single_apply]

/-- The form against a monomial in the elements `X̃ k`. -/
theorem form_tVec (hf : ∀ k, f.d k = 1) (c : I → ℤ) (x : I ⊕ I → ℤ) :
    (doubleFeed f).torusForm x (tVec f c) = -∑ k, c k * x (Sum.inl k) := by
  simp only [tVec, map_sum, map_zsmul, form_tilde hf, smul_eq_mul, mul_neg, Finset.sum_neg_distrib]

/-- The monomials in the elements `X̃ k` are orthogonal to those in the elements `X k`. -/
theorem form_tVec_inr (hf : ∀ k, f.d k = 1) (c c' : I → ℤ) :
    (doubleFeed f).torusForm (tVec f c) (Sum.elim 0 c') = 0 := by
  rw [Skein.form_antisymm (doubleFeed f).torusForm_self, form_tVec hf]
  simp

/-- The lattice map for the opposite matrix. -/
theorem latticeMap_neg (hf : ∀ k, f.d k = 1) (k : I) (x : I ⊕ I → ℤ) :
    latticeMap (-f.ε) k x = latticeMap f.ε k x -
      (doubleFeed f).torusForm (latticeMap f.ε k x) (Pi.single (Sum.inr k) 1) •
        Pi.single (Sum.inr k) 1 +
      (doubleFeed f).torusForm (latticeMap f.ε k x) (tildeVec f k) • tildeVec f k := by
  have h1 : (doubleFeed f).torusForm (latticeMap f.ε k x) (tildeVec f k) = x (Sum.inl k) := by
    rw [form_tildeVec, scale_eq_one hf, Nat.cast_one, one_mul, expT_latticeMap]
  have h2 : (doubleFeed f).torusForm (latticeMap f.ε k x) (Pi.single (Sum.inr k) 1) =
      ∑ i, f.ε i k * x (Sum.inr i) + x (Sum.inl k) := by
    rw [form_single_inr, scale_eq_one hf, Nat.cast_one, one_mul, expX_latticeMap]
  have hmax : ∀ a : ℤ, max (-a) 0 = max a 0 - a := fun a => by omega
  rw [h1, h2]
  ext (j | j)
  · simp only [latticeMap_apply_inl, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      tildeVec, Sum.elim_inl]
    rcases eq_or_ne j k with rfl | hj
    · simp [coeffB_self, ε_self]
    · rw [coeffB_of_ne _ hj, coeffB_of_ne _ hj, Matrix.neg_apply, hmax (-f.ε k j)]
      simp
      ring
  · simp only [latticeMap_apply_inr, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      tildeVec, Sum.elim_inr]
    rcases eq_or_ne j k with rfl | hj
    · have h3 : ∑ i, coeffX (-f.ε) j i * x (Sum.inr i) =
          ∑ i, coeffX f.ε j i * x (Sum.inr i) - ∑ i, f.ε i j * x (Sum.inr i) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rcases eq_or_ne i j with rfl | hi
        · rw [coeffX_self, coeffX_self, ε_self]
          ring
        · rw [coeffX_of_ne _ hi, coeffX_of_ne _ hi, Matrix.neg_apply, hmax]
          ring
      simp [h3]
      ring
    · simp [hj]

/-- The lattice map for a sign `s` is an isometry. -/
theorem form_latticeMap_sign (hf : ∀ k, f.d k = 1) {k : I} (hd : g.d = f.d)
    (hε : g.ε = matrixMutation id f.ε k) {s : ℤ} (hs : s = 1 ∨ s = -1) (x y : I ⊕ I → ℤ) :
    (doubleFeed f).torusForm (latticeMap (s • f.ε) k x) (latticeMap (s • f.ε) k y) =
      (doubleFeed g).torusForm x y := by
  rcases hs with rfl | rfl
  · rw [one_smul, form_latticeMap f g k hd hε]
  · have h0 := (doubleFeed f).torusForm_self
    have h1 : (doubleFeed f).torusForm (Pi.single (Sum.inr k) 1) (tildeVec f k) = 0 := by
      rw [form_tilde hf]
      simp
    have h2 := Skein.form_antisymm h0 (tildeVec f k) (Pi.single (Sum.inr k) 1)
    rw [h1, neg_zero] at h2
    rw [neg_one_smul, latticeMap_neg hf, latticeMap_neg hf, ← form_latticeMap f g k hd hε]
    set x' := latticeMap f.ε k x
    set y' := latticeMap f.ε k y
    simp only [map_add, map_sub, map_zsmul, AddMonoidHom.add_apply, AddMonoidHom.sub_apply,
      AddMonoidHom.smul_apply, h0, h1, h2, smul_eq_mul, Skein.form_antisymm h0 _ y']
    ring

/-- The lattice map for a sign `s` on the vector of `X̃ l`. -/
theorem latticeMap_sign_tildeVec (hf : ∀ k, f.d k = 1) {k : I}
    (hε : g.ε = matrixMutation id f.ε k) {s : ℤ} (hs : s = 1 ∨ s = -1) (l : I) :
    latticeMap (s • f.ε) k (tildeVec g l) = if l = k then -tildeVec f k else
      tildeVec f l + max (s * f.ε l k) 0 • tildeVec f k := by
  have h1 : latticeMap f.ε k (tildeVec g l) = if l = k then -tildeVec f k else
      tildeVec f l + max (f.ε l k) 0 • tildeVec f k := by
    split_ifs with h
    · subst h
      exact latticeMap_tildeVec f g l hε
    · exact latticeMap_tildeVec_of_ne f g h hε
  rcases hs with rfl | rfl
  · rw [one_smul, one_mul, h1]
  · have h2 : ∀ j, (doubleFeed f).torusForm (tildeVec f j) (Pi.single (Sum.inr k) 1) = 0 :=
      fun j => by rw [form_single_inr, expX_tildeVec_apply, mul_zero]
    have h3 : ∀ j, (doubleFeed f).torusForm (tildeVec f j) (tildeVec f k) = -f.ε j k := fun j => by
      rw [form_tilde hf]
      rfl
    rw [neg_one_smul, latticeMap_neg hf, h1]
    split_ifs with h
    · simp [h2, h3, ε_self]
    · simp only [map_add, map_zsmul, AddMonoidHom.add_apply, AddMonoidHom.smul_apply, h2, h3,
        ε_self, smul_zero, add_zero, zero_smul, sub_zero, neg_zero, add_assoc, ← add_smul,
        neg_one_mul]
      congr 2
      omega

/-- The exponents of the generators `B` under the lattice map. -/
theorem latticeMap_elim (ε : Matrix I I ℤ) (k : I) (a : I → ℤ) :
    latticeMap ε k (Sum.elim a 0) = Sum.elim (fun j => a j + a k * coeffB ε k j) 0 := by
  ext (j | j)
  · rw [latticeMap_apply_inl]
    rfl
  · rw [latticeMap_apply_inr]
    simp

end FurtherTheorems.QuantumDouble
