import Canon.Lemmas.LambdaLattice.ToCommutingSquares

/-!
# Traces of λ-lattices of commuting squares

A trace of a λ-lattice of commuting squares `G` is a normalised, positive and faithful trace on
its union that all the horizontal and vertical expectations of `G` preserve
(`CommutingSquareLattice.IsTrace`). A λ-lattice of commuting squares has at most one trace, and it
has one exactly when it is the λ-lattice of commuting squares under a tracial λ-lattice: the
trace-preserving conditional expectations onto the algebras `A i j` are composites of the
expectations of `G`, and the commuting square conditions of `G` are those of the tracial
λ-lattice.

## Main definitions

* `CommutingSquareLattice.IsTrace G tr`: `tr` is a trace of `G`.
* `CommutingSquareLattice.IsTrace.cond`: the conditional expectation of the union onto `A i j`
  that preserves the trace.
* `CommutingSquareLattice.IsTrace.toLambdaLattice`: the tracial λ-lattice of a λ-lattice of
  commuting squares with a trace.

## Main statements

* `CommutingSquareLattice.IsTrace.toCommutingSquareLattice_toLambdaLattice`: the λ-lattice of
  commuting squares under that tracial λ-lattice is `G`.
* `LambdaLattice.isTrace_toCommutingSquareLattice`: the trace of a tracial λ-lattice is a trace
  of the λ-lattice of commuting squares under it.
* `CommutingSquareLattice.IsTrace.eq`: a λ-lattice of commuting squares has at most one trace.
* `LambdaLattice.toCommutingSquareLattice_injective`: a tracial λ-lattice is determined by the
  λ-lattice of commuting squares under it.
* `CommutingSquareLattice.exists_toCommutingSquareLattice_eq_iff`: a λ-lattice of commuting
  squares comes from a tracial λ-lattice exactly when it has a trace.
-/

open Module

namespace CommutingSquareLattice

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

/-- A trace of a λ-lattice of commuting squares: a linear functional on the union that is
normalised, has the trace property, is strictly positive on `star x * x` for `x ≠ 0`, and is
preserved by every horizontal and every vertical expectation. -/
structure IsTrace (G : CommutingSquareLattice 𝔄) (tr : 𝔄 →ₗ[ℂ] ℂ) : Prop where
  /-- The trace is normalised. -/
  tr_one : tr 1 = 1
  /-- The trace property. -/
  tr_mul_comm : ∀ x y, tr (x * y) = tr (y * x)
  /-- The trace is positive and faithful. -/
  tr_star_mul_self_pos : ∀ x, x ≠ 0 → ∃ r : ℝ, 0 < r ∧ tr (star x * x) = r
  /-- The horizontal expectations preserve the trace. -/
  tr_condR : ∀ i j (x : G.alg i (j + 1)), tr (G.condR i j x : 𝔄) = tr (x : 𝔄)
  /-- The vertical expectations preserve the trace. -/
  tr_condL : ∀ i j (x : G.alg i j), tr (G.condL i j x : 𝔄) = tr (x : 𝔄)

/-- Two λ-lattices of commuting squares with the same algebras, Jones projections, modulus and
expectations are equal. -/
theorem ext_of_er_el {G G' : CommutingSquareLattice 𝔄} (halg : G.alg = G'.alg)
    (he : G.e = G'.e) (hm : G.modulus = G'.modulus)
    (hR : ∀ i j x, x ∈ G.alg i (j + 1) → G.er i j x = G'.er i j x)
    (hL : ∀ i j x, x ∈ G.alg i j → G.el i j x = G'.el i j x) : G = G' := by
  obtain ⟨alg, condR, condL, e, modulus⟩ := G
  obtain ⟨alg', condR', condL', e', modulus'⟩ := G'
  simp only at halg he hm
  subst halg he hm
  have hR' : condR = condR' := by
    funext i j
    ext x
    have h1 := hR i j x x.2
    rw [er_eq _ x.2, er_eq _ x.2] at h1
    exact h1
  have hL' : condL = condL' := by
    funext i j
    ext x
    have h1 := hL i j x x.2
    rw [el_eq _ x.2, el_eq _ x.2] at h1
    exact h1
  subst hR' hL'
  rfl

namespace IsTrace

variable {G : CommutingSquareLattice 𝔄} {tr : 𝔄 →ₗ[ℂ] ℂ} (h : G.IsTrace tr)

include h

/-- The horizontal expectations preserve the traces against `A i j`. -/
theorem tr_er_mul {i j : ℕ} {x y : 𝔄} (hx : x ∈ G.alg i (j + 1)) (hy : y ∈ G.alg i j) :
    tr (G.er i j x * y) = tr (x * y) := by
  have hxy : x * y ∈ G.alg i (j + 1) := mul_mem hx (G.alg_le_succ i j hy)
  rw [← G.er_mul_right hx hy, G.er_eq hxy]
  exact h.tr_condR i j ⟨x * y, hxy⟩

/-- The vertical expectations preserve the traces against `A (i + 1) j`. -/
theorem tr_el_mul {i j : ℕ} {x y : 𝔄} (hx : x ∈ G.alg i j) (hy : y ∈ G.alg (i + 1) j) :
    tr (G.el i j x * y) = tr (x * y) := by
  have hxy : x * y ∈ G.alg i j := mul_mem hx (G.alg_succ_le i j hy)
  rw [← G.el_mul_right hx hy, G.el_eq hxy]
  exact h.tr_condL i j ⟨x * y, hxy⟩

/-- The trace separates the elements of a star-subalgebra: two of them with the same traces
against the subalgebra are equal. -/
theorem eq_of_tr_mul_eq {S : StarSubalgebra ℂ 𝔄} {y y' : 𝔄} (hy : y ∈ S) (hy' : y' ∈ S)
    (hyy : ∀ z ∈ S, tr (y * z) = tr (y' * z)) : y = y' := by
  by_contra hne
  have hw : star (y - y') ≠ 0 := fun h0 => hne (sub_eq_zero.1 (star_eq_zero.1 h0))
  obtain ⟨r, hr, hr'⟩ := h.tr_star_mul_self_pos _ hw
  rw [star_star, sub_mul, map_sub, hyy _ (star_mem (sub_mem hy hy')), sub_self] at hr'
  exact hr.ne' (Complex.ofReal_eq_zero.1 hr'.symm)

/-- Every element of `A i n` has an expectation in `A i j`. -/
theorem exists_row (i j n : ℕ) {x : 𝔄} (hx : x ∈ G.alg i n) :
    ∃ y ∈ G.alg i j, ∀ z ∈ G.alg i j, tr (y * z) = tr (x * z) := by
  induction n generalizing x with
  | zero => exact ⟨x, G.alg_mono i 0 i j le_rfl (Nat.zero_le j) hx, fun _ _ => rfl⟩
  | succ m ih =>
    rcases Nat.lt_or_ge m j with hmj | hjm
    · exact ⟨x, G.alg_mono i (m + 1) i j le_rfl hmj hx, fun _ _ => rfl⟩
    · obtain ⟨y, hy, hyz⟩ := ih (G.er_mem i m x)
      exact ⟨y, hy, fun z hz => by
        rw [hyz z hz, h.tr_er_mul hx (G.alg_mono i j i m le_rfl hjm hz)]⟩

/-- Every element of `A 0 j` has an expectation in `A i j`. -/
theorem exists_col (i j : ℕ) {x : 𝔄} (hx : x ∈ G.alg 0 j) :
    ∃ y ∈ G.alg i j, ∀ z ∈ G.alg i j, tr (y * z) = tr (x * z) := by
  induction i with
  | zero => exact ⟨x, hx, fun _ _ => rfl⟩
  | succ i ih =>
    obtain ⟨y, hy, hyz⟩ := ih
    exact ⟨G.el i j y, G.el_mem i j y, fun z hz => by
      rw [h.tr_el_mul hy hz, hyz z (G.alg_succ_le i j hz)]⟩

/-- Every element of the union has an expectation in `A i j`. -/
theorem exists_cond (i j : ℕ) (x : 𝔄) :
    ∃ y ∈ G.alg i j, ∀ z ∈ G.alg i j, tr (y * z) = tr (x * z) := by
  obtain ⟨n, hn⟩ := G.exists_mem_alg x
  obtain ⟨y₀, hy₀, hyz₀⟩ := h.exists_row 0 j n hn
  obtain ⟨y, hy, hyz⟩ := h.exists_col i j hy₀
  exact ⟨y, hy, fun z hz => by
    rw [hyz z hz, hyz₀ z (G.alg_mono i j 0 j (Nat.zero_le i) le_rfl hz)]⟩

/-- The conditional expectation of the union onto `A i j` that preserves the trace. -/
noncomputable def cond (i j : ℕ) : 𝔄 →ₗ[ℂ] 𝔄 where
  toFun x := (h.exists_cond i j x).choose
  map_add' x y :=
    h.eq_of_tr_mul_eq (h.exists_cond i j (x + y)).choose_spec.1
      (add_mem (h.exists_cond i j x).choose_spec.1 (h.exists_cond i j y).choose_spec.1)
      fun z hz => by
        rw [(h.exists_cond i j (x + y)).choose_spec.2 z hz, add_mul, add_mul, map_add, map_add,
          (h.exists_cond i j x).choose_spec.2 z hz, (h.exists_cond i j y).choose_spec.2 z hz]
  map_smul' c x :=
    h.eq_of_tr_mul_eq (h.exists_cond i j (c • x)).choose_spec.1
      ((G.alg i j).smul_mem (h.exists_cond i j x).choose_spec.1 c)
      fun z hz => by
        rw [(h.exists_cond i j (c • x)).choose_spec.2 z hz, RingHom.id_apply, smul_mul_assoc,
          smul_mul_assoc, map_smul, map_smul, (h.exists_cond i j x).choose_spec.2 z hz]

/-- The conditional expectation takes its values in `A i j`. -/
theorem cond_mem (i j : ℕ) (x : 𝔄) : h.cond i j x ∈ G.alg i j :=
  (h.exists_cond i j x).choose_spec.1

/-- The conditional expectation preserves the traces against `A i j`. -/
theorem tr_cond_mul (i j : ℕ) (x : 𝔄) {z : 𝔄} (hz : z ∈ G.alg i j) :
    tr (h.cond i j x * z) = tr (x * z) :=
  (h.exists_cond i j x).choose_spec.2 z hz

/-- The conditional expectation of `x` is the only element of `A i j` with the traces of `x`
against `A i j`. -/
theorem cond_eq {i j : ℕ} {x y : 𝔄} (hy : y ∈ G.alg i j)
    (hyz : ∀ z ∈ G.alg i j, tr (y * z) = tr (x * z)) : h.cond i j x = y :=
  h.eq_of_tr_mul_eq (h.cond_mem i j x) hy fun z hz => by rw [h.tr_cond_mul i j x hz, hyz z hz]

/-- The conditional expectation onto `A i j` fixes `A i j`. -/
theorem cond_of_mem {i j : ℕ} {x : 𝔄} (hx : x ∈ G.alg i j) : h.cond i j x = x :=
  h.cond_eq hx fun _ _ => rfl

/-- On `A i (j + 1)` the conditional expectation onto `A i j` is the horizontal expectation. -/
theorem cond_eq_er {i j : ℕ} {x : 𝔄} (hx : x ∈ G.alg i (j + 1)) : h.cond i j x = G.er i j x :=
  h.cond_eq (G.er_mem i j x) fun _ hz => h.tr_er_mul hx hz

/-- On `A i j` the conditional expectation onto `A (i + 1) j` is the vertical expectation. -/
theorem cond_eq_el {i j : ℕ} {x : 𝔄} (hx : x ∈ G.alg i j) : h.cond (i + 1) j x = G.el i j x :=
  h.cond_eq (G.el_mem i j x) fun _ hz => h.tr_el_mul hx hz

/-- The commuting squares: the conditional expectation onto `A i j` carries `A k l` into
`A k j`, for `i ≤ k ≤ j ≤ l`. -/
theorem cond_mem_of_mem {i j k l : ℕ} (hik : i ≤ k) (hkj : k ≤ j) (hjl : j ≤ l) {x : 𝔄}
    (hx : x ∈ G.alg k l) : h.cond i j x ∈ G.alg k j := by
  induction l generalizing x with
  | zero =>
    obtain rfl : j = 0 := Nat.le_zero.1 hjl
    rw [h.cond_of_mem (G.alg_mono k 0 i 0 hik le_rfl hx)]
    exact hx
  | succ m ih =>
    rcases Nat.lt_or_ge m j with hmj | hjm
    · obtain rfl : j = m + 1 := le_antisymm hjl hmj
      rw [h.cond_of_mem (G.alg_mono k (m + 1) i (m + 1) hik le_rfl hx)]
      exact hx
    · have hx' : x ∈ G.alg i (m + 1) := G.alg_mono k (m + 1) i (m + 1) hik le_rfl hx
      have h1 : h.cond i j x = h.cond i j (G.er i m x) :=
        h.cond_eq (h.cond_mem i j _) fun z hz => by
          rw [h.tr_cond_mul i j _ hz, h.tr_er_mul hx' (G.alg_mono i j i m le_rfl hjm hz)]
      rw [h1]
      exact ih hjm (G.er_mem_of_mem hik (hkj.trans hjm) hx)

/-- The commuting square relations of the trace-preserving conditional expectations. -/
theorem cond_cond {i j k l : ℕ} (hik : i ≤ k) (hkj : k ≤ j) (hjl : j ≤ l) (x : 𝔄) :
    h.cond i j (h.cond k l x) = h.cond k j x :=
  (h.cond_eq (h.cond_mem_of_mem hik hkj hjl (h.cond_mem k l x)) fun z hz => by
    rw [h.tr_cond_mul i j _ (G.alg_mono k j i j hik le_rfl hz),
      h.tr_cond_mul k l x (G.alg_mono k j k l le_rfl hjl hz)]).symm

/-- **The tracial λ-lattice of a λ-lattice of commuting squares with a trace**: the same
algebras, Jones projections and modulus, with the given trace and the conditional expectations
that preserve it. -/
noncomputable def toLambdaLattice : LambdaLattice 𝔄 where
  alg := G.alg
  tr := tr
  cond := h.cond
  e := G.e
  modulus := G.modulus
  alg_eq_bot := G.alg_eq_bot
  alg_mono := G.alg_mono
  alg_finite := G.alg_finite
  exists_mem_alg := G.exists_mem_alg
  tr_one := h.tr_one
  tr_mul_comm := h.tr_mul_comm
  tr_star_mul_self_pos := h.tr_star_mul_self_pos
  cond_mem := h.cond_mem
  tr_cond_mul i j x _ hz := h.tr_cond_mul i j x hz
  cond_cond _ _ _ _ hik hkj hjl x := h.cond_cond hik hkj hjl x
  e_zero := G.e_zero
  e_mem := G.e_mem
  e_isStarProjection := G.e_isStarProjection
  e_mul_comm := G.e_mul_comm
  modulus_pos := G.modulus_pos
  e_mul_e_succ_mul_e := G.e_mul_e_succ_mul_e
  e_succ_mul_e_mul_e_succ := G.e_succ_mul_e_mul_e_succ
  e_mul_mul_e i j hij x hx := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_of_lt hij)
    rw [Nat.add_sub_cancel, h.cond_eq_er hx]
    exact G.e_mul_mul_e_eq (Nat.le_of_succ_le_succ hij) hx
  e_mul_mul_e' i j hi hij x hx := by
    rw [h.cond_eq_el hx]
    exact G.e_mul_mul_e_eq' hi hij hx
  finrank_alg_succ := G.finrank_alg_succ
  finrank_alg_mul_e := G.finrank_alg_mul_e
  cond_e i j hij := by
    rw [h.cond_eq_er (G.e_mem_alg hij le_rfl)]
    exact G.er_e hij
  cond_e' j k hj hjk := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
    rw [h.cond_eq_el (G.e_mem_alg le_rfl hjk)]
    exact G.el_e hjk

/-- The trace of the tracial λ-lattice is the given trace. -/
theorem toLambdaLattice_tr : h.toLambdaLattice.tr = tr := rfl

/-- **A λ-lattice of commuting squares with a trace is the λ-lattice of commuting squares under
its tracial λ-lattice.** -/
theorem toCommutingSquareLattice_toLambdaLattice :
    h.toLambdaLattice.toCommutingSquareLattice = G :=
  ext_of_er_el rfl rfl rfl
    (fun _ _ _ hx =>
      (h.toLambdaLattice.toCommutingSquareLattice_er hx).trans (h.cond_eq_er hx))
    (fun _ _ _ hx =>
      (h.toLambdaLattice.toCommutingSquareLattice_el hx).trans (h.cond_eq_el hx))

omit h in
/-- **A λ-lattice of commuting squares has at most one trace.** -/
protected theorem eq {tr' : 𝔄 →ₗ[ℂ] ℂ} (h : G.IsTrace tr) (h' : G.IsTrace tr') : tr = tr' := by
  have key : ∀ d i n : ℕ, n = i + d → ∀ x ∈ G.alg i n, tr x = tr' x := by
    intro d
    induction d with
    | zero =>
      intro i n hn x hx
      rw [G.alg_eq_bot i n (by omega), StarSubalgebra.mem_bot] at hx
      obtain ⟨c, rfl⟩ := hx
      rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, h.tr_one, h'.tr_one]
    | succ d ih =>
      intro i n hn x hx
      have h1 := h.tr_el_mul hx (one_mem (G.alg (i + 1) n))
      have h2 := h'.tr_el_mul hx (one_mem (G.alg (i + 1) n))
      rw [mul_one, mul_one] at h1 h2
      rw [← h1, ← h2]
      exact ih (i + 1) n (by omega) _ (G.el_mem i n x)
  ext x
  obtain ⟨n, hn⟩ := G.exists_mem_alg x
  exact key n 0 n (Nat.zero_add n).symm x hn

end IsTrace

end CommutingSquareLattice

namespace LambdaLattice

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

/-- The trace of a tracial λ-lattice is a trace of the λ-lattice of commuting squares under
it. -/
theorem isTrace_toCommutingSquareLattice (L : LambdaLattice 𝔄) :
    L.toCommutingSquareLattice.IsTrace L.tr where
  tr_one := L.tr_one
  tr_mul_comm := L.tr_mul_comm
  tr_star_mul_self_pos := L.tr_star_mul_self_pos
  tr_condR i j x := L.tr_cond i j x
  tr_condL i j x := L.tr_cond (i + 1) j x

/-- **A tracial λ-lattice is determined by the λ-lattice of commuting squares under it.** -/
theorem toCommutingSquareLattice_injective :
    Function.Injective (toCommutingSquareLattice (𝔄 := 𝔄)) := by
  intro L L' hLL
  have htr : L.tr = L'.tr :=
    (hLL ▸ L.isTrace_toCommutingSquareLattice).eq L'.isTrace_toCommutingSquareLattice
  have halg : L.alg = L'.alg := congrArg CommutingSquareLattice.alg hLL
  have he : L.e = L'.e := congrArg CommutingSquareLattice.e hLL
  have hm : L.modulus = L'.modulus := congrArg CommutingSquareLattice.modulus hLL
  have hcond : L.cond = L'.cond := by
    funext i j
    ext x
    refine L.cond_eq_of_tr_mul_eq (halg ▸ L'.cond_mem i j x) fun z hz => ?_
    rw [htr]
    exact L'.tr_cond_mul i j x z (halg ▸ hz)
  obtain ⟨alg, tr, cond, e, modulus⟩ := L
  obtain ⟨alg', tr', cond', e', modulus'⟩ := L'
  simp only at htr halg he hm hcond
  subst htr halg he hm hcond
  rfl

end LambdaLattice

namespace CommutingSquareLattice

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

/-- **A λ-lattice of commuting squares comes from a tracial λ-lattice exactly when it has a
trace.** -/
theorem exists_toCommutingSquareLattice_eq_iff (G : CommutingSquareLattice 𝔄) :
    (∃ L : LambdaLattice 𝔄, L.toCommutingSquareLattice = G) ↔ ∃ tr, G.IsTrace tr :=
  ⟨fun ⟨L, hL⟩ => ⟨L.tr, hL ▸ L.isTrace_toCommutingSquareLattice⟩,
    fun ⟨_, h⟩ => ⟨h.toLambdaLattice, h.toCommutingSquareLattice_toLambdaLattice⟩⟩

/-- A trace of a λ-lattice of commuting squares passes to an isomorphic one: it is carried over by
the inverse of the isomorphism. -/
theorem IsTrace.of_isomorphic {𝔅 : Type*} [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]
    {G : CommutingSquareLattice 𝔄} {G' : CommutingSquareLattice 𝔅} {tr : 𝔄 →ₗ[ℂ] ℂ}
    (h : G.IsTrace tr) (hiso : G.Isomorphic G') : ∃ tr', G'.IsTrace tr' := by
  obtain ⟨φ, hmem, -, hR, hL⟩ := hiso
  have hmem' : ∀ i j (y : 𝔅), y ∈ G'.alg i j → φ.symm y ∈ G.alg i j := fun i j y hy =>
    (hmem i j (φ.symm y)).mpr (by rwa [φ.apply_symm_apply])
  refine ⟨tr ∘ₗ φ.symm.toAlgEquiv.toLinearMap, ?_, fun x y => ?_, fun x hx => ?_,
    fun i j y => ?_, fun i j y => ?_⟩
  · change tr (φ.symm 1) = 1
    rw [map_one, h.tr_one]
  · change tr (φ.symm (x * y)) = tr (φ.symm (y * x))
    rw [map_mul φ.symm, map_mul φ.symm, h.tr_mul_comm]
  · have hx' : φ.symm x ≠ 0 := fun h0 => hx (by simpa using congrArg φ h0)
    obtain ⟨r, hr, hrx⟩ := h.tr_star_mul_self_pos (φ.symm x) hx'
    refine ⟨r, hr, ?_⟩
    change tr (φ.symm (star x * x)) = r
    rw [map_mul φ.symm, map_star φ.symm, hrx]
  · change tr (φ.symm (G'.condR i j y : 𝔅)) = tr (φ.symm (y : 𝔅))
    have hRx := hR i j ⟨φ.symm (y : 𝔅), hmem' i (j + 1) y y.2⟩ y (φ.apply_symm_apply _)
    rw [← hRx, φ.symm_apply_apply]
    exact h.tr_condR i j ⟨φ.symm (y : 𝔅), hmem' i (j + 1) y y.2⟩
  · change tr (φ.symm (G'.condL i j y : 𝔅)) = tr (φ.symm (y : 𝔅))
    have hLx := hL i j ⟨φ.symm (y : 𝔅), hmem' i j y y.2⟩ y (φ.apply_symm_apply _)
    rw [← hLx, φ.symm_apply_apply]
    exact h.tr_condL i j ⟨φ.symm (y : 𝔅), hmem' i j y y.2⟩

/-- Isomorphic λ-lattices of commuting squares have a trace together. -/
theorem Isomorphic.exists_isTrace {𝔅 : Type*} [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅]
    [StarModule ℂ 𝔅] {G : CommutingSquareLattice 𝔄} {G' : CommutingSquareLattice 𝔅}
    (h : G.Isomorphic G') : (∃ tr, G.IsTrace tr) ↔ ∃ tr', G'.IsTrace tr' :=
  ⟨fun ⟨_, ht⟩ => ht.of_isomorphic h, fun ⟨_, ht⟩ => ht.of_isomorphic h.symm⟩

end CommutingSquareLattice
