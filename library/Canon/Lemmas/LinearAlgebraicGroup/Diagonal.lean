/-
Diagonal matrices in the group of invertible complex matrices with its Zariski topology.
-/
import Canon.Lemmas.LinearAlgebraicGroup.Basic
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Algebra.Polynomial.Roots

/-!
# Diagonal matrices and the Zariski topology of `GL n ℂ`

Further facts about the Zariski topology on the group of invertible complex matrices and about
diagonal matrices in it, on top of `Canon.Lemmas.LinearAlgebraicGroup.Basic`.

* Points are Zariski closed; two distinct points do not form a connected set, and a finite
  preconnected set has at most one point.
* Matrices that are conjugated to diagonal matrices by one and the same matrix commute; a matrix
  commuting with a diagonal matrix with distinct entries is diagonal; a unipotent matrix that is
  conjugate to a diagonal matrix is the identity.
* The trivial subgroup, and for an index type with one element the whole group, are closed,
  connected and diagonal; the group of the powers of minus the identity is closed.
* Conjugations of `GL n ℂ` are continuous for the Zariski topology: they carry regular functions
  to regular functions.
* In `GL₁(ℂ)` a regular function is a polynomial in the entry divided by a power of the entry,
  so a Zariski closed subset is finite or everything.
* The diagonal matrices of determinant one in `GL₂(ℂ)` form a Zariski closed and Zariski
  connected set.
-/

namespace LinearAlgebraicGroup

open Matrix
open scoped Topology

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The common zero set of a family of regular functions is Zariski closed. -/
theorem isClosed_zariski_setOf_forall_eq_zero {ι : Type*} (F : ι → GL n ℂ → ℂ)
    (hF : ∀ a, F a ∈ regularFunctions n ℂ) :
    IsClosed[zariskiTopology n ℂ] {g : GL n ℂ | ∀ a, F a g = 0} := by
  have h := isClosed_zariskiTopology_setOf ℂ (Set.range F) (by
    rintro _ ⟨a, rfl⟩
    exact hF a)
  convert h using 1
  ext g
  simp

/-- Points of `GL n ℂ` are closed in the Zariski topology. -/
theorem isClosed_zariski_singleton (g₀ : GL n ℂ) :
    IsClosed[zariskiTopology n ℂ] ({g₀} : Set (GL n ℂ)) := by
  have h := isClosed_zariski_setOf_forall_eq_zero (n := n)
    (fun (p : n × n) (g : GL n ℂ) => (g : Matrix n n ℂ) p.1 p.2 - (g₀ : Matrix n n ℂ) p.1 p.2)
    (fun p => Subalgebra.sub_mem _ (entry_mem_regularFunctions ℂ p.1 p.2)
      (Subalgebra.algebraMap_mem _ ((g₀ : Matrix n n ℂ) p.1 p.2)))
  convert h using 1
  ext g
  simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq, Prod.forall, sub_eq_zero]
  exact ⟨fun h i j => by rw [h], fun h => Units.ext (Matrix.ext h)⟩

/-- Two invertible matrices that one matrix conjugates to diagonal matrices commute. -/
theorem mul_comm_of_isDiag_conj (P s t : GL n ℂ)
    (hs : ((P * s * P⁻¹ : GL n ℂ) : Matrix n n ℂ).IsDiag)
    (ht : ((P * t * P⁻¹ : GL n ℂ) : Matrix n n ℂ).IsDiag) : s * t = t * s := by
  have hcomm : P * s * P⁻¹ * (P * t * P⁻¹) = P * t * P⁻¹ * (P * s * P⁻¹) := by
    apply Units.ext
    change ((P * s * P⁻¹ : GL n ℂ) : Matrix n n ℂ) * ((P * t * P⁻¹ : GL n ℂ) : Matrix n n ℂ) =
      ((P * t * P⁻¹ : GL n ℂ) : Matrix n n ℂ) * ((P * s * P⁻¹ : GL n ℂ) : Matrix n n ℂ)
    rw [← hs.diagonal_diag, ← ht.diagonal_diag, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_comm _ _
  have h1 : s * t = P⁻¹ * (P * s * P⁻¹ * (P * t * P⁻¹)) * P := by group
  have h2 : t * s = P⁻¹ * (P * t * P⁻¹ * (P * s * P⁻¹)) * P := by group
  rw [h1, h2, hcomm]

/-- A matrix that commutes with a diagonal matrix with pairwise distinct diagonal entries is
diagonal. -/
theorem isDiag_of_mul_diagonal_eq (d : n → ℂ) (hd : Function.Injective d) (A : Matrix n n ℂ)
    (h : A * diagonal d = diagonal d * A) : A.IsDiag := by
  intro i j hij
  have h1 := congrFun (congrFun h i) j
  rw [mul_diagonal, diagonal_mul] at h1
  have h2 : A i j * (d j - d i) = 0 := by linear_combination h1
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact h3
  · exact absurd (hd (sub_eq_zero.1 h3)) (Ne.symm hij)

/-- There are pairwise distinct invertible complex numbers indexed by any finite type. -/
theorem exists_injective_units (n : Type*) [Fintype n] :
    ∃ d : n → ℂˣ, Function.Injective fun i => (d i : ℂ) := by
  refine ⟨fun i => Units.mk0 (((Fintype.equivFin n i : ℕ) : ℂ) + 1)
    (Nat.cast_add_one_ne_zero _), fun i j hij => ?_⟩
  have h1 : ((Fintype.equivFin n i : ℕ) : ℂ) = ((Fintype.equivFin n j : ℕ) : ℂ) :=
    add_right_cancel hij
  exact (Fintype.equivFin n).injective (Fin.ext (Nat.cast_injective h1))

/-- An invertible matrix that is conjugate to a diagonal matrix and unipotent is the identity. -/
theorem eq_one_of_isDiag_conj_of_isNilpotent (P u : GL n ℂ)
    (h : ((P * u * P⁻¹ : GL n ℂ) : Matrix n n ℂ).IsDiag)
    (hu : IsNilpotent ((u : Matrix n n ℂ) - 1)) : u = 1 := by
  obtain ⟨k, hk⟩ := hu
  set A : Matrix n n ℂ := ((P * u * P⁻¹ : GL n ℂ) : Matrix n n ℂ) with hA
  have hconj : A - 1 =
      (P : Matrix n n ℂ) * ((u : Matrix n n ℂ) - 1) * ((P⁻¹ : GL n ℂ) : Matrix n n ℂ) := by
    rw [hA, Units.val_mul, Units.val_mul, mul_sub, sub_mul, mul_one, Units.mul_inv]
  have hpow : (A - 1) ^ k = 0 := by
    rw [hconj, Units.conj_pow, hk, mul_zero, zero_mul]
  have hdiag : A - 1 = diagonal fun i => A i i - 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij, h hij]
  rw [hdiag, diagonal_pow] at hpow
  have hentry : ∀ i, A i i = 1 := by
    intro i
    have h1 := congrFun (congrFun hpow i) i
    rw [diagonal_apply_eq, Pi.pow_apply] at h1
    exact sub_eq_zero.1 (IsNilpotent.eq_zero ⟨k, h1⟩)
  have hA1 : A = 1 := by
    rw [← h.diagonal_diag, ← diagonal_one]
    congr 1
    funext i
    exact hentry i
  have hu1 : P * u * P⁻¹ = 1 := Units.ext hA1
  calc u = P⁻¹ * (P * u * P⁻¹) * P := by group
    _ = 1 := by rw [hu1]; group

/-- The product of two diagonal matrices is diagonal. -/
theorem isDiag_mul_of_isDiag {A B : Matrix n n ℂ} (hA : A.IsDiag) (hB : B.IsDiag) :
    (A * B).IsDiag := by
  rw [← hA.diagonal_diag, ← hB.diagonal_diag, diagonal_mul_diagonal]
  exact isDiag_diagonal _

/-- The inverse of an invertible diagonal matrix is diagonal. -/
theorem isDiag_inv_of_isDiag {g : GL n ℂ} (hg : (g : Matrix n n ℂ).IsDiag) :
    ((g⁻¹ : GL n ℂ) : Matrix n n ℂ).IsDiag := by
  obtain ⟨d, rfl⟩ : g ∈ Set.range (diagonalUnit : (n → ℂˣ) → GL n ℂ) := by
    rw [range_diagonalUnit]
    exact hg
  exact isDiag_diagonal _

/-- In `GL n ℂ` with `n` nonempty, minus the identity is not the identity. -/
theorem neg_one_ne_one_generalLinear [Nonempty n] : (-1 : GL n ℂ) ≠ 1 := by
  intro h
  obtain ⟨i⟩ := ‹Nonempty n›
  have h1 := congrArg (fun g : GL n ℂ => (g : Matrix n n ℂ) i i) h
  simp only [Units.val_neg, Units.val_one, one_apply_eq] at h1
  norm_num at h1

/-- The powers of minus the identity are the identity and minus the identity. -/
theorem eq_one_or_eq_neg_one_of_mem_zpowers {x : GL n ℂ}
    (hx : x ∈ Subgroup.zpowers (-1 : GL n ℂ)) : x = 1 ∨ x = -1 := by
  have key : ∀ k : ℤ, (-1 : GL n ℂ) ^ k = 1 ∨ (-1 : GL n ℂ) ^ k = -1 := by
    intro k
    induction k using Int.induction_on with
    | zero => exact Or.inl (zpow_zero _)
    | succ i ih =>
      rw [zpow_add_one]
      rcases ih with h | h
      · exact Or.inr (by rw [h, one_mul])
      · exact Or.inl (by rw [h, neg_mul_neg, one_mul])
    | pred i ih =>
      rw [zpow_sub_one, inv_neg_one]
      rcases ih with h | h
      · exact Or.inr (by rw [h, one_mul])
      · exact Or.inl (by rw [h, neg_mul_neg, one_mul])
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
  exact key k

/-- The group `{1, -1}` of the powers of minus the identity is Zariski closed. -/
theorem isClosed_zariski_zpowers_neg_one :
    IsClosed[zariskiTopology n ℂ] ((Subgroup.zpowers (-1 : GL n ℂ)) : Set (GL n ℂ)) := by
  have h : ((Subgroup.zpowers (-1 : GL n ℂ)) : Set (GL n ℂ)) = {1} ∪ {-1} := by
    ext x
    constructor
    · intro hx
      exact (eq_one_or_eq_neg_one_of_mem_zpowers hx).imp id id
    · rintro (rfl | rfl)
      · exact one_mem _
      · exact Subgroup.mem_zpowers _
  rw [h]
  let _ : TopologicalSpace (GL n ℂ) := zariskiTopology n ℂ
  exact (isClosed_zariski_singleton (1 : GL n ℂ)).union
    (isClosed_zariski_singleton (-1 : GL n ℂ))

/-- A subset of `GL n ℂ` that consists of two distinct points is not preconnected for the
Zariski topology. -/
theorem not_isPreconnected_zariski_of_pair {a b : GL n ℂ} (hab : a ≠ b) {s : Set (GL n ℂ)}
    (hs : ∀ x ∈ s, x = a ∨ x = b) (ha : a ∈ s) (hb : b ∈ s) :
    ¬ @IsPreconnected _ (zariskiTopology n ℂ) s := by
  intro h
  obtain ⟨x, -, hxa, hxb⟩ := (@isPreconnected_closed_iff _ (zariskiTopology n ℂ) s).1 h {a} {b}
    (isClosed_zariski_singleton a) (isClosed_zariski_singleton b)
    (fun x hx => (hs x hx).imp id id) ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
  exact hab (hxa.symm.trans hxb)

/-- The trivial subgroup of `GL n ℂ` is Zariski closed, Zariski connected and consists of
diagonal matrices. -/
theorem closed_connected_diagonalisable_bot :
    IsClosed[zariskiTopology n ℂ] ((⊥ : Subgroup (GL n ℂ)) : Set (GL n ℂ)) ∧
      @IsConnected _ (zariskiTopology n ℂ) ((⊥ : Subgroup (GL n ℂ)) : Set (GL n ℂ)) ∧
        ∃ P : GL n ℂ, ∀ t ∈ (⊥ : Subgroup (GL n ℂ)),
          ((P * t * P⁻¹ : GL n ℂ) : Matrix n n ℂ).IsDiag := by
  refine ⟨?_, ?_, 1, fun t ht => ?_⟩
  · rw [Subgroup.coe_bot]
    exact isClosed_zariski_singleton 1
  · rw [Subgroup.coe_bot]
    exact @isConnected_singleton _ (zariskiTopology n ℂ) 1
  · rw [Subgroup.mem_bot.1 ht]
    simp

/-- For an index type with at most one element, the whole group `GL n ℂ` is Zariski closed,
Zariski connected and consists of diagonal matrices. -/
theorem closed_connected_diagonalisable_top [Subsingleton n] :
    IsClosed[zariskiTopology n ℂ] ((⊤ : Subgroup (GL n ℂ)) : Set (GL n ℂ)) ∧
      @IsConnected _ (zariskiTopology n ℂ) ((⊤ : Subgroup (GL n ℂ)) : Set (GL n ℂ)) ∧
        ∃ P : GL n ℂ, ∀ t ∈ (⊤ : Subgroup (GL n ℂ)),
          ((P * t * P⁻¹ : GL n ℂ) : Matrix n n ℂ).IsDiag := by
  have huniv : ((⊤ : Subgroup (GL n ℂ)) : Set (GL n ℂ)) =
      {g : GL n ℂ | (g : Matrix n n ℂ).IsDiag} := by
    ext g
    simp [isDiag_of_subsingleton]
  refine ⟨?_, ?_, 1, fun t _ => isDiag_of_subsingleton _⟩
  · rw [huniv]
    exact isClosed_zariskiTopology_setOf_isDiag
  · rw [huniv]
    exact isConnected_zariskiTopology_setOf_isDiag

/-- A regular function composed with a conjugation of `GL n ℂ` is regular. -/
theorem comp_conj_mem_regularFunctions (Q : GL n ℂ) {f : GL n ℂ → ℂ}
    (hf : f ∈ regularFunctions n ℂ) :
    (fun g : GL n ℂ => f (Q * g * Q⁻¹)) ∈ regularFunctions n ℂ := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    rcases hf with ⟨⟨i, j⟩, rfl⟩ | rfl
    · have h : (fun g : GL n ℂ => ((Q * g * Q⁻¹ : GL n ℂ) : Matrix n n ℂ) i j) =
          ∑ k, ∑ l, algebraMap ℂ (GL n ℂ → ℂ) ((Q : Matrix n n ℂ) i k) *
            (fun g : GL n ℂ => (g : Matrix n n ℂ) k l) *
              algebraMap ℂ (GL n ℂ → ℂ) (((Q⁻¹ : GL n ℂ) : Matrix n n ℂ) l j) := by
        funext g
        simp only [Units.val_mul, Matrix.mul_apply, Finset.sum_apply, Pi.mul_apply,
          Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
      rw [h]
      exact Subalgebra.sum_mem _ fun k _ => Subalgebra.sum_mem _ fun l _ =>
        Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
          (entry_mem_regularFunctions ℂ k l)) (Subalgebra.algebraMap_mem _ _)
    · have h : (fun g : GL n ℂ => (((Q * g * Q⁻¹ : GL n ℂ) : Matrix n n ℂ).det)⁻¹) =
          fun g : GL n ℂ => ((g : Matrix n n ℂ).det)⁻¹ := by
        funext g
        rw [Units.val_mul, Units.val_mul, Matrix.det_units_conj]
      rw [h]
      exact Algebra.subset_adjoin (Or.inr rfl)
  | algebraMap r => exact Subalgebra.algebraMap_mem _ r
  | add f g _ _ hf hg => exact Subalgebra.add_mem _ hf hg
  | mul f g _ _ hf hg => exact Subalgebra.mul_mem _ hf hg

/-- The preimage of a Zariski closed set under a conjugation of `GL n ℂ` is Zariski closed. -/
theorem isClosed_zariski_preimage_conj (Q : GL n ℂ) {Z : Set (GL n ℂ)}
    (hZ : IsClosed[zariskiTopology n ℂ] Z) :
    IsClosed[zariskiTopology n ℂ] ((fun g : GL n ℂ => Q * g * Q⁻¹) ⁻¹' Z) := by
  obtain ⟨S, rfl⟩ := (AlgebraicSet.isClosed_iff (regularFunctions n ℂ) Z).1 hZ
  have h := isClosed_zariski_setOf_forall_eq_zero (n := n)
    (fun (f : S) (g : GL n ℂ) => (f.1 : GL n ℂ → ℂ) (Q * g * Q⁻¹))
    (fun f => comp_conj_mem_regularFunctions Q f.1.2)
  convert h using 1
  ext g
  simp [AlgebraicSet.zeroLocus]

/-- Conjugations of `GL n ℂ` are continuous for the Zariski topology. -/
theorem continuous_zariski_conj (Q : GL n ℂ) :
    @Continuous _ _ (zariskiTopology n ℂ) (zariskiTopology n ℂ)
      (fun g : GL n ℂ => Q * g * Q⁻¹) :=
  (@continuous_iff_isClosed _ _ (zariskiTopology n ℂ) (zariskiTopology n ℂ) _).2
    fun _ hZ => isClosed_zariski_preimage_conj Q hZ

/-- The image of a Zariski connected set under a conjugation of `GL n ℂ` is Zariski
connected. -/
theorem isConnected_zariski_image_conj (Q : GL n ℂ) {s : Set (GL n ℂ)}
    (hs : @IsConnected _ (zariskiTopology n ℂ) s) :
    @IsConnected _ (zariskiTopology n ℂ) ((fun g : GL n ℂ => Q * g * Q⁻¹) '' s) := by
  let _ : TopologicalSpace (GL n ℂ) := zariskiTopology n ℂ
  exact hs.image _ (continuous_zariski_conj Q).continuousOn

/-- A regular function on `GL₁(ℂ)` is a polynomial in the matrix entry divided by a power of
the entry. -/
theorem exists_polynomial_of_mem_regularFunctions_one {f : GL (Fin 1) ℂ → ℂ}
    (hf : f ∈ regularFunctions (Fin 1) ℂ) :
    ∃ (p : Polynomial ℂ) (m : ℕ), ∀ g : GL (Fin 1) ℂ,
      f g * ((g : Matrix (Fin 1) (Fin 1) ℂ) 0 0) ^ m =
        p.eval ((g : Matrix (Fin 1) (Fin 1) ℂ) 0 0) := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    rcases hf with ⟨⟨i, j⟩, rfl⟩ | rfl
    · refine ⟨Polynomial.X, 0, fun g => ?_⟩
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      simp
    · refine ⟨1, 1, fun g => ?_⟩
      have hdet : (g : Matrix (Fin 1) (Fin 1) ℂ).det ≠ 0 := (Matrix.isUnits_det_units g).ne_zero
      rw [Matrix.det_fin_one] at hdet
      simp [hdet]
  | algebraMap r => exact ⟨Polynomial.C r, 0, fun g => by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨p, m, hp⟩ := hf
    obtain ⟨q, k, hq⟩ := hg
    refine ⟨p * Polynomial.X ^ k + q * Polynomial.X ^ m, m + k, fun x => ?_⟩
    simp only [Pi.add_apply, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, ← hp x, ← hq x]
    ring
  | mul f g _ _ hf hg =>
    obtain ⟨p, m, hp⟩ := hf
    obtain ⟨q, k, hq⟩ := hg
    refine ⟨p * q, m + k, fun x => ?_⟩
    simp only [Pi.mul_apply, Polynomial.eval_mul, ← hp x, ← hq x]
    ring

/-- A Zariski closed subset of `GL₁(ℂ)` is finite or everything. -/
theorem finite_or_eq_univ_of_isClosed_zariski_one {Z : Set (GL (Fin 1) ℂ)}
    (hZ : IsClosed[zariskiTopology (Fin 1) ℂ] Z) : Z.Finite ∨ Z = Set.univ := by
  obtain ⟨S, rfl⟩ := (AlgebraicSet.isClosed_iff (regularFunctions (Fin 1) ℂ) Z).1 hZ
  by_cases hall : ∀ f ∈ S, ∀ g : GL (Fin 1) ℂ, (f : GL (Fin 1) ℂ → ℂ) g = 0
  · exact Or.inr (Set.eq_univ_of_forall fun g f hf => hall f hf g)
  · left
    push Not at hall
    obtain ⟨f, hfS, g₀, hg₀⟩ := hall
    obtain ⟨p, m, hp⟩ := exists_polynomial_of_mem_regularFunctions_one f.2
    have hne : ∀ g : GL (Fin 1) ℂ, (g : Matrix (Fin 1) (Fin 1) ℂ) 0 0 ≠ 0 := by
      intro g
      have hdet : (g : Matrix (Fin 1) (Fin 1) ℂ).det ≠ 0 := (Matrix.isUnits_det_units g).ne_zero
      rwa [Matrix.det_fin_one] at hdet
    have hp0 : p ≠ 0 := by
      rintro rfl
      have h := hp g₀
      rw [Polynomial.eval_zero] at h
      exact hg₀ ((mul_eq_zero.1 h).resolve_right (pow_ne_zero _ (hne g₀)))
    have hinj : Function.Injective fun g : GL (Fin 1) ℂ =>
        (g : Matrix (Fin 1) (Fin 1) ℂ) 0 0 := by
      intro g h hgh
      refine Units.ext (Matrix.ext fun i j => ?_)
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      exact hgh
    refine ((Polynomial.finite_setOfPred_isRoot hp0).preimage hinj.injOn).subset fun g hg => ?_
    have h := hp g
    rw [hg f hfS, zero_mul] at h
    exact h.symm

/-- A finite subset of `GL n ℂ` that is preconnected for the Zariski topology has at most one
point. -/
theorem subsingleton_of_finite_of_isPreconnected_zariski {s : Set (GL n ℂ)} (hs : s.Finite)
    (hc : @IsPreconnected _ (zariskiTopology n ℂ) s) : s.Subsingleton := by
  intro a ha b hb
  by_contra hab
  let _ : TopologicalSpace (GL n ℂ) := zariskiTopology n ℂ
  have hT1 : T1Space (GL n ℂ) := ⟨fun x => isClosed_zariski_singleton x⟩
  obtain ⟨x, -, hxa, hxb⟩ := isPreconnected_closed_iff.1 hc {a} (s \ {a}) isClosed_singleton
    (hs.subset Set.sdiff_subset).isClosed (fun x hx => by
      by_cases hxa : x = a
      · exact Or.inl hxa
      · exact Or.inr ⟨hx, hxa⟩) ⟨a, ha, rfl⟩ ⟨b, hb, hb, fun h => hab h.symm⟩
  exact hxb.2 hxa

/-- The invertible matrices of determinant one form a Zariski closed set. -/
theorem isClosed_zariski_setOf_det_eq_one :
    IsClosed[zariskiTopology n ℂ] {g : GL n ℂ | (g : Matrix n n ℂ).det = 1} := by
  have h := isClosed_zariski_setOf_forall_eq_zero (n := n)
    (fun (_ : Unit) (g : GL n ℂ) => (g : Matrix n n ℂ).det - 1)
    (fun _ => Subalgebra.sub_mem _ (det_mem_regularFunctions ℂ) (Subalgebra.one_mem _))
  convert h using 1
  ext g
  simp [sub_eq_zero]

/-- The diagonal matrices of determinant one in `GL₂(ℂ)` form a Zariski closed set. -/
theorem isClosed_zariski_setOf_isDiag_det_eq_one :
    IsClosed[zariskiTopology (Fin 2) ℂ] {g : GL (Fin 2) ℂ |
      (g : Matrix (Fin 2) (Fin 2) ℂ).IsDiag ∧ (g : Matrix (Fin 2) (Fin 2) ℂ).det = 1} := by
  let _ : TopologicalSpace (GL (Fin 2) ℂ) := zariskiTopology (Fin 2) ℂ
  exact (isClosed_zariskiTopology_setOf_isDiag (n := Fin 2)).inter
    isClosed_zariski_setOf_det_eq_one

/-- The diagonal matrices of determinant one in `GL₂(ℂ)`, the matrices with diagonal entries
`z` and `z⁻¹`, form a Zariski connected set. -/
theorem isConnected_zariski_setOf_isDiag_det_eq_one :
    @IsConnected _ (zariskiTopology (Fin 2) ℂ) {g : GL (Fin 2) ℂ |
      (g : Matrix (Fin 2) (Fin 2) ℂ).IsDiag ∧ (g : Matrix (Fin 2) (Fin 2) ℂ).det = 1} := by
  have hcont : Continuous fun z : ℂˣ => diagonalUnit (![z, z⁻¹] : Fin 2 → ℂˣ) := by
    refine continuous_diagonalUnit.comp (continuous_pi fun i => ?_)
    have h0 : Continuous fun z : ℂˣ => z := continuous_id
    have h1 : Continuous fun z : ℂˣ => z⁻¹ := continuous_inv
    fin_cases i
    · exact h0
    · exact h1
  have hrange : Set.range (fun z : ℂˣ => diagonalUnit (![z, z⁻¹] : Fin 2 → ℂˣ)) =
      {g : GL (Fin 2) ℂ |
        (g : Matrix (Fin 2) (Fin 2) ℂ).IsDiag ∧ (g : Matrix (Fin 2) (Fin 2) ℂ).det = 1} := by
    ext g
    constructor
    · rintro ⟨z, rfl⟩
      refine ⟨isDiag_diagonal _, ?_⟩
      change (diagonal fun i => (((![z, z⁻¹] : Fin 2 → ℂˣ) i : ℂˣ) : ℂ)).det = 1
      rw [det_diagonal, Fin.prod_univ_two]
      simp
    · rintro ⟨hg, hdet⟩
      have h01 : (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := hg (by simp)
      have h10 : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := hg (by simp)
      rw [Matrix.det_fin_two, h01, h10, mul_zero, sub_zero] at hdet
      have h00 : (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hdet
      have h11 : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0)⁻¹ :=
        eq_inv_of_mul_eq_one_right hdet
      refine ⟨Units.mk0 _ h00, Units.ext (Matrix.ext fun i j => ?_)⟩
      fin_cases i <;> fin_cases j <;> simp [diagonalUnit, h01, h10, h11]
  rw [← hrange]
  exact isConnected_zariskiTopology (isConnected_range hcont)

end LinearAlgebraicGroup
