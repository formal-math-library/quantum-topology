import Canon.Lemmas.JonesRep.Cable.AlphaSector
import Canon.Lemmas.JonesRep.Cable.FaceSeed
import Canon.Lemmas.JonesRep.Cable.FaceTower
import Canon.Lemmas.JonesRep.Cable.LieSeedThree
import Canon.Lemmas.JonesRep.Cable.SectorSeed
import Canon.Lemmas.JonesRep.Cable.ThreeCables
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Seeds at three cables

The sectors of the coarse model of three cables of `m` strands, for scalars `μ j` of the
crossing of two cables that are roots of unity `e^{2πi E j / M}` with pairwise different
exponents (the hypotheses `H2`, `hμ0`, `hμE`, `hE` of this file). For a sector `ℓ` in which the
top channel occurs:

* `exists_top_eigenvector`: the second generator has an eigenvector without zero coordinates
  for the scalar of the walk through the top channel;
* `eq_smul_one_of_commute_of_topAdm`: the sector is irreducible;
* `mem_of_topAdm`: if the quotients of the scalars of the sector are pairwise different
  (`eq_and_eq_of_scalar_mul_eq`: a finite check on the exponents), a real Lie algebra of
  skew-Hermitian matrices normalised by the two generators that contains a matrix that is not a
  scalar contains all traceless skew-Hermitian matrices;
* `mem_of_topAdm_of_coupled`: the same for a sector of four walks when one coincidence of two
  quotients of the scalars is allowed.

For every sector:

* `mem_of_card_le_three_of_three`: the same conclusion for a sector of at most three walks, if
  every column of the second generator has a nonzero entry off the diagonal;
* `pow_ne_one_of_commutant`: a statement about all irreducible braid pairs with the eigenvalues
  of the sector applies to the two generators;
* `pow_ne_smul_one_of_three`: if no power of `G_0 ^ e * star G_1 ^ e` is the identity, none is
  a scalar.

These are the hypotheses of `JonesRep.Face.dense_of_sectors` for the sectors of three cables.
-/

namespace JonesRep.Cable

open Matrix

/-- Equal products of two powers of `e^{2πi/M}` have exponents with the same sum modulo `M`. -/
theorem add_mod_eq_of_pow_mul_pow_eq {M : ℕ} (hM : 0 < M) {x y z w : ℕ}
    (h : Complex.exp (2 * Real.pi * Complex.I / (M : ℂ)) ^ x *
        Complex.exp (2 * Real.pi * Complex.I / (M : ℂ)) ^ w =
      Complex.exp (2 * Real.pi * Complex.I / (M : ℂ)) ^ z *
        Complex.exp (2 * Real.pi * Complex.I / (M : ℂ)) ^ y) :
    (x + w) % M = (z + y) % M := by
  have hζ := Complex.isPrimitiveRoot_exp M hM.ne'
  rw [← pow_add, ← pow_add] at h
  have hfin : IsOfFinOrder (Complex.exp (2 * Real.pi * Complex.I / (M : ℂ))) :=
    isOfFinOrder_iff_pow_eq_one.2 ⟨M, hM, hζ.pow_eq_one⟩
  have h1 := hfin.pow_eq_pow_iff_modEq.1 h
  rwa [← hζ.eq_orderOf] at h1

/-- The powers of `e^{2πi/M}` have absolute value one. -/
theorem exp_pow_mul_star {M : ℕ} (hM : 0 < M) (x : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I / (M : ℂ)) ^ x *
      star (Complex.exp (2 * Real.pi * Complex.I / (M : ℂ)) ^ x) = 1 := by
  have hζ := Complex.isPrimitiveRoot_exp M hM.ne'
  have h1 : ‖Complex.exp (2 * Real.pi * Complex.I / (M : ℂ)) ^ x‖ = 1 := by
    rw [norm_pow, Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one hM.ne', one_pow]
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, h1]
  norm_num

variable {r m ℓ : ℕ} {μ : ℕ → ℂ}

/-- If the top channel occurs between the vertices `m + 1` and `ℓ`, some coarse walk of three
cables to `ℓ` passes through the top channel `2 m + 1` after two cables. -/
theorem exists_vertex_two_eq_top (hr : 2 * m + 2 ≤ r) (hT : TopAdm r m (m + 1) ℓ) :
    ∃ t : CPath r m 3 ℓ, t.vertex 2 = 2 * m + 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hT
  have hlt : ∀ j, j ≤ 3 →
      (if j = 0 then 1 else if j = 1 then m + 1 else if j = 2 then 2 * m + 1 else ℓ) < r := by
    intro j hj
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hj' with rfl | rfl | rfl | rfl <;> simp <;> omega
  have hadm : ∀ j, j < 3 →
      Adm r m (if j = 0 then 1 else if j = 1 then m + 1 else if j = 2 then 2 * m + 1 else ℓ)
        (if j + 1 = 0 then 1 else if j + 1 = 1 then m + 1 else
          if j + 1 = 2 then 2 * m + 1 else ℓ) := by
    intro j hj
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hj' with rfl | rfl | rfl <;> simp [Adm] <;> omega
  refine ⟨CPath.ofFun
    (fun j => if j = 0 then 1 else if j = 1 then m + 1 else if j = 2 then 2 * m + 1 else ℓ)
    rfl (by simp) hlt hadm, ?_⟩
  rw [CPath.vertex_ofFun _ _ _ _ (by omega)]
  simp

section Spectrum

variable (H2 : ∀ j, j ≤ m → ∀ w ∈ cableSpace r m 2 (2 * m + 1 - 2 * j),
    cableBraid r m 2 (2 * m + 1 - 2 * j) 0 *ᵥ w = μ j • w)
  (hm : 0 < m) (hr : 2 * m + 2 ≤ r) (hμ0 : μ 0 = (kauffmanA r)⁻¹ ^ (m * m))
  {M : ℕ} (hM : 0 < M) {E : ℕ → ℕ}
  (hμE : ∀ j, j ≤ m → μ j = Complex.exp (2 * Real.pi * Complex.I / (M : ℂ)) ^ E j)
  (hE : ∀ j j' : Fin (m + 1), E j % M = E j' % M → j = j')

include hM hμE in
/-- The scalars `μ j` have absolute value one. -/
theorem scalar_mul_star (c : CPath r m 3 ℓ) : μ c.channel * star (μ c.channel) = 1 := by
  rw [hμE _ c.channel_le]
  exact exp_pow_mul_star hM _

include hM hμE hE in
/-- The scalars `μ j`, `j ≤ m`, are pairwise different. -/
theorem scalar_injective {j j' : ℕ} (hj : j ≤ m) (hj' : j' ≤ m) (h : μ j = μ j') : j = j' := by
  rw [hμE j hj, hμE j' hj'] at h
  have h1 := add_mod_eq_of_pow_mul_pow_eq hM (x := E j) (w := 0) (z := E j') (y := 0)
    (by rw [h])
  rw [add_zero, add_zero] at h1
  exact congrArg Fin.val (hE ⟨j, Nat.lt_succ_of_le hj⟩ ⟨j', Nat.lt_succ_of_le hj'⟩ h1)

include hM hμE hE in
/-- Coarse walks of three cables with the same scalar are equal. -/
theorem eq_of_scalar_eq {c c' : CPath r m 3 ℓ} (h : μ c.channel = μ c'.channel) : c = c' :=
  CPath.eq_of_channel_eq (scalar_injective hM hμE hE c.channel_le c'.channel_le h)

include hM hμE in
/-- **The quotients of the scalars of a sector from their phases.** If, among the channel
indices that occur in the sector `ℓ`, the differences `E j - E k`, `j ≠ k`, of the exponents
are pairwise different modulo `M`, then the quotients of the scalars of two different coarse
walks of the sector are pairwise different. -/
theorem eq_and_eq_of_scalar_mul_eq
    (hdec : ∀ j₁ j₂ j₃ j₄ : Fin (m + 1),
      (Adm r m (m + 1) (2 * m + 1 - 2 * j₁) ∧ Adm r m (2 * m + 1 - 2 * j₁) ℓ) →
      (Adm r m (m + 1) (2 * m + 1 - 2 * j₂) ∧ Adm r m (2 * m + 1 - 2 * j₂) ℓ) →
      (Adm r m (m + 1) (2 * m + 1 - 2 * j₃) ∧ Adm r m (2 * m + 1 - 2 * j₃) ℓ) →
      (Adm r m (m + 1) (2 * m + 1 - 2 * j₄) ∧ Adm r m (2 * m + 1 - 2 * j₄) ℓ) →
      j₃ ≠ j₄ → (E j₁ + E j₄) % M = (E j₃ + E j₂) % M → j₁ = j₃ ∧ j₂ = j₄)
    (c₁ c₂ c₃ c₄ : CPath r m 3 ℓ) (hne : c₃ ≠ c₄)
    (h : μ c₁.channel * μ c₄.channel = μ c₃.channel * μ c₂.channel) : c₁ = c₃ ∧ c₂ = c₄ := by
  rw [hμE _ c₁.channel_le, hμE _ c₂.channel_le, hμE _ c₃.channel_le, hμE _ c₄.channel_le] at h
  have h1 := add_mod_eq_of_pow_mul_pow_eq hM h
  have h2 := hdec ⟨_, Nat.lt_succ_of_le c₁.channel_le⟩ ⟨_, Nat.lt_succ_of_le c₂.channel_le⟩
    ⟨_, Nat.lt_succ_of_le c₃.channel_le⟩ ⟨_, Nat.lt_succ_of_le c₄.channel_le⟩ c₁.adm_channel
    c₂.adm_channel c₃.adm_channel c₄.adm_channel
    (fun e => hne (CPath.eq_of_channel_eq (congrArg Fin.val e))) h1
  exact ⟨CPath.eq_of_channel_eq (congrArg Fin.val h2.1),
    CPath.eq_of_channel_eq (congrArg Fin.val h2.2)⟩

include H2 hM hμE in
/-- **Generation in a sector of at most three walks of three cables.** If every column of the
second generator of the coarse model on the sector `ℓ` has a nonzero entry off the diagonal and
the quotients of the scalars of the channels of the sector are pairwise different, then a real
subspace of skew-Hermitian matrices on the sector that is closed under commutators, stable
under conjugation by the two generators and their adjoints, and contains a matrix that is not a
scalar, contains every traceless skew-Hermitian matrix. -/
theorem mem_of_card_le_three_of_three (hcard : Fintype.card (CPath r m 3 ℓ) ≤ 3)
    (hoff : ∀ c : CPath r m 3 ℓ, ∃ c', c' ≠ c ∧
      Face.gen r (Adm r m) (lastBlock r m) 3 ℓ 1 c' c ≠ 0)
    (hdec : ∀ j₁ j₂ j₃ j₄ : Fin (m + 1),
      (Adm r m (m + 1) (2 * m + 1 - 2 * j₁) ∧ Adm r m (2 * m + 1 - 2 * j₁) ℓ) →
      (Adm r m (m + 1) (2 * m + 1 - 2 * j₂) ∧ Adm r m (2 * m + 1 - 2 * j₂) ℓ) →
      (Adm r m (m + 1) (2 * m + 1 - 2 * j₃) ∧ Adm r m (2 * m + 1 - 2 * j₃) ℓ) →
      (Adm r m (m + 1) (2 * m + 1 - 2 * j₄) ∧ Adm r m (2 * m + 1 - 2 * j₄) ℓ) →
      j₃ ≠ j₄ → (E j₁ + E j₄) % M = (E j₃ + E j₂) % M → j₁ = j₃ ∧ j₂ = j₄)
    {L : Submodule ℝ (Matrix (CPath r m 3 ℓ) (CPath r m 3 ℓ) ℂ)} (hL : LieClosed L)
    (hskew : ∀ X ∈ L, Xᴴ = -X)
    (hG : ∀ k, k + 2 ≤ 3 → ∀ X ∈ L,
      Face.gen r (Adm r m) (lastBlock r m) 3 ℓ k * X *
        (Face.gen r (Adm r m) (lastBlock r m) 3 ℓ k)ᴴ ∈ L ∧
      (Face.gen r (Adm r m) (lastBlock r m) 3 ℓ k)ᴴ * X *
        Face.gen r (Adm r m) (lastBlock r m) 3 ℓ k ∈ L)
    (hX : ∃ X ∈ L, ∀ c : ℂ, X ≠ c • (1 : Matrix (CPath r m 3 ℓ) (CPath r m 3 ℓ) ℂ))
    {W : Matrix (CPath r m 3 ℓ) (CPath r m 3 ℓ) ℂ} (hW : Wᴴ = -W) (htr : W.trace = 0) :
    W ∈ L := by
  obtain ⟨X, hX, hXs⟩ := hX
  have hbraid : Face.gen r (Adm r m) (lastBlock r m) 3 ℓ 0 *
      Face.gen r (Adm r m) (lastBlock r m) 3 ℓ 1 * Face.gen r (Adm r m) (lastBlock r m) 3 ℓ 0 =
      Face.gen r (Adm r m) (lastBlock r m) 3 ℓ 1 * Face.gen r (Adm r m) (lastBlock r m) 3 ℓ 0 *
        Face.gen r (Adm r m) (lastBlock r m) 3 ℓ 1 := gen_braid (k := 0) (by omega)
  have hS := fun Y hY => (hG 0 (by omega) Y hY).1
  rw [gen_zero_eq_diagonal_of_scalars H2] at hbraid hS
  have ha0 : ∀ c : CPath r m 3 ℓ, μ c.channel ≠ 0 := fun c =>
    left_ne_zero_of_mul_eq_one (scalar_mul_star hM hμE c)
  have hinv : (fun c : CPath r m 3 ℓ => (μ c.channel)⁻¹) = star fun c => μ c.channel := by
    funext c
    exact inv_eq_of_mul_eq_one_right (scalar_mul_star hM hμE c)
  have hBu : (Face.gen r (Adm r m) (lastBlock r m) 3 ℓ 1)ᴴ *
      Face.gen r (Adm r m) (lastBlock r m) 3 ℓ 1 = 1 := by
    rw [← star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.1 (gen_mem_unitaryGroup (by omega))
  refine mem_of_card_le_three hcard hL hskew ha0 (eq_and_eq_of_scalar_mul_eq hM hμE hdec)
    (fun Y hY => ?_) hBu (fun Y hY => (hG 1 (by omega) Y hY).1)
    (fun Y hY => (hG 1 (by omega) Y hY).2)
    (exists_ne_apply_ne_zero_of_braid ha0 hBu hbraid hoff) hX hXs hW htr
  have h1 := hS Y hY
  rwa [diagonal_conjTranspose, ← hinv] at h1

include H2 hm hr hμ0 hM hμE hE in
/-- **The top vector of a sector of three cables.** If the top channel occurs between `m + 1`
and `ℓ`, the second generator of the coarse model has an eigenvector without zero coordinates
for the scalar of a coarse walk, the one through the top channel. -/
theorem exists_top_eigenvector (hT : TopAdm r m (m + 1) ℓ) :
    ∃ (t : CPath r m 3 ℓ) (u : CPath r m 3 ℓ → ℂ),
      Face.gen r (Adm r m) (lastBlock r m) 3 ℓ 1 *ᵥ u = μ t.channel • u ∧ ∀ x, u x ≠ 0 := by
  obtain ⟨t, ht⟩ := exists_vertex_two_eq_top hr hT
  have hμ : ∀ j, 0 < j → j ≤ m → μ j ≠ μ 0 := fun j hj0 hj h =>
    hj0.ne' (scalar_injective hM hμE hE hj (Nat.zero_le m) h)
  refine ⟨t, fun c => ((topVec r m (m + 1) ℓ (c.vertex 2) : ℝ) : ℂ), ?_, fun x => ?_⟩
  · have h0 : t.channel = 0 := by
      unfold CPath.channel
      rw [ht, Nat.sub_self, Nat.zero_div]
    rw [h0]
    exact gen_one_mulVec_topVec H2 hm hμ0 hμ hT
  · exact Complex.ofReal_ne_zero.2 (topVec_ne_zero hT x.adm_vertex_two.1 x.adm_vertex_two.2)

include H2 hM hμE in
/-- **From no power equal to the identity to no scalar power.** In a sector of three cables
of the coarse model, if no power of the word `G_0 ^ e * star G_1 ^ e` is the identity, then no
power of it is a scalar matrix: the word has determinant one. -/
theorem pow_ne_smul_one_of_three [Nonempty (CPath r m 3 ℓ)] (e : ℕ)
    (h : ∀ k : ℕ, 0 < k → (Face.gen r (Adm r m) (lastBlock r m) 3 ℓ 0 ^ e *
      star (Face.gen r (Adm r m) (lastBlock r m) 3 ℓ 1) ^ e) ^ k ≠ 1) (k : ℕ) (hk : 0 < k)
    (c : ℂ) :
    (Face.gen r (Adm r m) (lastBlock r m) 3 ℓ 0 ^ e *
      star (Face.gen r (Adm r m) (lastBlock r m) 3 ℓ 1) ^ e) ^ k ≠
        c • (1 : Matrix (CPath r m 3 ℓ) (CPath r m 3 ℓ) ℂ) := by
  have hbraid : Face.gen r (Adm r m) (lastBlock r m) 3 ℓ 0 *
      Face.gen r (Adm r m) (lastBlock r m) 3 ℓ 1 * Face.gen r (Adm r m) (lastBlock r m) 3 ℓ 0 =
      Face.gen r (Adm r m) (lastBlock r m) 3 ℓ 1 * Face.gen r (Adm r m) (lastBlock r m) 3 ℓ 0 *
        Face.gen r (Adm r m) (lastBlock r m) 3 ℓ 1 := gen_braid (k := 0) (by omega)
  rw [gen_zero_eq_diagonal_of_scalars H2] at h hbraid ⊢
  exact pow_ne_smul_one_of_pow_ne_one (scalar_mul_star hM hμE)
    (Matrix.mem_unitaryGroup_iff.1 (gen_mem_unitaryGroup (by omega))) hbraid e h k hk c

include H2 hm hr hμ0 hM hμE hE in
/-- **A sector of three cables with a top vector is irreducible**: a matrix that commutes with
the two generators of the coarse model is a scalar matrix. -/
theorem eq_smul_one_of_commute_of_topAdm (hT : TopAdm r m (m + 1) ℓ)
    {X : Matrix (CPath r m 3 ℓ) (CPath r m 3 ℓ) ℂ}
    (h0 : X * Face.gen r (Adm r m) (lastBlock r m) 3 ℓ 0 =
      Face.gen r (Adm r m) (lastBlock r m) 3 ℓ 0 * X)
    (h1 : X * Face.gen r (Adm r m) (lastBlock r m) 3 ℓ 1 =
      Face.gen r (Adm r m) (lastBlock r m) 3 ℓ 1 * X) :
    ∃ c : ℂ, X = c • (1 : Matrix (CPath r m 3 ℓ) (CPath r m 3 ℓ) ℂ) := by
  obtain ⟨t, u, hu, hu0⟩ := exists_top_eigenvector H2 hm hr hμ0 hM hμE hE hT
  have hbraid : Face.gen r (Adm r m) (lastBlock r m) 3 ℓ 0 *
      Face.gen r (Adm r m) (lastBlock r m) 3 ℓ 1 * Face.gen r (Adm r m) (lastBlock r m) 3 ℓ 0 =
      Face.gen r (Adm r m) (lastBlock r m) 3 ℓ 1 * Face.gen r (Adm r m) (lastBlock r m) 3 ℓ 0 *
        Face.gen r (Adm r m) (lastBlock r m) 3 ℓ 1 := gen_braid (k := 0) (by omega)
  rw [gen_zero_eq_diagonal_of_scalars H2] at h0 hbraid
  exact eq_smul_one_of_commute_of_braid
    (fun c => left_ne_zero_of_mul_eq_one (scalar_mul_star hM hμE c))
    (fun c c' h => eq_of_scalar_eq hM hμE hE h)
    (by
      rw [← star_eq_conjTranspose]
      exact Matrix.mem_unitaryGroup_iff'.1 (gen_mem_unitaryGroup (by omega)))
    hbraid hu hu0 h0 h1

include H2 hm hr hμ0 hM hμE hE in
/-- **Generation in a sector of three cables with a top vector.** If the top channel occurs
between `m + 1` and `ℓ` and the quotients of the scalars of the channels of the sector `ℓ` are
pairwise different, then a real subspace of skew-Hermitian matrices on the sector that is closed
under commutators, stable under conjugation by the two generators of the coarse model and
their adjoints, and contains a matrix that is not a scalar, contains every traceless
skew-Hermitian matrix. -/
theorem mem_of_topAdm (hT : TopAdm r m (m + 1) ℓ)
    (hdec : ∀ j₁ j₂ j₃ j₄ : Fin (m + 1),
      (Adm r m (m + 1) (2 * m + 1 - 2 * j₁) ∧ Adm r m (2 * m + 1 - 2 * j₁) ℓ) →
      (Adm r m (m + 1) (2 * m + 1 - 2 * j₂) ∧ Adm r m (2 * m + 1 - 2 * j₂) ℓ) →
      (Adm r m (m + 1) (2 * m + 1 - 2 * j₃) ∧ Adm r m (2 * m + 1 - 2 * j₃) ℓ) →
      (Adm r m (m + 1) (2 * m + 1 - 2 * j₄) ∧ Adm r m (2 * m + 1 - 2 * j₄) ℓ) →
      j₃ ≠ j₄ → (E j₁ + E j₄) % M = (E j₃ + E j₂) % M → j₁ = j₃ ∧ j₂ = j₄)
    {L : Submodule ℝ (Matrix (CPath r m 3 ℓ) (CPath r m 3 ℓ) ℂ)} (hL : LieClosed L)
    (hskew : ∀ X ∈ L, Xᴴ = -X)
    (hG : ∀ k, k + 2 ≤ 3 → ∀ X ∈ L,
      Face.gen r (Adm r m) (lastBlock r m) 3 ℓ k * X *
        (Face.gen r (Adm r m) (lastBlock r m) 3 ℓ k)ᴴ ∈ L ∧
      (Face.gen r (Adm r m) (lastBlock r m) 3 ℓ k)ᴴ * X *
        Face.gen r (Adm r m) (lastBlock r m) 3 ℓ k ∈ L)
    (hX : ∃ X ∈ L, ∀ c : ℂ, X ≠ c • (1 : Matrix (CPath r m 3 ℓ) (CPath r m 3 ℓ) ℂ))
    {W : Matrix (CPath r m 3 ℓ) (CPath r m 3 ℓ) ℂ} (hW : Wᴴ = -W) (htr : W.trace = 0) :
    W ∈ L := by
  obtain ⟨t, u, hu, hu0⟩ := exists_top_eigenvector H2 hm hr hμ0 hM hμE hE hT
  obtain ⟨X, hX, hXs⟩ := hX
  have hbraid : Face.gen r (Adm r m) (lastBlock r m) 3 ℓ 0 *
      Face.gen r (Adm r m) (lastBlock r m) 3 ℓ 1 * Face.gen r (Adm r m) (lastBlock r m) 3 ℓ 0 =
      Face.gen r (Adm r m) (lastBlock r m) 3 ℓ 1 * Face.gen r (Adm r m) (lastBlock r m) 3 ℓ 0 *
        Face.gen r (Adm r m) (lastBlock r m) 3 ℓ 1 := gen_braid (k := 0) (by omega)
  have hS := fun Y hY => (hG 0 (by omega) Y hY).1
  rw [gen_zero_eq_diagonal_of_scalars H2] at hbraid hS
  exact mem_of_braid_of_eigenvector (scalar_mul_star hM hμE)
    (eq_and_eq_of_scalar_mul_eq hM hμE hdec)
    (by
      rw [← star_eq_conjTranspose]
      exact Matrix.mem_unitaryGroup_iff'.1 (gen_mem_unitaryGroup (by omega)))
    hbraid hu hu0 hL hskew hS (fun Y hY => (hG 1 (by omega) Y hY).1)
    (fun Y hY => (hG 1 (by omega) Y hY).2) hX hXs hW htr

include H2 hm hr hμ0 hM hμE hE in
/-- **Generation in a sector of four walks of three cables with one coincidence.** Let the
sector `ℓ` have four coarse walks, through the channels `v 0`, `v 1`, `v 2`, `v 3`, the top
channel among them, and let the quotients of the scalars of the channels of the sector be
pairwise different except possibly for the coincidence `μ (v 0) / μ (v 1) = μ (v 1) / μ (v 2)`.
Then a real subspace of skew-Hermitian matrices on the sector that is closed under commutators,
stable under conjugation by the two generators of the coarse model and their adjoints, and
contains a matrix that is not a scalar, contains every traceless skew-Hermitian matrix. -/
theorem mem_of_topAdm_of_coupled (hT : TopAdm r m (m + 1) ℓ)
    (hcard : Fintype.card (CPath r m 3 ℓ) = 4) {v : Fin 4 → ℕ}
    (hv : ∀ j : Fin (m + 1),
      (Adm r m (m + 1) (2 * m + 1 - 2 * j) ∧ Adm r m (2 * m + 1 - 2 * j) ℓ) → ∃ k, (j : ℕ) = v k)
    (hdec : ∀ j₁ j₂ j₃ j₄ : Fin (m + 1),
      (Adm r m (m + 1) (2 * m + 1 - 2 * j₁) ∧ Adm r m (2 * m + 1 - 2 * j₁) ℓ) →
      (Adm r m (m + 1) (2 * m + 1 - 2 * j₂) ∧ Adm r m (2 * m + 1 - 2 * j₂) ℓ) →
      (Adm r m (m + 1) (2 * m + 1 - 2 * j₃) ∧ Adm r m (2 * m + 1 - 2 * j₃) ℓ) →
      (Adm r m (m + 1) (2 * m + 1 - 2 * j₄) ∧ Adm r m (2 * m + 1 - 2 * j₄) ℓ) →
      j₃ ≠ j₄ → (E j₁ + E j₄) % M = (E j₃ + E j₂) % M →
      (j₁ = j₃ ∧ j₂ = j₄) ∨
        ((j₁ : ℕ) = v 0 ∧ (j₂ : ℕ) = v 1 ∧ (j₃ : ℕ) = v 1 ∧ (j₄ : ℕ) = v 2) ∨
        ((j₁ : ℕ) = v 1 ∧ (j₂ : ℕ) = v 2 ∧ (j₃ : ℕ) = v 0 ∧ (j₄ : ℕ) = v 1) ∨
        ((j₁ : ℕ) = v 1 ∧ (j₂ : ℕ) = v 0 ∧ (j₃ : ℕ) = v 2 ∧ (j₄ : ℕ) = v 1) ∨
        ((j₁ : ℕ) = v 2 ∧ (j₂ : ℕ) = v 1 ∧ (j₃ : ℕ) = v 1 ∧ (j₄ : ℕ) = v 0))
    {L : Submodule ℝ (Matrix (CPath r m 3 ℓ) (CPath r m 3 ℓ) ℂ)} (hL : LieClosed L)
    (hskew : ∀ X ∈ L, Xᴴ = -X)
    (hG : ∀ k, k + 2 ≤ 3 → ∀ X ∈ L,
      Face.gen r (Adm r m) (lastBlock r m) 3 ℓ k * X *
        (Face.gen r (Adm r m) (lastBlock r m) 3 ℓ k)ᴴ ∈ L ∧
      (Face.gen r (Adm r m) (lastBlock r m) 3 ℓ k)ᴴ * X *
        Face.gen r (Adm r m) (lastBlock r m) 3 ℓ k ∈ L)
    (hX : ∃ X ∈ L, ∀ c : ℂ, X ≠ c • (1 : Matrix (CPath r m 3 ℓ) (CPath r m 3 ℓ) ℂ))
    {W : Matrix (CPath r m 3 ℓ) (CPath r m 3 ℓ) ℂ} (hW : Wᴴ = -W) (htr : W.trace = 0) :
    W ∈ L := by
  obtain ⟨t, u, hu, hu0⟩ := exists_top_eigenvector H2 hm hr hμ0 hM hμE hE hT
  obtain ⟨X, hX, hXs⟩ := hX
  obtain ⟨f, hf⟩ := exists_equiv_of_injective hcard (v := v)
    (p := fun c : CPath r m 3 ℓ => c.channel) (fun c c' h => CPath.eq_of_channel_eq h)
    (fun c => hv ⟨_, Nat.lt_succ_of_le c.channel_le⟩ c.adm_channel)
  have hbraid : Face.gen r (Adm r m) (lastBlock r m) 3 ℓ 0 *
      Face.gen r (Adm r m) (lastBlock r m) 3 ℓ 1 * Face.gen r (Adm r m) (lastBlock r m) 3 ℓ 0 =
      Face.gen r (Adm r m) (lastBlock r m) 3 ℓ 1 * Face.gen r (Adm r m) (lastBlock r m) 3 ℓ 0 *
        Face.gen r (Adm r m) (lastBlock r m) 3 ℓ 1 := gen_braid (k := 0) (by omega)
  have hS := fun Y hY => (hG 0 (by omega) Y hY).1
  rw [gen_zero_eq_diagonal_of_scalars H2] at hbraid hS
  have hfc : ∀ (c : CPath r m 3 ℓ) (k : Fin 4), c.channel = v k → c = f k := fun c k h =>
    CPath.eq_of_channel_eq (h.trans (hf k).symm)
  refine mem_of_braid_of_eigenvector_of_coupled (u := f 0) (v := f 1) (r := f 2) (w := f 3)
    (scalar_mul_star hM hμE) (f.injective.ne (by decide)) (f.injective.ne (by decide))
    (f.injective.ne (by decide)) (f.injective.ne (by decide)) (f.injective.ne (by decide))
    (f.injective.ne (by decide)) (fun x => ?_) (fun c₁ c₂ c₃ c₄ hne h => ?_)
    (by
      rw [← star_eq_conjTranspose]
      exact Matrix.mem_unitaryGroup_iff'.1 (gen_mem_unitaryGroup (by omega)))
    hbraid hu hu0 hL hskew hS (fun Y hY => (hG 1 (by omega) Y hY).1)
    (fun Y hY => (hG 1 (by omega) Y hY).2) hX hXs hW htr
  · obtain ⟨k, rfl⟩ := f.surjective x
    fin_cases k <;> simp
  · rw [hμE _ c₁.channel_le, hμE _ c₂.channel_le, hμE _ c₃.channel_le, hμE _ c₄.channel_le] at h
    have h1 := add_mod_eq_of_pow_mul_pow_eq hM h
    rcases hdec ⟨_, Nat.lt_succ_of_le c₁.channel_le⟩ ⟨_, Nat.lt_succ_of_le c₂.channel_le⟩
      ⟨_, Nat.lt_succ_of_le c₃.channel_le⟩ ⟨_, Nat.lt_succ_of_le c₄.channel_le⟩ c₁.adm_channel
      c₂.adm_channel c₃.adm_channel c₄.adm_channel
      (fun e => hne (CPath.eq_of_channel_eq (congrArg Fin.val e))) h1 with h2 | h2 | h2 | h2 | h2
    · exact Or.inl ⟨CPath.eq_of_channel_eq (congrArg Fin.val h2.1),
        CPath.eq_of_channel_eq (congrArg Fin.val h2.2)⟩
    · exact Or.inr (Or.inl ⟨hfc _ _ h2.1, hfc _ _ h2.2.1, hfc _ _ h2.2.2.1, hfc _ _ h2.2.2.2⟩)
    · exact Or.inr (Or.inr (Or.inl
        ⟨hfc _ _ h2.1, hfc _ _ h2.2.1, hfc _ _ h2.2.2.1, hfc _ _ h2.2.2.2⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        ⟨hfc _ _ h2.1, hfc _ _ h2.2.1, hfc _ _ h2.2.2.1, hfc _ _ h2.2.2.2⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr
        ⟨hfc _ _ h2.1, hfc _ _ h2.2.1, hfc _ _ h2.2.2.1, hfc _ _ h2.2.2.2⟩)))

include H2 hμE hE in
/-- **The seed of a sector from a statement about braid pairs.** Let the sector `ℓ` of three
cables have `d` coarse walks, whose exponents `E j` are the numbers `v k`, and let it be
irreducible. If, for every diagonal unitary matrix `A` with the entries `e^{2πi v k / M}` and
every unitary matrix `B` with `A B A = B A B` that commute only with scalars, no power of
`A ^ e * star B ^ e` is the identity, then no power of the word `G_0 ^ e * star G_1 ^ e` in
the generators of the coarse model is the identity. -/
theorem pow_ne_one_of_commutant
    (hirr : ∀ X : Matrix (CPath r m 3 ℓ) (CPath r m 3 ℓ) ℂ,
      X * Face.gen r (Adm r m) (lastBlock r m) 3 ℓ 0 =
        Face.gen r (Adm r m) (lastBlock r m) 3 ℓ 0 * X →
      X * Face.gen r (Adm r m) (lastBlock r m) 3 ℓ 1 =
        Face.gen r (Adm r m) (lastBlock r m) 3 ℓ 1 * X →
      ∃ c : ℂ, X = c • (1 : Matrix (CPath r m 3 ℓ) (CPath r m 3 ℓ) ℂ))
    {d : ℕ} (hcard : Fintype.card (CPath r m 3 ℓ) = d) {v : Fin d → ℕ}
    (hv : ∀ j : Fin (m + 1),
      (Adm r m (m + 1) (2 * m + 1 - 2 * j) ∧ Adm r m (2 * m + 1 - 2 * j) ℓ) → ∃ k, E j = v k)
    {e : ℕ}
    (inst : ∀ {a : CPath r m 3 ℓ → ℂ} {B : Matrix (CPath r m 3 ℓ) (CPath r m 3 ℓ) ℂ}
      (f : Fin d ≃ CPath r m 3 ℓ),
      (∀ i, a (f i) = 1 * Complex.exp (2 * Real.pi * Complex.I / (M : ℂ)) ^ v i) →
      B * star B = 1 →
      diagonal a * B * diagonal a = B * diagonal a * B →
      (∀ X : Matrix (CPath r m 3 ℓ) (CPath r m 3 ℓ) ℂ, X * diagonal a = diagonal a * X →
        X * B = B * X → ∃ c : ℂ, X = c • (1 : Matrix (CPath r m 3 ℓ) (CPath r m 3 ℓ) ℂ)) →
      ∀ k : ℕ, 0 < k → (diagonal a ^ e * star B ^ e) ^ k ≠ 1) :
    ∀ k : ℕ, 0 < k → (Face.gen r (Adm r m) (lastBlock r m) 3 ℓ 0 ^ e *
      star (Face.gen r (Adm r m) (lastBlock r m) 3 ℓ 1) ^ e) ^ k ≠ 1 := by
  have hbraid : Face.gen r (Adm r m) (lastBlock r m) 3 ℓ 0 *
      Face.gen r (Adm r m) (lastBlock r m) 3 ℓ 1 * Face.gen r (Adm r m) (lastBlock r m) 3 ℓ 0 =
      Face.gen r (Adm r m) (lastBlock r m) 3 ℓ 1 * Face.gen r (Adm r m) (lastBlock r m) 3 ℓ 0 *
        Face.gen r (Adm r m) (lastBlock r m) 3 ℓ 1 := gen_braid (k := 0) (by omega)
  rw [gen_zero_eq_diagonal_of_scalars H2] at hirr hbraid ⊢
  obtain ⟨f, hf⟩ := exists_equiv_of_injective hcard (v := v)
    (p := fun c : CPath r m 3 ℓ => E c.channel)
    (fun c c' h => CPath.eq_of_channel_eq (congrArg Fin.val
      (hE ⟨_, Nat.lt_succ_of_le c.channel_le⟩ ⟨_, Nat.lt_succ_of_le c'.channel_le⟩
        (congrArg (· % M) h))))
    (fun c => hv ⟨_, Nat.lt_succ_of_le c.channel_le⟩ c.adm_channel)
  refine inst f (fun i => ?_) (Matrix.mem_unitaryGroup_iff.1 (gen_mem_unitaryGroup (by omega)))
    hbraid hirr
  rw [one_mul, hμE _ (f i).channel_le, hf i]

end Spectrum

end JonesRep.Cable
