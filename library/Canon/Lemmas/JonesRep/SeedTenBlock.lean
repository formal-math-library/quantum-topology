import Canon.Lemmas.JonesRep.JointTen
import Canon.Lemmas.JonesRep.SuTwo

/-!
# The block of two walks for `r = 10`

For `r = 10` the density argument starts on four strands, in the sector of the vertex `3`, with
the three walks `a = 1, 2, 1, 2, 3`, `b = 1, 2, 3, 2, 3` and `c = 1, 2, 3, 4, 3`. The seed
`g = σ₃ u σ₃⁻¹ u⁻¹` with `u = σ₂ σ₁ σ₁ σ₂` (`JonesRep.seedTen`) gives the element `X₀ = g - g⁻¹`
of the joint Lie algebra, concentrated in this sector.

* `JonesRep.mem_of_bracket_mem_of_card_subtype_le_two`: two skew-Hermitian matrices that do not
  commute and are supported on a set of at most two indices generate, by sums, real multiples
  and brackets, every traceless skew-Hermitian matrix supported there.
* `JonesRep.commute_seedTen_braidMatrix_zero`: the seed commutes with the first braid matrix,
  which is diagonal and separates the walk `a` from the other two. Hence `X₀` and its conjugate
  by `σ₃` are supported on the walks `b`, `c` (`seedTen_sub_star_supported`,
  `conj_seedTen_sub_star_supported`).
* `JonesRep.mem_sectorLie_of_supported_of_seed`: the joint Lie algebra contains the traceless
  skew-Hermitian matrices supported on `b`, `c`.
* `JonesRep.sectorDense_ten_four_three`, `JonesRep.jointDense_ten_five`: for `r = 10` the
  sector `3` on four strands is dense, and the claim of the induction holds with five strands.
-/

namespace JonesRep

open Matrix

section Supported

variable {N : Type*} [Fintype N] [DecidableEq N] {p : N → Prop} [DecidablePred p]

omit [DecidableEq N] [DecidablePred p] in
/-- The product of two matrices supported on the indices with a property `p` is supported
there. -/
theorem mul_apply_ne_zero_of_supported {X Y : Matrix N N ℂ}
    (hX : ∀ a b, X a b ≠ 0 → p a ∧ p b) (hY : ∀ a b, Y a b ≠ 0 → p a ∧ p b) (a b : N)
    (h : (X * Y) a b ≠ 0) : p a ∧ p b := by
  rw [Matrix.mul_apply] at h
  obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨(hX a c (left_ne_zero_of_mul hc)).1, (hY c b (right_ne_zero_of_mul hc)).2⟩

omit [DecidableEq N] in
/-- Restricting to the indices with a property `p` is multiplicative on the matrices supported
there. -/
theorem toBlock_mul_of_supported {X : Matrix N N ℂ} (hX : ∀ a b, X a b ≠ 0 → p a ∧ p b)
    (Y : Matrix N N ℂ) :
    (X * Y).toBlock p p = X.toBlock p p * Y.toBlock p p := by
  ext x y
  rw [Matrix.toBlock_apply, Matrix.mul_apply, Matrix.mul_apply]
  have h1 : ∑ c, X x.1 c * Y c y.1 = ∑ c ∈ Finset.univ.filter p, X x.1 c * Y c y.1 := by
    symm
    apply Finset.sum_filter_of_ne
    intro c _ hc
    exact (hX x.1 c (left_ne_zero_of_mul hc)).2
  rw [h1, Finset.sum_subtype (p := p) (Finset.univ.filter p) (fun x => by simp)]
  rfl

omit [Fintype N] [DecidableEq N] in
/-- A matrix supported on the indices with a property `p` is determined by its restriction. -/
theorem eq_of_toBlock_eq_of_supported {X Y : Matrix N N ℂ}
    (hX : ∀ a b, X a b ≠ 0 → p a ∧ p b) (hY : ∀ a b, Y a b ≠ 0 → p a ∧ p b)
    (h : X.toBlock p p = Y.toBlock p p) : X = Y := by
  ext a b
  by_cases hab : p a ∧ p b
  · exact congrFun (congrFun h ⟨a, hab.1⟩) ⟨b, hab.2⟩
  · have h1 : X a b = 0 := by
      by_contra h0
      exact hab (hX a b h0)
    have h2 : Y a b = 0 := by
      by_contra h0
      exact hab (hY a b h0)
    rw [h1, h2]

omit [DecidableEq N] in
/-- The trace of a matrix supported on the indices with a property `p` is the trace of its
restriction. -/
theorem trace_toBlock_of_supported {X : Matrix N N ℂ} (hX : ∀ a b, X a b ≠ 0 → p a ∧ p b) :
    (X.toBlock p p).trace = X.trace := by
  rw [Matrix.trace, Matrix.trace]
  have h1 : ∑ c, X.diag c = ∑ c ∈ Finset.univ.filter p, X.diag c := by
    symm
    apply Finset.sum_filter_of_ne
    intro c _ hc
    exact (hX c c hc).1
  rw [h1, Finset.sum_subtype (p := p) (Finset.univ.filter p) (fun x => by simp)]
  rfl

/-- A set of complex matrices that is stable under sums, real multiples and the bracket, and
contains two skew-Hermitian matrices `X`, `Y` with `X * Y ≠ Y * X` that are supported on a set
of at most two indices, contains every traceless skew-Hermitian matrix supported there. -/
theorem mem_of_bracket_mem_of_card_subtype_le_two (h2 : Fintype.card {x // p x} ≤ 2)
    {L : Set (Matrix N N ℂ)} (hadd : ∀ X ∈ L, ∀ Y ∈ L, X + Y ∈ L)
    (hsmul : ∀ (c : ℝ), ∀ X ∈ L, c • X ∈ L) (hbr : ∀ X ∈ L, ∀ Y ∈ L, X * Y - Y * X ∈ L)
    {X Y Z : Matrix N N ℂ} (hX : X ∈ L) (hY : Y ∈ L) (hXs : Xᴴ = -X) (hYs : Yᴴ = -Y)
    (hXp : ∀ a b, X a b ≠ 0 → p a ∧ p b) (hYp : ∀ a b, Y a b ≠ 0 → p a ∧ p b)
    (hXY : X * Y ≠ Y * X) (hZs : Zᴴ = -Z) (hZt : Z.trace = 0)
    (hZp : ∀ a b, Z a b ≠ 0 → p a ∧ p b) : Z ∈ L := by
  set L' : Set (Matrix {x // p x} {x // p x} ℂ) :=
    {T | ∃ W ∈ L, (∀ a b, W a b ≠ 0 → p a ∧ p b) ∧ W.toBlock p p = T} with hL'
  have hadd' : ∀ S ∈ L', ∀ T ∈ L', S + T ∈ L' := by
    rintro _ ⟨V, hV, hVp, rfl⟩ _ ⟨W, hW, hWp, rfl⟩
    refine ⟨V + W, hadd V hV W hW, fun a b hab => ?_, rfl⟩
    by_contra hn
    have h1 : V a b = 0 := by
      by_contra h0
      exact hn (hVp a b h0)
    have h3 : W a b = 0 := by
      by_contra h0
      exact hn (hWp a b h0)
    exact hab (by rw [Matrix.add_apply, h1, h3, add_zero])
  have hsmul' : ∀ (c : ℝ), ∀ S ∈ L', c • S ∈ L' := by
    rintro c _ ⟨V, hV, hVp, rfl⟩
    refine ⟨c • V, hsmul c V hV, fun a b hab => hVp a b fun h0 => hab ?_, rfl⟩
    rw [Matrix.smul_apply, h0, smul_zero]
  have hbr' : ∀ S ∈ L', ∀ T ∈ L', S * T - T * S ∈ L' := by
    rintro _ ⟨V, hV, hVp, rfl⟩ _ ⟨W, hW, hWp, rfl⟩
    refine ⟨V * W - W * V, hbr V hV W hW, fun a b hab => ?_, ?_⟩
    · by_contra hn
      have h1 : (V * W) a b = 0 := by
        by_contra h0
        exact hn (mul_apply_ne_zero_of_supported hVp hWp a b h0)
      have h3 : (W * V) a b = 0 := by
        by_contra h0
        exact hn (mul_apply_ne_zero_of_supported hWp hVp a b h0)
      exact hab (by rw [Matrix.sub_apply, h1, h3, sub_zero])
    · rw [← toBlock_mul_of_supported hVp, ← toBlock_mul_of_supported hWp]
      rfl
  have hX' : X.toBlock p p ∈ L' := ⟨X, hX, hXp, rfl⟩
  have hY' : Y.toBlock p p ∈ L' := ⟨Y, hY, hYp, rfl⟩
  have hXs' : (X.toBlock p p)ᴴ = -X.toBlock p p := by
    ext x y
    have := congrFun (congrFun hXs x.1) y.1
    simpa using this
  have hYs' : (Y.toBlock p p)ᴴ = -Y.toBlock p p := by
    ext x y
    have := congrFun (congrFun hYs x.1) y.1
    simpa using this
  have hZs' : (Z.toBlock p p)ᴴ = -Z.toBlock p p := by
    ext x y
    have := congrFun (congrFun hZs x.1) y.1
    simpa using this
  have hXY' : X.toBlock p p * Y.toBlock p p ≠ Y.toBlock p p * X.toBlock p p := by
    intro h
    rw [← toBlock_mul_of_supported hXp, ← toBlock_mul_of_supported hYp] at h
    exact hXY (eq_of_toBlock_eq_of_supported (mul_apply_ne_zero_of_supported hXp hYp)
      (mul_apply_ne_zero_of_supported hYp hXp) h)
  have hZt' : (Z.toBlock p p).trace = 0 := by
    rw [trace_toBlock_of_supported hZp, hZt]
  have hcard : Fintype.card {x // p x} = 2 := by
    by_contra hne
    have : Subsingleton {x // p x} := Fintype.card_le_one_iff_subsingleton.1 (by omega)
    apply hXY'
    ext a b
    obtain rfl : a = b := Subsingleton.elim _ _
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_subsingleton _ a,
      Fintype.sum_subsingleton _ a, mul_comm]
  obtain ⟨W, hW, hWp, hWZ⟩ :=
    mem_of_bracket_mem_of_card_eq_two hcard hadd' hsmul' hbr' hX' hY' hXs' hYs' hXY' hZs' hZt'
  rw [← eq_of_toBlock_eq_of_supported hWp hZp hWZ]
  exact hW

end Supported

variable {r n ℓ : ℕ}

/-! ### Matrices that commute with the first braid matrix -/

/-- The adjoint of a braid matrix is its left inverse. -/
theorem star_mul_braidMatrix (i : Fin (n - 1)) :
    star (braidMatrix r n ℓ i) * braidMatrix r n ℓ i = 1 :=
  Matrix.mem_unitaryGroup_iff'.1 (braidMatrix_mem_unitaryGroup i)

/-- The adjoint of a matrix that commutes with a braid matrix commutes with it. -/
theorem commute_star_braidMatrix {M : Matrix (Path r n ℓ) (Path r n ℓ) ℂ} {i : Fin (n - 1)}
    (hM : Commute M (braidMatrix r n ℓ i)) : Commute (star M) (braidMatrix r n ℓ i) := by
  have h1 : star (braidMatrix r n ℓ i) * star M = star M * star (braidMatrix r n ℓ i) := by
    rw [← star_mul, ← star_mul, hM.eq]
  show star M * braidMatrix r n ℓ i = braidMatrix r n ℓ i * star M
  calc star M * braidMatrix r n ℓ i
      = braidMatrix r n ℓ i * (star (braidMatrix r n ℓ i) * star M) * braidMatrix r n ℓ i := by
        rw [← mul_assoc, braidMatrix_mul_star, one_mul]
    _ = braidMatrix r n ℓ i * star M * (star (braidMatrix r n ℓ i) * braidMatrix r n ℓ i) := by
        rw [h1]
        simp only [mul_assoc]
    _ = braidMatrix r n ℓ i * star M := by rw [star_mul_braidMatrix, mul_one]

/-- On four strands the third braid matrix commutes with the first. -/
theorem commute_braidMatrix_two_zero :
    Commute (braidMatrix r 4 ℓ 2) (braidMatrix r 4 ℓ 0) :=
  (braidMatrix_comm_of_add_two_le (i := 0) (j := 2) (by decide)).symm

/-- On four strands the matrix of the braid `σ₂ σ₁ σ₁ σ₂` commutes with the first braid
matrix. -/
theorem commute_twist_braidMatrix_zero :
    Commute (braidMatrix r 4 ℓ 1 * braidMatrix r 4 ℓ 0 * braidMatrix r 4 ℓ 0 * braidMatrix r 4 ℓ 1)
      (braidMatrix r 4 ℓ 0) := by
  have hb : braidMatrix r 4 ℓ 0 * braidMatrix r 4 ℓ 1 * braidMatrix r 4 ℓ 0 =
      braidMatrix r 4 ℓ 1 * braidMatrix r 4 ℓ 0 * braidMatrix r 4 ℓ 1 :=
    braidMatrix_braid (i := 0) (j := 1) rfl
  have hb' : ∀ x, braidMatrix r 4 ℓ 0 * (braidMatrix r 4 ℓ 1 * (braidMatrix r 4 ℓ 0 * x)) =
      braidMatrix r 4 ℓ 1 * (braidMatrix r 4 ℓ 0 * (braidMatrix r 4 ℓ 1 * x)) := fun x => by
    rw [← mul_assoc, ← mul_assoc, hb, mul_assoc, mul_assoc]
  have hb'' : braidMatrix r 4 ℓ 0 * (braidMatrix r 4 ℓ 1 * braidMatrix r 4 ℓ 0) =
      braidMatrix r 4 ℓ 1 * (braidMatrix r 4 ℓ 0 * braidMatrix r 4 ℓ 1) := by
    rw [← mul_assoc, hb, mul_assoc]
  show _ * _ = _ * _
  simp only [mul_assoc]
  rw [hb'', hb' (braidMatrix r 4 ℓ 0 * braidMatrix r 4 ℓ 1)]

/-- The seed in one sector, in terms of the braid matrices. -/
theorem seedTen_apply_eq (s : Fin r) :
    seedTen r s = braidMatrix r 4 s 2 *
      (braidMatrix r 4 s 1 * braidMatrix r 4 s 0 * braidMatrix r 4 s 0 * braidMatrix r 4 s 1) *
        star (braidMatrix r 4 s 2) *
      star (braidMatrix r 4 s 1 * braidMatrix r 4 s 0 * braidMatrix r 4 s 0 *
        braidMatrix r 4 s 1) :=
  rfl

/-- The seed commutes with the first braid matrix in every sector. -/
theorem commute_seedTen_braidMatrix_zero (s : Fin r) :
    Commute (seedTen r s) (braidMatrix r 4 s 0) := by
  rw [seedTen_apply_eq]
  exact ((Commute.mul_left commute_braidMatrix_two_zero commute_twist_braidMatrix_zero).mul_left
    (commute_star_braidMatrix commute_braidMatrix_two_zero)).mul_left
    (commute_star_braidMatrix commute_twist_braidMatrix_zero)

/-! ### The walks of four steps to the vertex `3` -/

/-- A walk of four steps to `3` that is back at `1` after two steps is unique. -/
theorem eq_of_vertex_two_eq_one {a q : Path r 4 3} (ha : a.vertex 2 = 1) (hq : q.vertex 2 = 1) :
    q = a := by
  have h1 := vertex_path_four a
  have h2 := vertex_path_four q
  exact path_four_ext (by omega) (by omega)

/-- At most two walks of four steps to `3` are not back at `1` after two steps. -/
theorem card_vertex_two_ne_one_le :
    Fintype.card {x : Path r 4 3 // x.vertex 2 ≠ 1} ≤ 2 := by
  have hinj : Function.Injective
      (fun x : {x : Path r 4 3 // x.vertex 2 ≠ 1} => decide (x.1.vertex 3 = 2)) := by
    intro x y hxy
    have h1 := vertex_path_four x.1
    have h2 := vertex_path_four y.1
    have hx := x.2
    have hy := y.2
    have h3 : x.1.vertex 3 = 2 ↔ y.1.vertex 3 = 2 := by simpa using hxy
    exact Subtype.ext (path_four_ext (by omega) (by omega))
  exact (Fintype.card_le_of_injective _ hinj).trans_eq Fintype.card_bool

/-- For a matrix that commutes with the first braid matrix, the diagonal entry of a product at
the walk that is back at `1` after two steps is the product of the diagonal entries. -/
theorem mul_apply_self_of_commute (hr : 3 ≤ r) {M : Matrix (Path r 4 3) (Path r 4 3) ℂ}
    (hM : Commute M (braidMatrix r 4 3 0)) (N : Matrix (Path r 4 3) (Path r 4 3) ℂ)
    {a : Path r 4 3} (ha : a.vertex 2 = 1) : (M * N) a a = M a a * N a a := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_single a (fun q _ hq => ?_) (fun h => absurd (Finset.mem_univ a) h)
  have hq2 : q.vertex 2 ≠ 1 := fun h => hq (eq_of_vertex_two_eq_one ha h)
  rw [(apply_eq_zero_of_commute_braidMatrix_zero hr (by norm_num) hM.eq ha hq2).1, zero_mul]

/-- A matrix that commutes with the first braid matrix and vanishes at the diagonal place of
the walk that is back at `1` after two steps is supported on the other walks. -/
theorem supported_of_commute (hr : 3 ≤ r) {X : Matrix (Path r 4 3) (Path r 4 3) ℂ}
    (hX : Commute X (braidMatrix r 4 3 0)) (h0 : ∀ a : Path r 4 3, a.vertex 2 = 1 → X a a = 0)
    (x y : Path r 4 3) (hxy : X x y ≠ 0) : x.vertex 2 ≠ 1 ∧ y.vertex 2 ≠ 1 := by
  by_cases hx : x.vertex 2 = 1
  · by_cases hy : y.vertex 2 = 1
    · obtain rfl := eq_of_vertex_two_eq_one hx hy
      exact absurd (h0 _ hx) hxy
    · exact absurd (apply_eq_zero_of_commute_braidMatrix_zero hr (by norm_num) hX.eq hx hy).1 hxy
  · by_cases hy : y.vertex 2 = 1
    · exact absurd (apply_eq_zero_of_commute_braidMatrix_zero hr (by norm_num) hX.eq hy hx).2 hxy
    · exact ⟨hx, hy⟩

/-! ### The seed on the sector `3` -/

/-- The matrices on a sector whose extension by zero lies in the joint Lie algebra are stable
under conjugation by the adjoints of the braid matrices. -/
theorem conj_mem_sectorLie' {ℓ : Fin r} (i : Fin (n - 1))
    {Z : Matrix (Path r n ℓ) (Path r n ℓ) ℂ} (hZ : Z ∈ sectorLie r n ℓ) :
    star (braidMatrix r n ℓ i) * Z * braidMatrix r n ℓ i ∈ sectorLie r n ℓ := by
  have h := jointLie_conj' i (mem_sectorLie.1 hZ)
  have e : star (jointBraid r n i) * Pi.single ℓ Z * jointBraid r n i =
      Pi.single ℓ (star (braidMatrix r n ℓ i) * Z * braidMatrix r n ℓ i) := by
    funext ℓ'
    by_cases hℓ : ℓ' = ℓ
    · subst hℓ
      simp [jointBraid]
    · simp [Pi.single_eq_of_ne hℓ]
  rw [e] at h
  exact h

/-- The difference of the seed and its inverse vanishes at the diagonal place of the walk to `3`
that is back at `1` after two steps. -/
theorem seedTen_sub_star_apply_self (h3 : 3 < r) {a : Path r 4 3} (ha : a.vertex 2 = 1) :
    (seedTen r ⟨3, h3⟩ - star (seedTen r) ⟨3, h3⟩) a a = 0 := by
  have hr : 3 ≤ r := by omega
  have hB : Commute (braidMatrix r 4 3 2) (braidMatrix r 4 3 0) := commute_braidMatrix_two_zero
  have hT : Commute
      (braidMatrix r 4 3 1 * braidMatrix r 4 3 0 * braidMatrix r 4 3 0 * braidMatrix r 4 3 1)
      (braidMatrix r 4 3 0) := commute_twist_braidMatrix_zero
  have e : seedTen r ⟨3, h3⟩ a a = braidMatrix r 4 3 2 a a *
      (braidMatrix r 4 3 1 * braidMatrix r 4 3 0 * braidMatrix r 4 3 0 * braidMatrix r 4 3 1) a a *
      star (braidMatrix r 4 3 2 a a) *
      star ((braidMatrix r 4 3 1 * braidMatrix r 4 3 0 * braidMatrix r 4 3 0 *
        braidMatrix r 4 3 1) a a) := by
    rw [seedTen_apply_eq]
    show (braidMatrix r 4 3 2 *
      (braidMatrix r 4 3 1 * braidMatrix r 4 3 0 * braidMatrix r 4 3 0 * braidMatrix r 4 3 1) *
        star (braidMatrix r 4 3 2) *
      star (braidMatrix r 4 3 1 * braidMatrix r 4 3 0 * braidMatrix r 4 3 0 *
        braidMatrix r 4 3 1)) a a = _
    rw [mul_apply_self_of_commute hr
        ((hB.mul_left hT).mul_left (commute_star_braidMatrix hB)) _ ha,
      mul_apply_self_of_commute hr (hB.mul_left hT) _ ha,
      mul_apply_self_of_commute hr hB _ ha, Matrix.star_apply, Matrix.star_apply]
  show seedTen r ⟨3, h3⟩ a a - star (seedTen r ⟨3, h3⟩) a a = 0
  rw [Matrix.star_apply, e, star_mul', star_mul', star_mul', star_star, star_star]
  ring

/-- The difference of the seed and its inverse is supported on the walks to `3` that are not
back at `1` after two steps. -/
theorem seedTen_sub_star_supported (h3 : 3 < r) (x y : Path r 4 3)
    (hxy : (seedTen r ⟨3, h3⟩ - star (seedTen r) ⟨3, h3⟩) x y ≠ 0) :
    x.vertex 2 ≠ 1 ∧ y.vertex 2 ≠ 1 := by
  have hc : Commute (seedTen r ⟨3, h3⟩) (braidMatrix r 4 3 0) :=
    commute_seedTen_braidMatrix_zero ⟨3, h3⟩
  exact supported_of_commute (by omega) (hc.sub_left (commute_star_braidMatrix hc))
    (fun a ha => seedTen_sub_star_apply_self h3 ha) x y hxy

/-- The conjugate by the third braid matrix of the difference of the seed and its inverse is
supported on the walks to `3` that are not back at `1` after two steps. -/
theorem conj_seedTen_sub_star_supported (h3 : 3 < r) (x y : Path r 4 3)
    (hxy : (star (braidMatrix r 4 3 2) * (seedTen r ⟨3, h3⟩ - star (seedTen r) ⟨3, h3⟩) *
      braidMatrix r 4 3 2) x y ≠ 0) :
    x.vertex 2 ≠ 1 ∧ y.vertex 2 ≠ 1 := by
  have hr : 3 ≤ r := by omega
  have hB : Commute (braidMatrix r 4 3 2) (braidMatrix r 4 3 0) := commute_braidMatrix_two_zero
  have hc : Commute (seedTen r ⟨3, h3⟩) (braidMatrix r 4 3 0) :=
    commute_seedTen_braidMatrix_zero ⟨3, h3⟩
  have hX : Commute (seedTen r ⟨3, h3⟩ - star (seedTen r) ⟨3, h3⟩) (braidMatrix r 4 3 0) :=
    hc.sub_left (commute_star_braidMatrix hc)
  have hsX : Commute (star (braidMatrix r 4 3 2) *
      (seedTen r ⟨3, h3⟩ - star (seedTen r) ⟨3, h3⟩)) (braidMatrix r 4 3 0) :=
    (commute_star_braidMatrix hB).mul_left hX
  refine supported_of_commute hr (hsX.mul_left hB) (fun a ha => ?_) x y hxy
  rw [mul_apply_self_of_commute hr hsX _ ha,
    mul_apply_self_of_commute hr (commute_star_braidMatrix hB) _ ha,
    seedTen_sub_star_apply_self h3 ha, mul_zero, zero_mul]

/-- **The block of two walks.** If the difference `X₀` of the seed and its inverse lies in the
joint Lie algebra and does not commute with its conjugate by the third braid matrix, then the
joint Lie algebra contains every traceless skew-Hermitian matrix on the sector `3` supported on
the two walks that are not back at `1` after two steps. -/
theorem mem_sectorLie_of_supported_of_seed (h3 : 3 < r)
    (hmem : seedTen r - star (seedTen r) ∈ jointLie r 4)
    (hnc : (seedTen r ⟨3, h3⟩ - star (seedTen r) ⟨3, h3⟩) *
        (star (braidMatrix r 4 3 2) * (seedTen r ⟨3, h3⟩ - star (seedTen r) ⟨3, h3⟩) *
          braidMatrix r 4 3 2) ≠
      star (braidMatrix r 4 3 2) * (seedTen r ⟨3, h3⟩ - star (seedTen r) ⟨3, h3⟩) *
          braidMatrix r 4 3 2 *
        (seedTen r ⟨3, h3⟩ - star (seedTen r) ⟨3, h3⟩))
    {Z : Matrix (Path r 4 3) (Path r 4 3) ℂ} (hZs : Zᴴ = -Z) (hZt : Z.trace = 0)
    (hZp : ∀ x y, Z x y ≠ 0 → x.vertex 2 ≠ 1 ∧ y.vertex 2 ≠ 1) :
    Z ∈ sectorLie r 4 ⟨3, h3⟩ := by
  have hX : seedTen r ⟨3, h3⟩ - star (seedTen r) ⟨3, h3⟩ ∈ sectorLie r 4 ⟨3, h3⟩ := by
    rw [mem_sectorLie, ← seedTen_sub_star_eq_single (ℓ := ⟨3, h3⟩) rfl]
    exact hmem
  have hY := conj_mem_sectorLie' (2 : Fin (4 - 1)) hX
  have hXs : (seedTen r ⟨3, h3⟩ - star (seedTen r) ⟨3, h3⟩)ᴴ =
      -(seedTen r ⟨3, h3⟩ - star (seedTen r) ⟨3, h3⟩) := by
    show star (seedTen r ⟨3, h3⟩ - star (seedTen r ⟨3, h3⟩)) = _
    rw [star_sub, star_star, neg_sub]
    rfl
  have hYs : (star (braidMatrix r 4 3 2) * (seedTen r ⟨3, h3⟩ - star (seedTen r) ⟨3, h3⟩) *
      braidMatrix r 4 3 2)ᴴ =
      -(star (braidMatrix r 4 3 2) * (seedTen r ⟨3, h3⟩ - star (seedTen r) ⟨3, h3⟩) *
        braidMatrix r 4 3 2) := by
    rw [conjTranspose_mul, conjTranspose_mul, hXs, star_eq_conjTranspose,
      conjTranspose_conjTranspose, neg_mul, mul_neg, Matrix.mul_assoc]
  have key : ∀ L : Submodule ℝ (Matrix (Path r 4 3) (Path r 4 3) ℂ), LieClosed L →
      seedTen r ⟨3, h3⟩ - star (seedTen r) ⟨3, h3⟩ ∈ L →
      star (braidMatrix r 4 3 2) * (seedTen r ⟨3, h3⟩ - star (seedTen r) ⟨3, h3⟩) *
        braidMatrix r 4 3 2 ∈ L → Z ∈ L := by
    intro L hL h1 h2
    exact mem_of_bracket_mem_of_card_subtype_le_two (p := fun x : Path r 4 3 => x.vertex 2 ≠ 1)
      card_vertex_two_ne_one_le (L := (L : Set (Matrix (Path r 4 3) (Path r 4 3) ℂ)))
      (fun X hX Y hY => add_mem hX hY) (fun c X hX => L.smul_mem c hX)
      (fun X hX Y hY => hL X hX Y hY) h1 h2 hXs hYs
      (seedTen_sub_star_supported h3) (conj_seedTen_sub_star_supported h3) hnc hZs hZt hZp
  exact key _ (lieClosed_sectorLie _) hX hY

/-! ### The density theorem for `r = 10` -/

/-- For `r = 10` the sector `3` on four strands is dense. -/
theorem sectorDense_ten_four_three : SectorDense 10 4 3 :=
  sectorDense_four_three_of_block (by norm_num) fun _ hZs hZt hZp =>
    mem_sectorLie_of_supported_of_seed (by norm_num) seedTen_sub_star_mem
      (seedTen_not_commute rfl) hZs hZt hZp

/-- For `r = 10` the claim of the induction holds with five strands. -/
theorem jointDense_ten_five : JointDense 10 5 :=
  jointDense_five (by norm_num) sectorDense_ten_four_three

end JonesRep
