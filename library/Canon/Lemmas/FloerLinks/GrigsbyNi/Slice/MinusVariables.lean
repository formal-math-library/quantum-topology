/-
A complex over a polynomial ring in which every variable is null-homotopic.
-/
import Canon.Lemmas.Dowlin.TildeEndgame
import Canon.Lemmas.Homology.GeneratorComplex
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.Finset.Powerset

/-!
# One generator when every variable is null-homotopic

A finite free complex over the polynomial ring in `a` variables is given by a matrix, with
gradings `M` (Maslov) and `A` (Alexander): the differential has degree `(-1, 0)` and every variable
degree `(-2, -1)`.  If every variable is null-homotopic, the homology with all the variables put to
zero is the sum of `2 ^ a` shifted copies of that of the complex.  If it has dimension at most
`2 ^ a` and its Euler characteristic does not vanish, the complex has one generator: the dimensions
with the variables at zero are the binomial coefficients on one interval of `A` and one value of
`M - A`, and the Euler characteristic is `± T ^ s (1 - T⁻¹) ^ a`.

## Main declarations

* `Grid.SpecialisedHomology`: the homology with all the variables put to zero.
* `Grid.exists_specialisedHomology_interval`: the interval and the Euler characteristic.
-/

open Finset MonomialGenerators MvPolynomial SubquotientHomology Module

namespace Grid

variable {K : Type*} [Field K] {σ ι : Type*} [Fintype σ] [Fintype ι]

/-- The homology in degree `p = (M - A, A)` with all the variables put to zero. -/
abbrev SpecialisedHomology (D : Matrix σ σ (MvPolynomial ι K)) (M A : σ → ℤ) (p : ℤ × ℤ) : Type _ :=
  homologyIn (D.map constantCoeff).vecMulLinear
    (CochainComplex.coordinatePiece (fun x => (M x - A x, A x)) p)
    (CochainComplex.coordinatePiece (fun x => (M x - A x, A x)) (p.1 + 1, p.2))

/-- The degree `(M - A, A)` of a monomial multiple of a generator. -/
abbrev monomialDegree (M A : σ → ℤ) (q : σ × (ι → ℕ)) : ℤ × ℤ :=
  (M q.1 - A q.1 - ∑ i, (q.2 i : ℤ), A q.1 - ∑ i, (q.2 i : ℤ))

variable {D : Matrix σ σ (MvPolynomial ι K)} {M A : σ → ℤ}

omit [Fintype σ] in
/-- Membership in a bigraded piece is membership in the two graded ones. -/
theorem mem_piece_monomialDegree {Z : Finset ι} {p : ℤ × ℤ} {c : (σ × (ι → ℕ)) →₀ K} :
    c ∈ piece K (monomialDegree M A) Z p ↔
      c ∈ piece K (fun q : σ × (ι → ℕ) => M q.1 - A q.1 - ∑ i, (q.2 i : ℤ)) Z p.1 ∧
      c ∈ piece K (fun q : σ × (ι → ℕ) => A q.1 - ∑ i, (q.2 i : ℤ)) Z p.2 := by
  simp only [mem_piece, monomialDegree, Prod.ext_iff]
  grind

/-- The complex with all variables put to zero, read on functions on the generators. -/
theorem nonempty_pieceHomology_univ_specialised [DecidableEq ι] (D : Matrix σ σ (MvPolynomial ι K)) (M A : σ → ℤ)
    (p : ℤ × ℤ) :
    Nonempty (pieceHomology (polyOp (D.map (killHom univ))) (monomialDegree M A) (-1, 0) univ p ≃ₗ[K]
      SpecialisedHomology D M A p) := by
  classical
  let f : (σ → K) →ₗ[K] ((σ × (ι → ℕ)) →₀ K) :=
    Finsupp.lmapDomain K K (fun x => (x, (0 : ι → ℕ))) ∘ₗ
      ((Finsupp.linearEquivFunOnFinite K K σ).symm : (σ → K) →ₗ[K] (σ →₀ K))
  have hinj : Function.Injective fun x : σ => (x, (0 : ι → ℕ)) := fun x y h => congrArg Prod.fst h
  have hf : Function.Injective f :=
    (Finsupp.mapDomain_injective hinj).comp (LinearEquiv.injective _)
  have hfs : ∀ x, f (Pi.single x 1) = Finsupp.single (x, 0) 1 := fun x => by
    simp [f]
  have happ : ∀ (v : σ → K) x, f v (x, 0) = v x := fun v x => by
    simp only [f, LinearMap.comp_apply, Finsupp.lmapDomain_apply]
    exact Finsupp.mapDomain_apply hinj _ x
  have hoff : ∀ (v : σ → K) (q : σ × (ι → ℕ)), f v q ≠ 0 → q.2 = 0 := fun v q hq => by
    simp only [f, LinearMap.comp_apply, Finsupp.lmapDomain_apply] at hq
    by_contra h
    exact hq (Finsupp.mapDomain_of_notMem_range _ _ fun ⟨x, hx⟩ => h (by rw [← hx]))
  have hkill : ∀ P : MvPolynomial ι K, killHom univ P = C (constantCoeff P) := fun P => by
    have h : (killHom univ : MvPolynomial ι K →+* MvPolynomial ι K) = C.comp constantCoeff :=
      ringHom_ext (fun r => by simp [killHom]) (fun i => by simp [killHom])
    rw [h]; rfl
  have hcomm : polyOp (D.map (killHom univ)) ∘ₗ f = f ∘ₗ (D.map constantCoeff).vecMulLinear := by
    refine LinearMap.pi_ext' fun x => LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, LinearMap.coe_single, hfs, polyOp_single, one_smul,
      Matrix.map_apply, hkill, Matrix.coe_vecMulLinear, Matrix.single_one_vecMul]
    conv_rhs => rw [pi_eq_sum_univ' ((D.map constantCoeff).row x), map_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [map_smul, hfs, ← monomial_zero', generatorMap_monomial, Finsupp.coe_zero, add_zero,
      Finsupp.smul_single_one, Matrix.row_apply, Matrix.map_apply]
  have hpiece : ∀ q, piece K (monomialDegree M A) univ q =
      (CochainComplex.coordinatePiece (fun x => (M x - A x, A x)) q).map f := by
    intro q
    refine le_antisymm (fun c hc => ?_) ?_
    · rw [mem_piece] at hc
      refine ⟨fun x => c (x, 0), fun x hx => ?_, Finsupp.ext fun ⟨x, m⟩ => ?_⟩
      · simpa [monomialDegree] using (hc _ hx).2
      · by_cases hm : m = 0
        · subst hm; exact happ _ x
        · have h1 : c (x, m) = 0 := by
            by_contra h
            exact hm (funext fun i => (hc _ h).1 i (mem_univ i))
          rw [h1]
          by_contra h
          exact hm (hoff _ _ h)
    · rintro _ ⟨v, hv, rfl⟩
      rw [mem_piece]
      rintro ⟨x, m⟩ hq
      obtain rfl : m = 0 := hoff v _ hq
      exact ⟨fun i _ => rfl, by simpa [monomialDegree] using hv x (by rwa [← happ v x])⟩
  obtain ⟨e⟩ := nonempty_homologyIn_map f hf _ _ hcomm
    (CochainComplex.coordinatePiece (fun x => (M x - A x, A x)) p)
    (CochainComplex.coordinatePiece (fun x => (M x - A x, A x)) (p.1 + 1, p.2))
  dsimp only [pieceHomology]
  rw [hpiece, hpiece, show p - (-1, 0) = (p.1 + 1, p.2) by ext <;> simp]
  exact ⟨e.symm⟩

/-- **One generator.**  See the module docstring. -/
theorem exists_specialisedHomology_interval [DecidableEq σ]
    (hDD : D * D = 0) (hDh : IsShift (M - A) (M - A) (-1) D) (hDA : IsShift A A 0 D)
    (hH : ∀ j, ∃ H, D * H + H * D = (X j : MvPolynomial ι K) • (1 : Matrix σ σ _) ∧
      IsShift (M - A) (M - A) 0 H ∧ IsShift A A (-1) H)
    (hdim : ∀ B : Finset (ℤ × ℤ),
      ∑ p ∈ B, finrank K (SpecialisedHomology D M A p) ≤ 2 ^ Fintype.card ι)
    (hne : ∑ x, ((M x).negOnePow : ℤ) • (LaurentPolynomial.T (A x) : LaurentPolynomial ℤ) ≠ 0) :
    ∃ h₀ s₀ : ℤ, (∀ p : ℤ × ℤ, finrank K (SpecialisedHomology D M A p) =
        if p.1 = h₀ ∧ p.2 ≤ s₀ then (Fintype.card ι).choose (s₀ - p.2).toNat else 0) ∧
      ∑ x, ((M x).negOnePow : ℤ) • (LaurentPolynomial.T (A x) : LaurentPolynomial ℤ) =
        ((h₀ + s₀).negOnePow : ℤ) • (LaurentPolynomial.T s₀ *
          (1 - LaurentPolynomial.T (-1)) ^ Fintype.card ι) := by
  classical
  set deg : σ × (ι → ℕ) → ℤ × ℤ := monomialDegree M A with hdeg
  let d : Finset ι → _ := fun Z => polyOp (D.map (killHom Z))
  have hfix : ∀ (Z : Finset ι) (N : Matrix σ σ (MvPolynomial ι K)),
      (N.map (killHom Z)).map (killHom Z) = (N.map (killHom Z) : Matrix σ σ _) := fun Z N => by
    ext x y; simp [killHom_killHom]
  have hmem : ∀ (Z : Finset ι) (N : Matrix σ σ (MvPolynomial ι K)) (u v : ℤ),
      IsShift (M - A) (M - A) u N → IsShift A A v N → ∀ q, ∀ c ∈ piece K deg Z q,
      polyOp (N.map (killHom Z)) c ∈ piece K deg Z (q + (u, v)) := fun Z N u v hu hv q c hc => by
    obtain ⟨h1, h2⟩ := mem_piece_monomialDegree.1 hc
    exact mem_piece_monomialDegree.2 ⟨polyOp_mem_piece (hu.killHom Z) Z (hfix Z N) _ h1,
      polyOp_mem_piece (hv.killHom Z) Z (hfix Z N) _ h2⟩
  have hstep : ∀ Z : Finset ι, ∅ ⊆ Z → ∀ j, j ∉ Z →
      d Z ∘ₗ d Z = 0 ∧ mulVar K σ j ∘ₗ d Z = d Z ∘ₗ mulVar K σ j ∧
      killVar K σ j ∘ₗ d Z = d (insert j Z) ∘ₗ killVar K σ j ∧
      (∀ q, ∀ c ∈ piece K deg Z q, d Z c ∈ piece K deg Z (q + (-1, 0))) ∧
      ∃ H, d Z ∘ₗ H + H ∘ₗ d Z = mulVar K σ j ∧
        ∀ q, ∀ c ∈ piece K deg Z q,
          H c ∈ piece K deg Z (q + (((-1 : ℤ), (-1 : ℤ)) - (-1, 0))) := by
    intro Z _ j hj
    refine ⟨?_, mulVar_comp_polyOp _ j, ?_, hmem Z D _ _ hDh hDA, ?_⟩
    · simp only [d]
      rw [← polyOp_mul, ← Matrix.map_mul, hDD, Matrix.map_zero _ (map_zero _), polyOp_zero]
    · simp only [d]
      rw [killVar_comp_polyOp]
      congr 2
      ext x y
      rw [Matrix.map_apply, Matrix.map_apply, Matrix.map_apply, killHom_killHom, insert_eq,
        union_comm]
    · obtain ⟨H, hE, hHh, hHA⟩ := hH j
      refine ⟨polyOp (H.map (killHom Z)), ?_, fun q c hc => ?_⟩
      · have hE' := congrArg (fun N : Matrix σ σ _ => N.map (killHom Z)) hE
        simp only [Matrix.map_add _ (map_add _), Matrix.map_mul] at hE'
        simp only [d]
        rw [← polyOp_mul, ← polyOp_mul, ← polyOp_add, add_comm (H.map (killHom Z) * _), hE',
          ← polyOp_X_smul_one]
        congr 1
        ext x y : 2
        by_cases hxy : x = y <;> simp [killHom, hj, hxy]
      · simpa using hmem Z H _ _ hHh hHA q c hc
  have hw : ∀ (j : ι) (q : σ × (ι → ℕ)),
      deg (q.1, q.2 + Pi.single j 1) = deg q + ((-1 : ℤ), (-1 : ℤ)) := fun j q => by
    simp only [hdeg, monomialDegree, Pi.add_apply, Nat.cast_add, sum_add_distrib, Pi.single_apply]
    ext <;> simp <;> ring
  set F : ℤ × ℤ → ℕ := fun q => finrank K (pieceHomology (d ∅) deg (-1, 0) ∅ q) with hF
  set T : ℤ × ℤ → ℕ := fun q => finrank K (SpecialisedHomology D M A q) with hT
  have hsum : ∀ q, T q = ∑ S : Finset ι, F (q.1, q.2 + S.card) := by
    intro q
    obtain ⟨e⟩ := nonempty_linearEquiv_pi_subsets d (fun _ => ((-1 : ℤ), (-1 : ℤ))) (-1, 0) hw ∅
      hstep univ (disjoint_empty_left _) q
    rw [empty_union] at e
    obtain ⟨e'⟩ := nonempty_pieceHomology_univ_specialised D M A q
    have : Module.Finite K (pieceHomology (d univ) deg (-1, 0) univ q) := Module.Finite.equiv e'.symm
    have := Module.Finite.equiv e
    have : ∀ S : {S : Finset ι // S ⊆ univ}, Module.Finite K (pieceHomology (d ∅) deg (-1, 0) ∅
        (q - ∑ _j ∈ S.1, (((-1 : ℤ), (-1 : ℤ)) - (-1, 0)))) := fun S =>
      Module.Finite.of_surjective
        (LinearMap.proj (R := K) (φ := fun S : {S : Finset ι // S ⊆ univ} =>
          pieceHomology (d ∅) deg (-1, 0) ∅
            (q - ∑ _j ∈ S.1, (((-1 : ℤ), (-1 : ℤ)) - (-1, 0)))) S)
        (LinearMap.proj_surjective S)
    refine (e'.finrank_eq.symm.trans e.finrank_eq).trans ((finrank_pi_fintype K).trans ?_)
    refine Fintype.sum_equiv (Equiv.subtypeUnivEquiv fun S => subset_univ S) _ _ fun S => ?_
    show F _ = F _
    congr 1
    simp [Prod.ext_iff, sum_const]
  have hEuler : ∀ B : Finset (ℤ × ℤ), (∀ q ∉ B, T q = 0) →
      ∑ x, ((M x).negOnePow : ℤ) • (LaurentPolynomial.T (A x) : LaurentPolynomial ℤ) =
        ∑ q ∈ B, ((q.1 + q.2).negOnePow : ℤ) • T q • LaurentPolynomial.T q.2 := by
    intro B hB
    have h := EulerPoincare.finsum_negOnePow_finrank_subquotient_of_generators
      (D.map constantCoeff).vecMulLinear (fun x => (-(M x - A x), A x))
      (fun i j => CochainComplex.coordinatePiece (fun x => (M x - A x, A x)) (-i, j))
      (fun i j f => by
        simp only [CochainComplex.mem_coordinatePiece, Prod.ext_iff, neg_eq_iff_eq_neg]) ?_ ?_
      (fun j => ((j.negOnePow : ℤ) • (LaurentPolynomial.T j : LaurentPolynomial ℤ)))
    · have hflip : ∀ x, ((-(M x - A x)).negOnePow : ℤ) •
          ((A x).negOnePow : ℤ) • (LaurentPolynomial.T (A x) : LaurentPolynomial ℤ) =
          ((M x).negOnePow : ℤ) • LaurentPolynomial.T (A x) := fun x => by
        rw [smul_smul, Int.negOnePow_neg, ← Units.val_mul, ← Int.negOnePow_add, sub_add_cancel]
      simp only [hflip] at h
      have hfr : ∀ i j, finrank K (EulerPoincare.cycles (D.map constantCoeff).vecMulLinear
          (CochainComplex.coordinatePiece (fun x => (M x - A x, A x)) (-i, j)) ⧸
            EulerPoincare.boundaries (D.map constantCoeff).vecMulLinear
              (CochainComplex.coordinatePiece (fun x => (M x - A x, A x)) (-i, j))
              (CochainComplex.coordinatePiece (fun x => (M x - A x, A x)) (-(i - 1), j))) =
          T (-i, j) := fun i j => by
        rw [show -(i - 1) = -i + 1 by ring]
        rfl
      simp only [hfr] at h
      rw [← h, ← finsum_comp_equiv ((Equiv.neg ℤ).prodCongr (Equiv.refl ℤ))]
      have hterm : ∀ q : ℤ × ℤ, ((q.1.negOnePow : ℤ) * (T q : ℤ)) •
            ((q.2.negOnePow : ℤ) • (LaurentPolynomial.T q.2 : LaurentPolynomial ℤ)) =
          ((q.1 + q.2).negOnePow : ℤ) • T q • LaurentPolynomial.T q.2 := fun q => by
        rw [Int.negOnePow_add, Units.val_mul, ← Nat.cast_smul_eq_nsmul ℤ, smul_smul, smul_smul]
        congr 1
        ring
      rw [finsum_eq_sum_of_support_subset _ (s := B) ?_]
      · refine sum_congr rfl fun q _ => ?_
        simp only [Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.neg_apply,
          Equiv.refl_apply, Int.negOnePow_neg, neg_neg]
        exact hterm q
      · intro q hq
        by_contra hqB
        refine hq ?_
        simp only [Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.neg_apply,
          Equiv.refl_apply, Int.negOnePow_neg, neg_neg]
        refine (hterm q).trans ?_
        rw [hB q hqB, zero_smul, smul_zero]
    · intro f
      simp [Matrix.vecMul_vecMul, ← Matrix.map_mul, hDD]
    · intro i j f hf y hy
      simp only [Matrix.coe_vecMulLinear, Matrix.vecMul, dotProduct, Matrix.map_apply] at hy
      obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero hy
      have hfx := hf x (left_ne_zero_of_mul hx)
      have hc : coeff 0 (D x y) ≠ 0 := right_ne_zero_of_mul hx
      have h1 := hDh x y 0 hc
      have h2 := hDA x y 0 hc
      simp only [Prod.ext_iff] at hfx ⊢
      simp only [Pi.sub_apply, Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, sum_const_zero,
        sub_zero] at h1 h2
      omega
  obtain ⟨p₀, hp₀⟩ : ∃ p, F p ≠ 0 := by
    by_contra h
    push Not at h
    refine hne ?_
    rw [hEuler ∅ fun q _ => by rw [hsum]; exact sum_eq_zero fun S _ => h _, sum_empty]
  have hone : ∀ q, F q = if q = p₀ then 1 else 0 := by
    intro p
    let B : Finset (ℤ × ℤ) :=
      ({p₀, p} : Finset (ℤ × ℤ)).biUnion fun q =>
        (range (Fintype.card ι + 1)).image fun j : ℕ => (q.1, q.2 - (j : ℤ))
    have hB : 2 ^ Fintype.card ι * ∑ q ∈ ({p₀, p} : Finset (ℤ × ℤ)), F q ≤
        2 ^ Fintype.card ι * 1 := by
      refine le_trans ?_ ((hdim B).trans (mul_one _).ge)
      show _ ≤ ∑ q ∈ B, T q
      calc 2 ^ Fintype.card ι * ∑ q ∈ ({p₀, p} : Finset (ℤ × ℤ)), F q
          = ∑ _S : Finset ι, ∑ q ∈ ({p₀, p} : Finset (ℤ × ℤ)), F q := by
            rw [sum_const, card_univ, Fintype.card_finset, smul_eq_mul]
        _ ≤ _ := ?_
      simp only [hsum]
      rw [sum_comm (s := B)]
      refine sum_le_sum fun S _ => ?_
      rw [← sum_image (f := F) (g := fun q : ℤ × ℤ => (q.1, q.2 + S.card)) (s := B)
        (fun q _ q' _ h => by simpa [Prod.ext_iff] using h)]
      refine sum_le_sum_of_subset fun q hq => mem_image.2 ⟨(q.1, q.2 - S.card),
        mem_biUnion.2 ⟨q, hq, mem_image.2 ⟨S.card, mem_range.2 ?_, rfl⟩⟩, by simp⟩
      exact Nat.lt_succ_of_le (card_le_univ S)
    have hle := Nat.le_of_mul_le_mul_left hB (by positivity)
    by_cases hp : p = p₀
    · subst hp
      simp at hle ⊢
      omega
    · rw [sum_pair (Ne.symm hp)] at hle
      rw [if_neg hp]
      omega
  obtain ⟨h₀, s₀⟩ := p₀
  refine ⟨h₀, s₀, ?_⟩
  have hval : ∀ p : ℤ × ℤ, T p =
      if p.1 = h₀ ∧ p.2 ≤ s₀ then (Fintype.card ι).choose (s₀ - p.2).toNat else 0 := by
    intro p
    simp only [hsum, hone, ← sum_filter, ← card_eq_sum_ones]
    split_ifs with h
    · rw [← card_univ, ← card_powersetCard]
      congr 1
      ext S
      simp [mem_powersetCard, Prod.ext_iff, h.1]
      omega
    · refine Finset.card_eq_zero.2 (filter_eq_empty_iff.2 fun S _ hS => h ?_)
      simp only [Prod.ext_iff] at hS
      omega
  refine ⟨hval, ?_⟩
  rw [hEuler ((range (Fintype.card ι + 1)).image fun j : ℕ => (h₀, s₀ - (j : ℤ))) fun q hq => ?_,
    sum_image (fun i _ j _ h => by simpa [Prod.ext_iff] using h),
    sub_eq_neg_add (1 : LaurentPolynomial ℤ), add_pow, mul_sum, smul_sum]
  · refine sum_congr rfl fun j _ => ?_
    rw [hval, if_pos ⟨rfl, by simp⟩, one_pow, mul_one, neg_pow, LaurentPolynomial.T_pow]
    simp only [sub_sub_cancel, Int.toNat_natCast]
    rw [show (h₀ + (s₀ - (j : ℤ))) = h₀ + s₀ - j by ring, Int.negOnePow_sub, Units.val_mul,
      zsmul_eq_mul, zsmul_eq_mul, nsmul_eq_mul, show ((j : ℕ) : ℤ) * -1 = -(j : ℤ) by ring,
      sub_eq_add_neg s₀, LaurentPolynomial.T_add]
    simp only [Int.coe_negOnePow_natCast]
    push_cast
    ring
  · rw [hval]
    split_ifs with h
    · refine Nat.choose_eq_zero_of_lt ?_
      by_contra hlt
      exact hq (mem_image.2 ⟨(s₀ - q.2).toNat, mem_range.2 (by omega), by
        ext <;> simp <;> omega⟩)
    · rfl

end Grid
