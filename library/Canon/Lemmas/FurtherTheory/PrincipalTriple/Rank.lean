/-
The rank of a compact group of unitary matrices as the least dimension of a centraliser.
-/
import Canon.Lemmas.Gauge.NahmPole.PrincipalCasimir
import Canon.Lemmas.Gauge.SimpleGroup

/-!
# The rank of a compact group of unitary matrices

Let `G` be a compact group of unitary matrices with Lie algebra `𝔤`, and let `T` in `𝔤` have a
commutative centraliser in the complexification of `𝔤`, as a generator of a maximal torus has.
Every element of `𝔤` is conjugate under `G` to one that commutes with `T`, so its centraliser is
at least as large as that of `T`; as the rank of a linear map drops only at special parameters, the
same holds for all elements of the complexification.

## Main results

* `FurtherTheory.PrincipalTriple.exists_conj_commute`: every element of the Lie algebra of a
  compact group has a conjugate that commutes with a given one.
* `FurtherTheory.PrincipalTriple.finrank_le_of_commutative`: a commutative centraliser of an element
  of the Lie algebra has the least dimension of all centralisers in the complexification.
* `FurtherTheory.PrincipalTriple.finrank_eq_of_isPrincipalTriple`: the nilpotent element of a
  principal triple has a centraliser of that dimension, the rank.
-/

open Module Matrix Gauge
open scoped Matrix.Norms.Frobenius ComplexOrder

noncomputable section

namespace FurtherTheory.PrincipalTriple

section GenericRank

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup W]
  [Module ℂ W]

/-- For some real `s` the map `A + s B` has at least the rank of `A + i B`. -/
theorem exists_real_finrank_range_le (A B : V →ₗ[ℂ] W) :
    ∃ s : ℝ, finrank ℂ (LinearMap.range (A + Complex.I • B)) ≤
      finrank ℂ (LinearMap.range (A + (s : ℂ) • B)) := by
  set R := LinearMap.range (A + Complex.I • B) with hR
  set r := finrank ℂ R
  let b : Basis (Fin r) ℂ R := finBasis ℂ R
  choose u hu using fun j => LinearMap.mem_range.1 (b j).2
  have hli : LinearIndependent ℂ fun j => (b j : W) :=
    b.linearIndependent.map' R.subtype (Submodule.ker_subtype R)
  obtain ⟨g, hg⟩ := (Fintype.linearCombination ℂ fun j => (b j : W)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hli.fintypeLinearCombination_injective)
  have hgb : ∀ j, g (b j : W) = Pi.single j 1 := fun j => by
    have h := LinearMap.congr_fun hg (Pi.single j 1)
    rw [LinearMap.comp_apply, Fintype.linearCombination_apply_single, one_smul] at h
    exact h
  let M : Matrix (Fin r) (Fin r) (Polynomial ℂ) := Matrix.of fun i j =>
    Polynomial.C (g (A (u j)) i) + Polynomial.X * Polynomial.C (g (B (u j)) i)
  have hM : ∀ z : ℂ, (Polynomial.evalRingHom z).mapMatrix M =
      Matrix.of fun i j => g ((A + z • B) (u j)) i := fun z => by
    ext i j
    simp only [M, RingHom.mapMatrix_apply, map_apply, of_apply, map_add, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X,
      LinearMap.add_apply, LinearMap.smul_apply, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hdet : M.det ≠ 0 := fun h => by
    have h1 := congrArg (Polynomial.evalRingHom Complex.I) h
    rw [RingHom.map_det, hM, map_zero] at h1
    have h2 : (Matrix.of fun i j => g ((A + Complex.I • B) (u j)) i) =
        (1 : Matrix (Fin r) (Fin r) ℂ) := by
      ext i j
      rw [Matrix.of_apply, hu, hgb, Matrix.one_apply, Pi.single_apply]
    rw [h2, Matrix.det_one] at h1
    exact one_ne_zero h1
  obtain ⟨s, hs⟩ : ∃ s : ℝ, ¬ M.det.IsRoot (s : ℂ) := by
    by_contra h
    push Not at h
    refine hdet (Polynomial.eq_zero_of_infinite_isRoot _ (Set.Infinite.mono ?_
      (Set.infinite_range_of_injective Complex.ofReal_injective)))
    rintro _ ⟨s, rfl⟩
    exact h s
  refine ⟨s, ?_⟩
  have hdet' : (Matrix.of fun i j => g ((A + (s : ℂ) • B) (u j)) i).det ≠ 0 := by
    rw [← hM, ← RingHom.map_det]
    exact hs
  have hli' : LinearIndependent ℂ fun j =>
      (⟨(A + (s : ℂ) • B) (u j), LinearMap.mem_range_self _ _⟩ :
        LinearMap.range (A + (s : ℂ) • B)) := by
    refine LinearIndependent.of_comp (g ∘ₗ (LinearMap.range (A + (s : ℂ) • B)).subtype) ?_
    have := Matrix.linearIndependent_cols_of_det_ne_zero hdet'
    exact this
  simpa using hli'.fintype_card_le_finrank

end GenericRank

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Submonoid (Matrix n n ℂ)}

omit [DecidableEq n] in
/-- A skew-Hermitian matrix whose square has trace with real part zero is zero. -/
theorem eq_zero_of_re_trace_sq {Z : Matrix n n ℂ} (hZ : Zᴴ = -Z) (h : (Z * Z).trace.re = 0) :
    Z = 0 := by
  have h1 : (Zᴴ * Z).trace = 0 := by
    have h2 : (Zᴴ * Z).trace.re = 0 := by rw [hZ, neg_mul, trace_neg, Complex.neg_re, h, neg_zero]
    refine Complex.ext h2 ?_
    have h3 := congrArg Complex.im (trace_conjTranspose (Zᴴ * Z))
    rw [conjTranspose_mul, conjTranspose_conjTranspose] at h3
    simp only [Complex.star_def, Complex.conj_im, Complex.zero_im] at h3 ⊢
    linarith
  exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.1 h1

/-- A conjugate of an element of the Lie algebra by an element of the group lies in the Lie
algebra. -/
theorem conj_mem_lieAlgebra {g g' Y : Matrix n n ℂ} (hg : g ∈ G) (hg' : g' ∈ G)
    (h1 : g * g' = 1) (hY : Y ∈ lieAlgebra G) : g * Y * g' ∈ lieAlgebra G := fun t => by
  have h3 : g' = g⁻¹ := (inv_eq_right_inv h1).symm
  have h4 : NormedSpace.exp (t • (g * Y * g')) = g * NormedSpace.exp (t • Y) * g' := by
    rw [h3, ← Matrix.exp_conj _ _ (IsUnit.of_mul_eq_one _ h1)]
    simp
  exact h4 ▸ mul_mem (mul_mem hg (hY t)) hg'

/-- Every element of the Lie algebra of a compact group of unitary matrices has a conjugate in the
Lie algebra that commutes with a given element `T`. -/
theorem exists_conj_commute (hu : ∀ g ∈ G, g ∈ unitaryGroup n ℂ)
    (hcl : IsClosed (G : Set (Matrix n n ℂ))) {T y : Matrix n n ℂ} (hT : T ∈ lieAlgebra G)
    (hy : y ∈ lieAlgebra G) :
    ∃ g ∈ G, ∃ g' ∈ G, g * g' = 1 ∧ g' * g = 1 ∧ g * y * g' ∈ lieAlgebra G ∧
      g * y * g' * T = T * (g * y * g') := by
  have hcpt : IsCompact (G : Set (Matrix n n ℂ)) :=
    isCompact_unitaryGroup.of_isClosed_subset hcl hu
  have hinv : ∀ g ∈ G, gᴴ ∈ G ∧ gᴴ * g = 1 ∧ g * gᴴ = 1 := fun g hg => by
    obtain ⟨h, hh, h1, h2⟩ := exists_inv_mem_of_isCompact
      (fun g hg => isUnit_of_mem_unitaryGroup (hu g hg)) hcpt hg
    have h3 : gᴴ * g = 1 := mem_unitaryGroup_iff'.1 (hu g hg)
    have h4 : gᴴ = h := by rw [← mul_one gᴴ, ← h2, ← mul_assoc, h3, one_mul]
    exact ⟨h4 ▸ hh, h3, h4 ▸ h2⟩
  have hcont : Continuous fun g : Matrix n n ℂ => (g * y * gᴴ * T).trace.re :=
    Complex.continuous_re.comp (((continuous_id.matrix_mul continuous_const).matrix_mul
      continuous_id.matrix_conjTranspose).matrix_mul continuous_const).matrix_trace
  obtain ⟨g, hg, hmax⟩ := hcpt.exists_isMaxOn ⟨1, one_mem G⟩ hcont.continuousOn
  obtain ⟨hg', h1, h2⟩ := hinv g hg
  obtain ⟨y', hy'⟩ : ∃ y', y' = g * y * gᴴ := ⟨_, rfl⟩
  have hyL : y' ∈ lieAlgebra G := hy' ▸ conj_mem_lieAlgebra hg hg' h2 hy
  refine ⟨g, hg, gᴴ, hg', h2, h1, hy' ▸ hyL, ?_⟩
  rw [← hy', ← sub_eq_zero]
  set Z := y' * T - T * y' with hZ
  have hZL : Z ∈ lieAlgebra G := commutator_mem_lieAlgebra hcl hyL hT
  refine eq_zero_of_re_trace_sq (conjTranspose_eq_neg_of_mem_lieAlgebra hu hZL) ?_
  have : CompleteSpace (Matrix n n ℂ) := FiniteDimensional.complete ℝ _
  -- the derivative along `exp (s Z)`
  let f : ℝ → ℝ := fun s =>
    (NormedSpace.exp (s • Z) * y' * NormedSpace.exp (s • -Z) * T).trace.re
  have hf : IsLocalMax f 0 := by
    refine Filter.Eventually.of_forall fun s => ?_
    have hs := hmax (mul_mem (hZL s) hg)
    have h3 : (NormedSpace.exp (s • Z))ᴴ = NormedSpace.exp (s • -Z) := by
      rw [← Matrix.exp_conjTranspose, conjTranspose_smul, star_trivial,
        conjTranspose_eq_neg_of_mem_lieAlgebra hu hZL]
    have h4 : (NormedSpace.exp (s • Z) * g) * y * (NormedSpace.exp (s • Z) * g)ᴴ * T =
        NormedSpace.exp (s • Z) * y' * NormedSpace.exp (s • -Z) * T := by
      rw [conjTranspose_mul, h3, hy']
      simp only [mul_assoc]
    have h5 : (NormedSpace.exp (s • Z) * y' * NormedSpace.exp (s • -Z) * T).trace.re ≤
        (y' * T).trace.re := by
      rw [← h4, hy']
      exact hs
    simpa [f] using h5
  have hd : HasDerivAt f ((Z * y' - y' * Z) * T).trace.re 0 := by
    let l : Matrix n n ℂ →ₗ[ℝ] ℝ := Complex.reLm ∘ₗ traceLinearMap n ℝ ℂ
    have h3 := ((hasDerivAt_exp_smul_const Z (0 : ℝ)).mul_const y').mul
      (hasDerivAt_exp_smul_const (-Z) (0 : ℝ))
    have h4 := (LinearMap.toContinuousLinearMap l).hasFDerivAt.comp_hasDerivAt 0 (h3.mul_const T)
    refine HasDerivAt.congr_deriv (f := f) h4 ?_
    simp only [zero_smul, NormedSpace.exp_zero, one_mul, mul_one, mul_neg, ← sub_eq_add_neg]
    rfl
  have h5 := hf.hasDerivAt_eq_zero hd
  have h6 : ((Z * y' - y' * Z) * T).trace = (Z * Z).trace := by
    rw [sub_mul, trace_sub, mul_assoc, mul_assoc, trace_mul_comm y', mul_assoc, ← trace_sub,
      ← mul_sub]
  rw [← h6, h5]

/-- The centraliser of an element does not grow under conjugation by the group. -/
theorem finrank_le_finrank_conj {g g' y : Matrix n n ℂ} (hg : g ∈ G) (hg' : g' ∈ G)
    (h1 : g * g' = 1) (h2 : g' * g = 1) :
    finrank ℂ (complexCentralizer G y) ≤ finrank ℂ (complexCentralizer G (g * y * g')) := by
  let φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ := LinearMap.mulLeft ℂ g ∘ₗ LinearMap.mulRight ℂ g'
  have hφ : ∀ X, φ X = g * X * g' := fun X => (mul_assoc _ _ _).symm
  have hinj : Function.Injective φ := fun X Y h => by
    have h3 := congrArg (fun Z => g' * Z * g) h
    simp only [hφ, mul_assoc, h2, mul_one] at h3
    simpa only [← mul_assoc, h2, one_mul] using h3
  have hle : (complexCentralizer G y).map φ ≤ complexCentralizer G (g * y * g') := by
    rintro _ ⟨X, ⟨hX, hc⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · refine (Submodule.span_le (p := (Submodule.span ℂ (lieAlgebra G)).comap φ)).2 (fun Y hY => ?_)
        hX
      exact Submodule.subset_span (hφ Y ▸ conj_mem_lieAlgebra hg hg' h1 hY)
    · rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.mulLeft_apply,
        LinearMap.mulRight_apply] at hc ⊢
      have h3 : g * y * g' * (g * X * g') - g * X * g' * (g * y * g') =
          g * (y * X - X * y) * g' := by
        simp only [mul_sub, sub_mul, mul_assoc]
        simp only [← mul_assoc g' g, h2, one_mul]
      rw [hφ, h3, hc, mul_zero, zero_mul]
  rw [(Submodule.equivMapOfInjective φ hinj _).finrank_eq]
  exact Submodule.finrank_mono hle

/-- A commutative centraliser of an element of the Lie algebra of a compact group has the least
dimension of all centralisers in the complexification: the rank of the group. -/
theorem finrank_le_of_commutative (hu : ∀ g ∈ G, g ∈ unitaryGroup n ℂ)
    (hcl : IsClosed (G : Set (Matrix n n ℂ))) {T : Matrix n n ℂ} (hT : T ∈ lieAlgebra G)
    (hab : ∀ X ∈ complexCentralizer G T, ∀ Y ∈ complexCentralizer G T, X * Y = Y * X)
    {x : Matrix n n ℂ} (hx : x ∈ Submodule.span ℂ (lieAlgebra G)) :
    finrank ℂ (complexCentralizer G T) ≤ finrank ℂ (complexCentralizer G x) := by
  -- the real elements
  have hreal : ∀ y ∈ lieAlgebra G,
      finrank ℂ (complexCentralizer G T) ≤ finrank ℂ (complexCentralizer G y) := fun y hy => by
    obtain ⟨g, hg, g', hg', h1, h2, hyL, hc⟩ := exists_conj_commute hu hcl hT hy
    have h3 := finrank_le_finrank_conj (y := g * y * g') hg' hg h2 h1
    have h4 : g' * (g * y * g') * g = y := by
      simp only [mul_assoc, h2, mul_one]
      rw [← mul_assoc, h2, one_mul]
    rw [h4] at h3
    refine le_trans (Submodule.finrank_mono fun X hX => Submodule.mem_inf.2 ⟨hX.1, ?_⟩) h3
    have h5 : g * y * g' ∈ complexCentralizer G T :=
      ⟨Submodule.subset_span hyL, by
        rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.mulLeft_apply,
          LinearMap.mulRight_apply, hc, sub_self]⟩
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      hab _ h5 _ hX, sub_self]
  -- the real and the imaginary part of `x`
  obtain ⟨a, ha, b, hb, rfl⟩ : ∃ a ∈ lieAlgebra G, ∃ b ∈ lieAlgebra G, a + Complex.I • b = x := by
    set S := Submodule.span ℝ (lieAlgebra G)
    have hS : ∀ {X}, X ∈ S ↔ X ∈ lieAlgebra G := mem_span_lieAlgebra_iff hcl
    obtain ⟨e, he⟩ := exists_pairEquiv S fun X hX =>
      conjTranspose_eq_neg_of_mem_lieAlgebra hu (hS.1 hX)
    have hx' : x ∈ Submodule.span ℂ (S : Set (Matrix n n ℂ)) :=
      Submodule.span_mono Submodule.subset_span hx
    refine ⟨_, hS.1 (e.symm ⟨x, hx'⟩).1.2, _, hS.1 (e.symm ⟨x, hx'⟩).2.2, ?_⟩
    rw [← he, e.apply_symm_apply]
  set V := Submodule.span ℂ (lieAlgebra G)
  let ad : Matrix n n ℂ → V →ₗ[ℂ] Matrix n n ℂ := fun X =>
    (LinearMap.mulLeft ℂ X - LinearMap.mulRight ℂ X) ∘ₗ V.subtype
  have had : ∀ X, finrank ℂ (LinearMap.range (ad X)) + finrank ℂ (complexCentralizer G X) =
      finrank ℂ V := fun X => by
    rw [← (ad X).finrank_range_add_finrank_ker, complexCentralizer, ← Submodule.map_comap_subtype,
      ← (Submodule.equivMapOfInjective V.subtype V.injective_subtype _).finrank_eq]
    rfl
  have hadd : ∀ z : ℂ, ad (a + z • b) = ad a + z • ad b := fun z => LinearMap.ext fun X => by
    simp [ad, add_mul, mul_add, smul_sub]
    abel
  obtain ⟨s, hs⟩ := exists_real_finrank_range_le (ad a) (ad b)
  rw [← hadd, ← hadd] at hs
  have h1 := had (a + Complex.I • b)
  have h2 := had (a + (s : ℂ) • b)
  have h3 : a + (s : ℂ) • b ∈ lieAlgebra G := by
    have h4 : (s : ℂ) • b = s • b := Complex.coe_smul s b
    rw [h4, ← mem_span_lieAlgebra_iff hcl]
    exact add_mem (Submodule.subset_span ha) (Submodule.smul_mem _ _ (Submodule.subset_span hb))
  have h4 := hreal _ h3
  omega

/-- The centraliser of the nilpotent element of a principal triple of a compact group has the rank
of the group as its dimension: the dimension of every commutative centraliser of an element of the
Lie algebra. -/
theorem finrank_eq_of_isPrincipalTriple (hu : ∀ g ∈ G, g ∈ unitaryGroup n ℂ)
    (hcl : IsClosed (G : Set (Matrix n n ℂ))) {t : Fin 3 → Matrix n n ℂ} (ht : IsPrincipalTriple G t)
    {T : Matrix n n ℂ} (hT : T ∈ lieAlgebra G)
    (hab : ∀ X ∈ complexCentralizer G T, ∀ Y ∈ complexCentralizer G T, X * Y = Y * X) :
    finrank ℂ (complexCentralizer G (t 0 + Complex.I • t 1)) =
      finrank ℂ (complexCentralizer G T) :=
  le_antisymm (ht.2.2 T (Submodule.subset_span hT)) (finrank_le_of_commutative hu hcl hT hab
    (add_mem (Submodule.subset_span (ht.1 0))
      (Submodule.smul_mem _ _ (Submodule.subset_span (ht.1 1)))))

end FurtherTheory.PrincipalTriple

end
