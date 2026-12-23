/-
Curves of words with a given velocity.
-/
import Canon.Lemmas.QuantisationTheory.ThetaGluing.Rotation
import Canon.Lemmas.FurtherProofs.LaszloLoops.Expansions
import Canon.Lemmas.FurtherProofs.LaszloLoops.Regular
import Canon.Lemmas.FurtherProofs.LaszloRoute.Basic
import Canon.Lemmas.FurtherProofs.LaszloVacuum.VacuumForm

/-!
# Velocities of words of loops

Every matrix of Laurent series without trace is the velocity, at the vector of a given word, of a
curve of words with affine coefficients through it.

## Main definitions

* `LaszloVacuum.HasVelocity`: the velocity at time zero of a curve of words through the unit.
* `LaszloVacuum.IsWordCurve`: curves of words through a given one.

## Main results

* `LaszloVacuum.exists_hasVelocity`, `LaszloVacuum.exists_isWordCurve`: all velocities occur.
-/

noncomputable section

open CFT CFT.Propagation FarTopology.ConformalBlocks LaszloLoops LaszloRoute LieAlgebra
  LieAlgebra.AffineLaurent LieAlgebra.SpecialLinear Module QuantumRep.SUn Topology
open QuantisationTheory.ThetaGluing (loopMatrix_append)
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LaszloVacuum

variable {N : ℕ} (hN : 2 ≤ N)

/-- The words `u`, with affine functions of a real time for coefficients, pass at time zero through
the unit, with the velocity `M` as loops and `A` as automorphisms of the vacuum modules. -/
structure HasVelocity (u : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × (ℝ → ℂ)))
    (M : ℂ → Matrix (Fin N) (Fin N) ℂ) (A : ∀ K, End ℂ (vacuumModule hN K)) : Prop where
  exists_affine : ∀ f ∈ u, ∃ α β : ℂ, ∀ t, f.2.2 t = α + t * β
  loopMatrix_zero : ∀ s, s ≠ 0 → loopMatrix (wordAt u 0) s = 1
  wordFlow_zero : ∀ K, wordFlow (exists_vacuumRep_rootLoop_pow_eq_zero hN K) (wordAt u 0) = 1
  hasDerivAt_loopMatrix : ∀ s, s ≠ 0 → ∀ i j,
    HasDerivAt (fun t => loopMatrix (wordAt u t) s i j) (M s i j) 0
  hasDerivAt_wordFlow : ∀ K (T : Dual ℂ (vacuumModule hN K)) w, HasDerivAt (fun t =>
    T (wordFlow (exists_vacuumRep_rootLoop_pow_eq_zero hN K) (wordAt u t) w)) (T (A K w)) 0

variable {hN} in
theorem HasVelocity.congr {u : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × (ℝ → ℂ))}
    {M M' : ℂ → Matrix (Fin N) (Fin N) ℂ} {A A' : ∀ K, End ℂ (vacuumModule hN K)}
    (h : HasVelocity hN u M A) (hM : M = M') (hA : A = A') : HasVelocity hN u M' A' :=
  hM ▸ hA ▸ h

variable {hN}

/-- The differentiable complex functions of two times. -/
def differentiableFunctions : Subalgebra ℂ (ℝ × ℝ → ℂ) where
  carrier := {f | Differentiable ℝ f}
  mul_mem' := fun hf hg => hf.mul hg
  add_mem' := fun hf hg => hf.add hg
  algebraMap_mem' := fun r => differentiable_const r

/-- The velocity of a composite of two curves. -/
theorem HasVelocity.append {u u' : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × (ℝ → ℂ))}
    {M M' : ℂ → Matrix (Fin N) (Fin N) ℂ} {A A' : ∀ K, End ℂ (vacuumModule hN K)}
    (h : HasVelocity hN u M A) (h' : HasVelocity hN u' M' A') :
    HasVelocity hN (u ++ u') (M + M') (A + A') := by
  have happ : ∀ t, wordAt (u ++ u') t = wordAt u t ++ wordAt u' t := fun t => List.map_append
  refine ⟨fun f hf => (List.mem_append.1 hf).elim (h.exists_affine f) (h'.exists_affine f),
    fun s hs => ?_, fun K => ?_, fun s hs i j => ?_, fun K T w => ?_⟩
  · rw [happ, loopMatrix_append, h.loopMatrix_zero s hs, h'.loopMatrix_zero s hs, one_mul]
  · rw [happ, wordFlow_append, h.wordFlow_zero, h'.wordFlow_zero, one_mul]
  · simp only [happ, loopMatrix_append, Matrix.mul_apply]
    have h1 := HasDerivAt.fun_sum (u := Finset.univ) fun l _ =>
      (h.hasDerivAt_loopMatrix s hs i l).mul (h'.hasDerivAt_loopMatrix s hs l j)
    refine h1.congr_deriv ?_
    rw [h.loopMatrix_zero s hs, h'.loopMatrix_zero s hs]
    simp [Matrix.one_apply, Finset.sum_add_distrib]
  · set hnil := exists_vacuumRep_rootLoop_pow_eq_zero hN K
    let P : ℝ × ℝ → ℂ := fun t => T (wordFlow hnil (wordAt u t.1) (wordFlow hnil (wordAt u' t.2) w))
    let L : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × (ℝ × ℝ → ℂ)) :=
      (u.map fun f => (f.1, f.2.1, fun t => f.2.2 t.1)) ++
        u'.map fun f => (f.1, f.2.1, fun t => f.2.2 t.2)
    have hP : Differentiable ℝ P := by
      have h1 : (fun t => T (wordFlow hnil (L.map fun f => (f.1, f.2.1, f.2.2 t)) w)) ∈
          differentiableFunctions := by
        refine apply_wordFlow_mem hnil _ L (fun f hf => ?_) T w
        rcases List.mem_append.1 hf with hf | hf
        · obtain ⟨f', hf', rfl⟩ := List.mem_map.1 hf
          obtain ⟨α, β, hαβ⟩ := h.exists_affine f' hf'
          simp only [hαβ]
          exact (differentiable_const α).add
            ((Complex.ofRealCLM.differentiable.comp differentiable_fst).mul_const β)
        · obtain ⟨f', hf', rfl⟩ := List.mem_map.1 hf
          obtain ⟨α, β, hαβ⟩ := h'.exists_affine f' hf'
          simp only [hαβ]
          exact (differentiable_const α).add
            ((Complex.ofRealCLM.differentiable.comp differentiable_snd).mul_const β)
      have h2 : P = fun t => T (wordFlow hnil (L.map fun f => (f.1, f.2.1, f.2.2 t)) w) := by
        ext t
        rw [List.map_append, wordFlow_append, List.map_map, List.map_map]
        rfl
      rw [h2]
      exact h1
    have h0 := (hP (0, 0)).hasFDerivAt
    have hid := hasDerivAt_id (0 : ℝ)
    have hconst := hasDerivAt_const (0 : ℝ) (0 : ℝ)
    have h1 : HasDerivAt (fun t => P (t, 0)) (fderiv ℝ P (0, 0) (1, 0)) 0 :=
      h0.comp_hasDerivAt_of_eq 0 (hid.prodMk hconst) rfl
    have h2 : HasDerivAt (fun t => P (0, t)) (fderiv ℝ P (0, 0) (0, 1)) 0 :=
      h0.comp_hasDerivAt_of_eq 0 (hconst.prodMk hid) rfl
    have h3 : HasDerivAt (fun t => P (t, t)) (fderiv ℝ P (0, 0) (1, 1)) 0 :=
      h0.comp_hasDerivAt_of_eq 0 (hid.prodMk hid) rfl
    have h4 := h.hasDerivAt_wordFlow K T w
    have h5 := h'.hasDerivAt_wordFlow K T w
    simp only [P, h.wordFlow_zero, h'.wordFlow_zero, End.one_apply] at h1 h2
    have h6 : fderiv ℝ P (0, 0) (1, 1) = T ((A + A') K w) := by
      rw [show ((1, 1) : ℝ × ℝ) = (1, 0) + (0, 1) by simp, map_add, h1.unique h4, h2.unique h5,
        Pi.add_apply, LinearMap.add_apply, map_add]
    rw [h6] at h3
    simpa only [happ, wordFlow_append, End.mul_apply] using h3

/-- The velocity of one root loop. -/
theorem hasVelocity_singleton (p : {p : Fin N × Fin N // p.1 ≠ p.2}) (n : ℤ) (β : ℂ) :
    HasVelocity hN [(p, n, fun t => t * β)] (fun s => Matrix.single p.1.1 p.1.2 (β * s ^ n))
      fun K => β • (vacuumRep hN K).toLieHom (rootLoop _ _ p.1.1 p.1.2 p.2 n) := by
  have hβ : HasDerivAt (fun t : ℝ => (t : ℂ) * β) β 0 := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := 0)).mul_const β
  refine ⟨fun f hf => ⟨0, β, fun t => by rw [List.mem_singleton.1 hf, zero_add]⟩, fun s _ => ?_,
    fun K => ?_, fun s _ i j => ?_, fun K T w => ?_⟩
  · simp [wordAt, loopMatrix]
  · simp [wordAt, wordFlow, flow_zero]
  · simp only [wordAt, List.map_singleton, loopMatrix, mul_one, Matrix.add_apply,
      Matrix.single_apply]
    split_ifs with h
    · exact ((hβ.mul_const _).const_add _).congr_deriv rfl
    · exact (hasDerivAt_const _ _)
  · set hnil := exists_vacuumRep_rootLoop_pow_eq_zero hN K p.1.1 p.1.2 p.2 n
    have h1 := hasDerivAt_apply_flow hnil T w ((0 : ℝ) * β)
    have h2 := h1.scomp (0 : ℝ) hβ
    rw [Complex.ofReal_zero, zero_mul, flow_zero] at h2
    simp only [wordAt, List.map_singleton, wordFlow, mul_one]
    refine h2.congr_deriv ?_
    rw [LinearMap.smul_apply, map_smul]
    rfl

/-- The velocity of a curve conjugated by a root loop. -/
theorem HasVelocity.conj {u : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × (ℝ → ℂ))}
    {M : ℂ → Matrix (Fin N) (Fin N) ℂ} {A : ∀ K, End ℂ (vacuumModule hN K)}
    (h : HasVelocity hN u M A) (x : RootFactor N) :
    HasVelocity hN ((x.1, x.2.1, fun _ => x.2.2) :: (u ++ [(x.1, x.2.1, fun _ => -x.2.2)]))
      (fun s => loopMatrix [x] s * M s * loopMatrix [(x.1, x.2.1, -x.2.2)] s)
      fun K => wordFlow (exists_vacuumRep_rootLoop_pow_eq_zero hN K) [x] * A K *
        wordFlow (exists_vacuumRep_rootLoop_pow_eq_zero hN K) [(x.1, x.2.1, -x.2.2)] := by
  have happ : ∀ t, wordAt ((x.1, x.2.1, fun _ => x.2.2) ::
      (u ++ [(x.1, x.2.1, fun _ => -x.2.2)])) t =
        [x] ++ (wordAt u t ++ [(x.1, x.2.1, -x.2.2)]) := fun t => by simp [wordAt]
  refine ⟨fun f hf => ?_, fun s hs => ?_, fun K => ?_, fun s hs i j => ?_, fun K T w => ?_⟩
  · rcases List.mem_cons.1 hf with rfl | hf
    · exact ⟨x.2.2, 0, fun t => by simp⟩
    · rcases List.mem_append.1 hf with hf | hf
      · exact h.exists_affine f hf
      · exact ⟨-x.2.2, 0, fun t => by rw [List.mem_singleton.1 hf]; simp⟩
  · rw [happ, loopMatrix_append, loopMatrix_append, h.loopMatrix_zero s hs, one_mul]
    have hE : Matrix.single x.1.1.1 x.1.1.2 (x.2.2 * s ^ x.2.1) *
        Matrix.single x.1.1.1 x.1.1.2 (x.2.2 * s ^ x.2.1) = 0 :=
      Matrix.single_mul_single_of_ne (h := x.1.2.symm) ..
    simp only [loopMatrix, mul_one, mul_add, add_mul, one_mul, neg_mul, ← Matrix.single_neg,
      mul_neg, hE]
    abel
  · rw [happ, wordFlow_append, wordFlow_append, h.wordFlow_zero, one_mul]
    ext1 w
    simp only [wordFlow, mul_one, End.mul_apply, End.one_apply]
    rw [← flow_add, add_neg_cancel, flow_zero, End.one_apply]
  · simp only [happ, loopMatrix_append, Matrix.mul_apply]
    refine (HasDerivAt.fun_sum fun k _ => (HasDerivAt.fun_sum fun l _ =>
      (h.hasDerivAt_loopMatrix s hs k l).mul_const _).const_mul _).congr_deriv ?_
    simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  · simp only [happ, wordFlow_append, End.mul_apply]
    exact h.hasDerivAt_wordFlow K (T ∘ₗ wordFlow _ [x]) _

/-- The root loop `t ^ n ⊗ Eᵢⱼ` conjugated by the exponential of `Eⱼᵢ`. -/
theorem flow_rootLoop_apply {i j : Fin N} (hij : i ≠ j) (n : ℤ) (K : ℕ) (w : vacuumModule hN K) :
    flow (exists_vacuumRep_rootLoop_pow_eq_zero hN K j i hij.symm 0) 1
        ((vacuumRep hN K).toLieHom (rootLoop _ _ i j hij n) w) =
      (vacuumRep hN K).toLieHom (rootLoop _ _ i j hij n + corootLoop _ _ j i n -
          rootLoop _ _ j i hij.symm n)
        (flow (exists_vacuumRep_rootLoop_pow_eq_zero hN K j i hij.symm 0) 1 w) := by
  have htr : ∀ X Y : sl (Fin N) ℂ, slTraceForm N X Y = (X.1 * Y.1).trace := fun _ _ => rfl
  have h1 := rootLoop_lie_rootLoop_symm (hκ := slTraceForm_lieInvariant N)
    (hκs := slTraceForm_isSymm N) htr hij.symm 0 n
  rw [zero_add, Int.cast_zero, ite_self, zero_smul, add_zero] at h1
  have h2 : ⁅rootLoop (slTraceForm_lieInvariant N) (slTraceForm_isSymm N) j i hij.symm 0,
      corootLoop (slTraceForm_lieInvariant N) (slTraceForm_isSymm N) j i n⁆ =
        -((2 : ℂ) • rootLoop _ _ j i hij.symm n) := by
    rw [← lie_skew, corootLoop_lie_rootLoop htr, add_zero]
  obtain ⟨k, hk⟩ := exists_vacuumRep_rootLoop_pow_eq_zero hN K j i hij.symm 0 w
  have h3 := expSum_apply_apply (vacuumRep hN K).toLieHom h1 h2 (by
    rw [lie_neg, lie_smul, rootLoop_lie_rootLoop_of_ne htr hij.symm hij.symm hij hij, smul_zero,
      neg_zero]) hk
  have hflow : ∀ w, flow (exists_vacuumRep_rootLoop_pow_eq_zero hN K j i hij.symm 0) 1 w =
      expSum ((vacuumRep hN K).toLieHom (rootLoop _ _ j i hij.symm 0)) w := fun w => by
    conv_rhs => rw [← one_smul ℂ ((vacuumRep hN K).toLieHom (rootLoop _ _ j i hij.symm 0))]
    rfl
  rw [hflow, hflow, h3, smul_neg, inv_smul_smul₀ two_ne_zero, ← sub_eq_add_neg]

/-- A coroot loop is a velocity. -/
theorem exists_hasVelocity_corootLoop {i j : Fin N} (hij : i ≠ j) (n : ℤ) (β : ℂ) :
    ∃ u, HasVelocity hN u (fun s => s ^ n • (β • singleSubSingle j i (1 : ℂ)).1)
      fun K => β • (vacuumRep hN K).toLieHom (corootLoop _ _ j i n) := by
  have h := ((hasVelocity_singleton (hN := hN) ⟨(i, j), hij⟩ n β).conj
    (⟨(j, i), hij.symm⟩, 0, 1)).append
      ((hasVelocity_singleton (hN := hN) ⟨(i, j), hij⟩ n (-β)).append
        (hasVelocity_singleton (hN := hN) ⟨(j, i), hij.symm⟩ n β))
  refine ⟨_, h.congr (funext fun s => ?_) (funext fun K => LinearMap.ext fun w => ?_)⟩
  · change loopMatrix _ s * Matrix.single i j (β * s ^ n) * loopMatrix _ s +
      (Matrix.single i j (-β * s ^ n) + Matrix.single j i (β * s ^ n)) =
        s ^ n • β • (Matrix.single j j (1 : ℂ) - Matrix.single i i 1)
    simp only [loopMatrix, zpow_zero, mul_one, mul_add, add_mul, one_mul, neg_mul,
      ← Matrix.single_neg, mul_neg, Matrix.single_mul_single_same, smul_sub, Matrix.smul_single,
      smul_eq_mul, mul_comm (s ^ n) β]
    abel
  · simp only [Pi.add_apply, LinearMap.add_apply, End.mul_apply, wordFlow, mul_one,
      LinearMap.smul_apply, map_smul, flow_rootLoop_apply]
    rw [← flow_add, add_neg_cancel, flow_zero, End.one_apply]
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
    module

/-- The loops `t ^ n ⊗ x` are velocities. -/
theorem exists_hasVelocity_monomial (n : ℤ) (x : sl (Fin N) ℂ) :
    ∃ u, HasVelocity hN u (fun s => s ^ n • x.1)
      fun K => (vacuumRep hN K).toLieHom (loop _ _ (HahnSeries.single n (1 : ℂ) ⊗ₜ x)) := by
  obtain ⟨l, rfl⟩ : ∃ l, N = l + 2 := ⟨N - 2, by omega⟩
  let P : Submodule ℂ (sl (Fin (l + 2)) ℂ) :=
    { carrier := {x | ∀ β : ℂ, ∃ u, HasVelocity hN u (fun s => s ^ n • (β • x).1) fun K =>
        (vacuumRep hN K).toLieHom (loop _ _ (HahnSeries.single n (1 : ℂ) ⊗ₜ (β • x)))}
      zero_mem' := fun β => ⟨[], by simp, fun _ _ => rfl, fun _ => rfl,
        fun s _ i j => by simpa using! hasDerivAt_const (0 : ℝ) ((1 : Matrix _ _ ℂ) i j),
        fun K T w => by simpa using! hasDerivAt_const (0 : ℝ) (T w)⟩
      add_mem' := fun {x y} hx hy β => by
        obtain ⟨u, hu⟩ := hx β
        obtain ⟨u', hu'⟩ := hy β
        refine ⟨_, (hu.append hu').congr (funext fun s => ?_) (funext fun K => ?_)⟩
        · rw [smul_add, Pi.add_apply, ← smul_add]
          rfl
        · rw [smul_add, TensorProduct.tmul_add, map_add, map_add]
          rfl
      smul_mem' := fun a x hx β => by
        rw [smul_smul]
        exact hx _ }
  have hP : P = ⊤ := by
    rw [eq_top_iff, ← diagonalPart_sup_span_single_eq_top]
    refine sup_le (diagonalPart_le_span_singleSubSingle.trans (Submodule.span_le.2 ?_))
      (Submodule.span_le.2 ?_)
    · rintro _ ⟨i, rfl⟩ β
      rcases eq_or_ne i (Fin.last (l + 1)) with rfl | hi
      · have h0 : singleSubSingle (Fin.last (l + 1)) (Fin.last (l + 1)) (1 : ℂ) = 0 :=
          Subtype.ext (sub_self _)
        simpa only [h0] using P.zero_mem β
      · obtain ⟨u, hu⟩ := exists_hasVelocity_corootLoop (hN := hN) hi.symm n β
        refine ⟨u, hu.congr rfl (funext fun K => ?_)⟩
        rw [TensorProduct.tmul_smul, map_smul, map_smul]
        rfl
    · rintro _ ⟨p, rfl⟩ β
      refine ⟨_, (hasVelocity_singleton p n β).congr (funext fun s => ?_) (funext fun K => ?_)⟩
      · change _ = s ^ n • β • Matrix.single p.1.1 p.1.2 (1 : ℂ)
        rw [Matrix.smul_single, Matrix.smul_single, smul_eq_mul, smul_eq_mul, mul_one, mul_comm]
      · rw [TensorProduct.tmul_smul, map_smul, map_smul]
        rfl
  obtain ⟨u, hu⟩ := (hP ▸ Submodule.mem_top : x ∈ P) 1
  rw [one_smul] at hu
  exact ⟨u, hu⟩

/-- **Every Laurent polynomial in traceless matrices is the velocity of a curve of words.** -/
theorem exists_hasVelocity (S : Finset ℤ) (y : ℤ → sl (Fin N) ℂ) :
    ∃ u, HasVelocity hN u (fun s => ∑ n ∈ S, s ^ n • (y n).1) fun K => (vacuumRep hN K).toLieHom
      (loop _ _ (∑ n ∈ S, HahnSeries.single n (1 : ℂ) ⊗ₜ y n)) := by
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨u, hu⟩ := exists_hasVelocity_monomial (hN := hN) 0 0
    exact ⟨u, hu.congr (funext fun s => by simp) (funext fun K => by simp)⟩
  | insert n S hn ih =>
    obtain ⟨u, hu⟩ := exists_hasVelocity_monomial (hN := hN) n (y n)
    obtain ⟨u', hu'⟩ := ih
    refine ⟨_, (hu.append hu').congr (funext fun s => ?_) (funext fun K => ?_)⟩
    · rw [Finset.sum_insert hn]
      rfl
    · rw [Finset.sum_insert hn, map_add, map_add]
      rfl

variable (hN) in
/-- The words `L`, with affine functions of a real time for coefficients, pass at time zero through
the loop and the orbit vectors of `w`; their velocity on the vacuum modules is the action of `X`, up
to scalars, and that of the loops is `X` on the left of `w`, up to holomorphic matrices on the
right. -/
structure IsWordCurve [NeZero N] (w : List (RootFactor N))
    (X : Matrix (Fin N) (Fin N) (LaurentSeries ℂ))
    (L : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × (ℝ → ℂ))) : Prop where
  exists_affine : ∀ f ∈ L, ∃ α β : ℂ, ∀ t, f.2.2 t = α + t * β
  loopMatrix_zero : ∀ s, s ≠ 0 → loopMatrix (wordAt L 0) s = loopMatrix w s
  loopOrbitVector_zero : ∀ K, loopOrbitVector hN K (wordAt L 0) = loopOrbitVector hN K w
  exists_hasDerivAt : ∀ K, ∃ c : ℂ, ∀ φ : Dual ℂ (vacuumModule hN K),
    HasDerivAt (fun t => φ (loopOrbitVector hN K (wordAt L t)))
      (φ (matrixAction (vacuumRep hN K) X (loopOrbitVector hN K w)) +
        c * φ (loopOrbitVector hN K w)) 0
  exists_hasDerivAt_loopMatrix : ∃ (Y : Matrix (Fin N) (Fin N) (LaurentSeries ℂ))
    (M : ℂ → Matrix (Fin N) (Fin N) ℂ), IsMatrixExpansion Y M ∧
      (∀ i j, VanishesBelow 0 ((((seriesMatrix (w.map monomialFactor))⁻¹).1 * X *
        (seriesMatrix (w.map monomialFactor)).1 - Y) i j)) ∧
      ∀ s, s ≠ 0 → ∀ i j, HasDerivAt (fun t => loopMatrix (wordAt L t) s i j)
        ((loopMatrix w s * M s) i j) 0

/-- **Every traceless matrix of Laurent series is the velocity of a curve of words.** -/
theorem exists_isWordCurve [NeZero N] (w : List (RootFactor N))
    {X : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)} (hX : X.trace = 0) :
    ∃ L, IsWordCurve hN w X L := by
  set W := seriesMatrix (w.map monomialFactor)
  have hW : W.1 * (W⁻¹).1 = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
  set Z := (W⁻¹).1 * X * W.1
  have hZ : Z.trace = 0 := by rw [Matrix.trace_mul_comm, ← mul_assoc, hW, one_mul, hX]
  have hWZ : W.1 * Z * (W⁻¹).1 = X := by
    rw [show W.1 * Z * (W⁻¹).1 = W.1 * (W⁻¹).1 * X * (W.1 * (W⁻¹).1) by simp only [Z, mul_assoc],
      hW, one_mul, mul_one]
  obtain ⟨m, hm⟩ := Finite.exists_ge fun q : Fin N × Fin N => (Z q.1 q.2).order
  let y : ℤ → sl (Fin N) ℂ := fun n => ⟨Matrix.of fun i j => (Z i j).coeff n, by
    change ∑ i, (Z i i).coeff n = 0
    rw [← HahnSeries.coeff_sum]
    exact congrArg (HahnSeries.coeff · n) hZ⟩
  let Y : Matrix (Fin N) (Fin N) (LaurentSeries ℂ) := ∑ n ∈ Finset.Ico m 0,
    (y n).1.map fun a => a • HahnSeries.single n (1 : ℂ)
  have hYe : ∀ i j, Y i j = ∑ n ∈ Finset.Ico m 0, (Z i j).coeff n • HahnSeries.single n (1 : ℂ) :=
    fun i j => Matrix.sum_apply ..
  have hY : ∀ i j, VanishesBelow 0 ((Z - Y) i j) := fun i j n hn => by
    rw [Matrix.sub_apply, hYe, HahnSeries.coeff_sub, HahnSeries.coeff_sum]
    simp only [HahnSeries.coeff_smul, HahnSeries.coeff_single, smul_eq_mul, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_Ico, hn, and_true]
    split_ifs with h
    · exact sub_self _
    · rw [sub_zero, HahnSeries.coeff_eq_zero_of_lt_order ((not_le.1 h).trans_le (hm (i, j)))]
  have hact : ∀ K, (vacuumRep hN K).toLieHom (loop _ _ (∑ n ∈ Finset.Ico m 0,
      HahnSeries.single n (1 : ℂ) ⊗ₜ y n)) = matrixAction (vacuumRep hN K) Y := fun K => by
    rw [← Finset.sum_congr rfl fun n _ => matrixLoop_map (HahnSeries.single n (1 : ℂ)) (y n),
      ← map_sum]
    rfl
  obtain ⟨u, hu⟩ := exists_hasVelocity (hN := hN) (Finset.Ico m 0) y
  have happ : ∀ t : ℝ, wordAt ((w.map fun f => (f.1, f.2.1, fun _ : ℝ => f.2.2)) ++ u) t =
      w ++ wordAt u t := fun t => by simp [wordAt, Function.comp_def]
  refine ⟨(w.map fun f => (f.1, f.2.1, fun _ => f.2.2)) ++ u, fun f hf => ?_, fun s hs => ?_,
    fun K => ?_, fun K => ⟨K * conjugationResidue W Z, fun φ => ?_⟩, Y,
    fun s => ∑ n ∈ Finset.Ico m 0, s ^ n • (y n).1, fun i j => ?_, hY, fun s hs i j => ?_⟩
  · rcases List.mem_append.1 hf with hf | hf
    · obtain ⟨f', -, rfl⟩ := List.mem_map.1 hf
      exact ⟨f'.2.2, 0, fun t => by simp⟩
    · exact hu.exists_affine f hf
  · rw [happ, loopMatrix_append, hu.loopMatrix_zero s hs, mul_one]
  · rw [happ, loopOrbitVector_append, hu.wordFlow_zero, loopOrbitVector_eq]
    rfl
  · have h1 := hu.hasDerivAt_wordFlow K
      (φ ∘ₗ (seriesOperator hN K (w.map monomialFactor)).toLinearMap)
      (slHighestVector hN (vacuumWeight hN K))
    have h2 := (isLoopOperator_seriesOperator hN K (w.map monomialFactor)).apply_eq hZ
      (slHighestVector hN (vacuumWeight hN K))
    have h3 := matrixAction_slHighestVector hN K hY
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at h3
    rw [hWZ, h3, ← loopOrbitVector_eq] at h2
    simp only [happ, loopOrbitVector_append]
    refine h1.congr_deriv ?_
    rw [hact, LinearMap.comp_apply, LinearEquiv.coe_coe, h2, map_add, map_smul, smul_eq_mul]
  · rw [hYe]
    refine (LaurentSeries.isExpansionAtZero_sum_smul _ _ _ (fun n s => s ^ n) fun n _ => by
      simpa using LaurentSeries.isExpansionAtZero_monomial n 1).of_eventuallyEq
        (.of_forall fun s => ?_)
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_comm]
    rfl
  · simp only [happ, loopMatrix_append, Matrix.mul_apply]
    exact HasDerivAt.fun_sum fun l _ => (hu.hasDerivAt_loopMatrix s hs l j).const_mul _

end LaszloVacuum

end
