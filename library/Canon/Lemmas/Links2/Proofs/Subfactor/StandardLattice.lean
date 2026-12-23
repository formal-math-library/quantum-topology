import Canon.Bridge.Proofs.Subfactor.Lattice
import Canon.LambdaLattice.Standard

/-!
# Standard λ-lattices: the two definitions agree

A standard λ-lattice is defined twice: officially, as `StandardLambdaLattice`, with its conditional
expectations as data, and in the proofs, as `Canon.Subfactor.StandardLambdaLattice`, with the trace
alone. `LambdaLattice.toOther` forgets the expectations; every standard λ-lattice in the second
sense comes from exactly one in the first.

## Main results

* `ofOther`: the lattice with its conditional expectations.
* `existsUnique_toOther_eq`: it is the only one.
-/

open Module

open scoped ComplexOrder

namespace Published2.Links.Subfactor.StandardLattice

/-- For a faithful positive functional `tr` and a finite-dimensional subalgebra `S` there is a
linear map onto `S` that keeps the values of `tr` against `S`. -/
theorem exists_expectation {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
    {tr : 𝔄 →ₗ[ℂ] ℂ} (htr : ∀ x, x ≠ 0 → 0 < tr (star x * x)) (S : StarSubalgebra ℂ 𝔄)
    [FiniteDimensional ℂ S] :
    ∃ E : 𝔄 →ₗ[ℂ] 𝔄, ∀ x, Canon.Subfactor.IsTraceExpectation tr S x (E x) := by
  let P : Submodule ℂ 𝔄 := S.toSubalgebra.toSubmodule
  have : FiniteDimensional ℂ P := ‹FiniteDimensional ℂ S›
  let b : 𝔄 →ₗ[ℂ] Dual ℂ P := P.dualRestrict ∘ₗ ((LinearMap.mul ℂ 𝔄).compr₂ tr).flip
  have hb (x : 𝔄) (z : P) : b x z = tr (z * x) := rfl
  have hinj : Function.Injective (b ∘ₗ P.subtype) := by
    refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
    by_contra h
    have h0 := htr y fun h' => h (Subtype.ext h')
    have h1 := hb y ⟨star y, star_mem (s := S) y.2⟩
    rw [show b y = 0 from hy] at h1
    exact h0.ne h1
  let e := LinearMap.linearEquivOfInjective (b ∘ₗ P.subtype) hinj Subspace.dual_finrank_eq.symm
  refine ⟨P.subtype ∘ₗ e.symm.toLinearMap ∘ₗ b, fun x => ⟨(e.symm (b x)).2, fun z hz => ?_⟩⟩
  exact congrArg (fun f => f ⟨z, hz⟩) (e.apply_symm_apply (b x))

variable (L : Canon.Subfactor.StandardLambdaLattice)

/-- The conditional expectation onto the algebra `A i j`. -/
noncomputable def cond (i j : ℕ) : L.Alg →ₗ[ℂ] L.Alg :=
  have := L.finiteDimensional i j
  (exists_expectation L.tr_star_mul_self_pos (L.alg i j)).choose

/-- The value of `cond` is a conditional expectation for the trace. -/
theorem isTraceExpectation_cond (i j : ℕ) (x : L.Alg) :
    Canon.Subfactor.IsTraceExpectation L.tr (L.alg i j) x (cond L i j x) :=
  have := L.finiteDimensional i j
  (exists_expectation L.tr_star_mul_self_pos (L.alg i j)).choose_spec x

variable {L}

/-- An element with the property of the expectation is the expectation. -/
theorem cond_eq {i j : ℕ} {x y : L.Alg}
    (h : Canon.Subfactor.IsTraceExpectation L.tr (L.alg i j) x y) : cond L i j x = y := by
  have h' := isTraceExpectation_cond L i j x
  by_contra hne
  have h0 := L.tr_star_mul_self_pos _ (sub_ne_zero.2 hne)
  have hm : star (cond L i j x - y) ∈ L.alg i j := star_mem (sub_mem h'.1 h.1)
  rw [mul_sub, map_sub, h'.2 _ hm, h.2 _ hm, sub_self] at h0
  exact h0.false

/-- The conditional expectation onto `A i j` fixes the elements of `A i j`. -/
theorem cond_of_mem {i j : ℕ} {x : L.Alg} (hx : x ∈ L.alg i j) : cond L i j x = x :=
  cond_eq ⟨hx, fun _ _ => rfl⟩

/-- If the expectation onto `A i j` lies in a smaller algebra, it is the expectation onto that. -/
theorem cond_eq_cond {i j k l : ℕ} (h : L.alg k l ≤ L.alg i j) {x : L.Alg}
    (hx : cond L i j x ∈ L.alg k l) : cond L k l x = cond L i j x :=
  cond_eq ⟨hx, fun z hz => (isTraceExpectation_cond L i j x).2 z (h hz)⟩

/-- The squares commute for all indices: the expectation onto `A i j` takes `A k l` into `A k j`. -/
theorem cond_mem {i j k l : ℕ} (hik : i ≤ k) (hjl : j ≤ l) {x : L.Alg} (hx : x ∈ L.alg k l) :
    cond L i j x ∈ L.alg k j := by
  induction k, hik using Nat.le_induction with
  | base => exact (isTraceExpectation_cond L i j x).1
  | succ k hik ih =>
    rw [← cond_eq_cond (L.alg_mono k j i j hik le_rfl)
      (ih (L.alg_mono _ _ k l k.le_succ le_rfl hx))]
    clear ih
    induction l, hjl using Nat.le_induction generalizing x with
    | base => rwa [cond_of_mem (L.alg_mono _ _ k j k.le_succ le_rfl hx)]
    | succ l hjl ih =>
      rcases le_or_gt l k with hlk | hkl
      · have h := (isTraceExpectation_cond L k j x).1
        rw [L.alg_eq_bot k j (hjl.trans hlk)] at h
        exact bot_le (a := L.alg (k + 1) j) h
      · have h := isTraceExpectation_cond L (k + 1) l x
        have h' : cond L k l x = cond L (k + 1) l x := cond_eq (L.commutingSquare k l hkl x hx _ h)
        have h2 := ih h.1
        rwa [← h', cond_eq (i := k) (j := j) (x := cond L k l x) (y := cond L k j x)
          ⟨(isTraceExpectation_cond L k j x).1, fun z hz => ?_⟩] at h2
        rw [(isTraceExpectation_cond L k j x).2 z hz,
          (isTraceExpectation_cond L k l x).2 z (L.alg_mono k j k l le_rfl hjl hz)]

variable (L)

/-- The square of the modulus is `λ`. -/
theorem inv_modulus_sq : (((√L.lam)⁻¹ : ℝ) : ℂ)⁻¹ ^ 2 = L.lam := by
  rw [Complex.ofReal_inv, inv_inv, ← Complex.ofReal_pow, Real.sq_sqrt L.lam_pos.le]

/-- The lattice with its conditional expectations as data. -/
noncomputable def ofOther : StandardLambdaLattice L.Alg where
  alg := L.alg
  tr := L.tr
  cond := cond L
  e
    | 0 => 0
    | n + 1 => L.proj n
  modulus := (√L.lam)⁻¹
  alg_eq_bot := L.alg_eq_bot
  alg_mono := L.alg_mono
  alg_finite := L.finiteDimensional
  exists_mem_alg := L.exhaustive
  tr_one := L.tr_one
  tr_mul_comm := L.tr_mul_comm
  tr_star_mul_self_pos x hx := by
    obtain ⟨h, h'⟩ := Complex.pos_iff.1 (L.tr_star_mul_self_pos x hx)
    exact ⟨_, h, Complex.ext rfl h'.symm⟩
  cond_mem i j x := (isTraceExpectation_cond L i j x).1
  tr_cond_mul i j x y hy := by
    rw [L.tr_mul_comm, (isTraceExpectation_cond L i j x).2 y hy, L.tr_mul_comm]
  cond_cond i j k l hik _ hjl x := by
    have h := isTraceExpectation_cond L k l x
    refine (cond_eq ⟨cond_mem hik hjl h.1, fun z hz => ?_⟩).symm
    rw [(isTraceExpectation_cond L i j _).2 z (L.alg_mono k j i j hik le_rfl hz),
      h.2 z (L.alg_mono k j k l le_rfl hjl hz)]
  e_zero := rfl
  e_mem
    | n + 1, _ => L.proj_mem n
  e_isStarProjection
    | n + 1, _ => L.isStarProjection_proj n
  e_mul_comm
    | m + 1, n + 1, _, h => L.proj_commute m n (by omega)
  modulus_pos := inv_pos.2 (Real.sqrt_pos.2 L.lam_pos)
  e_mul_e_succ_mul_e
    | n + 1, _ => inv_modulus_sq L ▸ L.proj_mul_proj_succ_mul_proj n
  e_succ_mul_e_mul_e_succ
    | n + 1, _ => inv_modulus_sq L ▸ L.proj_succ_mul_proj_mul_proj_succ n
  e_mul_mul_e
    | i, n + 1, h, x, hx =>
      L.proj_mul_mul_proj_right i n (by omega) x hx _ (isTraceExpectation_cond L i n x)
  e_mul_mul_e'
    | n + 1, j, _, h, x, hx =>
      L.proj_mul_mul_proj_left n j h x hx _ (isTraceExpectation_cond L (n + 2) j x)
  finrank_alg_succ i j _ := (L.finrank_shift i j).symm
  finrank_alg_mul_e
    | i, n + 1, h => L.finrank_mul_proj i n (by omega)
  cond_e
    | i, n + 1, _ => cond_eq ⟨(L.alg i (n + 1)).smul_mem (one_mem _) _, fun z hz => by
        rw [inv_modulus_sq, mul_smul_comm, mul_one, map_smul, smul_eq_mul,
          L.tr_mul_proj_right n z (L.alg_mono _ _ _ _ i.zero_le le_rfl hz)]⟩
  cond_e'
    | n + 1, k, _, _ => cond_eq ⟨(L.alg (n + 1) k).smul_mem (one_mem _) _, fun z hz => by
        rw [inv_modulus_sq, mul_smul_comm, mul_one, map_smul, smul_eq_mul,
          L.tr_mul_proj_left n k z hz]⟩
  isStandard i j k l hjk _ _ := L.commute i j k l hjk

/-- Forgetting the expectations gives the lattice back. -/
theorem toOther_ofOther :
    (ofOther L).toLambdaLattice.toOther (ofOther L).isStandard = L := by
  have h : ((√L.lam)⁻¹)⁻¹ ^ 2 = L.lam := by rw [inv_inv, Real.sq_sqrt L.lam_pos.le]
  obtain ⟨A, alg, tr, proj, lam, _⟩ := L
  simp only [LambdaLattice.toOther, ofOther]
  congr 1

/-- **Every standard λ-lattice in the sense without expectations comes from exactly one with
expectations.** -/
theorem existsUnique_toOther_eq :
    ∃! A : StandardLambdaLattice L.Alg, A.toLambdaLattice.toOther A.isStandard = L := by
  refine ⟨ofOther L, toOther_ofOther L, fun A hA => ?_⟩
  have h := hA.trans (toOther_ofOther L).symm
  injection h with _ _ _ _ halg _ he
  have hL : A.toLambdaLattice = (ofOther L).toLambdaLattice := by
    refine LambdaLattice.eq_of_alg_eq_of_e_eq (fun i j => congrFun (congrFun halg i) j) fun
      | 0 => A.e_zero.trans (ofOther L).e_zero.symm
      | n + 1 => congrFun he n
  cases A
  cases hL
  rfl

end Published2.Links.Subfactor.StandardLattice
