import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.PositivePart.Basis
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Reflect
import Canon.Lemmas.FurtherTheorems.PointedHopf.CentreCoproduct

/-!
# The coproduct of the powers of the root vectors

Skew primitive elements of a bialgebra that satisfy the relations of a positive part at a root of
unity give a linear map from the quantum group to the bialgebra, up to a twist by a bicharacter.
It respects the coproducts, so the coproduct of a power of a root vector that is normal is made of
products of such powers.

## Main definitions

* `PositiveFamily`: the skew primitive elements.
* `PositiveFamily.spec`: the map from the quantum group.
* `PositiveFamily.power`, `PositiveFamily.powerMonomial`: the powers and their ordered monomials.

## Main statements

* `PositiveFamily.comul_eval`: the map respects the coproducts.
* `PositiveFamily.comul_power_sub_mem`: the coproduct of a power.
-/

noncomputable section

open GarsideBaxter.FiniteGeneration.Pointed QuantumGroup
open QuantumGroup.Uq.deConciniKacSpecialization (E K)
open scoped TensorProduct

namespace FurtherTheorems.PointedHopf

section Bichar

variable {k ι : Type*} [Field k] [Fintype ι] [DecidableEq ι] (q : ι → ι → k)

/-- The bicharacter at a simple degree on the right. -/
theorem bichar_single_right (v : ι → ℤ) (j : ι) :
    bichar q v (Pi.single j 1) = ∏ i, q i j ^ v i :=
  Finset.prod_congr rfl fun i _ => (Finset.prod_eq_single j
    (fun b _ hb => by rw [Pi.single_eq_of_ne hb, mul_zero, zpow_zero]) (by simp)).trans
      (by rw [Pi.single_eq_same, mul_one])

/-- The bicharacter at a simple degree on the left. -/
theorem bichar_single_left (i : ι) (v : ι → ℤ) :
    bichar q (Pi.single i 1) v = ∏ j, q i j ^ v j :=
  (Finset.prod_eq_single i (fun a _ ha => Finset.prod_eq_one fun b _ => by
    rw [Pi.single_eq_of_ne ha, zero_mul, zpow_zero]) (by simp)).trans
      (Finset.prod_congr rfl fun j _ => by rw [Pi.single_eq_same, one_mul])

omit [DecidableEq ι] in
/-- The bicharacter at degree zero. -/
theorem bichar_zero_left (v : ι → ℤ) : bichar q 0 v = 1 := by
  simp [bichar]

end Bichar

/-- The quantum group of a positive datum. -/
abbrev Quantum {k ι : Type*} [Field k] [Fintype ι] [DecidableEq ι] (P : PositiveDatum k ι) :
    Type _ :=
  Uq.deConciniKacSpecialization k P.C P.ζ

/-- Skew primitive elements of a bialgebra with the relations of a positive part. -/
structure PositiveFamily {k ι : Type*} [Field k] [Fintype ι] [DecidableEq ι] (P : PositiveDatum k ι)
    (A Γ : Type*) [Ring A] [Bialgebra k A] [CommGroup Γ] extends Datum k Γ ι where
  /-- The group-like elements. -/
  group : Γ →* A
  /-- They are group-like. -/
  isGroupLikeElem : ∀ a, IsGroupLikeElem k (group a)
  /-- The skew primitive elements. -/
  x : ι → A
  /-- Their coproduct. -/
  comul_x : ∀ i, Coalgebra.comul (x i) = x i ⊗ₜ[k] 1 + group (g i) ⊗ₜ x i
  /-- The action of the group. -/
  group_mul_x : ∀ a i, group a * x i = (χ i a : k) • (x i * group a)
  /-- The braiding. -/
  q_eq : ∀ i j, toDatum.braiding i j = P.q i j
  /-- The Serre relations. -/
  serre : ∀ i j, i ≠ j → FreeAlgebra.lift k x (adString P.q i j (P.C.serreExp i j)) = 0

namespace PositiveFamily

variable {k ι Γ A : Type*} [Field k] [Fintype ι] [DecidableEq ι] {P : PositiveDatum k ι} [Ring A]
  [Bialgebra k A] [CommGroup Γ] (F : PositiveFamily P A Γ)

/-- The group-like element of a degree. -/
def torus (v : ι → ℤ) : A :=
  F.group (∏ i, F.g i ^ v i)

/-- The group-like elements multiply as the degrees add. -/
theorem torus_add (u v : ι → ℤ) : F.torus (u + v) = F.torus u * F.torus v := by
  rw [torus, torus, torus, ← map_mul, ← Finset.prod_mul_distrib]
  exact congrArg F.group (Finset.prod_congr rfl fun i _ => zpow_add _ _ _)

/-- The group-like element of degree zero. -/
theorem torus_zero : F.torus 0 = 1 := by
  simp [torus]

/-- The group-like element of a simple degree. -/
theorem torus_single (i : ι) : F.torus (Pi.single i 1) = F.group (F.g i) := by
  refine congrArg F.group ((Finset.prod_eq_single i (fun j _ hj => ?_) (by simp)).trans ?_)
  · rw [Pi.single_eq_of_ne hj, zpow_zero]
  · rw [Pi.single_eq_same, zpow_one]

/-- A group-like element moved past a skew primitive one. -/
theorem torus_mul_x (v : ι → ℤ) (j : ι) :
    F.torus v * F.x j = bichar P.q v (Pi.single j 1) • (F.x j * F.torus v) := by
  rw [torus, F.group_mul_x, bichar_single_right, map_prod, Units.coe_prod]
  refine congrArg (· • _) (Finset.prod_congr rfl fun i _ => ?_)
  rw [map_zpow, Units.val_zpow_eq_zpow_val, ← F.q_eq]
  rfl

/-- The evaluation of a twisted polynomial. -/
def eval : FreeAlgebra k ι →ₗ[k] A :=
  (FreeAlgebra.lift k F.x).toLinearMap ∘ₗ twist P.gamma

/-- The evaluation of one. -/
theorem eval_one : F.eval 1 = 1 := by
  simp [eval]

/-- It depends only on the value in the quantum group. -/
theorem eval_eq_zero {u : FreeAlgebra k ι} (hu : toSpec P.C P.ζ u = 0) : F.eval u = 0 :=
  eq_zero_of_serreMk_eq_zero (FreeAlgebra.lift k F.x).toLinearMap
    (fun u v i j hij => by simp [F.serre i j hij]) (P.proj_twist_eq_zero_iff.2 hu)

/-- The evaluation of a product with a generator. -/
theorem eval_ι_mul (i : ι) {f : ι → ℤ} {u : FreeAlgebra k ι} (hu : u ∈ freePiece k f) :
    F.eval (FreeAlgebra.ι k i * u) =
      bichar P.gamma (Pi.single i 1) f • (F.x i * F.eval u) := by
  rw [eval, LinearMap.comp_apply, LinearMap.comp_apply, twist_ι_mul,
    scaleHom_of_mem _ (twist_mem_freePiece hu), mul_smul_comm, map_smul, bichar_single_left,
    AlgHom.toLinearMap_apply, map_mul, FreeAlgebra.lift_ι_apply]
  rfl

/-- The scaling by the bicharacter of a degree. -/
def degreeScale (P : PositiveDatum k ι) (v : ι → ℤ) (j : ι) : k :=
  ∏ i, P.gamma i j ^ v i

/-- It multiplies homogeneous elements by the bicharacter. -/
theorem scaleHom_degreeScale (v : ι → ℤ) {f : ι → ℤ} {u : FreeAlgebra k ι}
    (hu : u ∈ freePiece k f) :
    scaleHom (degreeScale P v) u = bichar P.gamma v f • u := by
  rw [scaleHom_of_mem _ hu, bichar, Finset.prod_comm]
  refine congrArg (· • _) (Finset.prod_congr rfl fun j _ => ?_)
  simp only [degreeScale, ← Finset.prod_zpow, zpow_mul]

/-- The map of the quantum group that evaluates twisted polynomials. -/
def spec : Quantum P →ₗ[k] A :=
  (Uq.exists_basis_specMonomial P.finite P.isGoodValue P.longest).choose.constr k fun p =>
    if p.1 = 0 then F.torus p.2.1 * F.eval (scaleHom (degreeScale P p.2.1) (P.baseMonomial p.2.2))
    else 0

/-- The map on a product of a torus element and a polynomial. -/
theorem spec_K_mul_toSpec (ν : ι →₀ ℤ) {f : ι → ℤ} {u : FreeAlgebra k ι} (hu : u ∈ freePiece k f) :
    F.spec (K k P.C P.ζ ν * toSpec P.C P.ζ u) =
      bichar P.gamma ν f • (F.torus ν * F.eval u) := by
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1
    (toSpec_mem_span P.finite P.isGoodValue P.longest u)
  have h0 : toSpec P.C P.ζ (u - c.sum fun e a => a • P.baseMonomial e) = 0 := by
    rw [map_sub, map_finsuppSum, sub_eq_zero, ← hc]
    exact Finsupp.sum_congr fun e _ => by rw [map_smul, P.toSpec_baseMonomial]
  have h1 : F.eval (scaleHom (degreeScale P ν)
      (u - c.sum fun e a => a • P.baseMonomial e)) = 0 := by
    refine F.eval_eq_zero ?_
    rw [toSpec_eq_zero_iff P.finite P.one_lt P.odd P.coprime P.primitive P.isolated] at h0 ⊢
    exact serreMk_scaleHom_eq_zero _ h0
  rw [map_sub, map_sub, sub_eq_zero, scaleHom_degreeScale _ hu, map_smul] at h1
  rw [← mul_smul_comm, h1, ← hc, Finsupp.mul_sum, map_finsuppSum, map_finsuppSum, map_finsuppSum,
    Finsupp.mul_sum]
  refine Finsupp.sum_congr fun e _ => ?_
  have hb := (Uq.exists_basis_specMonomial P.finite P.isGoodValue P.longest).choose_spec
  rw [mul_smul_comm, K_mul_specMonomial_pos P.finite P.isGoodValue P.longest, add_zero, map_smul,
    map_smul, map_smul, mul_smul_comm, spec, ← congrFun hb, Module.Basis.constr_basis, if_pos rfl]

/-- The map on a polynomial. -/
theorem spec_toSpec (u : FreeAlgebra k ι) : F.spec (toSpec P.C P.ζ u) = F.eval u := by
  refine (iSup_le fun v u hu => ?_ : ⨆ v, freePiece k v ≤
    LinearMap.eqLocus (F.spec ∘ₗ (toSpec P.C P.ζ).toLinearMap) F.eval)
      (iSup_freePiece (k := k) (ι := ι) ▸ Submodule.mem_top (x := u))
  have h := F.spec_K_mul_toSpec 0 hu
  rw [spec_K_zero, one_mul, Finsupp.coe_zero, F.torus_zero, one_mul, bichar_zero_left,
    one_smul] at h
  exact h

/-- The commutation of a torus element with a generator is the bicharacter of the braiding. -/
theorem zpow_neg_pairing_mul_bichar (i : ι) (d : ι →₀ ℤ) :
    ((P.ζ ^ (-(RootDatum.rootLattice P.C).pairing i d) : kˣ) : k) *
      bichar (baseBraiding P.C P.ζ) d (Pi.single i 1) = 1 := by
  induction d using Finsupp.induction_linear with
  | zero => simp [bichar_zero_left]
  | add d d' h h' =>
    rw [map_add, neg_add, zpow_add, Units.val_mul, Finsupp.coe_add,
      bichar_add_left baseBraiding_ne_zero, mul_mul_mul_comm, h, h', one_mul]
  | single a n =>
    rw [bichar_single_right, Finset.prod_eq_single a (fun b _ hb => by simp [hb]) (by simp),
      Finsupp.single_eq_same, Uq.rootLattice_pairing_single, baseBraiding,
      ← Units.val_zpow_eq_zpow_val, ← Units.val_mul, ← zpow_mul, ← zpow_add, mul_comm n,
      neg_add_cancel, zpow_zero, Units.val_one]

/-- The flipped coproduct of the quantum group. -/
def specComul (P : PositiveDatum k ι) : Quantum P →ₐ[k] Quantum P ⊗[k] Quantum P :=
  (Algebra.TensorProduct.comm k _ _).toAlgHom.comp (Uq.comulSpec P.finite P.isGoodValue)

/-- The pairs of a tensor over the quantum group and its evaluation, of a given degree. -/
def pairs (v : ι → ℤ) : Submodule k ((Quantum P ⊗[k] Quantum P) × (A ⊗[k] A)) :=
  Submodule.span k {X | ∃ (d : ι →₀ ℤ) (f : ι → ℤ) (a b : FreeAlgebra k ι), ⇑d + f = v ∧
    a ∈ freePiece k f ∧ b ∈ freePiece k (⇑d) ∧
    X = ((K k P.C P.ζ d * toSpec P.C P.ζ a) ⊗ₜ toSpec P.C P.ζ b,
      bichar P.gamma d f • ((F.torus d * F.eval a) ⊗ₜ F.eval b))}

/-- A generator of the pairs. -/
theorem tmul_mem_pairs {d : ι →₀ ℤ} {f v : ι → ℤ} {a b : FreeAlgebra k ι} (h : ⇑d + f = v)
    (ha : a ∈ freePiece k f) (hb : b ∈ freePiece k (⇑d)) :
    ((K k P.C P.ζ d * toSpec P.C P.ζ a) ⊗ₜ[k] toSpec P.C P.ζ b,
      bichar P.gamma d f • ((F.torus d * F.eval a) ⊗ₜ[k] F.eval b)) ∈ F.pairs v :=
  Submodule.subset_span ⟨d, f, a, b, h, ha, hb, rfl⟩

/-- The second member is the evaluation of the first. -/
theorem snd_eq_of_mem_pairs {v : ι → ℤ} {X : (Quantum P ⊗[k] Quantum P) × (A ⊗[k] A)}
    (hX : X ∈ F.pairs v) : TensorProduct.map F.spec F.spec X.1 = X.2 := by
  refine (Submodule.span_le (p := LinearMap.eqLocus (TensorProduct.map F.spec F.spec ∘ₗ
    LinearMap.fst k _ _) (LinearMap.snd k _ _))).2 ?_ hX
  rintro _ ⟨d, f, a, b, -, ha, -, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_eqLocus, LinearMap.comp_apply, LinearMap.fst_apply,
    LinearMap.snd_apply, TensorProduct.map_tmul, F.spec_K_mul_toSpec d ha, F.spec_toSpec,
    TensorProduct.smul_tmul']

/-- The coproducts of a generator raise the degree. -/
theorem comul_mul_mem_pairs (i : ι) {v : ι → ℤ} {X : (Quantum P ⊗[k] Quantum P) × (A ⊗[k] A)}
    (hX : X ∈ F.pairs v) : (specComul P (E k P.C P.ζ i) * X.1,
      bichar P.gamma (Pi.single i 1) v • (Coalgebra.comul (F.x i) * X.2)) ∈
        F.pairs (Pi.single i 1 + v) := by
  refine (Submodule.span_le (p := (F.pairs (Pi.single i 1 + v)).comap (LinearMap.prodMap
    (LinearMap.mulLeft k (specComul P (E k P.C P.ζ i)))
    (bichar P.gamma (Pi.single i 1) v • LinearMap.mulLeft k (Coalgebra.comul (F.x i)))))).2 ?_ hX
  rintro _ ⟨d, f, a, b, rfl, ha, hb, rfl⟩
  have hd : ⇑(Finsupp.single i (1 : ℤ) + d) = Pi.single i 1 + ⇑d := by
    rw [Finsupp.coe_add, Finsupp.single_eq_pi_single]
  have h1 := F.tmul_mem_pairs (d := Finsupp.single i 1 + d) (hd ▸ add_assoc _ _ f) ha
    (hd ▸ mul_mem_freePiece (ι_mem_freePiece i) hb)
  rw [hd] at h1
  have h2 := F.tmul_mem_pairs (add_left_comm _ _ _) (mul_mem_freePiece (ι_mem_freePiece i) ha) hb
  have hs : ((P.ζ ^ (-(RootDatum.rootLattice P.C).pairing i d) : kˣ) : k) *
      bichar (baseBraiding P.C P.ζ) d (Pi.single i 1) = 1 := zpow_neg_pairing_mul_bichar i d
  have hsym : bichar P.q d (Pi.single i 1) * bichar P.gamma d (Pi.single i 1) =
      bichar (baseBraiding P.C P.ζ) d (Pi.single i 1) * bichar P.gamma (Pi.single i 1) d := by
    simp only [bichar_single_right, bichar_single_left, ← Finset.prod_mul_distrib, ← mul_zpow,
      P.q_mul_gamma]
  set s := ((P.ζ ^ (-(RootDatum.rootLattice P.C).pairing i d) : kˣ) : k)
  have e1 : specComul P (E k P.C P.ζ i) * ((K k P.C P.ζ d * toSpec P.C P.ζ a) ⊗ₜ toSpec P.C P.ζ b) =
      (K k P.C P.ζ (Finsupp.single i 1 + d) * toSpec P.C P.ζ a) ⊗ₜ
          toSpec P.C P.ζ (FreeAlgebra.ι k i * b) +
        s • ((K k P.C P.ζ d * toSpec P.C P.ζ (FreeAlgebra.ι k i * a)) ⊗ₜ toSpec P.C P.ζ b) := by
    have h : specComul P (E k P.C P.ζ i) =
        K k P.C P.ζ (Finsupp.single i 1) ⊗ₜ E k P.C P.ζ i + E k P.C P.ζ i ⊗ₜ 1 := by
      rw [specComul, AlgHom.comp_apply, Uq.comulSpec_E, LatticeDatum.rootLattice_root, map_add]
      rfl
    rw [h, add_mul, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul, ← mul_assoc, spec_K_mul_K, ← mul_assoc, E_mul_spec_K, smul_mul_assoc, map_mul,
      map_mul, toSpec_ι, TensorProduct.smul_tmul', mul_assoc]
  have e2 : bichar P.gamma (Pi.single i 1) (⇑d + f) • (Coalgebra.comul (F.x i) *
        (bichar P.gamma d f • ((F.torus d * F.eval a) ⊗ₜ[k] F.eval b))) =
      bichar P.gamma (Pi.single i 1 + ⇑d) f •
          ((F.torus (Pi.single i 1 + ⇑d) * F.eval a) ⊗ₜ F.eval (FreeAlgebra.ι k i * b)) +
        s • (bichar P.gamma d (Pi.single i 1 + f) •
          ((F.torus d * F.eval (FreeAlgebra.ι k i * a)) ⊗ₜ F.eval b)) := by
    have hγ := P.gamma_ne_zero
    rw [F.comul_x, F.torus_add, F.torus_single, F.eval_ι_mul i hb, F.eval_ι_mul i ha,
      mul_smul_comm _ (F.torus d), ← mul_assoc (F.torus d), F.torus_mul_x, mul_smul_comm,
      add_mul, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    simp only [smul_mul_assoc, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul,
      smul_add, mul_assoc, bichar_add_left hγ, bichar_add_right hγ]
    rw [add_comm]
    refine congrArg₂ _ (congrArg (· • _) ?_) (congrArg (· • _) ?_)
    · ring
    · linear_combination (-(bichar P.gamma (Pi.single i 1) f * bichar P.gamma d f)) *
        (s * hsym + bichar P.gamma (Pi.single i 1) d * hs)
  exact (congrArg (· ∈ F.pairs _) (Prod.ext e1 e2)).mpr (add_mem h1 (Submodule.smul_mem _ s h2))

/-- **The coproduct of an evaluation is that of the quantum group.** -/
theorem comul_eval (u : FreeAlgebra k ι) : Coalgebra.comul (F.eval u) =
    TensorProduct.map F.spec F.spec (specComul P (toSpec P.C P.ζ u)) := by
  have hword : ∀ L : List ι, (specComul P (toSpec P.C P.ζ (wordProd L)),
      Coalgebra.comul (F.eval (wordProd L))) ∈ F.pairs (wordDegree L) := fun L => by
    induction L with
    | nil =>
      have h := F.tmul_mem_pairs (d := 0) (add_zero _) one_mem_freePiece one_mem_freePiece
      rw [Finsupp.coe_zero, F.torus_zero, spec_K_zero, bichar_zero_left, one_smul, one_mul,
        one_mul, map_one, F.eval_one] at h
      rw [wordProd_nil, wordDegree_nil, map_one, map_one, F.eval_one, Bialgebra.comul_one]
      exact h
    | cons i L ih =>
      have h := F.comul_mul_mem_pairs i ih
      rw [← map_mul, ← toSpec_ι, ← map_mul, ← Bialgebra.comul_mul, ← map_smul,
        ← F.eval_ι_mul i (wordProd_mem_freePiece L)] at h
      rw [wordProd_cons, wordDegree_cons]
      exact h
  refine (iSup_le fun v => Submodule.span_le.2 ?_ : ⨆ v, freePiece k v ≤
    LinearMap.eqLocus (Coalgebra.comul ∘ₗ F.eval) (TensorProduct.map F.spec F.spec ∘ₗ
      (specComul P).toLinearMap ∘ₗ (toSpec P.C P.ζ).toLinearMap))
      (iSup_freePiece (k := k) (ι := ι) ▸ Submodule.mem_top (x := u))
  rintro _ ⟨L, -, rfl⟩
  exact (F.snd_eq_of_mem_pairs (hword L)).symm

variable (P) in
/-- The inclusion of the coordinates of the `l`-centre. -/
def centreHom : CentreRing k P.w →ₐ[k] Quantum P :=
  Uq.lCenterHom P.finite P.one_lt P.odd P.coprime P.primitive P.longest

/-- The monomials in the powers of the root vectors. -/
def powerMonomial (b : Fin P.w.length → ℕ) : A :=
  FreeAlgebra.lift k F.x (P.monomial (P.l • b))

/-- The map on a member of the `l`-centre. -/
theorem exists_spec_centreHom (μ : ι →₀ ℤ) (b : Fin P.w.length → ℕ) :
    ∃ c : k, F.spec (centreHom P (AddMonoidAlgebra.single (0, μ, b) 1)) =
      c • (F.torus (⇑(P.l • μ)) * F.powerMonomial b) := by
  obtain ⟨c, hc⟩ := P.exists_twist_baseMonomial (P.l • b)
  have h := F.spec_K_mul_toSpec (P.l • μ) (prod_ofFn_mem_freePiece fun r =>
    pow_mem_freePiece (P.baseRootVector_mem r) ((P.l • b) r))
  have e : centreHom P (AddMonoidAlgebra.single (0, μ, b) 1) =
      K k P.C P.ζ (P.l • μ) * toSpec P.C P.ζ (P.baseMonomial (P.l • b)) := by
    rw [centreHom, Uq.lCenterHom_apply, Uq.coe_lCenterEquiv_single, one_smul,
      P.toSpec_baseMonomial, K_mul_specMonomial_pos P.finite P.isGoodValue P.longest, add_zero,
      Prod.smul_mk, Prod.smul_mk, smul_zero]
  have h1 : F.eval (P.baseMonomial (P.l • b)) = (c : k) • F.powerMonomial b := by
    rw [eval, LinearMap.comp_apply, hc, map_smul]
    rfl
  change _ = _ • (_ * F.eval (P.baseMonomial (P.l • b))) at h
  rw [h1, mul_smul_comm, smul_smul] at h
  exact ⟨_, (congrArg F.spec e).trans h⟩

/-- The map on the torus multiples of positive members of the `l`-centre of one degree. -/
theorem spec_centreHom_mem (μ : ι →₀ ℤ) {δ : ι →₀ ℤ} {b : CentreRing k P.w}
    (hb : b ∈ Uq.posDegree k P.C P.w δ) :
    F.spec (centreHom P (AddMonoidAlgebra.single (0, μ, 0) 1 * b)) ∈ Submodule.span k
      {y | ∃ c, Uq.posWeight P.C P.w c = δ ∧ y = F.torus (⇑(P.l • μ)) * F.powerMonomial c} := by
  refine (Submodule.span_le (p := (Submodule.span k _).comap (F.spec ∘ₗ (centreHom P).toLinearMap ∘ₗ
    LinearMap.mulLeft k (AddMonoidAlgebra.single (0, μ, 0) 1)))).2 ?_ hb
  rintro _ ⟨c, rfl, rfl⟩
  obtain ⟨t, ht⟩ := F.exists_spec_centreHom μ c
  rw [SetLike.mem_coe, Submodule.mem_comap]
  change F.spec (centreHom P (_ * Uq.posMonomial k P.w c)) ∈ Submodule.span k _
  rw [Uq.single_torus_mul_posMonomial, ht]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl, rfl⟩)

/-- The span of the tensors of monomials in the powers, of a given degree. -/
def powerTensors (v : ι →₀ ℤ) : Submodule k (A ⊗[k] A) :=
  Submodule.span k {T | ∃ b c, Uq.posWeight P.C P.w b + Uq.posWeight P.C P.w c = v ∧
    T = (F.torus (⇑(P.l • Uq.posWeight P.C P.w b)) * F.powerMonomial c) ⊗ₜ F.powerMonomial b}

/-- The evaluation of the tensors over the `l`-centre. -/
theorem map_spec_mem_powerTensors {v : ι →₀ ℤ} {T : CentreRing k P.w ⊗[k] CentreRing k P.w}
    (hT : T ∈ tensorDegree k P.C P.w v) :
    TensorProduct.map F.spec F.spec (Algebra.TensorProduct.comm k _ _
      (Algebra.TensorProduct.map (centreHom P) (centreHom P) T)) ∈ F.powerTensors v := by
  refine (Submodule.span_le (p := (F.powerTensors v).comap (TensorProduct.map F.spec F.spec ∘ₗ
    (Algebra.TensorProduct.comm k _ _).toLinearMap ∘ₗ
      (Algebra.TensorProduct.map (centreHom P) (centreHom P)).toLinearMap))).2 ?_ hT
  rintro _ ⟨δ₁, δ₂, rfl, a, ha, b, hb, rfl⟩
  have h := Submodule.apply_mem_map₂ (TensorProduct.mk k A A) (F.spec_centreHom_mem δ₁ hb)
    (F.spec_centreHom_mem 0 ha)
  rw [Submodule.map₂_span_span, show (AddMonoidAlgebra.single (0, 0, 0) 1 : CentreRing k P.w) = 1
    from rfl, one_mul] at h
  refine (Submodule.span_mono ?_ : _ ≤ F.powerTensors (δ₁ + δ₂)) h
  rintro _ ⟨_, ⟨c, rfl, rfl⟩, _, ⟨b, rfl, rfl⟩, rfl⟩
  refine ⟨b, c, rfl, ?_⟩
  rw [smul_zero, Finsupp.coe_zero, F.torus_zero, one_mul]
  rfl

/-- The power of a root vector. -/
def power (r : Fin P.w.length) : A :=
  FreeAlgebra.lift k F.x (P.z r)

/-- The coproduct of a power of a root vector. -/
theorem comul_power_mem [CharZero k] (r : Fin P.w.length) :
    Coalgebra.comul (R := k) (F.power r) ∈ F.powerTensors (P.C.wordRoot P.w r) := by
  obtain ⟨T, hT, h⟩ := exists_comulSpec_rootCoordinate P.finite P.one_lt P.odd P.coprime P.primitive
    P.longest r
  obtain ⟨c, hc⟩ := exists_twist_pow P.gamma_ne_zero (P.baseRootVector_mem r) P.l
  have hz : F.eval (P.baseRootVector r ^ P.l) = (c : k) • F.power r := by
    rw [eval, LinearMap.comp_apply, hc, map_smul]
    rfl
  have hx : toSpec P.C P.ζ (P.baseRootVector r ^ P.l) =
      centreHom P (Uq.rootCoordinate k P.w (.inl r)) := by
    rw [map_pow, P.toSpec_baseRootVector]
    exact (Uq.coe_lCenterEquiv_pos P.finite P.one_lt P.odd P.coprime P.primitive P.longest r).symm
  have h1 := F.comul_eval (P.baseRootVector r ^ P.l)
  rw [hz, hx, map_smul] at h1
  refine (Submodule.smul_mem_iff _ (Units.ne_zero c)).1 (h1 ▸ ?_)
  have h2 : specComul P (centreHom P (Uq.rootCoordinate k P.w (.inl r))) =
      Algebra.TensorProduct.comm k _ _ (Algebra.TensorProduct.map (centreHom P) (centreHom P) T) :=
    congrArg (Algebra.TensorProduct.comm k _ _) h
  rw [h2]
  exact F.map_spec_mem_powerTensors hT

/-- The counit of a skew primitive element. -/
theorem counit_x (i : ι) : Coalgebra.counit (R := k) (F.x i) = 0 := by
  have h := congrArg (TensorProduct.lid k A) (Coalgebra.rTensor_counit_comul (R := k) (F.x i))
  rw [F.comul_x, map_add, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
    (F.isGroupLikeElem _).counit_eq_one, map_add, TensorProduct.lid_tmul, TensorProduct.lid_tmul,
    add_eq_right] at h
  simpa using congrArg (Coalgebra.counit (R := k)) h

/-- The counit of a monomial in the powers. -/
theorem counit_powerMonomial (b : Fin P.w.length → ℕ) :
    Coalgebra.counit (R := k) (F.powerMonomial b) = if b = 0 then 1 else 0 := by
  have h : (Bialgebra.counitAlgHom k A).comp (FreeAlgebra.lift k F.x) =
      (FreeAlgebra.algebraMapInv : FreeAlgebra k ι →ₐ[k] k) :=
    FreeAlgebra.hom_ext (funext fun i => by simp [FreeAlgebra.algebraMapInv, F.counit_x])
  refine (DFunLike.congr_fun h (P.monomial (P.l • b))).trans ?_
  split_ifs with hb
  · simp [hb, PositiveDatum.monomial]
  · refine algebraMapInv_eq_zero (fun h0 => hb (funext fun r => ?_)) (P.monomial_mem (P.l • b))
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (P.rootDegree_ne_zero r)
    have h1 := (Finset.sum_eq_zero_iff.1 (Int.natCast_eq_zero.1 (congrFun h0 i))) r
      (Finset.mem_univ r)
    rw [Pi.smul_apply, smul_eq_mul, mul_eq_zero, mul_eq_zero] at h1
    exact (h1.resolve_right hi).resolve_left (Nat.zero_lt_of_lt P.one_lt).ne'

/-- The monomial of the exponent zero. -/
theorem powerMonomial_zero : F.powerMonomial 0 = 1 := by
  simp [powerMonomial, PositiveDatum.monomial]

/-- The group-like elements of the degrees have counit one. -/
theorem counit_torus (v : ι → ℤ) : Coalgebra.counit (R := k) (F.torus v) = 1 :=
  (F.isGroupLikeElem _).counit_eq_one

/-- **The coproduct of a power of a root vector.** -/
theorem comul_power_sub_mem [CharZero k] (r : Fin P.w.length) :
    Coalgebra.comul (R := k) (F.power r) - F.power r ⊗ₜ[k] 1 -
        F.torus (⇑(P.l • P.C.wordRoot P.w r)) ⊗ₜ F.power r ∈
      Submodule.span k {T | ∃ b c, b ≠ 0 ∧ c ≠ 0 ∧
        Uq.posWeight P.C P.w b + Uq.posWeight P.C P.w c = P.C.wordRoot P.w r ∧
        T = (F.torus (⇑(P.l • Uq.posWeight P.C P.w b)) * F.powerMonomial c) ⊗ₜ
          F.powerMonomial b} := by
  let R : A ⊗[k] A →ₗ[k] A := (TensorProduct.rid k A).toLinearMap ∘ₗ
    (Coalgebra.counit (R := k) (A := A)).lTensor A
  let L : A ⊗[k] A →ₗ[k] A := (TensorProduct.lid k A).toLinearMap ∘ₗ
    (Coalgebra.counit (R := k) (A := A)).rTensor A
  let Φ : A ⊗[k] A →ₗ[k] A ⊗[k] A := LinearMap.id - (TensorProduct.mk k A A).flip 1 ∘ₗ R -
    TensorProduct.mk k A A (F.torus (⇑(P.l • P.C.wordRoot P.w r))) ∘ₗ L
  have hΦ : Φ (Coalgebra.comul (R := k) (F.power r)) = Coalgebra.comul (R := k) (F.power r) -
      F.power r ⊗ₜ[k] 1 - F.torus (⇑(P.l • P.C.wordRoot P.w r)) ⊗ₜ F.power r := by
    simp [Φ, R, L]
  rw [← hΦ]
  refine (Submodule.span_le (p := (Submodule.span k _).comap Φ)).2 ?_ (F.comul_power_mem r)
  rintro _ ⟨b, c, hbc, rfl⟩
  have h : Φ ((F.torus (⇑(P.l • Uq.posWeight P.C P.w b)) * F.powerMonomial c) ⊗ₜ
        F.powerMonomial b) =
      (F.torus (⇑(P.l • Uq.posWeight P.C P.w b)) * F.powerMonomial c) ⊗ₜ F.powerMonomial b -
        ((if b = 0 then (1 : k) else 0) • (F.torus (⇑(P.l • Uq.posWeight P.C P.w b)) *
          F.powerMonomial c)) ⊗ₜ 1 -
        F.torus (⇑(P.l • P.C.wordRoot P.w r)) ⊗ₜ
          ((if c = 0 then (1 : k) else 0) • F.powerMonomial b) := by
    simp [Φ, R, L, F.counit_torus, F.counit_powerMonomial]
  rw [SetLike.mem_coe, Submodule.mem_comap, h]
  by_cases hb : b = 0
  · have hc : c ≠ 0 := fun hc => P.C.wordRoot_ne_zero P.w r (by simpa [hb, hc] using hbc.symm)
    simp [hb, hc, F.torus_zero, F.powerMonomial_zero]
  · by_cases hc : c = 0
    · rw [hc, map_zero, add_zero] at hbc
      simp [hb, hc, hbc, F.powerMonomial_zero]
    · rw [if_neg hb, if_neg hc, zero_smul, zero_smul, TensorProduct.zero_tmul,
        TensorProduct.tmul_zero, sub_zero, sub_zero]
      exact Submodule.subset_span ⟨b, c, hb, hc, hbc, rfl⟩

end PositiveFamily

end FurtherTheorems.PointedHopf

end
