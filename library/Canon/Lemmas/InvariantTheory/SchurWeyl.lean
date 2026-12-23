import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RingTheory.SimpleModule.WedderburnArtin

/-!
# Schur–Weyl duality for tensor powers of `Kⁿ`

The tensor power of `Kⁿ` indexed by a finite type `ι` is the space of functions on `ι → Fin n`.
A matrix `g` acts by `tensorPower ι g`, a permutation `σ` of `ι` by `permMatrix σ`.

For a field `K` of characteristic zero:

* `InvariantTheory.mem_span_tensorPower`: a matrix that commutes with all permutations is a
  combination of tensor powers of invertible matrices;
* `InvariantTheory.exists_tensorPower_eigen_lift`: a vector which is an eigenvector of all tensor
  powers modulo a stable subspace can be moved along that subspace to such an eigenvector
  (complete reducibility), also componentwise on finitely many copies;
* `InvariantTheory.mem_span_permMatrix`: a matrix that commutes with all tensor powers of
  invertible matrices is a combination of permutations.
-/

namespace InvariantTheory

open Matrix

universe u v

variable {K : Type v} [Field K] {n : ℕ} {ι : Type u} [Fintype ι]

/-- The matrix of the tensor power of `g`, on functions on `ι → Fin n`. -/
def tensorPower (ι : Type u) [Fintype ι] {R : Type*} [CommRing R] (g : Matrix (Fin n) (Fin n) R) :
    Matrix (ι → Fin n) (ι → Fin n) R :=
  of fun i j => ∏ x, g (i x) (j x)

variable (K) in
/-- The matrix that permutes the tensor factors by `σ`: it sends `v` to `i ↦ v (i ∘ σ)`. -/
def permMatrix (σ : Equiv.Perm ι) : Matrix (ι → Fin n) (ι → Fin n) K :=
  of fun i j => if j = i ∘ σ then 1 else 0

variable [DecidableEq ι]

/-- A permutation of the tensor factors moves the coordinates of a vector. -/
theorem permMatrix_mulVec (σ : Equiv.Perm ι) (v : (ι → Fin n) → K) (i : ι → Fin n) :
    (permMatrix K σ *ᵥ v) i = v (i ∘ σ) := by
  simp [permMatrix, mulVec, dotProduct]

/-- Tensor powers are multiplicative. -/
theorem tensorPower_mul {R : Type*} [CommRing R] (g h : Matrix (Fin n) (Fin n) R) :
    tensorPower ι (g * h) = tensorPower ι g * tensorPower ι h := by
  ext i j
  simp only [tensorPower, of_apply, mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib]

omit [DecidableEq ι] in
/-- The tensor power of the identity is the identity. -/
theorem tensorPower_one {R : Type*} [CommRing R] :
    tensorPower ι (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  ext i j
  simp only [tensorPower, of_apply, one_apply, Fintype.prod_boole, funext_iff]

variable (K n ι) in
/-- Permutation of the tensor factors as a representation of the group of permutations. -/
def permRep : Representation K (Equiv.Perm ι) ((ι → Fin n) → K) where
  toFun σ := (permMatrix K σ).mulVecLin
  map_one' := by
    refine LinearMap.ext fun v => funext fun i => ?_
    simp [permMatrix_mulVec]
  map_mul' σ τ := by
    refine LinearMap.ext fun v => funext fun i => ?_
    simp [permMatrix_mulVec, Function.comp_assoc]

omit [DecidableEq ι] in
/-- Tensor powers commute with the permutations of the factors. -/
theorem tensorPower_apply_comp {R : Type*} [CommRing R] (g : Matrix (Fin n) (Fin n) R)
    (σ : Equiv.Perm ι) (i j : ι → Fin n) :
    tensorPower ι g (i ∘ σ) (j ∘ σ) = tensorPower ι g i j := by
  simp only [tensorPower, of_apply, Function.comp_apply]
  exact Equiv.prod_comp σ fun x => g (i x) (j x)

/-- The pairs of values of two index functions, counted with multiplicity. -/
noncomputable def pairCount (p : (ι → Fin n) × (ι → Fin n)) : Fin n × Fin n →₀ ℕ :=
  ∑ x, Finsupp.single (p.1 x, p.2 x) 1

omit [DecidableEq ι] in
/-- Two pairs of index functions with the same counts differ by a permutation of `ι`. -/
theorem exists_perm_of_pairCount_eq {p q : (ι → Fin n) × (ι → Fin n)}
    (h : pairCount p = pairCount q) :
    ∃ σ : Equiv.Perm ι, q.1 ∘ σ = p.1 ∧ q.2 ∘ σ = p.2 := by
  classical
  have hc : ∀ (r : (ι → Fin n) × (ι → Fin n)) y,
      pairCount r y = Fintype.card {x // (r.1 x, r.2 x) = y} := by
    intro r y
    rw [pairCount, Finsupp.finsetSum_apply, Fintype.card_subtype, Finset.card_filter]
    exact Finset.sum_congr rfl fun x _ => Finsupp.single_apply
  have he : ∀ y, {x // (p.1 x, p.2 x) = y} ≃ {x // (q.1 x, q.2 x) = y} := fun y =>
    Fintype.equivOfCardEq (by rw [← hc, ← hc, h])
  refine ⟨Equiv.ofFiberEquiv he, funext fun x => ?_, funext fun x => ?_⟩
  · exact congrArg Prod.fst
      (Equiv.ofFiberEquiv_map (g := fun x => (q.1 x, q.2 x)) he x :)
  · exact congrArg Prod.snd
      (Equiv.ofFiberEquiv_map (g := fun x => (q.1 x, q.2 x)) he x :)

variable [CharZero K]

/-- A matrix on the tensor power that commutes with all permutations of the factors is a linear
combination of tensor powers of invertible matrices. -/
theorem mem_span_tensorPower {M : Matrix (ι → Fin n) (ι → Fin n) K}
    (hM : ∀ (σ : Equiv.Perm ι) i j, M (i ∘ σ) (j ∘ σ) = M i j) :
    M ∈ Submodule.span K (tensorPower ι '' {g : Matrix (Fin n) (Fin n) K | g.det ≠ 0}) := by
  classical
  have : Infinite K := Infinite.of_injective Nat.cast Nat.cast_injective
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  intro φ hφ
  rw [Submodule.mem_dualAnnihilator] at hφ
  let c : (ι → Fin n) × (ι → Fin n) → K := fun p => φ (single p.1 p.2 1)
  have hφ' : ∀ N, φ N = ∑ p : (ι → Fin n) × (ι → Fin n), c p * N p.1 p.2 := by
    intro N
    conv_lhs => rw [matrix_eq_sum_single N]
    simp only [map_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_single, smul_eq_mul, mul_one]
  -- the polynomial `g ↦ φ (tensorPower g)`
  let q : MvPolynomial (Fin n × Fin n) K := ∑ p, MvPolynomial.monomial (pairCount p) (c p)
  have hq : q = 0 := by
    have hdet : (Matrix.mvPolynomialX (Fin n) (Fin n) K).det ≠ 0 :=
      Matrix.det_mvPolynomialX_ne_zero (Fin n) K
    refine (mul_eq_zero.1 (MvPolynomial.funext (p := q *
      (Matrix.mvPolynomialX (Fin n) (Fin n) K).det) (q := 0) fun x => ?_)).resolve_right hdet
    rw [map_mul, map_zero]
    by_cases hx : (of fun a b => x (a, b)).det = 0
    · refine mul_eq_zero_of_right _ ?_
      rw [RingHom.map_det]
      convert hx using 2
      ext a b
      simp
    · refine mul_eq_zero_of_left ?_ _
      rw [← hφ _ (Submodule.subset_span ⟨_, hx, rfl⟩), hφ']
      simp only [q, map_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [MvPolynomial.eval_monomial, Finsupp.prod_pow]
      congr 1
      simp only [pairCount, tensorPower, of_apply]
      rw [← Finset.prod_fiberwise (g := fun y => (p.1 y, p.2 y))]
      refine Finset.prod_congr rfl fun y _ => ?_
      have hconst : ∀ z ∈ Finset.univ.filter (fun z => (p.1 z, p.2 z) = y),
          x (p.1 z, p.2 z) = x y := fun z hz => congrArg x (Finset.mem_filter.1 hz).2
      rw [Finset.prod_congr rfl hconst, Finset.prod_const, Finset.card_filter,
        Finsupp.finsetSum_apply]
      congr 1
      exact Finset.sum_congr rfl fun z _ => Finsupp.single_apply
  rw [hφ' M, ← Finset.sum_fiberwise_of_maps_to
    (t := Finset.univ.image pairCount) (g := pairCount) fun p hp => Finset.mem_image_of_mem _ hp]
  refine Finset.sum_eq_zero fun m hm => ?_
  obtain ⟨p₀, -, rfl⟩ := Finset.mem_image.1 hm
  have hM' : ∀ p ∈ Finset.univ.filter (fun p => pairCount p = pairCount p₀),
      c p * M p.1 p.2 = c p * M p₀.1 p₀.2 := by
    intro p hp
    obtain ⟨σ, h1, h2⟩ := exists_perm_of_pairCount_eq (Finset.mem_filter.1 hp).2
    rw [← h1, ← h2, hM]
  rw [Finset.sum_congr rfl hM', ← Finset.sum_mul]
  refine mul_eq_zero_of_left ?_ _
  have h := congrArg (MvPolynomial.coeff (pairCount p₀)) hq
  simpa [q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_filter] using h

omit [CharZero K] in
/-- Tensor powers commute with the permutation matrices. -/
theorem tensorPower_mulVec_permMatrix (g : Matrix (Fin n) (Fin n) K) (σ : Equiv.Perm ι)
    (v : (ι → Fin n) → K) :
    tensorPower ι g *ᵥ (permMatrix K σ *ᵥ v) = permMatrix K σ *ᵥ (tensorPower ι g *ᵥ v) := by
  refine funext fun i => ?_
  rw [permMatrix_mulVec]
  simp only [mulVec, dotProduct]
  change ∑ j, tensorPower ι g i j * (permMatrix K σ *ᵥ v) j = _
  simp only [permMatrix_mulVec]
  exact Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl (Fin n))) _ _ fun j => by
    rw [← tensorPower_apply_comp g σ i j]
    rfl

/-- The maps on the tensor power that commute with all permutations of the factors. -/
abbrev PermEnd (K : Type v) [Field K] (n : ℕ) (ι : Type u) [Fintype ι] [DecidableEq ι] :=
  Module.End (MonoidAlgebra K (Equiv.Perm ι)) (permRep K n ι).asModule

omit [CharZero K] in
/-- A map that commutes with the action of each permutation commutes with the group algebra. -/
theorem map_smul_of_permMatrix (F : ((ι → Fin n) → K) →ₗ[K] ((ι → Fin n) → K))
    (hF : ∀ σ v, F (permMatrix K σ *ᵥ v) = permMatrix K σ *ᵥ F v)
    (r : MonoidAlgebra K (Equiv.Perm ι)) (v : (ι → Fin n) → K) :
    F ((permRep K n ι).asAlgebraHom r v) = (permRep K n ι).asAlgebraHom r (F v) := by
  induction r using MonoidAlgebra.induction_on with
  | of σ =>
    rw [Representation.asAlgebraHom_of]
    exact hF σ v
  | add a b ha hb => rw [map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, ha, hb]
  | smul c a ha => rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, ha]

/-- A map that commutes with the permutations, as a linear map on the tensor power. -/
noncomputable def permEndLin : PermEnd K n ι →ₗ[K] (((ι → Fin n) → K) →ₗ[K] ((ι → Fin n) → K)) where
  toFun f :=
    { toFun := fun v => (permRep K n ι).asModuleEquiv (f ((permRep K n ι).asModuleEquiv.symm v))
      map_add' := fun v w => by rw [map_add, map_add, map_add]
      map_smul' := fun c v => by
        rw [Representation.asModuleEquiv_symm_map_smul, f.map_smul,
          Representation.asModuleEquiv_map_smul, AlgHom.commutes, Module.algebraMap_end_apply]
        rfl }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [CharZero K] in
/-- A map that commutes with the permutations commutes with each permutation matrix. -/
theorem permEndLin_permMatrix (f : PermEnd K n ι) (σ : Equiv.Perm ι) (v : (ι → Fin n) → K) :
    permEndLin f (permMatrix K σ *ᵥ v) = permMatrix K σ *ᵥ permEndLin f v := by
  have h1 : (permRep K n ι).asModuleEquiv.symm (permMatrix K σ *ᵥ v) =
      MonoidAlgebra.of K (Equiv.Perm ι) σ • (permRep K n ι).asModuleEquiv.symm v :=
    Representation.asModuleEquiv_symm_map_rho (ρ := permRep K n ι) σ v
  change (permRep K n ι).asModuleEquiv (f _) = _
  rw [h1, f.map_smul, Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_of]
  rfl

/-- The tensor power of a matrix, as a map that commutes with the permutations of the factors. -/
noncomputable def tensorPowerEnd (g : Matrix (Fin n) (Fin n) K) : PermEnd K n ι where
  toFun v := (permRep K n ι).asModuleEquiv.symm
    (tensorPower ι g *ᵥ (permRep K n ι).asModuleEquiv v)
  map_add' v w := by rw [map_add, mulVec_add, map_add]
  map_smul' r v := map_smul_of_permMatrix (tensorPower ι g).mulVecLin
    (tensorPower_mulVec_permMatrix g) r v

omit [CharZero K] in
/-- The linear map of a tensor power is multiplication by its matrix. -/
theorem permEndLin_tensorPowerEnd (g : Matrix (Fin n) (Fin n) K) (v : (ι → Fin n) → K) :
    permEndLin (tensorPowerEnd g : PermEnd K n ι) v = tensorPower ι g *ᵥ v :=
  rfl

/-- The maps that commute with the permutations form a semisimple ring. -/
theorem isSemisimpleRing_permEnd : IsSemisimpleRing (PermEnd K n ι) := by
  have : Module.Finite K (permRep K n ι).asModule :=
    inferInstanceAs (Module.Finite K ((ι → Fin n) → K))
  have : Module.Finite (MonoidAlgebra K (Equiv.Perm ι)) (permRep K n ι).asModule :=
    Module.Finite.of_restrictScalars_finite K _ _
  have : NeZero (Nat.card (Equiv.Perm ι) : K) := ⟨Nat.cast_ne_zero.2 Nat.card_pos.ne'⟩
  exact IsSemisimpleRing.moduleEnd _ _

/-- Every map that commutes with the permutations is a combination of tensor powers of invertible
matrices. -/
theorem mem_span_tensorPowerEnd (f : PermEnd K n ι) :
    f ∈ Submodule.span K (tensorPowerEnd '' {g : Matrix (Fin n) (Fin n) K | g.det ≠ 0}) := by
  classical
  let Ψ : PermEnd K n ι →ₗ[K] Matrix (ι → Fin n) (ι → Fin n) K :=
    LinearMap.toMatrix'.toLinearMap ∘ₗ permEndLin
  have hinj : Function.Injective Ψ := by
    refine LinearMap.toMatrix'.injective.comp fun a b h => LinearMap.ext fun v => ?_
    have := LinearMap.congr_fun h ((permRep K n ι).asModuleEquiv v)
    exact this
  have hM := mem_span_tensorPower (M := Ψ f) fun σ i j => by
    have hsingle : permMatrix K σ *ᵥ (Pi.single (j ∘ σ) (1 : K) : (ι → Fin n) → K) =
        Pi.single j (1 : K) := by
      refine funext fun k => ?_
      rw [permMatrix_mulVec]
      simp only [Pi.single_apply, σ.surjective.injective_comp_right.eq_iff]
    have h := congrFun (permEndLin_permMatrix f σ (Pi.single (j ∘ σ) (1 : K))) i
    rw [hsingle, permMatrix_mulVec] at h
    simp only [Ψ, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.toMatrix'_apply]
    exact h.symm
  have h : Ψ f ∈ Submodule.map Ψ
      (Submodule.span K (tensorPowerEnd '' {g : Matrix (Fin n) (Fin n) K | g.det ≠ 0})) := by
    rw [Submodule.map_span]
    refine Submodule.span_mono ?_ hM
    rintro _ ⟨g, hg, rfl⟩
    refine ⟨tensorPowerEnd g, ⟨g, hg, rfl⟩, ?_⟩
    change LinearMap.toMatrix' (Matrix.toLin' (tensorPower ι g)) = _
    rw [LinearMap.toMatrix'_toLin']
  obtain ⟨f', hf', he⟩ := h
  rwa [← hinj he]

/-- Complete reducibility: on finitely many copies of the tensor power, if `v` is an eigenvector
of the tensor powers of invertible matrices modulo a subspace that they preserve, inside another
such subspace `N`, then some translate of `v` in `N` along the subspace is such an eigenvector. -/
theorem exists_tensorPower_eigen_lift {S : Type*}
    (N K' : Submodule K (S → (ι → Fin n) → K)) (hK'N : K' ≤ N)
    (hK' : ∀ g : Matrix (Fin n) (Fin n) K, g.det ≠ 0 → ∀ w ∈ K',
      (fun s => tensorPower ι g *ᵥ w s) ∈ K')
    (c : Matrix (Fin n) (Fin n) K → K) {v : S → (ι → Fin n) → K} (hv : v ∈ N)
    (heig : ∀ g : Matrix (Fin n) (Fin n) K, g.det ≠ 0 →
      (fun s => tensorPower ι g *ᵥ v s) - c g • v ∈ K') :
    ∃ w ∈ N, w - v ∈ K' ∧ ∀ g : Matrix (Fin n) (Fin n) K, g.det ≠ 0 → ∀ s,
      tensorPower ι g *ᵥ w s = c g • w s := by
  classical
  have : IsSemisimpleRing (PermEnd K n ι) := isSemisimpleRing_permEnd
  let e := (permRep K n ι).asModuleEquiv
  let E : (S → (permRep K n ι).asModule) →ₗ[K] (S → (ι → Fin n) → K) :=
    LinearMap.pi fun s => e.toLinearMap ∘ₗ LinearMap.proj s
  have stable : ∀ (f : PermEnd K n ι), ∀ w ∈ K', (fun s => permEndLin f (w s)) ∈ K' := by
    intro f w hw
    induction mem_span_tensorPowerEnd f using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g, hg, rfl⟩ := hx
      simp only [permEndLin_tensorPowerEnd]
      exact hK' g hg w hw
    | zero => simp only [map_zero, LinearMap.zero_apply]; exact K'.zero_mem
    | add x y _ _ hx hy =>
      simp only [map_add, LinearMap.add_apply]
      exact K'.add_mem hx hy
    | smul a x _ hx =>
      simp only [map_smul, LinearMap.smul_apply]
      exact K'.smul_mem a hx
  let K'' : Submodule (PermEnd K n ι) (S → (permRep K n ι).asModule) :=
    { carrier := {u | E u ∈ K'}
      add_mem' := fun {a b} ha hb => by
        change E (a + b) ∈ K'
        rw [map_add]
        exact K'.add_mem ha hb
      zero_mem' := by
        change E 0 ∈ K'
        rw [map_zero]
        exact K'.zero_mem
      smul_mem' := fun f u hu => stable f (E u) hu }
  have : IsSemisimpleModule (PermEnd K n ι) (S → (permRep K n ι).asModule) := inferInstance
  have : ComplementedLattice (Submodule (PermEnd K n ι) (S → (permRep K n ι).asModule)) :=
    (isSemisimpleModule_iff (PermEnd K n ι) (S → (permRep K n ι).asModule)).1 inferInstance
  obtain ⟨C, hC⟩ := exists_isCompl K''
  obtain ⟨k, hk, w, hw, hkw⟩ := Submodule.mem_sup.1
    (show (fun s => e.symm (v s)) ∈ K'' ⊔ C by rw [hC.sup_eq_top]; trivial)
  have hk' : E k ∈ K' := hk
  have hv' : E k + E w = v := by
    rw [← map_add, hkw]
    exact funext fun s => e.apply_symm_apply (v s)
  refine ⟨E w, ?_, ?_, fun g hg s => ?_⟩
  · rw [show E w = v - E k by rw [← hv']; abel]
    exact N.sub_mem hv (hK'N hk')
  · rw [show E w - v = -E k by rw [← hv']; abel]
    exact K'.neg_mem hk'
  · let u : S → (permRep K n ι).asModule :=
      (tensorPowerEnd g : PermEnd K n ι) • w + (-(c g • (1 : PermEnd K n ι))) • w
    have hu : E u = (fun s => tensorPower ι g *ᵥ E w s) - c g • E w := by
      rw [sub_eq_add_neg]
      rfl
    have h2 : u ∈ C :=
      C.add_mem (C.smul_mem _ hw) (C.smul_mem _ hw)
    have h1 : u ∈ K'' := by
      change E u ∈ K'
      have hlin : E u = ((fun s => tensorPower ι g *ᵥ v s) - c g • v) -
          ((fun s => tensorPower ι g *ᵥ E k s) - c g • E k) := by
        rw [hu, ← hv']
        funext s
        simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, mulVec_add, smul_add]
        abel
      rw [hlin]
      exact K'.sub_mem (heig g hg) (K'.sub_mem (hK' g hg _ hk') (K'.smul_mem _ hk'))
    have h3 : E u = 0 := by rw [Submodule.disjoint_def.1 hC.disjoint u h1 h2, map_zero]
    exact sub_eq_zero.1 (congrFun (hu.symm.trans h3) s)

/-- The bicommutant: a matrix that commutes with the tensor powers of all invertible matrices is
a linear combination of permutations of the factors. -/
theorem mem_span_permMatrix {Y : Matrix (ι → Fin n) (ι → Fin n) K}
    (hY : ∀ g : Matrix (Fin n) (Fin n) K, g.det ≠ 0 →
      Y * tensorPower ι g = tensorPower ι g * Y) :
    Y ∈ Submodule.span K (Set.range (permMatrix (n := n) (ι := ι) K)) := by
  classical
  have : NeZero (Nat.card (Equiv.Perm ι) : K) := ⟨Nat.cast_ne_zero.2 Nat.card_pos.ne'⟩
  have hY' : ∀ (f : PermEnd K n ι) v, Y *ᵥ permEndLin f v = permEndLin f (Y *ᵥ v) := by
    intro f v
    induction mem_span_tensorPowerEnd f using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g, hg, rfl⟩ := hx
      rw [permEndLin_tensorPowerEnd, permEndLin_tensorPowerEnd, mulVec_mulVec, mulVec_mulVec,
        hY g hg]
    | zero => simp
    | add x y _ _ hx hy =>
      rw [map_add, LinearMap.add_apply, mulVec_add, hx, hy, LinearMap.add_apply]
    | smul a x _ hx => rw [map_smul, LinearMap.smul_apply, mulVec_smul, hx, LinearMap.smul_apply]
  let e := (permRep K n ι).asModuleEquiv
  let Y' : Module.End (PermEnd K n ι) (permRep K n ι).asModule :=
    { toFun := fun v => e.symm (Y *ᵥ e v)
      map_add' := fun v w => by rw [map_add, mulVec_add, map_add]
      map_smul' := fun f v => hY' f (e v) }
  have : Module.Finite K (permRep K n ι).asModule :=
    inferInstanceAs (Module.Finite K ((ι → Fin n) → K))
  have : Module.Finite (PermEnd K n ι) (permRep K n ι).asModule := by
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := K) (M := (permRep K n ι).asModule)
    refine ⟨⟨s, eq_top_iff.2 fun x hx => ?_⟩⟩
    clear hx
    induction hs.ge (trivial : x ∈ ⊤) using Submodule.span_induction with
    | mem m hm => exact Submodule.subset_span hm
    | zero => exact zero_mem _
    | add _ _ _ _ h₁ h₂ => exact add_mem h₁ h₂
    | smul a m _ h => exact Submodule.smul_mem _ (a • (1 : PermEnd K n ι)) h
  obtain ⟨r, hr⟩ := Module.Finite.toModuleEnd_moduleEnd_surjective
    (R := MonoidAlgebra K (Equiv.Perm ι)) Y'
  have hr' : ∀ v : (ι → Fin n) → K, (permRep K n ι).asAlgebraHom r v = Y *ᵥ v := fun v =>
    LinearMap.congr_fun hr v
  clear hr
  have key : ∀ r : MonoidAlgebra K (Equiv.Perm ι), ∃ Z ∈ Submodule.span K
      (Set.range (permMatrix (n := n) (ι := ι) K)),
      ∀ v, (permRep K n ι).asAlgebraHom r v = Z *ᵥ v := by
    intro r
    induction r using MonoidAlgebra.induction_on with
    | of σ =>
      refine ⟨permMatrix K σ, Submodule.subset_span ⟨σ, rfl⟩, fun v => ?_⟩
      rw [Representation.asAlgebraHom_of]
      rfl
    | add a b ha hb =>
      obtain ⟨Za, hZa, ea⟩ := ha
      obtain ⟨Zb, hZb, eb⟩ := hb
      refine ⟨Za + Zb, add_mem hZa hZb, fun v => ?_⟩
      rw [map_add, LinearMap.add_apply, ea, eb, add_mulVec]
    | smul c a ha =>
      obtain ⟨Za, hZa, ea⟩ := ha
      refine ⟨c • Za, Submodule.smul_mem _ c hZa, fun v => ?_⟩
      rw [map_smul, LinearMap.smul_apply, ea, smul_mulVec]
  obtain ⟨Z, hZ, eZ⟩ := key r
  have : Y = Z := Matrix.ext_of_mulVec_single fun j => by rw [← hr', eZ]
  rwa [this]

end InvariantTheory
