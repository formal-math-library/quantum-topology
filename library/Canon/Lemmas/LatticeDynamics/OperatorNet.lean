/-
The net of local operators on a finite system of sites.
-/
import Canon.Lemmas.LatticeDynamics.LocalNet
import Canon.Lemmas.Quantum.SiteOperator
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The net of operators acting on sets of sites

On a finite system of sites `X` with basis states `L x` at the site `x`, the operators `A ⊗ Id`
of `Quantum.localOpOn` for a set `S` form a star subalgebra, and these subalgebras form a local
net: the average over the signed permutations of the states of one site removes that site from
the support.

* `LatticeDynamics.localOpHom`: `A ↦ A ⊗ Id` as a homomorphism of star algebras.
* `LatticeDynamics.operatorNet`: its range.
* `LatticeDynamics.mem_operatorNet_iff_commute`: the operators on `S` are those commuting with
  the observables of every site outside `S`.
* `LatticeDynamics.isLocalNet_operatorNet`: the axioms of a local net.
-/

open scoped Kronecker
open Quantum

namespace LatticeDynamics

section SignedPermutation

variable {n m : Type*} [DecidableEq n]

/-- The matrix of a permutation of the basis followed by a change of signs. -/
def signedPermMatrix (σ : Equiv.Perm n) (ε : n → ℤˣ) : Matrix n n ℂ :=
  Matrix.of fun a b => if σ a = b then ((ε a : ℤ) : ℂ) else 0

/-- The adjoint of a signed permutation matrix is one. -/
theorem star_signedPermMatrix (σ : Equiv.Perm n) (ε : n → ℤˣ) :
    star (signedPermMatrix σ ε) = signedPermMatrix σ.symm fun a => ε (σ.symm a) := by
  ext a b
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
  simp only [signedPermMatrix, Matrix.of_apply]
  by_cases h : σ b = a
  · subst h
    simp
  · rw [if_neg h, star_zero, if_neg fun h' => h (by rw [← h', Equiv.apply_symm_apply])]

variable [Fintype n]

/-- The product of two signed permutation matrices is one. -/
theorem signedPermMatrix_mul (σ τ : Equiv.Perm n) (ε η : n → ℤˣ) :
    signedPermMatrix σ ε * signedPermMatrix τ η
      = signedPermMatrix (σ.trans τ) fun a => ε a * η (σ a) := by
  ext a c
  simp only [signedPermMatrix, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (σ a) (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
  simp

omit [Fintype n] in
/-- The trivial signed permutation matrix is the identity. -/
theorem signedPermMatrix_refl :
    signedPermMatrix (Equiv.refl n) 1 = 1 := by
  ext a b
  simp [signedPermMatrix, Matrix.one_apply]

/-- A signed permutation matrix is unitary. -/
theorem signedPermMatrix_mem_unitary (σ : Equiv.Perm n) (ε : n → ℤˣ) :
    signedPermMatrix σ ε ∈ unitary (Matrix n n ℂ) := by
  rw [Unitary.mem_iff, star_signedPermMatrix, signedPermMatrix_mul, signedPermMatrix_mul,
    ← signedPermMatrix_refl]
  constructor <;> congr 1 <;> ext a <;> simp [Int.units_mul_self]

variable (n) in
/-- The finitely many signed permutation matrices. -/
noncomputable def signedPermSet : Finset (Matrix n n ℂ) :=
  open scoped Classical in
  Finset.univ.image fun p : Equiv.Perm n × (n → ℤˣ) => signedPermMatrix p.1 p.2

/-- Every signed permutation matrix is in the set. -/
theorem mem_signedPermSet (σ : Equiv.Perm n) (ε : n → ℤˣ) :
    signedPermMatrix σ ε ∈ signedPermSet n := by
  classical
  exact Finset.mem_image.2 ⟨(σ, ε), Finset.mem_univ _, rfl⟩

/-- The signed permutation matrices are unitary and form a group. -/
theorem signedPermSet_group {u w : Matrix n n ℂ} (hu : u ∈ signedPermSet n)
    (hw : w ∈ signedPermSet n) :
    u ∈ unitary (Matrix n n ℂ) ∧ u * w ∈ signedPermSet n ∧ u * star w ∈ signedPermSet n := by
  classical
  obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hu
  obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hw
  rw [star_signedPermMatrix, signedPermMatrix_mul, signedPermMatrix_mul]
  exact ⟨signedPermMatrix_mem_unitary _ _, mem_signedPermSet _ _, mem_signedPermSet _ _⟩

variable [Fintype m] [DecidableEq m]

/-- A matrix on `n × m` commuting with the signed permutations of `n` vanishes between different
states of `n` and does not depend on the state of `n` on the diagonal. -/
theorem apply_eq_of_commute_signedPermMatrix {M : Matrix (n × m) (n × m) ℂ}
    (h : ∀ σ ε, Commute (signedPermMatrix σ ε ⊗ₖ (1 : Matrix m m ℂ)) M) (a b : n) (r s : m) :
    (a ≠ b → M (a, r) (b, s) = 0) ∧ M (a, r) (a, s) = M (b, r) (b, s) := by
  have key : ∀ (σ : Equiv.Perm n) (ε : n → ℤˣ) (a b : n),
      ((ε a : ℤ) : ℂ) * M (σ a, r) (σ b, s) = M (a, r) (b, s) * ((ε b : ℤ) : ℂ) := by
    intro σ ε a b
    have h' := congrFun (congrFun (h σ ε).eq (a, r)) (σ b, s)
    simpa [Matrix.mul_apply, signedPermMatrix, Matrix.one_apply, Fintype.sum_prod_type] using h'
  refine ⟨fun hab => ?_, ?_⟩
  · have h' := key (Equiv.refl n) (fun c => if c = a then -1 else 1) a b
    simp [Ne.symm hab] at h'
    linear_combination (-1 / 2 : ℂ) * h'
  · have h' := key (Equiv.swap a b) 1 a a
    simpa [Equiv.swap_apply_left] using h'.symm

end SignedPermutation

variable {X : Type*} [Fintype X] [DecidableEq X] {L : X → Type*} [∀ x, Fintype (L x)]
  [∀ x, DecidableEq (L x)]

/-- Splitting a configuration into its parts on and off `S` turns `A ⊗ Id` into a Kronecker
product. -/
theorem localOpOn_eq_submatrix (S : Finset X) (A : Matrix (∀ i : S, L i) (∀ i : S, L i) ℂ) :
    localOpOn S A = Matrix.toEuclideanCLM (𝕜 := ℂ)
      ((A ⊗ₖ (1 : Matrix (∀ i : {x // x ∉ S}, L i) (∀ i : {x // x ∉ S}, L i) ℂ)).submatrix
        (Equiv.piEquivPiSubtypeProd (· ∈ S) L) (Equiv.piEquivPiSubtypeProd (· ∈ S) L)) := by
  rw [localOpOn]
  congr 1
  ext x y
  simp only [Matrix.of_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Equiv.piEquivPiSubtypeProd_apply, funext_iff, Subtype.forall, mul_ite, mul_one, mul_zero]

/-- `A ↦ A ⊗ Id` as a homomorphism of star algebras. -/
noncomputable def localOpHom (S : Finset X) : Matrix (∀ i : S, L i) (∀ i : S, L i) ℂ →⋆ₐ[ℂ]
    (EuclideanSpace ℂ (∀ x, L x) →L[ℂ] EuclideanSpace ℂ (∀ x, L x)) where
  toFun := localOpOn S
  map_one' := by
    rw [localOpOn_eq_submatrix, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv, map_one]
  map_mul' A B := by
    simp only [localOpOn_eq_submatrix, ← map_mul, Matrix.submatrix_mul_equiv,
      ← Matrix.mul_kronecker_mul, one_mul]
  map_zero' := localOpOn_zero S
  map_add' A B := by
    simp only [localOpOn_eq_submatrix, Matrix.add_kronecker, Matrix.submatrix_add, Pi.add_apply,
      map_add]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, localOpOn_smul_one, Algebra.algebraMap_eq_smul_one]
  map_star' A := by
    simp only [localOpOn_eq_submatrix, ← map_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

/-- The homomorphism `A ↦ A ⊗ Id`, applied. -/
@[simp]
theorem localOpHom_apply (S : Finset X) (A : Matrix (∀ i : S, L i) (∀ i : S, L i) ℂ) :
    localOpHom S A = localOpOn S A := rfl

variable (X L) in
/-- The operators acting only on the sites of `S`, as a star subalgebra. -/
noncomputable def operatorNet (S : Finset X) :
    StarSubalgebra ℂ (EuclideanSpace ℂ (∀ x, L x) →L[ℂ] EuclideanSpace ℂ (∀ x, L x)) :=
  (localOpHom S).range

/-- The operators of the net at `S` are those of the form `A ⊗ Id`. -/
theorem mem_operatorNet {S : Finset X}
    {O : EuclideanSpace ℂ (∀ x, L x) →L[ℂ] EuclideanSpace ℂ (∀ x, L x)} :
    O ∈ operatorNet X L S ↔ ∃ M, O = localOpOn S M :=
  ⟨fun ⟨M, h⟩ => ⟨M, h.symm⟩, fun ⟨M, h⟩ => ⟨M, h.symm⟩⟩

/-- Operators on disjoint sets of sites commute. -/
theorem commute_localOpOn {S T : Finset X} (h : Disjoint S T)
    (A : Matrix (∀ i : S, L i) (∀ i : S, L i) ℂ) (B : Matrix (∀ i : T, L i) (∀ i : T, L i) ℂ) :
    Commute (localOpOn S A) (localOpOn T B) := by
  have hT : ∀ i : T, (i : X) ∉ S := fun i hi => Finset.disjoint_left.1 h hi i.2
  have hB : localOpOn T B = Matrix.toEuclideanCLM (𝕜 := ℂ)
      (((1 : Matrix (∀ i : S, L i) (∀ i : S, L i) ℂ) ⊗ₖ Matrix.of fun u v :
          ∀ i : {x // x ∉ S}, L i => if ∀ i : {x // x ∉ S}, (i : X) ∉ T → u i = v i then
            B (fun i => u ⟨i, hT i⟩) (fun i => v ⟨i, hT i⟩) else 0).submatrix
        (Equiv.piEquivPiSubtypeProd (· ∈ S) L) (Equiv.piEquivPiSubtypeProd (· ∈ S) L)) := by
    rw [localOpOn]
    congr 1
    ext x y
    simp only [Matrix.of_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Equiv.piEquivPiSubtypeProd_apply, funext_iff, Subtype.forall, ite_mul,
      one_mul, zero_mul, ← ite_and]
    refine if_congr ⟨fun hxy => ⟨fun i hi => hxy i (Finset.disjoint_left.1 h hi),
      fun i _ hi => hxy i hi⟩, fun hxy i hi => ?_⟩ rfl rfl
    by_cases hiS : i ∈ S
    · exact hxy.1 i hiS
    · exact hxy.2 i hiS hi
  rw [localOpOn_eq_submatrix, hB, Commute, SemiconjBy, ← map_mul, ← map_mul,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, one_mul, mul_one, one_mul, mul_one]

/-- An operator acting on `S` commutes with the operators on a disjoint set. -/
theorem commute_of_mem_operatorNet {S T : Finset X} (h : Disjoint S T)
    {a b : EuclideanSpace ℂ (∀ x, L x) →L[ℂ] EuclideanSpace ℂ (∀ x, L x)}
    (ha : a ∈ operatorNet X L S) (hb : b ∈ operatorNet X L T) : Commute a b := by
  obtain ⟨A, rfl⟩ := mem_operatorNet.1 ha
  obtain ⟨B, rfl⟩ := mem_operatorNet.1 hb
  exact commute_localOpOn h A B

/-- The operators acting on `S` are those commuting with the signed permutations of the states of
each site outside `S`. -/
theorem mem_operatorNet_of_commute {S : Finset X}
    {O : EuclideanSpace ℂ (∀ x, L x) →L[ℂ] EuclideanSpace ℂ (∀ x, L x)}
    (h : ∀ x ∉ S, ∀ σ ε, Commute (localOpOn {x} (signedPermMatrix σ ε)) O) :
    O ∈ operatorNet X L S := by
  rw [mem_operatorNet]
  set M := (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm O with hM
  have hO : O = Matrix.toEuclideanCLM (𝕜 := ℂ) M := by simp [hM]
  have hsite : ∀ x ∉ S, ∀ u v : ∀ y, L y,
      (u x ≠ v x → M u v = 0) ∧ ∀ c, u x = v x →
        M u v = M (Function.update u x c) (Function.update v x c) := by
    intro x hx u v
    let e := Equiv.piEquivPiSubtypeProd (· ∈ ({x} : Finset X)) L
    have hc : ∀ σ ε, Commute (signedPermMatrix σ ε ⊗ₖ
        (1 : Matrix (∀ i : {y // y ∉ ({x} : Finset X)}, L i) _ ℂ))
        (M.submatrix e.symm e.symm) := by
      intro σ ε
      have h' := h x hx σ ε
      rw [hO, localOpOn_eq_submatrix, Commute, SemiconjBy, ← map_mul, ← map_mul,
        EmbeddingLike.apply_eq_iff_eq] at h'
      have h'' := congrArg (fun N : Matrix (∀ y, L y) (∀ y, L y) ℂ => N.submatrix e.symm e.symm) h'
      simp only [← Matrix.submatrix_mul_equiv _ _ _ e.symm _, Matrix.submatrix_submatrix] at h''
      simpa [e, Commute, SemiconjBy] using h''
    have hfst : ∀ u v : ∀ y, L y, u x = v x → (e u).1 = (e v).1 := fun u v huv =>
      funext fun i => by
        obtain ⟨i, hi⟩ := i
        obtain rfl := Finset.mem_singleton.1 hi
        exact huv
    have hsnd : ∀ (u : ∀ y, L y) c, (e (Function.update u x c)).2 = (e u).2 := fun u c =>
      funext fun i => Function.update_of_ne (fun hi => i.2 (Finset.mem_singleton.2 hi)) _ _
    have hM' : ∀ u v : ∀ y, L y,
        M u v = M.submatrix e.symm e.symm ((e u).1, (e u).2) ((e v).1, (e v).2) := fun u v => by
      simp
    refine ⟨fun huv => ?_, fun c huv => ?_⟩
    · rw [hM']
      refine (apply_eq_of_commute_signedPermMatrix hc _ _ _ _).1 fun he => huv ?_
      exact congrFun he ⟨x, Finset.mem_singleton_self x⟩
    · rw [hM', hM' (Function.update u x c), hsnd, hsnd, ← hfst u v huv,
        ← hfst (Function.update u x c) (Function.update v x c) (by simp)]
      exact (apply_eq_of_commute_signedPermMatrix hc _ _ _ _).2
  rcases isEmpty_or_nonempty (∀ y, L y) with hE | ⟨⟨z⟩⟩
  · exact ⟨0, ContinuousLinearMap.ext fun v => Subsingleton.elim _ _⟩
  have hind : ∀ R : Finset X, Disjoint R S → ∀ u v : ∀ y, L y, (∀ i, i ∉ S → u i = v i) →
      M u v = M (R.piecewise z u) (R.piecewise z v) := by
    intro R
    induction R using Finset.induction_on with
    | empty => simp
    | insert x R hxR ih =>
      intro hd u v huv
      rw [Finset.disjoint_insert_left] at hd
      rw [Finset.piecewise_insert, Finset.piecewise_insert, ih hd.2 u v huv]
      exact (hsite x hd.1 _ _).2 _ (by simp [hxR, huv x hd.1])
  refine ⟨Matrix.of fun a b => M (fun i => if hi : i ∈ S then a ⟨i, hi⟩ else z i)
    (fun i => if hi : i ∈ S then b ⟨i, hi⟩ else z i), ?_⟩
  rw [hO, localOpOn]
  congr 1
  ext u v
  simp only [Matrix.of_apply]
  split_ifs with huv
  · rw [hind Sᶜ disjoint_compl_left u v huv]
    congr 1 <;> funext i <;> by_cases hi : i ∈ S <;> simp [hi]
  · push Not at huv
    obtain ⟨x, hx, hne⟩ := huv
    exact (hsite x hx u v).1 hne

/-- The operators acting on `S` are those commuting with the observables of every site outside
`S`. -/
theorem mem_operatorNet_iff_commute {S : Finset X}
    {O : EuclideanSpace ℂ (∀ x, L x) →L[ℂ] EuclideanSpace ℂ (∀ x, L x)} :
    O ∈ operatorNet X L S ↔ ∀ x ∉ S, ∀ b ∈ operatorNet X L {x}, Commute O b :=
  ⟨fun h _ hx _ hb => commute_of_mem_operatorNet (Finset.disjoint_singleton_right.2 hx) h hb,
    fun h => mem_operatorNet_of_commute fun x hx _ _ =>
      (h x hx _ (mem_operatorNet.2 ⟨_, rfl⟩)).symm⟩

variable (X L) in
/-- The net of operators is monotone. -/
theorem monotone_operatorNet : Monotone (operatorNet X L) := fun _ _ hST _ ha =>
  mem_operatorNet_iff_commute.2 fun x hx => mem_operatorNet_iff_commute.1 ha x fun h => hx (hST h)

variable (X L) in
/-- Every operator acts on the set of all sites. -/
theorem operatorNet_univ : operatorNet X L Finset.univ = ⊤ :=
  eq_top_iff.2 fun _ _ => mem_operatorNet_iff_commute.2 fun x hx => absurd (Finset.mem_univ x) hx

/-- An operator acts only on `S` exactly when its support lies in `S`. -/
theorem mem_operatorNet_iff_support_subset {S : Finset X}
    {O : EuclideanSpace ℂ (∀ x, L x) →L[ℂ] EuclideanSpace ℂ (∀ x, L x)} :
    O ∈ operatorNet X L S ↔ support O ⊆ S := by
  refine ⟨fun h x hx => hx S (mem_operatorNet.1 h), fun h => ?_⟩
  refine mem_operatorNet_iff_commute.2 fun x hx => ?_
  have hx' : x ∉ support O := fun h' => hx (h h')
  simp only [support, Set.mem_ofPred_eq, not_forall] at hx'
  obtain ⟨T, hT, hxT⟩ := hx'
  exact mem_operatorNet_iff_commute.1 (mem_operatorNet.2 hT) x hxT

/-- The average conjugation over a finite group of unitaries of a site that contains its signed
permutations removes the site from the support. -/
theorem twirl_mem_operatorNet {x : X}
    {G : Finset (EuclideanSpace ℂ (∀ y, L y) →L[ℂ] EuclideanSpace ℂ (∀ y, L y))}
    (hG : ∀ u ∈ G, u ∈ unitary _ ∧ u ∈ operatorNet X L {x})
    (hmul : ∀ u ∈ G, ∀ w ∈ G, u * w ∈ G ∧ u * star w ∈ G)
    (hperm : ∀ σ ε, localOpOn {x} (signedPermMatrix σ ε) ∈ G) {S : Finset X}
    {a : EuclideanSpace ℂ (∀ y, L y) →L[ℂ] EuclideanSpace ℂ (∀ y, L y)}
    (ha : a ∈ operatorNet X L S) :
    (G.card : ℂ)⁻¹ • ∑ u ∈ G, star u * a * u ∈ operatorNet X L (S.erase x) := by
  refine mem_operatorNet_of_commute fun y hy σ ε => ?_
  rw [Finset.mem_erase, not_and] at hy
  refine Commute.smul_right ?_ _
  by_cases hyx : y = x
  · subst hyx
    set w := localOpOn {y} (signedPermMatrix σ ε) with hw
    have hwG : w ∈ G := hperm σ ε
    obtain ⟨hwu, -⟩ := hG w hwG
    have hsum : star w * (∑ u ∈ G, star u * a * u) * w = ∑ u ∈ G, star u * a * u := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_nbij' (· * w) (· * star w) (fun u hu => (hmul u hu w hwG).1)
        (fun u hu => (hmul u hu w hwG).2) (fun u _ => ?_) (fun u _ => ?_) fun u _ => ?_
      · simp only [mul_assoc, Unitary.mul_star_self_of_mem hwu, mul_one]
      · simp only [mul_assoc, Unitary.star_mul_self_of_mem hwu, mul_one]
      · simp only [star_mul, mul_assoc]
    calc w * ∑ u ∈ G, star u * a * u
        = w * (star w * (∑ u ∈ G, star u * a * u) * w) := by rw [hsum]
      _ = (∑ u ∈ G, star u * a * u) * w := by
        rw [← mul_assoc, ← mul_assoc, Unitary.mul_star_self_of_mem hwu, one_mul]
  · refine Commute.sum_right _ _ _ fun u hu => ?_
    have hw : localOpOn {y} (signedPermMatrix σ ε) ∈ operatorNet X L {y} :=
      mem_operatorNet.2 ⟨_, rfl⟩
    have hd : Disjoint ({y} : Finset X) {x} := Finset.disjoint_singleton.2 hyx
    exact ((commute_of_mem_operatorNet hd hw (star_mem (hG u hu).2)).mul_right
      (commute_of_mem_operatorNet (Finset.disjoint_singleton_left.2 (hy hyx)) hw ha)).mul_right
      (commute_of_mem_operatorNet hd hw (hG u hu).2)

variable (X L) in
/-- The operators acting on sets of sites form a local net. -/
theorem isLocalNet_operatorNet : IsLocalNet (operatorNet X L) where
  mono := monotone_operatorNet X L
  commute _ _ h _ ha _ hb := commute_of_mem_operatorNet h ha hb
  isClosed S := (operatorNet X L S).toSubalgebra.toSubmodule.closed_of_finiteDimensional
  exists_twirl x := by
    classical
    set G := (signedPermSet (∀ i : ({x} : Finset X), L i)).image (localOpHom {x}) with hG
    have hunit : ∀ u ∈ G, u ∈ unitary _ ∧ u ∈ operatorNet X L {x} := by
      simp only [hG, Finset.forall_mem_image]
      exact fun u hu => ⟨Unitary.map_mem (localOpHom {x}) (signedPermSet_group hu hu).1,
        mem_operatorNet.2 ⟨_, rfl⟩⟩
    have hmul : ∀ u ∈ G, ∀ w ∈ G, u * w ∈ G ∧ u * star w ∈ G := by
      simp only [hG, Finset.forall_mem_image, ← map_star, ← map_mul]
      exact fun u hu w hw => ⟨Finset.mem_image_of_mem _ (signedPermSet_group hu hw).2.1,
        Finset.mem_image_of_mem _ (signedPermSet_group hu hw).2.2⟩
    exact ⟨G, ⟨_, Finset.mem_image_of_mem _ (mem_signedPermSet (Equiv.refl _) 1)⟩, hunit,
      fun S a ha => twirl_mem_operatorNet hunit hmul
        (fun σ ε => Finset.mem_image_of_mem _ (mem_signedPermSet σ ε)) ha⟩

end LatticeDynamics
