/-
Fusion theories of monomial representations.
-/
import Canon.FusionTheory.Braiding
import Mathlib.Analysis.Complex.Circle
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Fusion theories of monomial representations

A finite list of irreducible representations of a group, closed under products, gives a fusion
theory with a symmetric braiding as soon as orthonormal bases of the spaces of splittings are
chosen. Here the representations are monomial: a group element permutes the vectors of a basis and
multiplies them by phases. By Schur's lemma the splittings of a product of three representations
in its two bracketings differ by scalars, the F-symbols.

## Main definitions

* `FusionTheory.MonomialFamily`: the representations and the bases of the spaces of splittings.
* `FusionTheory.MonomialFamily.theory`: their fusion theory.
* `FusionTheory.MonomialFamily.braiding`: its symmetric braiding.
-/

namespace FusionTheory

/-- Irreducible monomial representations of a group, closed under products, with orthonormal bases
of the spaces of splittings. -/
structure MonomialFamily (M : Type*) [Fintype M] [DecidableEq M] where
  /-- Generators of the group. -/
  S : Type
  /-- The basis of the representation of a label. -/
  I : M → Type
  [fintypeI : ∀ a, Fintype (I a)]
  [decEqI : ∀ a, DecidableEq (I a)]
  /-- One of the basis vectors. -/
  base : ∀ a, I a
  /-- How a generator permutes the basis. -/
  perm : ∀ a, S → Equiv.Perm (I a)
  /-- The phase by which a generator multiplies a basis vector. -/
  phase : ∀ a, S → I a → Circle
  /-- Schur's lemma for two representations. -/
  schur_ne : ∀ {a b} (A : I a → I b → ℂ), a ≠ b →
    (∀ s i j, A (perm a s i) (perm b s j) = phase a s i / phase b s j * A i j) → ∀ i j, A i j = 0
  /-- Schur's lemma for one representation. -/
  schur_self : ∀ {a} (A : I a → I a → ℂ),
    (∀ s i j, A (perm a s i) (perm a s j) = phase a s i / phase a s j * A i j) →
      ∀ i j, A i j = if i = j then A (base a) (base a) else 0
  /-- The basis of the space of splittings of `c` into `a` and `b`. -/
  V : M → M → M → Type
  [fintypeV : ∀ a b c, Fintype (V a b c)]
  [decEqV : ∀ a b c, DecidableEq (V a b c)]
  /-- The coefficient of the product of the vectors `i` and `j` in the image of the vector `k`. -/
  E : ∀ {a b c}, V a b c → I a → I b → I c → ℂ
  E_perm : ∀ {a b c} (ψ : V a b c) (s i j k), E ψ (perm a s i) (perm b s j) (perm c s k) =
    phase a s i * phase b s j / phase c s k * E ψ i j k
  orthonormal : ∀ {a b c} (ψ ψ' : V a b c),
    ∑ i, ∑ j, star (E ψ i j (base c)) * E ψ' i j (base c) = if ψ = ψ' then 1 else 0
  card_eq : ∀ a b, ∑ c, Fintype.card (V a b c) * Fintype.card (I c) =
    Fintype.card (I a) * Fintype.card (I b)
  /-- The label of the trivial representation. -/
  one : M
  /-- The label of the dual representation. -/
  dual : M → M
  /-- The splitting of `a` into `a` and the trivial representation. -/
  unitL : ∀ a, V a one a
  /-- The splitting of `a` into the trivial representation and `a`. -/
  unitR : ∀ a, V one a a
  /-- The invariant vector in the product of `a` and its dual. -/
  cup : ∀ a, V a (dual a) one
  /-- The invariant vector in the product of the dual of `a` and `a`. -/
  cupRev : ∀ a, V (dual a) a one
  unitL_unique : ∀ a (x : V a one a), x = unitL a
  unitR_unique : ∀ a (x : V one a a), x = unitR a
  vacuum_right : ∀ a b, V a one b → a = b
  vacuum_left : ∀ a b, V one a b → a = b
  eq_base_one : ∀ i : I one, i = base one
  E_unitL : ∀ a i j k, E (unitL a) i j k = if i = k then 1 else 0
  E_unitR : ∀ a i j k, E (unitR a) i j k = if j = k then 1 else 0
  duality : ∀ a,
    ∑ j, star (E (cupRev a) j (base a) (base one)) * E (cup a) (base a) j (base one) ≠ 0

namespace MonomialFamily

variable {M : Type*} [Fintype M] [DecidableEq M] (D : MonomialFamily M) {a b c : M}
  {W W' : Type*} [AddCommMonoid W] [Module ℂ W] [AddCommMonoid W'] [Module ℂ W']

instance (a : M) : Fintype (D.I a) := D.fintypeI a

instance (a : M) : DecidableEq (D.I a) := D.decEqI a

instance (a b c : M) : Fintype (D.V a b c) := D.fintypeV a b c

instance (a b c : M) : DecidableEq (D.V a b c) := D.decEqV a b c

/-! ### Splitting and fusing -/

/-- The operator of a generator, on the first factor of a product. -/
def rep (a : M) (s : D.S) : (D.I a → W) →ₗ[ℂ] (D.I a → W) where
  toFun f i := (D.phase a s ((D.perm a s).symm i) : ℂ) • f ((D.perm a s).symm i)
  map_add' f g := by ext; simp
  map_smul' r f := by ext; simp [smul_comm r]

/-- The splitting with the coefficients of `ψ`, on the first factor of a product. -/
def split (ψ : D.V a b c) : (D.I c → W) →ₗ[ℂ] (D.I a → D.I b → W) where
  toFun f i j := ∑ k, D.E ψ i j k • f k
  map_add' f g := by ext; simp [Finset.sum_add_distrib]
  map_smul' r f := by ext; simp [Finset.smul_sum, smul_comm r]

/-- The adjoint of `split`. -/
def fuse (ψ : D.V a b c) : (D.I a → D.I b → W) →ₗ[ℂ] (D.I c → W) where
  toFun g k := ∑ i, ∑ j, star (D.E ψ i j k) • g i j
  map_add' f g := by ext; simp [Finset.sum_add_distrib]
  map_smul' r f := by ext; simp [Finset.smul_sum, smul_comm r]

/-- The exchange of two factors. -/
def swap {A B : Type*} : (A → B → W) →ₗ[ℂ] (B → A → W) where
  toFun g b a := g a b
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {D}

/-- A generator takes a basis vector to a multiple of its image. -/
theorem rep_perm (s : D.S) (f : D.I a → W) (i) :
    D.rep a s f (D.perm a s i) = (D.phase a s i : ℂ) • f i := by
  simp [rep]

/-- A generator on the first factor commutes with the maps of the other factors. -/
theorem map_rep (T : W →ₗ[ℂ] W') (s : D.S) (f : D.I a → W) (i) :
    T (D.rep a s f i) = D.rep a s (fun i => T (f i)) i := by
  simp [rep]

/-- Splitting the first factor commutes with the maps of the other factors. -/
theorem map_split (T : W →ₗ[ℂ] W') (ψ : D.V a b c) (f : D.I c → W) (i j) :
    T (D.split ψ f i j) = D.split ψ (fun k => T (f k)) i j := by
  simp [split]

/-- Splittings are morphisms of representations. -/
theorem split_rep (ψ : D.V a b c) (s : D.S) (f : D.I c → W) :
    D.split ψ (D.rep c s f) = D.rep a s fun i => D.rep b s (D.split ψ f i) := by
  ext i j
  obtain ⟨i, rfl⟩ := (D.perm a s).surjective i
  obtain ⟨j, rfl⟩ := (D.perm b s).surjective j
  rw [rep_perm, Pi.smul_apply, rep_perm]
  simp only [split, LinearMap.coe_mk, AddHom.coe_mk, Finset.smul_sum]
  rw [← Equiv.sum_comp (D.perm c s)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [rep_perm, D.E_perm, smul_smul, smul_smul, smul_smul]
  congr 1
  field_simp [Circle.coe_ne_zero]

/-- Adjoints of splittings are morphisms of representations. -/
theorem fuse_rep (ψ : D.V a b c) (s : D.S) (g : D.I a → D.I b → W) :
    D.fuse ψ (D.rep a s fun i => D.rep b s (g i)) = D.rep c s (D.fuse ψ g) := by
  ext k
  obtain ⟨k, rfl⟩ := (D.perm c s).surjective k
  rw [rep_perm]
  simp only [fuse, LinearMap.coe_mk, AddHom.coe_mk, Finset.smul_sum]
  rw [← Equiv.sum_comp (D.perm a s)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp (D.perm b s)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [rep_perm, Pi.smul_apply, rep_perm, D.E_perm, smul_smul, smul_smul, smul_smul]
  congr 1
  simp only [star_mul', star_div₀, Complex.star_def, ← Circle.coe_inv_eq_conj, Circle.coe_inv]
  field_simp [Circle.coe_ne_zero]

/-! ### Schur's lemma -/

/-- The matrix of a morphism of representations is invariant. -/
theorem single_perm {K : (D.I a → ℂ) →ₗ[ℂ] (D.I b → ℂ)}
    (hK : ∀ s f, K (D.rep a s f) = D.rep b s (K f)) (s i j) :
    K (Pi.single (D.perm a s j) 1) (D.perm b s i) =
      D.phase b s i / D.phase a s j * K (Pi.single j 1) i := by
  have h : D.rep a s (Pi.single j (1 : ℂ)) = (D.phase a s j : ℂ) • Pi.single (D.perm a s j) 1 := by
    ext k
    obtain ⟨k, rfl⟩ := (D.perm a s).surjective k
    rw [rep_perm]
    by_cases hk : k = j <;> simp [hk]
  have h' := congrFun (hK s (Pi.single j 1)) (D.perm b s i)
  rw [h, map_smul, rep_perm, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at h'
  field_simp [Circle.coe_ne_zero]
  linear_combination h'

/-- A morphism between different representations vanishes. -/
theorem eq_zero_of_ne {K : (D.I a → ℂ) →ₗ[ℂ] (D.I b → ℂ)}
    (hK : ∀ s f, K (D.rep a s f) = D.rep b s (K f)) (h : a ≠ b) : K = 0 := by
  refine LinearMap.pi_ext' fun j => LinearMap.ext_ring <| funext fun i => ?_
  exact D.schur_ne (fun i j => K (Pi.single j 1) i) h.symm (fun s i j => single_perm hK s i j) i j

/-- A morphism from a representation to itself is a number. -/
theorem eq_smul {K : (D.I a → ℂ) →ₗ[ℂ] (D.I a → ℂ)}
    (hK : ∀ s f, K (D.rep a s f) = D.rep a s (K f)) :
    K = K (Pi.single (D.base a) 1) (D.base a) • LinearMap.id := by
  refine LinearMap.pi_ext' fun j => LinearMap.ext_ring <| funext fun i => ?_
  refine (D.schur_self (fun i j => K (Pi.single j 1) i)
    (fun s i j => single_perm hK s i j) i j).trans ?_
  simp [Pi.single_apply]

/-- A composite of a splitting with an adjoint, from its values on the complex numbers. -/
theorem fuse_split_apply {c' : M} (ψ : D.V a b c) (ψ' : D.V a b c') (f : D.I c → W) (k') :
    D.fuse ψ' (D.split ψ f) k' =
      ∑ k, D.fuse ψ' (D.split ψ (Pi.single k (1 : ℂ))) k' • f k := by
  simp only [fuse, split, LinearMap.coe_mk, AddHom.coe_mk, Finset.smul_sum, Pi.single_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm_cycle]

/-- Splittings with the same labels are orthonormal. -/
theorem fuse_split (ψ ψ' : D.V a b c) (f : D.I c → W) :
    D.fuse ψ' (D.split ψ f) = if ψ' = ψ then f else 0 := by
  have h (v : D.I c → ℂ) : D.fuse ψ' (D.split ψ v) = (if ψ' = ψ then (1 : ℂ) else 0) • v := by
    refine (LinearMap.congr_fun (eq_smul (K := D.fuse ψ' ∘ₗ D.split ψ) fun s f => by
      simp only [LinearMap.comp_apply, split_rep, fuse_rep]) v).trans ?_
    rw [← D.orthonormal]
    simp [fuse, split, Pi.single_apply]
  ext k
  rw [fuse_split_apply]
  simp only [h]
  split_ifs <;> simp [Pi.single_apply]

/-- Splittings of different labels are orthogonal. -/
theorem fuse_split_of_ne {c' : M} (h : c ≠ c') (ψ : D.V a b c) (ψ' : D.V a b c') (f : D.I c → W) :
    D.fuse ψ' (D.split ψ f) = 0 := by
  have h (v : D.I c → ℂ) : D.fuse ψ' (D.split ψ v) = 0 :=
    LinearMap.congr_fun (eq_zero_of_ne (K := D.fuse ψ' ∘ₗ D.split ψ) (fun s f => by
      simp only [LinearMap.comp_apply, split_rep, fuse_rep]) h) v
  ext k
  rw [fuse_split_apply]
  simp [h]

/-- Splittings span the product of two representations. -/
theorem sum_split_fuse (g : D.I a → D.I b → ℂ) :
    ∑ c, ∑ ψ : D.V a b c, D.split ψ (D.fuse ψ g) = g := by
  let U : Matrix (Σ c, D.V a b c × D.I c) (D.I a × D.I b) ℂ :=
    Matrix.of fun q x => star (D.E q.2.1 x.1 x.2 q.2.2)
  have h : U * U.conjTranspose = 1 := by
    ext ⟨c, ψ, k⟩ ⟨c', ψ', k'⟩
    have h : (U * U.conjTranspose) ⟨c, ψ, k⟩ ⟨c', ψ', k'⟩ =
        D.fuse ψ (D.split ψ' (Pi.single k' (1 : ℂ))) k := by
      simp [U, Matrix.mul_apply, fuse, split, Pi.single_apply, Fintype.sum_prod_type]
    rw [h, Matrix.one_apply]
    by_cases hc : c' = c
    · subst hc
      rw [fuse_split]
      by_cases hψ : ψ = ψ' <;> simp [hψ, Pi.single_apply]
    · rw [fuse_split_of_ne hc, if_neg (by simp [Ne.symm hc]), Pi.zero_apply]
  have h' := (Matrix.mul_eq_one_comm_of_card_eq _ _ _ (by
    simpa [Fintype.card_sigma] using D.card_eq a b)).1 h
  ext i j
  have := congrFun (congrArg (Matrix.mulVec · fun x => g x.1 x.2) h') (i, j)
  simp only [Matrix.one_mulVec, ← Matrix.mulVec_mulVec] at this
  refine Eq.trans ?_ this
  simp [U, Matrix.mulVec, dotProduct, fuse, split, Fintype.sum_sigma, Fintype.sum_prod_type]

/-! ### The two bracketings -/

variable (D) in
/-- The F-symbols: the component of a left tree in the direction of a right tree. -/
noncomputable def F (a b c u : M) (l : Σ e, D.V a b e × D.V e c u)
    (r : Σ f, D.V a f u × D.V b c f) : ℂ :=
  D.fuse r.2.1 (fun i => D.fuse r.2.2
    (D.split l.2.1 (D.split l.2.2 (Pi.single (D.base u) (1 : ℂ))) i)) (D.base u)

/-- The projection of a left tree onto a right tree is a morphism of representations. -/
theorem fuse_fuse_split_split_rep {e f u u' : M} (ξ : D.V a b e) (η : D.V e c u) (ξ' : D.V a f u')
    (η' : D.V b c f) (s : D.S) (v : D.I u → ℂ) :
    D.fuse ξ' (fun i => D.fuse η' (D.split ξ (D.split η (D.rep u s v)) i)) =
      D.rep u' s (D.fuse ξ' fun i => D.fuse η' (D.split ξ (D.split η v) i)) := by
  have h (i) : D.fuse η' (D.rep b s (D.split ξ (fun e => D.rep c s (D.split η v e)) i)) =
      D.rep f s (D.fuse η' (D.split ξ (D.split η v) i)) := by
    rw [← fuse_rep]
    exact congrArg (fun g => D.fuse η' (D.rep b s g))
      (funext fun j => (map_split (D.rep c s) ξ (D.split η v) i j).symm)
  rw [split_rep, split_rep, ← fuse_rep]
  simp only [map_rep (D.fuse η'), h]

/-- The projection of a left tree onto a right tree with the same total label is the F-symbol. -/
theorem fuse_fuse_split_split {u : M} (l : Σ e, D.V a b e × D.V e c u)
    (r : Σ f, D.V a f u × D.V b c f) (v : D.I u → ℂ) :
    D.fuse r.2.1 (fun i => D.fuse r.2.2 (D.split l.2.1 (D.split l.2.2 v) i)) =
      D.F a b c u l r • v :=
  LinearMap.congr_fun (eq_smul (K := D.fuse r.2.1 ∘ₗ (D.fuse r.2.2).compLeft _ ∘ₗ D.split l.2.1 ∘ₗ
    D.split l.2.2) fun s v => fuse_fuse_split_split_rep l.2.1 l.2.2 r.2.1 r.2.2 s v) v

/-- The projection of a left tree onto a right tree with another total label vanishes. -/
theorem fuse_fuse_split_split_of_ne {e f u u' : M} (h : u ≠ u') (ξ : D.V a b e) (η : D.V e c u)
    (ξ' : D.V a f u') (η' : D.V b c f) (v : D.I u → ℂ) :
    D.fuse ξ' (fun i => D.fuse η' (D.split ξ (D.split η v) i)) = 0 :=
  LinearMap.congr_fun (eq_zero_of_ne (K := D.fuse ξ' ∘ₗ (D.fuse η').compLeft _ ∘ₗ D.split ξ ∘ₗ
    D.split η) (fun s v => fuse_fuse_split_split_rep ξ η ξ' η' s v) h) v

/-- A left tree is the sum of the right trees with the F-symbols as coefficients. -/
theorem split_split {u : M} (l : Σ e, D.V a b e × D.V e c u) (v : D.I u → ℂ) :
    D.split l.2.1 (D.split l.2.2 v) =
      ∑ r : Σ f, D.V a f u × D.V b c f,
        D.F a b c u l r • fun i => D.split r.2.2 (D.split r.2.1 v i) := by
  ext1 i
  rw [← sum_split_fuse (D.split l.2.1 (D.split l.2.2 v) i), Fintype.sum_sigma, Finset.sum_apply]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Fintype.sum_prod_type_right, Finset.sum_apply]
  refine Finset.sum_congr rfl fun η' _ => ?_
  have h := congrFun (sum_split_fuse fun i => D.fuse η' (D.split l.2.1 (D.split l.2.2 v) i)) i
  rw [← h, Finset.sum_eq_single u, Finset.sum_apply, Finset.sum_apply, map_sum]
  · refine Finset.sum_congr rfl fun ξ' _ => ?_
    rw [fuse_fuse_split_split l ⟨f, ξ', η'⟩, map_smul, Pi.smul_apply, map_smul, Pi.smul_apply]
  · intro u' _ hu
    refine Finset.sum_eq_zero fun ξ' _ => ?_
    rw [fuse_fuse_split_split_of_ne hu.symm, map_zero]
  · simp

/-- The component of a right tree in the direction of a left tree. -/
theorem star_F {u : M} (l : Σ e, D.V a b e × D.V e c u) (r : Σ f, D.V a f u × D.V b c f) :
    star (D.F a b c u l r) = D.fuse l.2.2 (D.fuse l.2.1 fun i =>
      D.split r.2.2 (D.split r.2.1 (Pi.single (D.base u) (1 : ℂ)) i)) (D.base u) := by
  simp only [F, fuse, split, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_apply,
    Pi.smul_apply, Finset.mul_sum, star_sum, star_mul', star_star]
  simp only [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv ⟨fun ⟨i, f, j, m, e⟩ => (e, m, i, j, f),
    fun ⟨e, m, i, j, f⟩ => (i, f, j, m, e), fun _ => rfl, fun _ => rfl⟩ _ _ fun x => ?_
  simp only [Equiv.coe_fn_mk]
  ring

/-- The matrices of F-symbols have orthonormal rows. -/
theorem F_mul_star {u : M} (l l' : Σ e, D.V a b e × D.V e c u) :
    ∑ r, D.F a b c u l r * star (D.F a b c u l' r) = if l = l' then 1 else 0 := by
  have h : ∑ r, D.F a b c u l r * star (D.F a b c u l' r) = D.fuse l'.2.2 (D.fuse l'.2.1
      (D.split l.2.1 (D.split l.2.2 (Pi.single (D.base u) (1 : ℂ))))) (D.base u) := by
    rw [split_split]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, star_F]
  rw [h]
  obtain ⟨e, ξ, η⟩ := l
  obtain ⟨e', ξ', η'⟩ := l'
  by_cases he : e = e'
  · subst he
    rw [fuse_split]
    by_cases hξ : ξ' = ξ
    · subst hξ
      rw [if_pos rfl, fuse_split]
      by_cases hη : η' = η
      · simp [hη]
      · simp [hη, Ne.symm hη]
    · simp [hξ, Ne.symm hξ]
  · rw [fuse_split_of_ne he]
    simp [he]

/-- The matrix of F-symbols times its adjoint is the identity. -/
theorem F_mul_conjTranspose (a b c u : M) :
    Matrix.of (D.F a b c u) * (Matrix.of (D.F a b c u)).conjTranspose = 1 := by
  ext l l'
  simpa [Matrix.mul_apply, Matrix.one_apply] using F_mul_star l l'

/-- The two bracketings have equally many trees. -/
theorem card_trees (a b c u : M) : Fintype.card (Σ e, D.V a b e × D.V e c u) =
    Fintype.card (Σ f, D.V a f u × D.V b c f) := by
  have hle (u : M) : Fintype.card (Σ e, D.V a b e × D.V e c u) ≤
      Fintype.card (Σ f, D.V a f u × D.V b c f) :=
    calc _ = (1 : Matrix (Σ e, D.V a b e × D.V e c u) _ ℂ).rank := Matrix.rank_one.symm
      _ ≤ (Matrix.of (D.F a b c u)).rank :=
        F_mul_conjTranspose a b c u ▸ Matrix.rank_mul_le_left _ _
      _ ≤ _ := Matrix.rank_le_card_width _
  have hsum : ∑ u, Fintype.card (Σ e, D.V a b e × D.V e c u) * Fintype.card (D.I u) =
      ∑ u, Fintype.card (Σ f, D.V a f u × D.V b c f) * Fintype.card (D.I u) := by
    simp only [Fintype.card_sigma, Fintype.card_prod, Finset.sum_mul]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    simp only [mul_right_comm _ (Fintype.card (D.V b c _)), ← Finset.sum_mul, D.card_eq]
    simp only [mul_assoc, ← Finset.mul_sum, D.card_eq]
    simp only [mul_comm (Fintype.card (D.I _)) (Fintype.card (D.V b c _)), ← mul_assoc,
      ← Finset.sum_mul, D.card_eq]
  exact Nat.eq_of_mul_eq_mul_right (Fintype.card_pos_iff.2 ⟨D.base u⟩)
    ((Finset.sum_eq_sum_iff_of_le fun u _ => Nat.mul_le_mul_right _ (hle u)).1 hsum u
      (Finset.mem_univ u))

/-- The matrices of F-symbols have orthonormal columns. -/
theorem star_F_mul {u : M} (r r' : Σ f, D.V a f u × D.V b c f) :
    ∑ l, star (D.F a b c u l r) * D.F a b c u l r' = if r = r' then 1 else 0 := by
  have h := congrFun₂ ((Matrix.mul_eq_one_comm_of_card_eq _ _ _ (D.card_trees a b c u)).1
    (F_mul_conjTranspose a b c u)) r r'
  simpa [Matrix.mul_apply, Matrix.one_apply] using h

/-- The triangle equation. -/
theorem triangle {u : M} (ψ : D.V a b u) :
    D.F a D.one b u ⟨a, D.unitL a, ψ⟩ ⟨b, ψ, D.unitR b⟩ = 1 := by
  have h : D.fuse ψ (D.split ψ (Pi.single (D.base u) (1 : ℂ))) (D.base u) = 1 := by
    rw [fuse_split, if_pos rfl, Pi.single_eq_same]
  refine Eq.trans ?_ h
  have hU : Finset.univ = {D.base D.one} :=
    Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_univ _, fun i _ => D.eq_base_one i⟩
  simp [F, fuse, split, D.E_unitL, D.E_unitR, hU]

/-- A left tree of functions is the sum of the right trees with the F-symbols as coefficients. -/
theorem split_split_fun {Y : Type*} {u : M} (l : Σ e, D.V a b e × D.V e c u) (v : D.I u → Y → ℂ) :
    D.split l.2.1 (D.split l.2.2 v) =
      ∑ r : Σ f, D.V a f u × D.V b c f,
        D.F a b c u l r • fun i => D.split r.2.2 (D.split r.2.1 v i) := by
  ext i j m y
  have h := congrFun₃ (split_split l fun k => v k y) i j m
  simpa [split, Finset.sum_apply] using h

/-- The pentagon equation. -/
theorem pentagon {x y z w u p q s t : M} (a : D.V x y p) (b : D.V p z q) (c : D.V q w u)
    (a' : D.V x s u) (b' : D.V y t s) (c' : D.V z w t) :
    ∑ g : D.V p t u, D.F p z w u ⟨q, b, c⟩ ⟨t, g, c'⟩ * D.F x y t u ⟨p, a, g⟩ ⟨s, a', b'⟩ =
      ∑ r : M, ∑ h : D.V x r q, ∑ i : D.V y z r, ∑ j : D.V r w s,
        D.F x y z q ⟨p, a, b⟩ ⟨r, h, i⟩ * D.F x r w u ⟨q, h, c⟩ ⟨s, a', j⟩ *
          D.F y z w s ⟨r, i, j⟩ ⟨t, b', c'⟩ := by
  let v : D.I u → ℂ := Pi.single (D.base u) 1
  have hv : v (D.base u) = 1 := Pi.single_eq_same _ _
  let Q : (D.I y → D.I z → D.I w → ℂ) →ₗ[ℂ] (D.I s → ℂ) := D.fuse b' ∘ₗ (D.fuse c').compLeft _
  let L : (D.I x → D.I y → D.I z → D.I w → ℂ) →ₗ[ℂ] (D.I u → ℂ) := D.fuse a' ∘ₗ Q.compLeft _
  trans L (D.split a (D.split b (D.split c v))) (D.base u)
  · have hL (t') (g : D.V p t' u) (c'' : D.V z w t') :
        L (D.split a fun k => D.split c'' (D.split g v k)) = D.fuse a' fun i =>
          D.fuse b' fun j => D.fuse c' (D.split c'' (D.split a (D.split g v) i j)) :=
      congrArg (D.fuse a') <| funext fun i => congrArg (D.fuse b') <| funext fun j =>
        congrArg (D.fuse c') (map_split (D.split c'') a (D.split g v) i j).symm
    rw [split_split ⟨q, b, c⟩]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hL]
    rw [Fintype.sum_sigma, Finset.sum_eq_single t _ (by simp), Fintype.sum_prod_type]
    · refine Finset.sum_congr rfl fun g _ => ?_
      rw [Finset.sum_eq_single c' _ (by simp)]
      · have h := fuse_fuse_split_split ⟨p, a, g⟩ ⟨s, a', b'⟩ v
        simp only [fuse_split, if_true, h, Pi.smul_apply, hv, smul_eq_mul, mul_one]
      · intro c'' _ hc
        simp [fuse_split, hc.symm, ← Pi.zero_def]
    · intro t' _ ht
      simp [fuse_split_of_ne ht, ← Pi.zero_def]
  · have hR (r : M) (h : D.V x r q) (i : D.V y z r) :
        L (fun k => D.split i (D.split h (D.split c v) k)) (D.base u) = ∑ j : D.V r w s,
          D.F x r w u ⟨q, h, c⟩ ⟨s, a', j⟩ * D.F y z w s ⟨r, i, j⟩ ⟨t, b', c'⟩ := by
      have hL (s') (a'' : D.V x s' u) (j : D.V r w s') :
          (L ∘ₗ (D.split i).compLeft _) (fun k => D.split j (D.split a'' v k)) =
            D.fuse a' fun k => D.fuse b' fun k' =>
              D.fuse c' (D.split i (D.split j (D.split a'' v k)) k') := rfl
      have hz (z : ℂ) (a'' : D.V x s u) : D.fuse a' (fun k => z • D.split a'' v k) =
          if a' = a'' then z • v else 0 := by
        refine (map_smul (D.fuse a') z (D.split a'' v)).trans ?_
        rw [fuse_split, smul_ite, smul_zero]
      change (L ∘ₗ (D.split i).compLeft _) (D.split h (D.split c v)) _ = _
      rw [split_split ⟨q, h, c⟩]
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hL]
      rw [Fintype.sum_sigma, Finset.sum_eq_single s _ (by simp), Fintype.sum_prod_type,
        Finset.sum_eq_single a' _ (by simp)]
      · refine Finset.sum_congr rfl fun j _ => congrArg (_ * ·) ?_
        simp only [fun k => fuse_fuse_split_split ⟨r, i, j⟩ ⟨t, b', c'⟩ (D.split a' v k), hz,
          if_true, Pi.smul_apply, hv, smul_eq_mul, mul_one]
      · refine fun a'' _ ha => Finset.sum_eq_zero fun j _ => mul_eq_zero_of_right _ ?_
        simp only [fun k => fuse_fuse_split_split ⟨r, i, j⟩ ⟨t, b', c'⟩ (D.split a'' v k), hz,
          if_neg ha.symm, Pi.zero_apply]
      · refine fun s' _ hs => Finset.sum_eq_zero fun S _ => mul_eq_zero_of_right _ ?_
        simp only [fun k => fuse_fuse_split_split_of_ne hs i S.2 b' c' (D.split S.1 v k)]
        exact congrFun (map_zero (D.fuse a')) _
    rw [split_split_fun ⟨p, a, b⟩]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hR]
    simp only [Fintype.sum_sigma, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]

/-- The amplitude of the duality axiom. -/
theorem F_cup (a : M) :
    D.F a (D.dual a) a a ⟨D.one, D.cup a, D.unitR a⟩ ⟨D.one, D.unitL a, D.cupRev a⟩ =
    ∑ j, star (D.E (D.cupRev a) j (D.base a) (D.base D.one)) *
      D.E (D.cup a) (D.base a) j (D.base D.one) := by
  have hU : Finset.univ = {D.base D.one} :=
    Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_univ _, fun i _ => D.eq_base_one i⟩
  simp [F, fuse, split, D.E_unitL, D.E_unitR, hU, Pi.single_apply]

variable (D) in
/-- The fusion theory of the representations. -/
noncomputable def theory : FusionTheory M where
  V := D.V
  one := D.one
  dual := D.dual
  F := D.F
  unitL := D.unitL
  unitR := D.unitR
  cup := D.cup
  cupRev := D.cupRev
  unitL_unique := D.unitL_unique
  unitR_unique := D.unitR_unique
  vacuum_right := D.vacuum_right
  vacuum_left := D.vacuum_left
  F_mul_star _ _ _ _ := F_mul_star
  star_F_mul _ _ _ _ := star_F_mul
  triangle _ _ _ := triangle
  pentagon _ _ _ _ _ _ _ _ _ := pentagon
  duality a := F_cup a ▸ D.duality a

/-! ### The braiding -/

variable (D) in
/-- The matrix of the exchange of two factors. -/
noncomputable def R (a b c : M) : Matrix (D.V a b c) (D.V b a c) ℂ :=
  Matrix.of fun ψ ψ' =>
    D.fuse ψ' (swap (D.split ψ (Pi.single (D.base c) (1 : ℂ)))) (D.base c)

/-- An entry of the matrix of the exchange. -/
theorem R_apply (ψ : D.V a b c) (ψ' : D.V b a c) : D.R a b c ψ ψ' =
    ∑ j, ∑ i, star (D.E ψ' j i (D.base c)) * D.E ψ i j (D.base c) := by
  simp [R, fuse, split, swap, Pi.single_apply]

/-- The exchange of the factors of a splitting is a morphism of representations. -/
theorem fuse_swap_split_rep {c' : M} (ψ : D.V a b c) (ψ' : D.V b a c') (s : D.S) (f : D.I c → ℂ) :
    (D.fuse ψ' ∘ₗ swap ∘ₗ D.split ψ) (D.rep c s f) =
      D.rep c' s ((D.fuse ψ' ∘ₗ swap ∘ₗ D.split ψ) f) := by
  refine Eq.trans (congrArg (fun g => D.fuse ψ' (swap g)) (split_rep ψ s f))
    (Eq.trans (congrArg (D.fuse ψ') ?_) (fuse_rep ψ' s (swap (D.split ψ f))))
  ext j i
  simp only [swap, rep, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_smul, mul_comm]

/-- The component of an exchanged splitting in the direction of a splitting. -/
theorem fuse_swap_split (ψ : D.V a b c) (ψ' : D.V b a c) (f : D.I c → ℂ) :
    D.fuse ψ' (swap (D.split ψ f)) = D.R a b c ψ ψ' • f :=
  LinearMap.congr_fun (eq_smul (fuse_swap_split_rep ψ ψ')) f

/-- An exchanged splitting is orthogonal to the splittings of other labels. -/
theorem fuse_swap_split_of_ne {c' : M} (h : c ≠ c') (ψ : D.V a b c) (ψ' : D.V b a c')
    (f : D.I c → ℂ) : D.fuse ψ' (swap (D.split ψ f)) = 0 :=
  LinearMap.congr_fun (eq_zero_of_ne (fuse_swap_split_rep ψ ψ') h) f

/-- An exchanged splitting is the sum of the splittings with the coefficients of the exchange. -/
theorem swap_split (ψ : D.V a b c) (f : D.I c → ℂ) :
    swap (D.split ψ f) = ∑ ψ' : D.V b a c, D.R a b c ψ ψ' • D.split ψ' f := by
  rw [← sum_split_fuse (swap (D.split ψ f)), Finset.sum_eq_single c _ (by simp)]
  · simp only [fuse_swap_split, map_smul]
  · intro c' _ hc
    simp only [fuse_swap_split_of_ne hc.symm, map_zero, Finset.sum_const_zero]

/-- An exchanged splitting of functions. -/
theorem swap_split_fun {Y : Type*} (ψ : D.V a b c) (f : D.I c → Y → ℂ) :
    swap (D.split ψ f) = ∑ ψ' : D.V b a c, D.R a b c ψ ψ' • D.split ψ' f := by
  ext j i y
  simpa [split, swap, Finset.sum_apply] using congrFun₂ (swap_split ψ fun k => f k y) j i

/-- The exchange of `b` and `a` is the adjoint of that of `a` and `b`. -/
theorem conjTranspose_R (a b c : M) : (D.R a b c).conjTranspose = D.R b a c := by
  ext ψ' ψ
  rw [Matrix.conjTranspose_apply, R_apply, R_apply, star_sum, Finset.sum_comm]
  simp only [star_sum, star_mul', star_star, mul_comm]

/-- Two exchanges are the identity. -/
theorem R_mul_R (a b c : M) : D.R a b c * D.R b a c = 1 := by
  ext ψ ψ''
  let v : D.I c → ℂ := Pi.single (D.base c) 1
  have hv : v (D.base c) = 1 := Pi.single_eq_same _ _
  have h : D.split ψ v = ∑ ψ', D.R a b c ψ ψ' • swap (D.split ψ' v) := by
    simp only [← map_smul swap, ← map_sum, ← swap_split]
    rfl
  have h' := congrFun (congrArg (D.fuse ψ'') h) (D.base c)
  simp only [fuse_split, map_sum, map_smul, fuse_swap_split, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, hv, mul_one] at h'
  rw [Matrix.mul_apply, ← h', Matrix.one_apply]
  split_ifs with h₁ h₂ h₂
  · exact hv
  · exact (h₂ h₁.symm).elim
  · exact (h₁ h₂.symm).elim
  · rfl

/-- The hexagon equation. -/
theorem hexagon {x y z u p q : M} (i : D.V x y p) (j : D.V p z u) (k : D.V y q u) (l : D.V z x q) :
    ∑ i' : D.V y x p, ∑ m : D.V x z q,
        D.R x y p i i' * D.F y x z u ⟨p, i', j⟩ ⟨q, k, m⟩ * D.R x z q m l =
      ∑ r : M, ∑ g : D.V x r u, ∑ h : D.V y z r, ∑ g' : D.V r x u,
        D.F x y z u ⟨p, i, j⟩ ⟨r, g, h⟩ * D.R x r u g g' * D.F y z x u ⟨r, h, g'⟩ ⟨q, k, l⟩ := by
  let v : D.I u → ℂ := Pi.single (D.base u) 1
  have hv : v (D.base u) = 1 := Pi.single_eq_same _ _
  let L : (D.I y → D.I x → D.I z → ℂ) →ₗ[ℂ] (D.I u → ℂ) := D.fuse k ∘ₗ (D.fuse l ∘ₗ swap).compLeft _
  trans L (swap (D.split i (D.split j v))) (D.base u)
  · rw [swap_split_fun]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i' _ => ?_
    simp only [mul_assoc, ← Finset.mul_sum]
    congr 1
    have hL (q') (k' : D.V y q' u) (m : D.V x z q') :
        L (fun b => D.split m (D.split k' v b)) = D.fuse k fun b =>
          D.fuse l (swap (D.split m (D.split k' v b))) := rfl
    have hz (w : ℂ) (k' : D.V y q u) : D.fuse k (fun b => w • D.split k' v b) =
        if k = k' then w • v else 0 := by
      refine (map_smul (D.fuse k) w (D.split k' v)).trans ?_
      rw [fuse_split, smul_ite, smul_zero]
    rw [split_split ⟨p, i', j⟩]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hL]
    rw [Fintype.sum_sigma, Finset.sum_eq_single q _ (by simp), Fintype.sum_prod_type,
      Finset.sum_eq_single k _ (by simp)]
    · simp only [fuse_swap_split, hz, if_true, Pi.smul_apply, hv, smul_eq_mul, mul_one]
    · refine fun k' _ hk => Finset.sum_eq_zero fun m _ => mul_eq_zero_of_right _ ?_
      simp only [fuse_swap_split, hz, if_neg hk.symm, Pi.zero_apply]
    · refine fun q' _ hq => Finset.sum_eq_zero fun S _ => mul_eq_zero_of_right _ ?_
      simp only [fuse_swap_split_of_ne hq]
      exact congrFun (map_zero (D.fuse k)) _
  · rw [split_split ⟨p, i, j⟩]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp only [Fintype.sum_sigma, Fintype.sum_prod_type, mul_assoc, ← Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun g _ =>
      Finset.sum_congr rfl fun h _ => congrArg (_ * ·) ?_
    have hL : L (swap fun a => D.split h (D.split g v a)) =
        (D.fuse k ∘ₗ (D.fuse l).compLeft _) (D.split h (swap (D.split g v))) := by
      refine congrArg (D.fuse k) (funext fun b => congrArg (D.fuse l) (funext₂ fun c a => ?_))
      simp [split, swap, Finset.sum_apply]
    rw [hL, swap_split]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun g' _ => congrArg (_ * ·) ?_
    have h' := congrFun (fuse_fuse_split_split ⟨r, h, g'⟩ ⟨q, k, l⟩ v) (D.base u)
    rw [Pi.smul_apply, hv, smul_eq_mul, mul_one] at h'
    exact h'.symm

/-- The hexagon equation for the clockwise exchanges. -/
theorem hexagon_clockwise {x y z u p q : M} (i : D.V x y p) (j : D.V p z u) (k : D.V y q u)
    (l : D.V z x q) : ∑ i' : D.V y x p, ∑ m : D.V x z q,
        (D.R y x p).conjTranspose i i' * D.F y x z u ⟨p, i', j⟩ ⟨q, k, m⟩ *
          (D.R z x q).conjTranspose m l =
      ∑ r : M, ∑ g : D.V x r u, ∑ h : D.V y z r, ∑ g' : D.V r x u,
        D.F x y z u ⟨p, i, j⟩ ⟨r, g, h⟩ * (D.R r x u).conjTranspose g g' *
          D.F y z x u ⟨r, h, g'⟩ ⟨q, k, l⟩ := by
  simp only [conjTranspose_R]
  exact hexagon i j k l

variable (D) in
/-- The symmetric braiding that exchanges the factors of a product of representations. -/
noncomputable def braiding : D.theory.Braiding where
  R := D.R
  R_mul_conjTranspose a b c := (congrArg (_ * ·) (conjTranspose_R a b c)).trans (R_mul_R a b c)
  conjTranspose_mul_R a b c := (congrArg (· * _) (conjTranspose_R a b c)).trans (R_mul_R b a c)
  hexagon _ _ _ _ _ _ := hexagon
  hexagon_clockwise _ _ _ _ _ _ := hexagon_clockwise

end MonomialFamily

end FusionTheory
