/-
Biproducts in the category of finite-dimensional representations of an algebra, and the
representations of a product of matrix algebras.
-/
import Canon.Lemmas.Hopf.FDRepSemisimple
import Canon.Lemmas.SemisimpleAbelian.Fusion
import Canon.Lemmas.TensorCat.SimpleClassSum
import Canon.Lemmas.Tilting.Representation
import Mathlib.Algebra.Algebra.Pi
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Representations of a product of matrix algebras

Let `A` be an algebra over a field `k` with an isomorphism `e` onto a product of `N` matrix
algebras `Mat_{d j}(k)`.

* `Hopf.FDRep.hasFiniteBiproducts`: the category `Hopf.FDRep k A` has finite biproducts (for
  every algebra `A`); `Hopf.FDRep.finrank_of_isBilimit`: the dimension is additive on them.
* `Hopf.FDRep.block e j`: the `j`-th block, the column vectors of the `j`-th matrix algebra.
* `Hopf.FDRep.block_end_eq_smul`, `Hopf.FDRep.block_hom_eq_zero`: the endomorphisms of a block
  are the scalars, and there are no non-zero morphisms between different blocks.
* `Hopf.FDRep.exists_bicone_block`: every representation is a finite biproduct of blocks.
* `Hopf.FDRep.simple_block`, `Hopf.FDRep.exists_iso_block_of_simple`, `Hopf.FDRep.rank_eq`: the
  blocks are the simple objects up to isomorphism, so that the rank is `N`.

The decomposition is by matrix units: with `E_{rs}` the matrix units of the block `j` and `z`
a fixed index, a basis `w_t` of the range of `E_{zz}` on a representation `M` gives the
morphisms `v ↦ ∑ r, v r • E_{rz} w_t` from the block to `M`, and the coordinates of
`E_{zr} m` in that basis give the morphisms back.
-/

namespace Hopf

universe u v

open CategoryTheory CategoryTheory.Limits

namespace FDRep

variable {k : Type u} {A : Type v} [Field k] [Ring A] [Algebra k A]

section Biproducts

variable (k A) in
/-- The representation on the zero space. -/
def zeroRep : FDRep k A where
  V := PUnit
  ρ :=
    { toFun := fun _ => 0
      map_one' := Subsingleton.elim _ _
      map_mul' := fun _ _ => Subsingleton.elim _ _
      map_zero' := rfl
      map_add' := fun _ _ => Subsingleton.elim _ _
      commutes' := fun _ => Subsingleton.elim _ _ }

/-- The representation on the zero space is a zero object. -/
theorem isZero_zeroRep : IsZero (zeroRep k A) := by
  rw [IsZero.iff_id_eq_zero]
  exact hom_ext (LinearMap.ext fun x => Subsingleton.elim (α := PUnit) _ _)

instance instHasZeroObject : HasZeroObject (FDRep k A) :=
  ⟨⟨zeroRep k A, isZero_zeroRep⟩⟩

/-- The direct sum of two representations, with its inclusions and projections. -/
def prodBicone (M N : FDRep k A) : BinaryBicone M N where
  pt := prod M N
  fst := ⟨LinearMap.fst k M.V N.V, mem_intertwiners (isRepHom_fst M.ρ N.ρ)⟩
  snd := ⟨LinearMap.snd k M.V N.V, mem_intertwiners (isRepHom_snd M.ρ N.ρ)⟩
  inl := ⟨LinearMap.inl k M.V N.V, mem_intertwiners (isRepHom_inl M.ρ N.ρ)⟩
  inr := ⟨LinearMap.inr k M.V N.V, mem_intertwiners (isRepHom_inr M.ρ N.ρ)⟩
  inl_fst := hom_ext (LinearMap.ext fun _ => rfl)
  inl_snd := hom_ext (LinearMap.ext fun _ => rfl)
  inr_fst := hom_ext (LinearMap.ext fun _ => rfl)
  inr_snd := hom_ext (LinearMap.ext fun _ => rfl)

/-- Isomorphic representations have the same dimension. -/
theorem finrank_eq_of_iso {M N : FDRep k A} (φ : M ≅ N) :
    Module.finrank k M.V = Module.finrank k N.V :=
  (linearEquivOfIso φ).finrank_eq

/-- The direct sum of two representations is their biproduct. -/
def prodBiconeIsBilimit (M N : FDRep k A) : (prodBicone M N).IsBilimit :=
  isBinaryBilimitOfTotal _ (hom_ext (LinearMap.ext fun x => by
    change (x.1, (0 : N.V)) + ((0 : M.V), x.2) = x
    ext <;> simp))

instance instHasBinaryBiproducts : HasBinaryBiproducts (FDRep k A) :=
  ⟨fun M N => HasBinaryBiproduct.mk
    { bicone := prodBicone M N
      isBilimit := prodBiconeIsBilimit M N }⟩

/-- The dimension of a biproduct of two representations is the sum of the dimensions. -/
theorem finrank_of_isBilimit {M N : FDRep k A} (b : BinaryBicone M N) (hb : b.IsBilimit) :
    Module.finrank k b.pt.V = Module.finrank k M.V + Module.finrank k N.V :=
  (finrank_eq_of_iso (hb.isLimit.conePointUniqueUpToIso (prodBiconeIsBilimit M N).isLimit)).trans
    Module.finrank_prod

/-- The category of finite-dimensional representations of an algebra has finite
biproducts. -/
instance hasFiniteBiproducts : HasFiniteBiproducts (FDRep k A) :=
  have : HasFiniteProducts (FDRep k A) := hasFiniteProducts_of_has_binary_and_terminal
  HasFiniteBiproducts.of_hasFiniteProducts

end Biproducts

section Blocks

variable {N : ℕ} {d : Fin N → ℕ}
  (e : A ≃ₐ[k] ∀ j : Fin N, Matrix (Fin (d j)) (Fin (d j)) k)

/-- The element of the algebra that is the matrix unit `E_{rs}` in the block `j` and zero
in the other blocks. -/
def matUnit (j : Fin N) (r s : Fin (d j)) : A :=
  e.symm (Pi.single j (Matrix.single r s 1))

/-- The matrix unit `E_{rs}` of the block `j`, seen in the product of matrix algebras. -/
theorem map_matUnit (j : Fin N) (r s : Fin (d j)) :
    e (matUnit e j r s) = Pi.single j (Matrix.single r s 1) :=
  e.apply_symm_apply _

/-- The product of two matrix units of the same block. -/
theorem matUnit_mul_matUnit (j : Fin N) (r s t u : Fin (d j)) :
    matUnit e j r s * matUnit e j t u = if s = t then matUnit e j r u else 0 := by
  apply e.injective
  rw [map_mul, map_matUnit, map_matUnit, ← Pi.single_mul]
  split_ifs with h
  · subst h
    rw [Matrix.single_mul_single_same, mul_one, map_matUnit]
  · rw [Matrix.single_mul_single_of_ne _ _ _ _ h, Pi.single_zero, map_zero]

/-- Matrix units of different blocks multiply to zero. -/
theorem matUnit_mul_matUnit_of_ne {i j : Fin N} (h : i ≠ j) (r s : Fin (d i))
    (t u : Fin (d j)) : matUnit e i r s * matUnit e j t u = 0 := by
  apply e.injective
  rw [map_mul, map_matUnit, map_matUnit, map_zero]
  funext l
  by_cases hl : l = i
  · subst hl
    rw [Pi.mul_apply, Pi.single_eq_of_ne h, mul_zero, Pi.zero_apply]
  · rw [Pi.mul_apply, Pi.single_eq_of_ne hl, zero_mul, Pi.zero_apply]

/-- The diagonal matrix units of all the blocks add up to one. -/
theorem sum_matUnit : ∑ j, ∑ r, matUnit e j r r = 1 := by
  apply e.injective
  rw [map_sum, map_one]
  funext l
  rw [Finset.sum_apply, Finset.sum_eq_single l]
  · rw [map_sum, Finset.sum_apply]
    simp only [map_matUnit, Pi.single_eq_same]
    rw [Matrix.sum_single_one, Pi.one_apply]
  · intro j _ hj
    rw [map_sum, Finset.sum_apply]
    exact Finset.sum_eq_zero fun r _ => by rw [map_matUnit, Pi.single_eq_of_ne hj.symm]
  · intro h
    exact absurd (Finset.mem_univ l) h

/-- An element times a matrix unit, in terms of the entries of its `j`-th component. -/
theorem mul_matUnit (a : A) (j : Fin N) (s t : Fin (d j)) :
    a * matUnit e j s t = ∑ r, e a j r s • matUnit e j r t := by
  apply e.injective
  rw [map_mul, map_sum, map_matUnit]
  funext l
  rw [Finset.sum_apply]
  by_cases hl : l = j
  · subst hl
    simp only [map_smul, map_matUnit, Pi.mul_apply, Pi.smul_apply, Pi.single_eq_same]
    ext x y
    rw [Matrix.sum_apply]
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
    by_cases hy : t = y
    · simp [hy]
    · simp [hy]
  · rw [Pi.mul_apply, Pi.single_eq_of_ne hl, mul_zero]
    exact (Finset.sum_eq_zero fun r _ => by
      rw [map_smul, map_matUnit, Pi.smul_apply, Pi.single_eq_of_ne hl, smul_zero]).symm

/-- A matrix unit times an element, in terms of the entries of its `j`-th component. -/
theorem matUnit_mul (a : A) (j : Fin N) (t r : Fin (d j)) :
    matUnit e j t r * a = ∑ s, e a j r s • matUnit e j t s := by
  apply e.injective
  rw [map_mul, map_sum, map_matUnit]
  funext l
  rw [Finset.sum_apply]
  by_cases hl : l = j
  · subst hl
    simp only [map_smul, map_matUnit, Pi.mul_apply, Pi.smul_apply, Pi.single_eq_same]
    ext x y
    rw [Matrix.sum_apply]
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
    by_cases hx : t = x
    · simp [hx]
    · simp [hx]
  · rw [Pi.mul_apply, Pi.single_eq_of_ne hl, zero_mul]
    exact (Finset.sum_eq_zero fun s _ => by
      rw [map_smul, map_matUnit, Pi.smul_apply, Pi.single_eq_of_ne hl, smul_zero]).symm

/-- The action of the algebra on the column vectors of the `j`-th matrix algebra: an
element acts by its `j`-th component. -/
noncomputable def blockRep (j : Fin N) : A →ₐ[k] Module.End k (Fin (d j) → k) :=
  (Matrix.toLinAlgEquiv' : Matrix (Fin (d j)) (Fin (d j)) k ≃ₐ[k] _).toAlgHom.comp
    ((Pi.evalAlgHom k (fun j : Fin N => Matrix (Fin (d j)) (Fin (d j)) k) j).comp e.toAlgHom)

/-- An element of the algebra acts on column vectors by its `j`-th component. -/
theorem blockRep_apply (j : Fin N) (a : A) (v : Fin (d j) → k) :
    blockRep e j a v = (e a j).mulVec v := rfl

/-- The matrix unit `E_{rs}` of the block `j` sends a column vector `v` to `v s` times the
`r`-th basis vector. -/
theorem blockRep_matUnit (j : Fin N) (r s : Fin (d j)) (v : Fin (d j) → k) :
    blockRep e j (matUnit e j r s) v = v s • Pi.single r (1 : k) := by
  rw [blockRep_apply, map_matUnit, Pi.single_eq_same, Matrix.single_mulVec_eq, one_mul]

/-- The matrix units of another block act by zero. -/
theorem blockRep_matUnit_of_ne {i j : Fin N} (h : i ≠ j) (r s : Fin (d i))
    (v : Fin (d j) → k) : blockRep e j (matUnit e i r s) v = 0 := by
  rw [blockRep_apply, map_matUnit, Pi.single_eq_of_ne h.symm, Matrix.zero_mulVec]

/-- A homomorphism between the column vectors of different blocks is zero. -/
theorem eq_zero_of_isRepHom_blockRep {i j : Fin N} (h : i ≠ j)
    {f : (Fin (d i) → k) →ₗ[k] (Fin (d j) → k)}
    (hf : IsRepHom (blockRep e i) (blockRep e j) f) : f = 0 := by
  refine LinearMap.ext fun v => ?_
  have h1 : blockRep e i (∑ r, matUnit e i r r) v = v := by
    rw [blockRep_apply, map_sum, Finset.sum_apply]
    simp only [map_matUnit, Pi.single_eq_same]
    rw [Matrix.sum_single_one, Matrix.one_mulVec]
  have h2 : blockRep e j (∑ r, matUnit e i r r) (f v) = 0 := by
    rw [map_sum, LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun r _ => blockRep_matUnit_of_ne e h r r _
  rw [LinearMap.zero_apply, ← h2, ← hf.apply, h1]

/-- An endomorphism of the column vectors of a block is a scalar. -/
theorem eq_smul_id_of_isRepHom_blockRep (j : Fin N) (z : Fin (d j))
    {f : (Fin (d j) → k) →ₗ[k] (Fin (d j) → k)}
    (hf : IsRepHom (blockRep e j) (blockRep e j) f) :
    f = (f (Pi.single z 1) z) • LinearMap.id := by
  refine LinearMap.ext fun v => ?_
  have key : ∀ s : Fin (d j), f (Pi.single s (1 : k)) =
      (f (Pi.single z 1) z) • (Pi.single s (1 : k) : Fin (d j) → k) := by
    intro s
    have h1 : blockRep e j (matUnit e j s z) (Pi.single z (1 : k)) = Pi.single s (1 : k) := by
      rw [blockRep_matUnit, Pi.single_eq_same, one_smul]
    rw [← h1, hf.apply, blockRep_matUnit, h1]
  have hv : v = ∑ s, v s • (Pi.single s (1 : k) : Fin (d j) → k) := by
    funext x
    simp [Finset.sum_apply, Pi.single_apply]
  rw [LinearMap.smul_apply, LinearMap.id_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  conv_rhs => rw [hv, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_smul, key s, smul_comm]

section Decomposition

variable {V : Type*} [AddCommGroup V] [Module k V] (ρ : A →ₐ[k] Module.End k V)

/-- The homomorphism from the column vectors of the block `j` to a representation that
sends the basis vector `r` to `E_{rz} w`. -/
noncomputable def blockIncl (j : Fin N) (z : Fin (d j)) (w : V) : (Fin (d j) → k) →ₗ[k] V :=
  ∑ r, (LinearMap.proj r : (Fin (d j) → k) →ₗ[k] k).smulRight (ρ (matUnit e j r z) w)

/-- The value of `blockIncl` on a column vector. -/
theorem blockIncl_apply (j : Fin N) (z : Fin (d j)) (w : V) (v : Fin (d j) → k) :
    blockIncl e ρ j z w v = ∑ r, v r • ρ (matUnit e j r z) w := by
  rw [blockIncl, LinearMap.sum_apply]
  rfl

/-- `blockIncl` is a homomorphism of representations. -/
theorem isRepHom_blockIncl (j : Fin N) (z : Fin (d j)) (w : V) :
    IsRepHom (blockRep e j) ρ (blockIncl e ρ j z w) := by
  intro a
  refine LinearMap.ext fun v => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, blockIncl_apply, blockIncl_apply, map_sum]
  simp only [map_smul, ← Module.End.mul_apply, ← map_mul, mul_matUnit, map_sum,
    LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum, blockRep_apply,
    Matrix.mulVec, dotProduct, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  rw [smul_smul, mul_comm]

/-- The homomorphism from a representation to the column vectors of the block `j` whose
`r`-th coordinate is the functional `φ` after `E_{zr}`. -/
noncomputable def blockProj (j : Fin N) (z : Fin (d j)) (φ : V →ₗ[k] k) :
    V →ₗ[k] (Fin (d j) → k) :=
  LinearMap.pi fun r => φ ∘ₗ ρ (matUnit e j z r)

/-- The coordinates of a value of `blockProj`. -/
theorem blockProj_apply (j : Fin N) (z : Fin (d j)) (φ : V →ₗ[k] k) (m : V) (r : Fin (d j)) :
    blockProj e ρ j z φ m r = φ (ρ (matUnit e j z r) m) := rfl

/-- `blockProj` is a homomorphism of representations. -/
theorem isRepHom_blockProj (j : Fin N) (z : Fin (d j)) (φ : V →ₗ[k] k) :
    IsRepHom ρ (blockRep e j) (blockProj e ρ j z φ) := by
  intro a
  refine LinearMap.ext fun m => funext fun r => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, blockProj_apply, ← Module.End.mul_apply,
    ← map_mul, matUnit_mul, map_sum, LinearMap.sum_apply, map_sum, blockRep_apply]
  simp only [map_smul, LinearMap.smul_apply, Matrix.mulVec, dotProduct, blockProj_apply,
    smul_eq_mul]

/-- `blockProj` after `blockIncl`, for the same block, is a scalar. -/
theorem blockProj_comp_blockIncl (j : Fin N) (z : Fin (d j)) (φ : V →ₗ[k] k) (w : V) :
    blockProj e ρ j z φ ∘ₗ blockIncl e ρ j z w =
      φ (ρ (matUnit e j z z) w) • LinearMap.id := by
  refine LinearMap.ext fun v => funext fun r => ?_
  rw [LinearMap.comp_apply, blockProj_apply, blockIncl_apply, map_sum, map_sum,
    Finset.sum_eq_single r]
  · rw [map_smul, ← Module.End.mul_apply, ← map_mul, matUnit_mul_matUnit, if_pos rfl, map_smul,
      LinearMap.smul_apply, LinearMap.id_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      mul_comm]
  · intro s _ hs
    rw [map_smul, ← Module.End.mul_apply, ← map_mul, matUnit_mul_matUnit, if_neg (Ne.symm hs),
      map_zero, LinearMap.zero_apply, smul_zero, map_zero]
  · intro h
    exact absurd (Finset.mem_univ r) h

/-- `blockProj` after `blockIncl`, for different blocks, is zero. -/
theorem blockProj_comp_blockIncl_of_ne {i j : Fin N} (h : i ≠ j) (z : Fin (d j))
    (z' : Fin (d i)) (φ : V →ₗ[k] k) (w : V) :
    blockProj e ρ j z φ ∘ₗ blockIncl e ρ i z' w = 0 := by
  refine LinearMap.ext fun v => funext fun r => ?_
  rw [LinearMap.comp_apply, blockProj_apply, blockIncl_apply, map_sum, map_sum]
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [map_smul, ← Module.End.mul_apply, ← map_mul, matUnit_mul_matUnit_of_ne e h.symm, map_zero,
    LinearMap.zero_apply, smul_zero, map_zero]

/-- Every vector of a representation is the sum of its components `E_{rz} E_{zz} E_{zr} m`. -/
theorem sum_matUnit_apply (z : ∀ j, Fin (d j)) (m : V) :
    ∑ j, ∑ r, ρ (matUnit e j r (z j))
      (ρ (matUnit e j (z j) (z j)) (ρ (matUnit e j (z j) r) m)) = m := by
  have h : ∀ j r, ρ (matUnit e j r (z j)) (ρ (matUnit e j (z j) (z j))
      (ρ (matUnit e j (z j) r) m)) = ρ (matUnit e j r r) m := by
    intro j r
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul,
      matUnit_mul_matUnit, if_pos rfl, matUnit_mul_matUnit, if_pos rfl]
  simp only [h]
  simp only [← LinearMap.sum_apply, ← map_sum]
  rw [sum_matUnit, map_one, Module.End.one_apply]

/-- The coordinates, in a basis of the range of an endomorphism, of a value of the
endomorphism recover that value. -/
theorem sum_coord_rangeRestrict_smul {n : ℕ} (P : Module.End k V)
    (b : Module.Basis (Fin n) k (LinearMap.range P)) (x : V) :
    ∑ t, b.coord t (P.rangeRestrict x) • (b t : V) = P x := by
  have h := congrArg Subtype.val (b.sum_repr (P.rangeRestrict x))
  rw [Submodule.coe_sum] at h
  exact h

end Decomposition

/-- The `j`-th block of a product of matrix algebras, as a representation: the space of
column vectors of the `j`-th matrix algebra, on which an element of the algebra acts by
its `j`-th component. -/
noncomputable def block (j : Fin N) : FDRep k A where
  V := Fin (d j) → k
  ρ := blockRep e j

/-- The dimension of the `j`-th block is the size of the `j`-th matrix algebra. -/
theorem finrank_block (j : Fin N) : Module.finrank k (block e j).V = d j := by
  change Module.finrank k (Fin (d j) → k) = d j
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- There are no non-zero morphisms between different blocks. -/
theorem block_hom_eq_zero {i j : Fin N} (h : i ≠ j) (f : block e i ⟶ block e j) : f = 0 :=
  hom_ext (eq_zero_of_isRepHom_blockRep e h f.2)

/-- The endomorphisms of a block are the scalars. -/
theorem block_end_eq_smul (j : Fin N) (f : block e j ⟶ block e j) :
    ∃ c : k, f = c • 𝟙 (block e j) := by
  by_cases hd : 0 < d j
  · exact ⟨_, hom_ext (eq_smul_id_of_isRepHom_blockRep e j ⟨0, hd⟩ f.2)⟩
  · refine ⟨0, hom_ext (LinearMap.ext fun v => funext fun r => ?_)⟩
    exact absurd (lt_of_le_of_lt (Nat.zero_le _) r.2) hd

/-- A block of positive size is not a zero object. -/
theorem not_isZero_block (hd : ∀ j, 0 < d j) (j : Fin N) : ¬ IsZero (block e j) := by
  intro h
  have h0 := (IsZero.iff_id_eq_zero _).1 h
  have h1 : (Pi.single (⟨0, hd j⟩ : Fin (d j)) (1 : k) : Fin (d j) → k) = 0 :=
    LinearMap.congr_fun (congrArg Subtype.val h0) (Pi.single (⟨0, hd j⟩ : Fin (d j)) (1 : k))
  have h2 :
      (Pi.single (⟨0, hd j⟩ : Fin (d j)) (1 : k) : Fin (d j) → k) ⟨0, hd j⟩ = 0 := by
    rw [h1, Pi.zero_apply]
  rw [Pi.single_eq_same] at h2
  exact one_ne_zero h2

/-- Every representation of a product of matrix algebras of positive sizes is a finite
biproduct of blocks. -/
theorem exists_bicone_block (hd : ∀ j, 0 < d j) (M : FDRep k A) :
    ∃ (n : ℕ) (c : Fin n → Fin N) (b : Bicone fun a => block e (c a)),
      Nonempty b.IsBilimit ∧ Nonempty (M ≅ b.pt) := by
  classical
  let z : ∀ j, Fin (d j) := fun j => ⟨0, hd j⟩
  let P : ∀ j, Module.End k M.V := fun j => M.ρ (matUnit e j (z j) (z j))
  let m : Fin N → ℕ := fun j => Module.finrank k (LinearMap.range (P j))
  let b : ∀ j, Module.Basis (Fin (m j)) k (LinearMap.range (P j)) := fun j =>
    Module.finBasis k _
  have hP : ∀ j (w : LinearMap.range (P j)), P j (w : M.V) = w := by
    rintro j ⟨_, x, rfl⟩
    change M.ρ _ (M.ρ _ x) = M.ρ _ x
    rw [← Module.End.mul_apply, ← map_mul, matUnit_mul_matUnit, if_pos rfl]
  let ι : ∀ p : (Σ j, Fin (m j)), block e p.1 ⟶ M := fun p =>
    ⟨blockIncl e M.ρ p.1 (z p.1) (b p.1 p.2 : M.V),
      mem_intertwiners (isRepHom_blockIncl e M.ρ p.1 (z p.1) _)⟩
  let π : ∀ p : (Σ j, Fin (m j)), M ⟶ block e p.1 := fun p =>
    ⟨blockProj e M.ρ p.1 (z p.1) ((b p.1).coord p.2 ∘ₗ (P p.1).rangeRestrict),
      mem_intertwiners (isRepHom_blockProj e M.ρ p.1 (z p.1) _)⟩
  have hself : ∀ p, ι p ≫ π p = 𝟙 _ := by
    rintro ⟨j, t⟩
    refine hom_ext ?_
    rw [comp_val, id_val]
    refine (blockProj_comp_blockIncl e M.ρ j (z j) _ _).trans ?_
    have h1 : (P j).rangeRestrict (P j (b j t : M.V)) = b j t := Subtype.ext (by
      change P j (P j (b j t : M.V)) = b j t
      rw [hP j (b j t), hP j (b j t)])
    rw [LinearMap.comp_apply, h1, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_eq_same, one_smul]
    rfl
  have hne : ∀ p q, p ≠ q → ι p ≫ π q = 0 := by
    rintro ⟨i, t⟩ ⟨j, t'⟩ hpq
    refine hom_ext ?_
    rw [comp_val, zero_val]
    by_cases hij : i = j
    · subst hij
      have htt : t ≠ t' := fun h => hpq (by rw [h])
      refine (blockProj_comp_blockIncl e M.ρ i (z i) _ _).trans ?_
      have h1 : (P i).rangeRestrict (P i (b i t : M.V)) = b i t := Subtype.ext (by
        change P i (P i (b i t : M.V)) = b i t
        rw [hP i (b i t), hP i (b i t)])
      rw [LinearMap.comp_apply, h1, Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_eq_of_ne htt.symm, zero_smul]
      rfl
    · exact blockProj_comp_blockIncl_of_ne e M.ρ hij _ _ _ _
  have htot : ∑ p, π p ≫ ι p = 𝟙 M := by
    refine hom_ext (LinearMap.ext fun x => ?_)
    have hsum : (∑ p, π p ≫ ι p : M ⟶ M).1 = ∑ p, (π p ≫ ι p).1 :=
      map_sum (intertwiners M M).subtype _ _
    rw [hsum, LinearMap.sum_apply, Fintype.sum_sigma, id_val, LinearMap.id_apply]
    refine Eq.trans ?_ (sum_matUnit_apply e M.ρ z x)
    refine Finset.sum_congr rfl fun j _ => ?_
    have h2 : ∀ t : Fin (m j), (π ⟨j, t⟩ ≫ ι ⟨j, t⟩).1 x =
        ∑ r, M.ρ (matUnit e j r (z j))
          ((b j).coord t ((P j).rangeRestrict (M.ρ (matUnit e j (z j) r) x)) •
            (b j t : M.V)) := by
      intro t
      rw [comp_val, LinearMap.comp_apply]
      refine (blockIncl_apply e M.ρ j (z j) _ _).trans ?_
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [map_smul]
      rfl
    simp only [h2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← map_sum, sum_coord_rangeRestrict_smul]
  let eq : (Σ j, Fin (m j)) ≃ Fin (Fintype.card (Σ j, Fin (m j))) := Fintype.equivFin _
  refine ⟨Fintype.card (Σ j, Fin (m j)), fun a => (eq.symm a).1,
    { pt := M, π := fun a => π (eq.symm a), ι := fun a => ι (eq.symm a),
      ι_π := fun a a' => ?_ }, ⟨isBilimitOfTotal _ ?_⟩, ⟨Iso.refl _⟩⟩
  · by_cases h : a = a'
    · subst h
      rw [dif_pos rfl, hself]
      rfl
    · rw [dif_neg h]
      exact hne _ _ fun h' => h (eq.symm.injective h')
  · exact (Equiv.sum_comp eq.symm fun p => π p ≫ ι p).trans htot

/-- A morphism between blocks is zero or an isomorphism. -/
theorem block_hom_eq_zero_or_isIso (i j : Fin N) (f : block e i ⟶ block e j) :
    f = 0 ∨ IsIso f :=
  SemisimpleAbelian.eq_zero_or_isIso_of_split k (block e) (block_end_eq_smul e)
    (fun _ _ h f => block_hom_eq_zero e h f) i j f

/-- The blocks of a product of matrix algebras of positive sizes are simple objects. -/
theorem simple_block (hd : ∀ j, 0 < d j) (j : Fin N) : Simple (block e j) :=
  SemisimpleAbelian.simple_of_schur (· ∈ Set.range (block e))
    (SemisimpleAbelian.schur_range_of_family (block e) (block_hom_eq_zero_or_isIso e))
    (SemisimpleAbelian.exists_cover_of_forall_bicone _
      (SemisimpleAbelian.forall_bicone_range_of_family (block e) (exists_bicone_block e hd)))
    ⟨j, rfl⟩ (not_isZero_block e hd j)

/-- Every simple representation of a product of matrix algebras of positive sizes is
isomorphic to a block. -/
theorem exists_iso_block_of_simple (hd : ∀ j, 0 < d j) (M : FDRep k A) [Simple M] :
    ∃ j, Nonempty (M ≅ block e j) := by
  obtain ⟨_, ⟨j, rfl⟩, ⟨φ⟩⟩ := SemisimpleAbelian.exists_iso_of_simple
    (· ∈ Set.range (block e))
    (SemisimpleAbelian.schur_range_of_family (block e) (block_hom_eq_zero_or_isIso e))
    (SemisimpleAbelian.exists_cover_of_forall_bicone _
      (SemisimpleAbelian.forall_bicone_range_of_family (block e) (exists_bicone_block e hd))) M
  exact ⟨j, ⟨φ.symm⟩⟩

/-- Different blocks of positive sizes are not isomorphic. -/
theorem eq_of_iso_block (hd : ∀ j, 0 < d j) {i j : Fin N}
    (h : Nonempty (block e i ≅ block e j)) : i = j := by
  obtain ⟨φ⟩ := h
  by_contra hij
  apply not_isZero_block e hd i
  rw [IsZero.iff_id_eq_zero, ← φ.hom_inv_id, block_hom_eq_zero e hij φ.hom, zero_comp]

include e in
/-- The category of finite-dimensional representations of a product of `N` matrix algebras
of positive sizes has `N` isomorphism classes of simple objects. -/
theorem rank_eq (hd : ∀ j, 0 < d j) : TensorCat.rank (FDRep k A) = N := by
  have := simple_block e hd
  rw [TensorCat.rank, TensorCat.SimpleClass.card_eq_of_complete (block e)
    (fun i j h => eq_of_iso_block e hd h) (fun M hM => exists_iso_block_of_simple e hd M),
    Nat.card_eq_fintype_card, Fintype.card_fin]

end Blocks

end FDRep

end Hopf
