/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.TwistedPairing
import Canon.Lemmas.KTheory.CentralIdempotent
import Canon.Lemmas.KTheory.EquivariantTrace
import Canon.Lemmas.KTheory.InvariantIdempotent
import Canon.Lemmas.KTheory.NonUnitalMap
import Canon.Lemmas.KTheory.ProjectiveTwisting
import Canon.Lemmas.KTheory.TwistingFibre
import Canon.Lemmas.FurtherNotions.TwistedPairing.RankZero
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension

/-!
# Twistings by bundles of algebras with fibre `ℂ`

For a twisting whose Hilbert space is `ℂ` a section has a value in `ℂ` at each frame, which
depends only on the point below it.  So a class has a rank at each point, and the rank of an
exterior product is the product of the ranks.

## Main definitions

* `KTheory.CompactOperatorBundle.valueAt`: the value of a section with a unit at a frame.
* `KTheory.CompactOperatorBundle.rankAt`: the rank of a class at a frame.
* `KTheory.equivariantK0.rankHom`: the rank of a class at a character of the algebra.
-/

noncomputable section

open Matrix

namespace KTheory

namespace equivariantK0

variable {G R S : Type*} [Group G] [TopologicalSpace G] [Semiring R] [Algebra ℂ R]
  [Semiring S] [Algebra ℂ S] {α : G →* (R →ₐ[ℂ] R)} {β : G →* (S →ₐ[ℂ] S)}

/-- The rank of a class at a character of the algebra: the trace of the values of an idempotent. -/
def rankHom (t : R →ₐ[ℂ] ℂ) : equivariantK0 α →+ ℂ :=
  traceHom t.toLinearMap fun a b => by simp [mul_comm]

theorem rankHom_of (t : R →ₐ[ℂ] ℂ) (P : EquivariantIdempotent α) :
    rankHom t (of P) = t (Matrix.trace P.matrix) :=
  traceHom_of _ _ P

/-- The rank of an image is the rank at the composite. -/
theorem rankHom_map (f : R →ₐ[ℂ] S) (hf : ∀ g r, f (α g r) = β g (f r)) (t : S →ₐ[ℂ] ℂ)
    (x : equivariantK0 α) : rankHom t (map f hf x) = rankHom (t.comp f) x := by
  have key : (rankHom t).comp (map f hf) = rankHom (α := α) (t.comp f) := hom_ext fun P => by
    rw [AddMonoidHom.comp_apply, map_of, rankHom_of, rankHom_of]
    simp [Matrix.trace, EquivariantIdempotent.map]
    rfl
  exact DFunLike.congr_fun key x

variable {D : Type*} [Semiring D] [Algebra ℂ D] {δ : G →* (D →ₐ[ℂ] D)}

/-- The image of an image is the image under the composite. -/
theorem map_map {γ : G →* (D →ₐ[ℂ] D)} (f : R →ₐ[ℂ] S) (hf : ∀ g r, f (α g r) = β g (f r))
    (h : S →ₐ[ℂ] D) (hh : ∀ g r, h (β g r) = γ g (h r))
    (hhf : ∀ g r, (h.comp f) (α g r) = γ g ((h.comp f) r)) (x : equivariantK0 α) :
    map h hh (map f hf x) = map (h.comp f) hhf x := by
  have key : (map h hh).comp (map f hf) = map (h.comp f) hhf := hom_ext fun P => by
    rw [AddMonoidHom.comp_apply, map_of, map_of, map_of]
    rfl
  exact DFunLike.congr_fun key x

/-- The product of the classes of two idempotents is the class of their product. -/
theorem cross_of (i : CommutingMaps α β δ) (P : EquivariantIdempotent α)
    (Q : EquivariantIdempotent β) : cross i (of P) (of Q) = of (i.prod P Q) :=
  (DFunLike.congr_fun (lift_of _ _ _ P) _).trans (lift_of _ _ _ Q)

/-- The rank of a product is the product of the ranks. -/
theorem rankHom_cross (i : CommutingMaps α β δ) (t : D →ₐ[ℂ] ℂ) (x : equivariantK0 α)
    (y : equivariantK0 β) :
    rankHom t (cross i x y) = rankHom (t.comp i.left) x * rankHom (t.comp i.right) y := by
  have key : (AddMonoidHom.compHom (rankHom t)).comp (cross i) =
      (AddMonoidHom.mul.compl₂ (rankHom (α := β) (t.comp i.right))).comp
        (rankHom (α := α) (t.comp i.left)) := hom_ext fun P => hom_ext fun Q => by
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.compHom_apply_apply, cross_of,
      AddMonoidHom.compl₂_apply, AddMonoidHom.mul_apply, rankHom_of, AlgHom.comp_apply]
    show t (∑ k : Fin (P.rank * Q.rank), i.kron P.matrix Q.matrix k k) = _
    simp only [Matrix.trace, map_sum, Finset.sum_mul_sum,
      CommutingMaps.kron, diag_apply, reindex_apply, submatrix_apply, kroneckerMap_apply]
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by simp
  exact DFunLike.congr_fun (DFunLike.congr_fun key x) y

/-- **Multiplying by a unit idempotent.**  A map `T` that agrees with the right factor on the
part cut out by the fixed central idempotent `left e`, and with a character on the complementary
part, takes the difference of two idempotents with equal characters to the product with `e`. -/
theorem map_sub_eq_cross (i : CommutingMaps α β δ) (e : R) (hee : e * e = e)
    (hαe : ∀ g, α g e = e) (hze : ∀ x, x * i.left e = i.left e * x) (T : S →ₐ[ℂ] D)
    (hT : ∀ g r, T (β g r) = δ g (T r)) (ε : S →ₐ[ℂ] ℂ)
    (hA : ∀ y, T y * i.left e = i.left e * i.right y)
    (hB : ∀ y, T y * i.left (1 + (-1 : ℂ) • e) =
      algebraMap ℂ D (ε y) * i.left (1 + (-1 : ℂ) • e))
    (P Q : EquivariantIdempotent β) (σ : Fin P.rank ≃ Fin Q.rank)
    (hm : Q.matrix.map ε = reindex σ σ (P.matrix.map ε))
    (hr : ∀ g, Q.rep g = reindex σ σ (P.rep g)) :
    map T hT (of P - of Q) =
      cross i (of (EquivariantIdempotent.ofInvariant α e hee hαe)) (of P - of Q) := by
  let c : R := 1 + (-1 : ℂ) • e
  have h1 : e + c = 1 := by simp only [c]; module
  have hcc : c * c = c := by
    simp only [c, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, hee]
    module
  have hec : e * c = 0 := by
    simp only [c, mul_add, mul_one, mul_smul_comm, hee]
    module
  have hce : c * e = 0 := by
    simp only [c, add_mul, one_mul, smul_mul_assoc, hee]
    module
  have hαc : ∀ g, α g c = c := fun g => by simp [c, hαe g]
  have hzc : ∀ x, x * i.left c = i.left c * x := fun x => by
    simp only [c, map_add, map_one, map_smul, mul_add, add_mul, mul_one, one_mul, mul_smul_comm,
      smul_mul_assoc, hze x]
  have key : ∀ P : EquivariantIdempotent β, map T hT (of P) =
      cross i (of (EquivariantIdempotent.ofInvariant α e hee hαe)) (of P) +
        of ((P.map T hT).mulCentral (i.left c) (by rw [← map_mul, hcc]) hzc
          fun g => by rw [← i.left_comm, hαc]) := fun P => by
    rw [map_of, of_eq_of_mulCentral_add (P.map T hT) (i.left e) (i.left c)
      (by rw [← map_mul, hee]) (by rw [← map_mul, hcc]) (by rw [← map_mul, hec, map_zero])
      (by rw [← map_mul, hce, map_zero]) (by rw [← map_add, h1, map_one]) hze hzc
      (fun g => by rw [← i.left_comm, hαe]) (fun g => by rw [← i.left_comm, hαc]), cross_of]
    congr 1
    have hlast : ∀ a : Fin P.rank,
        finProdFinEquiv.symm (finCongr (one_mul P.rank).symm a) = (0, a) := fun a => by
      rw [Equiv.symm_apply_eq]
      ext
      simp [finProdFinEquiv]
    refine of_eq_of_equivalent (EquivariantIdempotent.equivalent_of_reindex
      (finCongr (one_mul P.rank).symm) ?_ fun g => ?_)
    · show i.kron _ P.matrix = _
      ext a b
      obtain ⟨a, rfl⟩ := (finCongr (one_mul P.rank).symm).surjective a
      obtain ⟨b, rfl⟩ := (finCongr (one_mul P.rank).symm).surjective b
      let σ := finCongr (one_mul P.rank).symm
      show i.left e * i.right (P.matrix (finProdFinEquiv.symm (σ a)).2 (finProdFinEquiv.symm (σ b)).2) =
        T (P.matrix (σ.symm (σ a)) (σ.symm (σ b))) * i.left e
      rw [hlast, hlast, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact (hA _).symm
    · show CommutingMaps.prodRep _ P.rep g = _
      ext a b
      obtain ⟨a, rfl⟩ := (finCongr (one_mul P.rank).symm).surjective a
      obtain ⟨b, rfl⟩ := (finCongr (one_mul P.rank).symm).surjective b
      let σ := finCongr (one_mul P.rank).symm
      show (1 : Matrix (Fin 1) (Fin 1) ℂ) (finProdFinEquiv.symm (σ a)).1 (finProdFinEquiv.symm (σ b)).1 *
          P.rep g (finProdFinEquiv.symm (σ a)).2 (finProdFinEquiv.symm (σ b)).2 =
        P.rep g (σ.symm (σ a)) (σ.symm (σ b))
      rw [hlast, hlast, Equiv.symm_apply_apply, Equiv.symm_apply_apply, Matrix.one_apply_eq, one_mul]
  rw [map_sub, map_sub, key, key, add_sub_add_comm, add_eq_left, sub_eq_zero]
  refine of_eq_of_equivalent (EquivariantIdempotent.equivalent_of_reindex σ ?_ hr)
  ext a b
  show T (Q.matrix a b) * i.left c = T (P.matrix (σ.symm a) (σ.symm b)) * i.left c
  rw [hB, hB, show ε (Q.matrix a b) = ε (P.matrix (σ.symm a) (σ.symm b)) from
    congrFun (congrFun hm a) b]

end equivariantK0

/-- An operator of `ℂ` multiplies by its value at `1`. -/
theorem clm_apply_eq_mul (T : ℂ →L[ℂ] ℂ) (z : ℂ) : T z = T 1 * z := by
  conv_lhs => rw [← mul_one z, ← smul_eq_mul, map_smul]
  rw [smul_eq_mul, mul_comm]

/-- The value at `1` of the operators of `ℂ`, as a map of algebras. -/
def scalarValue : (ℂ →L[ℂ] ℂ) →ₐ[ℂ] ℂ where
  toFun T := T 1
  map_one' := rfl
  map_mul' T T' := by rw [mul_apply_eq_comp, clm_apply_eq_mul]
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' c := by simp [Algebra.algebraMap_eq_smul_one]

/-- The value of an operator of `ℂ` is its value at `1`. -/
theorem scalarValue_apply (T : ℂ →L[ℂ] ℂ) : scalarValue T = T 1 :=
  rfl

namespace CompactOperatorBundle

variable {G X P : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [TopologicalSpace P] [MulAction G P]
  (τ : CompactOperatorBundle G X ℂ P)

/-- The value at a frame of a section with a unit adjoined. -/
def valueAt (p : P) : Unitization ℂ τ.sectionAlgebra →ₐ[ℂ] ℂ :=
  Unitization.lift
    { toFun := fun s => scalarValue (s.1 p)
      map_smul' := fun c s => map_smul scalarValue c (s.1 p)
      map_zero' := map_zero scalarValue
      map_add' := fun s s' => map_add scalarValue (s.1 p) (s'.1 p)
      map_mul' := fun s s' => map_mul scalarValue (s.1 p) (s'.1 p) }

theorem valueAt_apply (p : P) (x : Unitization ℂ τ.sectionAlgebra) :
    τ.valueAt p x = x.fst + x.snd.1 p 1 := by
  simp [valueAt, Unitization.lift_apply, scalarValue_apply]

/-- The values of a section at two frames over one point agree. -/
theorem apply_eq_of_proj_eq (s : τ.sectionAlgebra) {p q : P} (h : τ.proj p = τ.proj q) :
    s.1 p = s.1 q := by
  obtain ⟨u, rfl⟩ := τ.exists_act_eq p q h
  obtain ⟨-, -, hu, -⟩ := s.2
  rw [hu p u]
  refine ContinuousLinearMap.ext fun z => ?_
  have hone : scalarValue (star (u : ℂ →L[ℂ] ℂ)) * scalarValue (u : ℂ →L[ℂ] ℂ) = 1 := by
    rw [← map_mul, Unitary.star_mul_self_of_mem u.2, map_one]
  have e : scalarValue (star (u : ℂ →L[ℂ] ℂ) * s.1 p * u) = scalarValue (s.1 p) := by
    rw [map_mul, map_mul, mul_right_comm, hone, one_mul]
  rw [clm_apply_eq_mul, clm_apply_eq_mul (star (u : ℂ →L[ℂ] ℂ) * s.1 p * u)]
  exact congrArg (· * z) e.symm

/-- The rank of a class at a frame: the trace of the value of an idempotent. -/
def rankAt (p : P) : equivariantK0 τ.action →+ ℂ :=
  equivariantK0.rankHom (τ.valueAt p)

theorem rankAt_of (p : P) (e : EquivariantIdempotent τ.action) :
    τ.rankAt p (equivariantK0.of e) = τ.valueAt p (Matrix.trace e.matrix) :=
  equivariantK0.rankHom_of _ e

/-- At a frame over a fixed point the value is invariant. -/
theorem valueAt_action {p : P} (hp : ∀ g : G, g • τ.proj p = τ.proj p) (g : G)
    (x : Unitization ℂ τ.sectionAlgebra) :
    τ.valueAt p (τ.action g x) = (1 : G →* (ℂ →ₐ[ℂ] ℂ)) g (τ.valueAt p x) := by
  have h : x.snd.1 (g⁻¹ • p) = x.snd.1 p :=
    τ.apply_eq_of_proj_eq x.snd (by rw [τ.proj_smul, hp])
  rw [MonoidHom.one_apply, AlgHom.one_apply, valueAt_apply, valueAt_apply]
  simp [action, translate, Unitization.algebraMap_eq_inl, h]

/-- The restriction of classes to a fixed point. -/
def restrictPoint (p : P) (hp : ∀ g : G, g • τ.proj p = τ.proj p) :
    equivariantK0 τ.action →+ equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ)) :=
  equivariantK0.map (τ.valueAt p) (τ.valueAt_action hp)

variable {X₁ X₂ P₁ P₂ : Type*} [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂] [TopologicalSpace P₁]
  [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  {τ₁ : CompactOperatorBundle G X₁ ℂ P₁} {τ₂ : CompactOperatorBundle G X₂ ℂ P₂}
  {f : EquivariantMap G (X₁ × X₂) X} {τ}

/-- The value at a pair of frames in the algebra of products of a pairing. -/
def Pairing.valueAt (μ : Pairing τ₁ τ₂ τ f) (p : P₁) (q : P₂) : μ.productAlgebra →ₐ[ℂ] ℂ :=
  scalarValue.comp ((Pi.evalAlgHom ℂ (fun _ : P₂ => ℂ →L[ℂ] ℂ) q).comp
    ((Pi.evalAlgHom ℂ (fun _ : P₁ => P₂ → ℂ →L[ℂ] ℂ) p).comp
      (((AlgHom.snd ℂ _ _).comp (AlgHom.snd ℂ _ _)).comp μ.productAlgebra.val)))

/-- At a pair of frames a section of the target has its value at the product of the frames. -/
theorem Pairing.valueAt_targetMap (μ : Pairing τ₁ τ₂ τ f) (p : P₁) (q : P₂)
    (x : Unitization ℂ τ.sectionAlgebra) :
    μ.valueAt p q (μ.targetMap x) = τ.valueAt (μ.frame p q) x := by
  refine DFunLike.congr_fun (?_ : (μ.valueAt p q).comp μ.targetMap = _) x
  exact Unitization.algHom_ext'' fun s => by
    simp [Pairing.valueAt, Pairing.targetMap, Pairing.ofTarget, CompactOperatorBundle.valueAt]

/-- At a pair of frames a section of the first twisting has its value at the first frame. -/
theorem Pairing.valueAt_left (μ : Pairing τ₁ τ₂ τ f) (p : P₁) (q : P₂)
    (x : Unitization ℂ τ₁.sectionAlgebra) :
    μ.valueAt p q (μ.commutingMaps.left x) = τ₁.valueAt p x := by
  refine DFunLike.congr_fun (?_ : (μ.valueAt p q).comp μ.commutingMaps.left = _) x
  exact Unitization.algHom_ext'' fun s => by
    obtain ⟨v, w, hv⟩ : ∃ v w, μ.tensor v w ≠ 0 := ⟨1, 1, fun h0 => by
      simpa [h0] using μ.inner_tensor 1 1 1 1⟩
    have key : μ.left (s.1 p) 1 = s.1 p 1 := by
      have := μ.left_tensor (s.1 p) v w
      rw [clm_apply_eq_mul (s.1 p) v, ← smul_eq_mul, LinearMap.map_smul,
        LinearMap.smul_apply, clm_apply_eq_mul, smul_eq_mul] at this
      exact mul_right_cancel₀ hv this
    simp [Pairing.valueAt, Pairing.commutingMaps, Pairing.ofLeft,
      CompactOperatorBundle.valueAt, scalarValue_apply, key]

/-- At a pair of frames a section of the second twisting has its value at the second frame. -/
theorem Pairing.valueAt_right (μ : Pairing τ₁ τ₂ τ f) (p : P₁) (q : P₂)
    (x : Unitization ℂ τ₂.sectionAlgebra) :
    μ.valueAt p q (μ.commutingMaps.right x) = τ₂.valueAt q x := by
  refine DFunLike.congr_fun (?_ : (μ.valueAt p q).comp μ.commutingMaps.right = _) x
  exact Unitization.algHom_ext'' fun s => by
    obtain ⟨v, w, hv⟩ : ∃ v w, μ.tensor v w ≠ 0 := ⟨1, 1, fun h0 => by
      simpa [h0] using μ.inner_tensor 1 1 1 1⟩
    have key : μ.right (s.1 q) 1 = s.1 q 1 := by
      have := μ.right_tensor (s.1 q) v w
      rw [clm_apply_eq_mul (s.1 q) w, ← smul_eq_mul, LinearMap.map_smul, clm_apply_eq_mul,
        smul_eq_mul] at this
      exact mul_right_cancel₀ hv this
    simp [Pairing.valueAt, Pairing.commutingMaps, Pairing.ofRight,
      CompactOperatorBundle.valueAt, scalarValue_apply, key]

/-- The first sections of a product. -/
theorem Pairing.mul_fst (μ : Pairing τ₁ τ₂ τ f) (x y : μ.productAlgebra) :
    (x * y).1.1 = x.1.1 * y.1.1 :=
  rfl

/-- The second sections of a product. -/
theorem Pairing.mul_snd (μ : Pairing τ₁ τ₂ τ f) (x y : μ.productAlgebra) :
    (x * y).1.2.1 = x.1.2.1 * y.1.2.1 :=
  rfl

/-- The sections of a scalar. -/
theorem Pairing.algebraMap_sections (μ : Pairing τ₁ τ₂ τ f) (r : ℂ) :
    (algebraMap ℂ μ.productAlgebra r).1.1 = algebraMap ℂ _ r ∧
      (algebraMap ℂ μ.productAlgebra r).1.2.1 = algebraMap ℂ _ r :=
  ⟨rfl, rfl⟩

/-- An element of the algebra of products is given by its two sections and its values. -/
theorem Pairing.ext_valueAt (μ : Pairing τ₁ τ₂ τ f) {x y : μ.productAlgebra}
    (h₁ : x.1.1 = y.1.1) (h₂ : x.1.2.1 = y.1.2.1)
    (h : ∀ p q, μ.valueAt p q x = μ.valueAt p q y) : x = y := by
  refine Subtype.ext (Prod.ext h₁ (Prod.ext h₂ (funext fun p => funext fun q => ?_)))
  refine ContinuousLinearMap.ext fun z => ?_
  rw [clm_apply_eq_mul, clm_apply_eq_mul (y.1.2.2 p q)]
  exact congrArg (· * z) (h p q)

/-- The rank of an exterior product is the product of the ranks. -/
theorem Pairing.IsProduct.rankAt_eq {μ : Pairing τ₁ τ₂ τ f} {x : equivariantK0 τ₁.action}
    {y : equivariantK0 τ₂.action} {z : equivariantK0 τ.action} (h : μ.IsProduct x y z)
    (p : P₁) (q : P₂) : τ.rankAt (μ.frame p q) z = τ₁.rankAt p x * τ₂.rankAt q y := by
  have e₀ : (μ.valueAt p q).comp μ.targetMap = τ.valueAt (μ.frame p q) :=
    AlgHom.ext (μ.valueAt_targetMap p q)
  have e₁ : (μ.valueAt p q).comp μ.commutingMaps.left = τ₁.valueAt p :=
    AlgHom.ext (μ.valueAt_left p q)
  have e₂ : (μ.valueAt p q).comp μ.commutingMaps.right = τ₂.valueAt q :=
    AlgHom.ext (μ.valueAt_right p q)
  have h' := congrArg (equivariantK0.rankHom (μ.valueAt p q)) h.map_eq_cross
  rw [equivariantK0.rankHom_map, equivariantK0.rankHom_cross] at h'
  simp only [e₀, e₁, e₂] at h'
  exact h'

/-- Over a compact space the unit section is a fixed idempotent. -/
def unitSection [CompactSpace X] : τ.sectionAlgebra :=
  ⟨fun _ => 1, continuous_const, fun _ => isCompactOperator_of_locallyCompactSpace_dom _,
    fun _ u => by rw [mul_one, Unitary.star_mul_self_of_mem u.2],
    fun ε hε => ⟨Set.univ, isCompact_univ, fun p hp => absurd (Set.mem_univ _) hp⟩⟩

variable (τ) in
/-- Over a compact space the class of the unit section, the unit of the `K`-ring. -/
def unitClass [CompactSpace X] : equivariantK0 τ.action :=
  equivariantK0.of (EquivariantIdempotent.ofInvariant τ.action
    (τ.unitSection : Unitization ℂ τ.sectionAlgebra)
    (by rw [← Unitization.inr_mul]; exact congrArg _ (Subtype.ext (funext fun _ => mul_one _)))
    (fun g => by simp [action, Unitization.algebraMap_eq_inl, translate, unitSection]))

/-- The class of the unit section has rank zero: its idempotent is a section. -/
theorem augmentation_unitClass [CompactSpace X] : τ.augmentation τ.unitClass = 0 := by
  rw [unitClass, augmentation, equivariantK0.map_of]
  exact equivariantK0.of_eq_zero_of_matrix_eq_zero _ (Matrix.ext fun _ _ =>
    Unitization.fst_inr ℂ τ.unitSection)

/-- The rank of the unit is one. -/
theorem rankAt_unitClass [CompactSpace X] (p : P) : τ.rankAt p τ.unitClass = 1 := by
  rw [unitClass, rankAt_of]
  show τ.valueAt p (Matrix.trace (Matrix.of fun _ _ : Fin 1 => (τ.unitSection : Unitization ℂ τ.sectionAlgebra))) = 1
  simp [Matrix.trace, valueAt_apply, unitSection]

-- the instances on the algebra of products make each rewriting step slow
set_option maxHeartbeats 1000000 in
/-- **Classes from the second factor are products with the unit.**  If `F` carries a section of
`τ₂` to the section with the same values at the products of frames, the image under `F` of a
difference of idempotents with equal scalar parts is their product with the unit of `τ₁`. -/
theorem Pairing.isProduct_unitClass [CompactSpace X₁] (μ : Pairing τ₁ τ₂ τ f)
    (hf : IsHomeomorph f.1)
    (F : Unitization ℂ τ₂.sectionAlgebra →ₐ[ℂ] Unitization ℂ τ.sectionAlgebra)
    (hF : ∀ g y, F (τ₂.action g y) = τ.action g (F y)) (hfst : ∀ y, (F y).fst = y.fst)
    (hval : ∀ p q y, τ.valueAt (μ.frame p q) (F y) = τ₂.valueAt q y)
    (P Q : EquivariantIdempotent τ₂.action) (σ : Fin P.rank ≃ Fin Q.rank)
    (hm : Q.matrix.map (Unitization.fstHom ℂ _) = reindex σ σ (P.matrix.map (Unitization.fstHom ℂ _)))
    (hr : ∀ g, Q.rep g = reindex σ σ (P.rep g)) :
    μ.IsProduct τ₁.unitClass (equivariantK0.of P - equivariantK0.of Q)
      (equivariantK0.map F hF (equivariantK0.of P - equivariantK0.of Q)) := by
  have hPQ := FurtherNotions.TwistedPairing.augmentation_sub_eq_zero P Q σ hm hr
  refine ⟨hf, augmentation_unitClass, hPQ,
    (FurtherNotions.TwistedPairing.augmentation_map F hF hfst _).trans hPQ, ?_⟩
  let e : Unitization ℂ τ₁.sectionAlgebra := (τ₁.unitSection : _)
  let c : Unitization ℂ τ₁.sectionAlgebra := 1 + (-1 : ℂ) • e
  have hαe : ∀ g, τ₁.action g e = e := fun g => by
    simp [e, CompactOperatorBundle.action, translate, unitSection, Unitization.algebraMap_eq_inl]
  have hee : e * e = e := by
    rw [← Unitization.inr_mul]
    exact congrArg _ (Subtype.ext (funext fun _ => one_mul _))
  have hve : ∀ p, τ₁.valueAt p e = 1 := fun p => by simp [e, valueAt_apply, unitSection]
  have hvc : ∀ p, τ₁.valueAt p c = 0 := fun p => by simp [c, hve p]
  have he₂ : (μ.commutingMaps.left e).1.2.1 = 0 := by
    show (Unitization.lift μ.ofLeft e).2.1 = 0
    simp [e, Unitization.lift_apply, Pairing.ofLeft]
  have hmul : ∀ w : Unitization ℂ τ₁.sectionAlgebra, w * e = e * w := fun w => by
    refine Unitization.ext (by simp [e]) (Subtype.ext (funext fun p => ?_))
    simp [e, unitSection]
  have he₁ : (μ.commutingMaps.left e).1.1 = e := by
    show (Unitization.lift μ.ofLeft e).1 = e
    simp [e, Unitization.lift_apply, Pairing.ofLeft]
  have hze : ∀ x, x * μ.commutingMaps.left e = μ.commutingMaps.left e * x := fun x =>
    μ.ext_valueAt
      (by rw [μ.mul_fst, μ.mul_fst, he₁, hmul])
      (by rw [μ.mul_snd, μ.mul_snd, he₂, mul_zero, zero_mul])
      fun p q => by rw [map_mul, map_mul, mul_comm]
  have ht₁ : ∀ y, (μ.targetMap (F y)).1.1 = algebraMap ℂ _ y.fst := fun y => by
    show (Unitization.lift μ.ofTarget (F y)).1 = _
    simp [Unitization.lift_apply, Pairing.ofTarget, hfst]
  have ht₂ : ∀ y, (μ.targetMap (F y)).1.2.1 = algebraMap ℂ _ y.fst := fun y => by
    show (Unitization.lift μ.ofTarget (F y)).2.1 = _
    simp [Unitization.lift_apply, Pairing.ofTarget, hfst]
  have hr₁ : ∀ y, (μ.commutingMaps.right y).1.1 = algebraMap ℂ _ y.fst := fun y => by
    show (Unitization.lift μ.ofRight y).1 = _
    simp [Unitization.lift_apply, Pairing.ofRight]
  have hT : ∀ g r, (μ.targetMap.comp F) (τ₂.action g r) =
      μ.productAction g ((μ.targetMap.comp F) r) := fun g r => by
    rw [AlgHom.comp_apply, hF, μ.targetMap_action]
    rfl
  have hA : ∀ y, (μ.targetMap.comp F) y * μ.commutingMaps.left e =
      μ.commutingMaps.left e * μ.commutingMaps.right y := fun y => by
    refine μ.ext_valueAt ?_ ?_ fun p q => ?_
    · rw [μ.mul_fst, μ.mul_fst, AlgHom.comp_apply, ht₁, hr₁, he₁, hmul]
    · rw [μ.mul_snd, μ.mul_snd, he₂, mul_zero, zero_mul]
    · rw [map_mul, map_mul, AlgHom.comp_apply, valueAt_targetMap, valueAt_left, valueAt_right, hve,
        hval, mul_one, one_mul]
  have hB : ∀ y, (μ.targetMap.comp F) y * μ.commutingMaps.left c =
      algebraMap ℂ μ.productAlgebra (Unitization.fstHom ℂ _ y) * μ.commutingMaps.left c :=
    fun y => by
    refine μ.ext_valueAt ?_ ?_ fun p q => ?_
    · rw [μ.mul_fst, μ.mul_fst, AlgHom.comp_apply, ht₁, (μ.algebraMap_sections _).1,
        Unitization.fstHom_apply]
    · rw [μ.mul_snd, μ.mul_snd, AlgHom.comp_apply, ht₂, (μ.algebraMap_sections _).2,
        Unitization.fstHom_apply]
    · rw [map_mul, map_mul, valueAt_left, hvc, mul_zero, mul_zero]
  have key := equivariantK0.map_sub_eq_cross μ.commutingMaps e hee hαe hze (μ.targetMap.comp F) hT
    (Unitization.fstHom ℂ τ₂.sectionAlgebra) hA hB P Q σ hm hr
  exact (equivariantK0.map_map F hF μ.targetMap μ.targetMap_action hT _).trans key

end CompactOperatorBundle

end KTheory
