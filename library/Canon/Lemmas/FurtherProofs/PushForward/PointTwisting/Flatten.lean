/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.CollapseCompression
import Canon.Lemmas.KTheory.Banach.RelativeClass

/-!
# Flattening idempotents along a map to a matrix algebra

An algebra map `f : R → M_δ(S)` that respects the actions of a group up to the conjugation by a
matrix representation `W` takes an idempotent matrix over `R`, fixed by a representation `ρ`, to
an idempotent matrix over `S`, fixed by `ρ ⊗ W`.  This gives a homomorphism of equivariant `K_0`.
Besides, the difference of the classes of two idempotents depends only on the difference of the
idempotents, compressed to a corner that contains it.

## Main results

* `KTheory.flattenHom`: the homomorphism.
* `KTheory.idemClass_sub_eq_of_compress`: differences of classes and compression.
-/

open Matrix

namespace KTheory

variable {G : Type*} [Group G]

section Flatten

variable {R S : Type*} [Ring R] [Algebra ℂ R] [Ring S] [Algebra ℂ S]
  {σ : G →* (R →ₐ[ℂ] R)} {α : G →* (S →ₐ[ℂ] S)} {δ : Type*} [Fintype δ] [DecidableEq δ]
  {ι κ μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The matrix over `S` of a matrix over `R`, for a map of `R` to matrices over `S`. -/
def flatten (f : R →ₐ[ℂ] Matrix δ δ S) (u : Matrix κ ι R) : Matrix (κ × δ) (ι × δ) S :=
  Matrix.of fun x y => f (u x.1 y.1) x.2 y.2

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- The entries of the matrix over `S`. -/
@[simp]
theorem flatten_apply (f : R →ₐ[ℂ] Matrix δ δ S) (u : Matrix κ ι R) (x : κ × δ) (y : ι × δ) :
    flatten f u x y = f (u x.1 y.1) x.2 y.2 := rfl

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- Flattening is multiplicative. -/
theorem flatten_mul (f : R →ₐ[ℂ] Matrix δ δ S) (u : Matrix κ ι R) (v : Matrix ι μ R) :
    flatten f (u * v) = flatten f u * flatten f v := by
  ext x y
  simp [Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]

omit [DecidableEq ι] in
/-- The flattening of an idempotent is idempotent. -/
theorem isIdempotentElem_flatten (f : R →ₐ[ℂ] Matrix δ δ S) {e : Matrix ι ι R}
    (he : IsIdempotentElem e) : IsIdempotentElem (flatten f e) := by
  rw [IsIdempotentElem, ← flatten_mul, he.eq]

/-- A map to matrices respects the actions up to the conjugation by a representation. -/
def IsMatrixEquivariant (σ : G →* (R →ₐ[ℂ] R)) (α : G →* (S →ₐ[ℂ] S)) (W : G →* Matrix δ δ ℂ)
    (f : R →ₐ[ℂ] Matrix δ δ S) : Prop :=
  ∀ g r, (W g).map (algebraMap ℂ S) * (f r).map (α g) = f (σ g r) * (W g).map (algebraMap ℂ S)

variable {W : G →* Matrix δ δ ℂ} {f : R →ₐ[ℂ] Matrix δ δ S}

/-- The flattening of an intertwiner is an intertwiner. -/
theorem Intertwines.flatten (hf : IsMatrixEquivariant σ α W f)
    {π : G →* Matrix κ κ ℂ} {ρ : G →* Matrix ι ι ℂ} {u : Matrix κ ι R}
    (hu : Intertwines σ π ρ u) :
    Intertwines α (tensorRep π W) (tensorRep ρ W) (KTheory.flatten f u) := fun g => by
  ext ⟨i, a⟩ ⟨j, c⟩
  have h := congrArg (fun M : Matrix κ ι R => (f (M i j) * (W g).map (algebraMap ℂ S)) a c) (hu g)
  simp only [Matrix.mul_apply (M := (π g).map _), Matrix.mul_apply (M := u), map_sum, map_mul,
    Matrix.map_apply, AlgHom.commutes, Matrix.sum_mul, Matrix.sum_apply, mul_assoc, ← hf g] at h
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  convert h using 2 with k _ k _
  · simp [Algebra.algebraMap_eq_smul_one, Matrix.mul_apply, Matrix.one_apply, Finset.smul_sum,
      mul_smul]
  · simp [Algebra.algebraMap_eq_smul_one, Matrix.mul_apply, mul_smul]

/-- Equivalent idempotents have equivalent flattenings. -/
theorem IdemEquiv.flatten (hf : IsMatrixEquivariant σ α W f) {ρ : G →* Matrix ι ι ℂ}
    {π : G →* Matrix κ κ ℂ} {e : Matrix ι ι R} {d : Matrix κ κ R} (h : IdemEquiv σ ρ e π d) :
    IdemEquiv α (tensorRep ρ W) (KTheory.flatten f e) (tensorRep π W) (KTheory.flatten f d) := by
  obtain ⟨u, v, h₁, h₂, h₃, h₄⟩ := h
  exact ⟨_, _, by rw [← flatten_mul, h₁], by rw [← flatten_mul, h₂], h₃.flatten hf, h₄.flatten hf⟩

/-- The flattening of a block sum is equivalent to the block sum of the flattenings. -/
theorem idemEquiv_flatten_fromBlocks (hf : IsMatrixEquivariant σ α W f)
    {ρ : G →* Matrix ι ι ℂ} {π : G →* Matrix κ κ ℂ} {e : Matrix ι ι R} {d : Matrix κ κ R}
    (he : IsIdempotentElem e) (hd : IsIdempotentElem d) (heq : Intertwines σ ρ ρ e)
    (hdq : Intertwines σ π π d) :
    IdemEquiv α (tensorRep (blockRep ρ π) W) (flatten f (fromBlocks e 0 0 d))
      (blockRep (tensorRep ρ W) (tensorRep π W))
      (fromBlocks (flatten f e) 0 0 (flatten f d)) := by
  have hrep : ∀ g, blockRep (tensorRep ρ W) (tensorRep π W) g =
      (tensorRep (blockRep ρ π) W g).submatrix (Equiv.sumProdDistrib ι κ δ).symm
        (Equiv.sumProdDistrib ι κ δ).symm := fun g => by
    ext (⟨i, a⟩ | ⟨i, a⟩) (⟨j, b⟩ | ⟨j, b⟩) <;> simp
  have hmat : fromBlocks (flatten f e) 0 0 (flatten f d) =
      (flatten f (fromBlocks e 0 0 d)).submatrix (Equiv.sumProdDistrib ι κ δ).symm
        (Equiv.sumProdDistrib ι κ δ).symm := by
    ext (⟨i, a⟩ | ⟨i, a⟩) (⟨j, b⟩ | ⟨j, b⟩) <;> simp
  rw [hmat, funext hrep]
  exact idemEquiv_submatrix _ (isIdempotentElem_flatten f (isIdempotentElem_fromBlocks he hd))
    ((heq.fromBlocks intertwines_zero intertwines_zero hdq).flatten hf)

/-- A map to matrices stays equivariant after an equivariant map of algebras. -/
theorem IsMatrixEquivariant.comp {T : Type*} [Ring T] [Algebra ℂ T] {τ : G →* (T →ₐ[ℂ] T)}
    (hf : IsMatrixEquivariant σ α W f) (t : T →ₐ[ℂ] R) (ht : ∀ g r, t (τ g r) = σ g (t r)) :
    IsMatrixEquivariant τ α W (f.comp t) := fun g r => by
  rw [AlgHom.comp_apply, AlgHom.comp_apply, hf g, ht]

variable [TopologicalSpace G]

/-- **The homomorphism of equivariant `K_0` that flattens idempotent matrices.** -/
noncomputable def flattenHom (hf : IsMatrixEquivariant σ α W f) (hW : Continuous W) :
    equivariantK0 σ →+ equivariantK0 α :=
  equivariantK0.lift
    (fun P => idemClass α (tensorRep P.rep W) (continuous_tensorRep P.continuous_rep hW)
      (flatten f P.matrix) (isIdempotentElem_flatten f P.isIdempotentElem)
      (Intertwines.flatten hf P.equivariant))
    (fun _ _ h => idemClass_congr _ _ _ _ _ _ (IdemEquiv.flatten hf h))
    (fun P Q => by
      rw [← idemClass_fromBlocks]
      refine idemClass_congr _ _ _ _ _ _ (IdemEquiv.trans
        (isIdempotentElem_flatten f (P.sum Q).isIdempotentElem)
        (isIdempotentElem_fromBlocks (isIdempotentElem_flatten f P.isIdempotentElem)
          (isIdempotentElem_flatten f Q.isIdempotentElem))
        (IdemEquiv.flatten hf ?_)
        (idemEquiv_flatten_fromBlocks hf P.isIdempotentElem Q.isIdempotentElem P.equivariant
          Q.equivariant))
      exact (idemEquiv_submatrix finSumFinEquiv.symm
        (isIdempotentElem_fromBlocks P.isIdempotentElem Q.isIdempotentElem)
        (Intertwines.fromBlocks P.equivariant intertwines_zero intertwines_zero
          Q.equivariant)).symm)

/-- The value of the homomorphism on the class of an idempotent matrix. -/
theorem flattenHom_idemClass (hf : IsMatrixEquivariant σ α W f) (hW : Continuous W)
    {ρ : G →* Matrix ι ι ℂ} (hρ : Continuous ρ) {e : Matrix ι ι R} (he : IsIdempotentElem e)
    (heq : Intertwines σ ρ ρ e) :
    flattenHom hf hW (idemClass σ ρ hρ e he heq) =
      idemClass α (tensorRep ρ W) (continuous_tensorRep hρ hW) (flatten f e)
        (isIdempotentElem_flatten f he) (heq.flatten hf) :=
  (equivariantK0.lift_of _ _ _ _).trans (idemClass_congr _ _ _ _ _ _
    (IdemEquiv.flatten hf (idemEquiv_numbered σ hρ he heq).symm))

/-- Flattening after a map of algebras is flattening along the composite. -/
theorem flattenHom_map {T : Type*} [Ring T] [Algebra ℂ T] {τ : G →* (T →ₐ[ℂ] T)}
    (hf : IsMatrixEquivariant σ α W f) (hW : Continuous W) (t : T →ₐ[ℂ] R)
    (ht : ∀ g r, t (τ g r) = σ g (t r)) (x : equivariantK0 τ) :
    flattenHom hf hW (equivariantK0.map t ht x) = flattenHom (hf.comp t ht) hW x := by
  refine DFunLike.congr_fun (AlgAction.k0_hom_ext
    (φ := (flattenHom hf hW).comp (equivariantK0.map t ht)) (ψ := flattenHom (hf.comp t ht) hW)
    fun P => ?_) x
  simp only [AddMonoidHom.comp_apply, equivariantK0.map, equivariantK0.lift_of, flattenHom]
  exact idemClass_of_eq _ _ _ _ _ rfl

end Flatten

section Lift

variable [TopologicalSpace G] {I : Type*} [NonUnitalNormedRing I] [NormedSpace ℂ I]
  [IsScalarTower ℂ I I] [SMulCommClass ℂ I I] {ζ : AlgAction G I}
  {S : Type*} [Ring S] [Algebra ℂ S] {α : G →* (S →ₐ[ℂ] S)} {δ : Type*} [Fintype δ] [DecidableEq δ]
  {W : G →* Matrix δ δ ℂ}

/-- The extension of a map to the algebra with a unit adjoined, on an element of the algebra. -/
theorem lift_inr {C : Type*} [Ring C] [Algebra ℂ C] (s : I →ₙₐ[ℂ] C) (c : I) :
    Unitization.lift s (c : Unitization ℂ I) = s c := by
  simp [Unitization.lift_apply, NonUnitalAlgHom.toAlgHom_apply]

/-- For the equivariance of the extension of a map to the algebra with a unit adjoined, the map
itself is enough. -/
theorem isMatrixEquivariant_lift {s : I →ₙₐ[ℂ] Matrix δ δ S}
    (h : ∀ g c, (W g).map (algebraMap ℂ S) * (s c).map (α g) =
      s (ζ.toFun g c) * (W g).map (algebraMap ℂ S)) :
    IsMatrixEquivariant ζ.unitAction α W (Unitization.lift s) := fun g r => by
  have hz : ∀ z : ℂ, (algebraMap ℂ (Matrix δ δ S) z).map (α g) = algebraMap ℂ (Matrix δ δ S) z :=
    fun z => by
      ext i j
      rw [Matrix.map_apply, Matrix.algebraMap_matrix_apply]
      split <;> simp
  have hadd : (Unitization.lift s r).map (α g) =
      algebraMap ℂ (Matrix δ δ S) r.fst + (s r.snd).map (α g) := by
    rw [Unitization.lift_apply, NonUnitalAlgHom.toAlgHom_apply, Matrix.map_add _ (map_add (α g)),
      hz]
  rw [hadd, mul_add, h, ← Algebra.commutes, Unitization.lift_apply, NonUnitalAlgHom.toAlgHom_apply,
    add_mul, AlgAction.unitAction_apply, AlgAction.fst_unitMap, AlgAction.snd_unitMap]

/-- The equivariance of a map to matrices without scalar part, by its entries. -/
theorem isMatrixEquivariant_lift_inr {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] {α : AlgAction G A}
    {s : I →ₙₐ[ℂ] Matrix δ δ (Unitization ℂ A)} (S : δ → δ → I → A)
    (hs : ∀ c i j, s c i j = S i j c)
    (h : ∀ g c i j, ∑ k, W g i k • α.toFun g (S k j c) = ∑ k, W g k j • S i k (ζ.toFun g c)) :
    IsMatrixEquivariant ζ.unitAction α.unitAction W (Unitization.lift s) := by
  refine isMatrixEquivariant_lift fun g c => Matrix.ext fun i j => ?_
  have hsum : ∀ S : δ → A, ((∑ k, S k : A) : Unitization ℂ A) = ∑ k, (S k : Unitization ℂ A) :=
    fun S => map_sum (Unitization.inrNonUnitalAlgHom ℂ A) _ _
  have hα : ∀ a : A, α.unitAction g a = (α.toFun g a : Unitization ℂ A) := fun a =>
    Unitization.ext (by simp [AlgAction.unitAction_apply]) (by simp [AlgAction.unitAction_apply])
  have key := congrArg (fun a : A => (a : Unitization ℂ A)) (h g c i j)
  simpa only [hsum, Unitization.inr_smul, Matrix.mul_apply, Matrix.map_apply, hs, hα,
    ← Algebra.commutes, ← Algebra.smul_def] using key

/-- Flattening along matrices without scalar part keeps the classes of rank zero. -/
theorem flattenHom_mem_k0 {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] {α : AlgAction G A}
    {s : I →ₙₐ[ℂ] Matrix δ δ (Unitization ℂ A)}
    (hs : IsMatrixEquivariant ζ.unitAction α.unitAction W (Unitization.lift s)) (hW : Continuous W)
    (h0 : ∀ c a b, (s c a b).fst = 0) (y : ζ.k0) : flattenHom hs hW y ∈ α.k0 := by
  obtain ⟨n, θ, hθ, Q, hQ, hQq, rfl⟩ := AlgAction.exists_eq_relClass y
  show α.augmentation _ = 0
  rw [AlgAction.coe_relClass, map_sub, flattenHom_idemClass, flattenHom_idemClass, map_sub,
    AlgAction.augmentation, map_idemClass, map_idemClass, sub_eq_zero]
  refine idemClass_of_eq _ _ _ _ _ (Matrix.ext fun x y => ?_)
  obtain ⟨c, hc⟩ : ∃ c : I, Q x.1 y.1 = AlgAction.scalarPart Q x.1 y.1 + c :=
    ⟨_, (Unitization.inl_fst_add_inr_snd_eq _).symm⟩
  rw [Matrix.map_apply, Matrix.map_apply, flatten_apply, flatten_apply, hc, map_add,
    Matrix.add_apply, map_add]
  simp [Unitization.lift_apply, h0]

end Lift

section Compress

variable {S : Type*} [Ring S] [Algebra ℂ S] {α : G →* (S →ₐ[ℂ] S)} [TopologicalSpace G]
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- **Compression of a difference.**  If `e'` differs from `d'` by `u (e - d) v`, where `v u`
is a unit for `e` and `d` and `u`, `v` take `d` and `d'` to each other, then the classes have the
same difference. -/
theorem idemClass_sub_eq_of_compress {ρ : G →* Matrix ι ι ℂ} {π : G →* Matrix κ κ ℂ}
    (hρ : Continuous ρ) (hπ : Continuous π) {e d : Matrix ι ι S} {e' d' : Matrix κ κ S}
    (he : IsIdempotentElem e) (hd : IsIdempotentElem d) (he' : IsIdempotentElem e')
    (hd' : IsIdempotentElem d') (heq : Intertwines α ρ ρ e) (hdq : Intertwines α ρ ρ d)
    (heq' : Intertwines α π π e') (hdq' : Intertwines α π π d') {u : Matrix κ ι S}
    {v : Matrix ι κ S} (hu : Intertwines α π ρ u) (hv : Intertwines α ρ π v)
    (hvue : v * u * e = e) (hvud : v * u * d = d) (hdu : d' * u = u * d) (hvd : v * d' = d * v)
    (h : e' = d' + u * (e - d) * v) :
    idemClass α π hπ e' he' heq' - idemClass α π hπ d' hd' hdq' =
      idemClass α ρ hρ e he heq - idemClass α ρ hρ d hd hdq := by
  -- the two idempotents have the common summand `d' - u d v`
  have key : ∀ {s : Matrix ι ι S} (hs : IsIdempotentElem s) (hsq : Intertwines α ρ ρ s)
      (_ : v * u * s = s) {s' : Matrix κ κ S} (hs' : IsIdempotentElem s')
      (hsq' : Intertwines α π π s') (_ : s' = u * s * v + (d' - u * d * v))
      (hn : IsIdempotentElem (d' - u * d * v)) (hnq : Intertwines α π π (d' - u * d * v)),
      idemClass α π hπ s' hs' hsq' =
        idemClass α ρ hρ s hs hsq + idemClass α π hπ (d' - u * d * v) hn hnq := by
    intro s hs hsq hvus s' hs' hsq' h' hn hnq
    have h₁ : u * s * v * (u * s * v) = u * s * v := by
      calc u * s * v * (u * s * v) = u * s * (v * u * s) * v := by simp only [Matrix.mul_assoc]
        _ = u * s * v := by rw [hvus, Matrix.mul_assoc u s s, hs.eq]
    have h₂ : u * s * v * (d' - u * d * v) = 0 := by
      calc u * s * v * (d' - u * d * v) = u * s * (v * d') - u * s * (v * u * d) * v := by
            simp only [Matrix.mul_sub, Matrix.mul_assoc]
        _ = 0 := by rw [hvd, hvud, ← Matrix.mul_assoc, sub_self]
    have h₃ : (d' - u * d * v) * (u * s * v) = 0 := by
      calc (d' - u * d * v) * (u * s * v) = d' * u * s * v - u * d * (v * u * s) * v := by
            simp only [Matrix.sub_mul, Matrix.mul_assoc]
        _ = 0 := by rw [hdu, hvus, sub_self]
    subst h'
    rw [idemClass_add_of_mul_eq_zero hπ h₁ hn ((hu.mul hsq).mul hv) hnq h₂ h₃ hs' hsq']
    congr 1
    refine (idemClass_congr _ _ _ _ _ _ ⟨u * s, s * v, ?_, ?_, hu.mul hsq, hsq.mul hv⟩).symm
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc v, hvus, hs.eq]
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc s, hs.eq, ← Matrix.mul_assoc]
  have hn : IsIdempotentElem (d' - u * d * v) := by
    calc (d' - u * d * v) * (d' - u * d * v)
        = d' * d' - d' * u * d * v - (u * d * (v * d') - u * d * (v * u * d) * v) := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
          abel
      _ = d' - u * d * v := by
          rw [hd'.eq, hdu, hvd, hvud, Matrix.mul_assoc u d d, hd.eq, ← Matrix.mul_assoc,
            Matrix.mul_assoc u d d, hd.eq, sub_self, sub_zero]
  have hnq : Intertwines α π π (d' - u * d * v) := fun g => by
    rw [Matrix.map_sub _ (map_sub (α g)), Matrix.mul_sub, Matrix.sub_mul, hdq' g,
      ((hu.mul hdq).mul hv) g]
  rw [key he heq hvue he' heq' (by rw [h, Matrix.mul_sub, Matrix.sub_mul]; abel) hn hnq,
    key hd hdq hvud hd' hdq' (by abel) hn hnq, add_sub_add_right_eq_sub]

end Compress

end KTheory
