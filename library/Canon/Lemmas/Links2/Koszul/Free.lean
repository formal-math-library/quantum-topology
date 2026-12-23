/-
Koszul factorizations given by matrices.
-/
import Canon.Algebra.Homology.MatrixFactorization.Basic
import Canon.Algebra.Homology.MatrixFactorization.TensorProduct
import Canon.Published2.Koszul.Basic

/-!
# Koszul factorizations given by matrices

The library has the Koszul factorization of two sequences also as a free module with a basis and a
matrix, `FreeFactorization.koszul`.  It is isomorphic to the one that is made of tensor products.

## Main results

* `Published2.Koszul.exists_equiv_koszul`: the isomorphism.
-/

universe u

open TensorProduct

namespace Published2.Koszul

variable {R : Type u} [CommRing R] {w w' : R}

/-- A linear isomorphism of a factorization that is given by a matrix with another one: it respects
the parity and the differential. -/
private def IsIso (M : FreeFactorization R w) (K : Duplex.{u} R w')
    (e : (M.ι → R) ≃ₗ[R] K.X₀ × K.X₁) : Prop :=
  (∀ i, (M.parity i = 0 → (e (Pi.single i 1)).2 = 0) ∧
    (M.parity i = 1 → (e (Pi.single i 1)).1 = 0)) ∧
  ∀ x, e (M.d.mulVec x) = K.oddEnd (e x)

variable {M : FreeFactorization R w} {K : Duplex.{u} R w'} {e : (M.ι → R) ≃ₗ[R] K.X₀ × K.X₁}

private theorem zmod_two (p : ZMod 2) : p = 0 ∨ p = 1 := by
  revert p
  decide

private theorem IsIso.sign (h : IsIso M K e) (x : M.ι → R) :
    e (M.sign.mulVec x) = ((e x).1, -(e x).2) := by
  suffices e.toLinearMap ∘ₗ M.sign.mulVecLin =
      ((LinearMap.fst R K.X₀ K.X₁).prod (-LinearMap.snd R K.X₀ K.X₁)) ∘ₗ e.toLinearMap from
    LinearMap.congr_fun this x
  refine (Pi.basisFun R M.ι).ext fun i => ?_
  rcases zmod_two (M.parity i) with h2 | h2
  · have := (h.1 i).1 h2
    simp [FreeFactorization.sign, h2, Prod.ext_iff, this]
  · have := (h.1 i).2 h2
    simp [FreeFactorization.sign, h2, Prod.ext_iff, this, Pi.single_neg]

/-- A vector with entries at the pairs `(i, 0)` and `(i, 1)` as two vectors. -/
private def split (R ι : Type*) [CommRing R] : (ι × Fin 2 → R) ≃ₗ[R] (ι → R) × (ι → R) where
  toFun x := (fun i => x (i, 0), fun i => x (i, 1))
  invFun y p := if p.2 = 0 then y.1 p.1 else y.2 p.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by
    funext ⟨i, j⟩
    fin_cases j <;> rfl
  right_inv _ := rfl

private theorem split_single {ι : Type*} [DecidableEq ι] (i : ι) :
    split R ι (Pi.single (i, 0) 1) = (Pi.single i 1, 0) ∧
      split R ι (Pi.single (i, 1) 1) = (0, Pi.single i 1) := by
  constructor <;> refine Prod.ext (funext fun i' => ?_) (funext fun i' => ?_)
  · change (Pi.single (i, 0) 1 : ι × Fin 2 → R) (i', 0) = _
    simp [Pi.single_apply]
  · change (Pi.single (i, 0) 1 : ι × Fin 2 → R) (i', 1) = _
    simp
  · change (Pi.single (i, 1) 1 : ι × Fin 2 → R) (i', 0) = _
    simp
  · change (Pi.single (i, 1) 1 : ι × Fin 2 → R) (i', 1) = _
    simp [Pi.single_apply]

/-- The differential of the tensor product with a factorization of rank one. -/
private theorem split_d (a b : R) (k : ℤ) (x : M.ι × Fin 2 → R) :
    split R M.ι ((M.tensor (FreeFactorization.rankOne a b k)).d.mulVec x) =
      (M.d.mulVec (fun i => x (i, 0)) + b • M.sign.mulVec fun i => x (i, 1),
        M.d.mulVec (fun i => x (i, 1)) + a • M.sign.mulVec fun i => x (i, 0)) := by
  have h (i : M.ι) (j : Fin 2) : (M.tensor (FreeFactorization.rankOne a b k)).d.mulVec x (i, j) =
      ∑ i', ∑ j', (M.d i i' * (1 : Matrix (Fin 2) (Fin 2) R) j j' +
        M.sign i i' * !![0, b; a, 0] j j') * x (i', j') :=
    Fintype.sum_prod_type _
  refine Prod.ext (funext fun i => (h i 0).trans ?_) (funext fun i => (h i 1).trans ?_)
  · simp [Matrix.mulVec, dotProduct, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm,
      mul_assoc]
  · simp [Matrix.mulVec, dotProduct, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm,
      mul_assoc, add_comm]

/-- The two modules of a tensor product with a factorization of rank one. -/
private noncomputable def tensorEquiv (A B : Type*) [AddCommGroup A] [Module R A] [AddCommGroup B]
    [Module R B] :
    ((A × B) × (A × B)) ≃ₗ[R] ((A ⊗[R] R) × (B ⊗[R] R)) × ((A ⊗[R] R) × (B ⊗[R] R)) :=
  let swap : ((A × B) × (A × B)) ≃ₗ[R] (A × B) × (A × B) :=
    { toFun x := ((x.1.1, x.2.2), (x.2.1, x.1.2))
      invFun x := ((x.1.1, x.2.2), (x.2.1, x.1.2))
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      left_inv _ := rfl
      right_inv _ := rfl }
  let r := (TensorProduct.rid R A).symm.prodCongr (TensorProduct.rid R B).symm
  swap.trans (r.prodCongr r)

private theorem IsIso.tensor (h : IsIso M K e) (a b : R) (k : ℤ) {v : R} (hv : w' + a * b = v) :
    IsIso (M.tensor (FreeFactorization.rankOne a b k))
      (K.tensorProduct (Duplex.rankOne a b rfl) hv)
      ((split R M.ι).trans ((e.prodCongr e).trans (tensorEquiv (R := R) K.X₀ K.X₁))) := by
  have ht (y : (M.ι → R) × (M.ι → R)) : tensorEquiv (R := R) K.X₀ K.X₁ (e y.1, e y.2) =
    (((e y.1).1 ⊗ₜ 1, (e y.2).2 ⊗ₜ 1), ((e y.2).1 ⊗ₜ 1, (e y.1).2 ⊗ₜ 1)) := rfl
  constructor
  · rintro ⟨i, j⟩
    change Fin 2 at j
    obtain ⟨h2, h3⟩ := h.1 i
    have h0 : (1 : ZMod 2) ≠ 0 := by decide
    have h1 : (1 : ZMod 2) + 1 = 0 := by decide
    change (M.parity i + (![0, 1] : Fin 2 → ZMod 2) j = 0 → (tensorEquiv (R := R) K.X₀ K.X₁
        (e (split R M.ι (Pi.single (i, j) 1)).1, e (split R M.ι (Pi.single (i, j) 1)).2)).2 = 0) ∧
      (M.parity i + (![0, 1] : Fin 2 → ZMod 2) j = 1 → (tensorEquiv (R := R) K.X₀ K.X₁
        (e (split R M.ι (Pi.single (i, j) 1)).1, e (split R M.ι (Pi.single (i, j) 1)).2)).1 = 0)
    rw [ht]
    rcases zmod_two (M.parity i) with h4 | h4 <;> fin_cases j
    · simp [(split_single i).1, h4, h2 h4, h0.symm]
    · simp [(split_single i).2, h4, h2 h4]
    · simp [(split_single i).1, h4, h3 h4]
    · simp [(split_single i).2, h4, h3 h4, h1, h0.symm]
  · intro (x : M.ι × Fin 2 → R)
    refine (congrArg (fun y => tensorEquiv (R := R) K.X₀ K.X₁ (e y.1, e y.2))
      (split_d a b k x)).trans ((ht _).trans ?_)
    simp only [map_add, map_smul, h.sign, h.2]
    generalize hp : e (fun i => x (i, 0)) = p
    generalize hq : e (fun i => x (i, 1)) = q
    have hx : ((split R M.ι).trans ((e.prodCongr e).trans (tensorEquiv (R := R) K.X₀ K.X₁))) x =
        ((p.1 ⊗ₜ 1, q.2 ⊗ₜ 1), (q.1 ⊗ₜ 1, p.2 ⊗ₜ 1)) := by
      rw [← hp, ← hq]
      rfl
    refine Eq.trans ?_
      (congrArg (K.tensorProduct (Duplex.rankOne a b rfl) hv).oddEnd hx).symm
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
    · change (K.d₁ p.2 + b • q.1) ⊗ₜ (1 : R) = q.1 ⊗ₜ (b • (1 : R)) + K.d₁ p.2 ⊗ₜ (1 : R)
      rw [add_tmul, ← smul_tmul, add_comm]
    · change (K.d₀ q.1 + a • -p.2) ⊗ₜ (1 : R) = K.d₀ q.1 ⊗ₜ (1 : R) + -(p.2 ⊗ₜ (a • (1 : R)))
      rw [add_tmul, ← smul_tmul, smul_neg, neg_tmul]
    · change (K.d₁ q.2 + a • p.1) ⊗ₜ (1 : R) = p.1 ⊗ₜ (a • (1 : R)) + K.d₁ q.2 ⊗ₜ (1 : R)
      rw [add_tmul, ← smul_tmul, add_comm]
    · change (K.d₀ p.1 + b • -q.2) ⊗ₜ (1 : R) = K.d₀ p.1 ⊗ₜ (1 : R) + -(q.2 ⊗ₜ (b • (1 : R)))
      rw [add_tmul, ← smul_tmul, smul_neg, neg_tmul]

private theorem exists_isIso : ∀ (m : ℕ) (a b : Fin m → R) (k : Fin m → ℤ),
    ∃ e, IsIso (FreeFactorization.koszul m a b k) (Duplex.koszulFactorization m a b) e
  | 0, a, b, k => by
    let e : (Unit → R) ≃ₗ[R] R × PUnit.{u + 1} :=
      { toFun x := (x (), ⟨⟩)
        invFun y _ := y.1
        map_add' _ _ := rfl
        map_smul' _ _ := rfl
        left_inv _ := rfl
        right_inv _ := rfl }
    refine ⟨e, fun i => ⟨fun _ => rfl, fun h => ?_⟩, fun x => ?_⟩
    · exact absurd h (by decide : (0 : ZMod 2) ≠ 1)
    · exact (congrArg e (Matrix.zero_mulVec x)).trans (map_zero e)
  | 1, a, b, k => by
    let e : (Unit × Fin 2 → R) ≃ₗ[R] R × R :=
      { toFun x := (x ((), 0), x ((), 1))
        invFun y p := if p.2 = 0 then y.1 else y.2
        map_add' _ _ := rfl
        map_smul' _ _ := rfl
        left_inv x := by
          funext ⟨i, j⟩
          fin_cases j <;> rfl
        right_inv _ := rfl }
    refine ⟨e, ?_, fun x => ?_⟩
    · rintro ⟨i, j⟩
      change Fin 2 at j
      change ((0 : ZMod 2) + (![0, 1] : Fin 2 → ZMod 2) j = 0 →
          (Pi.single ((), j) 1 : Unit × Fin 2 → R) ((), 1) = 0) ∧
        ((0 : ZMod 2) + (![0, 1] : Fin 2 → ZMod 2) j = 1 →
          (Pi.single ((), j) 1 : Unit × Fin 2 → R) ((), 0) = 0)
      fin_cases j <;> simp
    · let M := FreeFactorization.koszul 0 (Fin.init a) (Fin.init b) (Fin.init k)
      have hs (y : Unit → R) : M.sign.mulVec y () = y () :=
        (Matrix.mulVec_diagonal _ y ()).trans (one_mul _)
      have hd (y : Unit → R) : M.d.mulVec y () = 0 := congrFun (Matrix.zero_mulVec y) ()
      exact (congrArg (fun y : (Unit → R) × (Unit → R) => (y.1 (), y.2 ()))
        (split_d (M := M) (a 0) (b 0) (k 0) x)).trans (Prod.ext
          ((congrArg₂ (· + b 0 • ·) (hd _) (hs _)).trans (zero_add _))
          ((congrArg₂ (· + a 0 • ·) (hd _) (hs _)).trans (zero_add _)))
  | m + 2, a, b, k => by
    obtain ⟨e, he⟩ := exists_isIso (m + 1) (fun i => a i.castSucc) (fun i => b i.castSucc)
      fun i => k i.castSucc
    exact ⟨_, he.tensor (a (Fin.last _)) (b (Fin.last _)) (k (Fin.last _)) _⟩

/-- The Koszul factorization that is given by a matrix is isomorphic to the one with coefficients in
the ring. -/
theorem exists_equiv_koszul {m : ℕ} (a b : Fin m → R) (k : Fin m → ℤ) :
    ∃ e : ((FreeFactorization.koszul m a b k).ι → R) ≃ₗ[R]
        (factorization R a b).X₀ × (factorization R a b).X₁,
      (∀ i, ((FreeFactorization.koszul m a b k).parity i = 0 → (e (Pi.single i 1)).2 = 0) ∧
        ((FreeFactorization.koszul m a b k).parity i = 1 → (e (Pi.single i 1)).1 = 0)) ∧
      ∀ x, e ((FreeFactorization.koszul m a b k).d.mulVec x) =
        (factorization R a b).oddEnd (e x) := by
  obtain ⟨e, h1, h2⟩ := exists_isIso m a b k
  let K := Duplex.koszulFactorization m a b
  refine ⟨e.trans ((TensorProduct.lid R K.X₀).symm.prodCongr (TensorProduct.lid R K.X₁).symm),
    fun i => ⟨fun h => ?_, fun h => ?_⟩, fun x => ?_⟩
  · exact (congrArg (TensorProduct.lid R K.X₁).symm ((h1 i).1 h)).trans (map_zero _)
  · exact (congrArg (TensorProduct.lid R K.X₀).symm ((h1 i).2 h)).trans (map_zero _)
  · exact congrArg ((TensorProduct.lid R K.X₀).symm.prodCongr (TensorProduct.lid R K.X₁).symm)
      (h2 x)

end Published2.Koszul
