import Canon.Lemmas.Soergel.Singular.PolynomialAction
import Canon.Lemmas.Soergel.Singular.SquarePoint
import Canon.Soergel.Singular.Crossing
import Canon.Soergel.Singular.Extension

/-!
# Points of complexes of bimodules

A linear form on a complex of bimodules over two polynomial rings is a point if the variables act
on it by fixed values.  Points of two complexes whose values agree on the ring in the middle give a
point of their tensor product, so elements of a tensor product can be told apart.

## Main results

* `FurtherTheory.IsPoint`: the notion.
* `FurtherTheory.IsPoint.exists_tensor`, `FurtherTheory.IsPoint.extendScalars`,
  `FurtherTheory.IsPoint.comap`.
* `FurtherTheory.isPoint_positiveCrossing`: the points of the terms of a crossing.
* `FurtherTheory.exists_isPoint_crossing`: the points at which its strands change places.
-/

open Polynomial TensorProduct

noncomputable section

namespace FurtherTheory

open Soergel Soergel.Singular Soergel.GradedBimoduleComplex

variable {k : Type} [CommRing k] {ι κ μ σ : Type} {wl : ι → ℤ} {wm : κ → ℤ} {wr : μ → ℤ}

/-- The linear form `v` is a point of `M`: the variables of the left ring have the values `l`
there, those of the right ring the values `r`. -/
structure IsPoint (M : GradedBimoduleComplex k wl wr) (l : ι → k) (r : μ → k)
    (v : M.carrier →ₗ[k] k) : Prop where
  left : ∀ i m, v (M.xl i m) = l i * v m
  right : ∀ j m, v (M.xr j m) = r j * v m

theorem IsPoint.congr {M : GradedBimoduleComplex k wl wr} {l l' : ι → k} {r r' : μ → k}
    {v : M.carrier →ₗ[k] k} (h : IsPoint M l r v) (hl : ∀ i, l i = l' i) (hr : ∀ j, r j = r' j) :
    IsPoint M l' r' v := by
  rwa [← funext hl, ← funext hr]

/-- The difference of a right and a left variable acts by the difference of their values. -/
theorem IsPoint.sub {M : GradedBimoduleComplex k wl wr} {l : ι → k} {r : μ → k}
    {v : M.carrier →ₗ[k] k} (h : IsPoint M l r v) (j : μ) (i : ι) (m : M.carrier) :
    v ((M.xr j - M.xl i) m) = (r j - l i) * v m := by
  rw [LinearMap.sub_apply, map_sub, h.right, h.left, sub_mul]

/-- Evaluation is a point of the ring as a bimodule. -/
theorem isPoint_regular (l : ι → k) :
    IsPoint (regularGraded k wl) l l (MvPolynomial.aeval l).toLinearMap := by
  have h : ∀ i (f : MvPolynomial ι k),
      MvPolynomial.aeval l (MvPolynomial.X i * f) = l i * MvPolynomial.aeval l f := fun i f => by
    rw [map_mul, MvPolynomial.aeval_X]
  exact ⟨h, h⟩

/-- Points that agree on the ring in the middle give a point of the tensor product. -/
theorem IsPoint.exists_tensor {M : GradedBimoduleComplex k wl wm}
    {N : GradedBimoduleComplex k wm wr} {l : ι → k} {c c' : κ → k} {r : μ → k}
    {v : M.carrier →ₗ[k] k} {v' : N.carrier →ₗ[k] k} (h : IsPoint M l c v) (h' : IsPoint N c' r v')
    (hc : ∀ j, c j = c' j) :
    ∃ φ : (M.tensor N).carrier →ₗ[k] k,
      IsPoint (M.tensor N) l r φ ∧ ∀ m m', φ (tmul M N m m') = v m * v' m' := by
  let φ : (M.tensor N).carrier →ₗ[k] k :=
    tensorLift M N ((LinearMap.mul k k ∘ₗ v).compl₂ v') fun j m m' => by
      show v (M.xr j m) * v' m' = v m * v' (N.xl j m')
      rw [h.right, h'.left, hc]
      ring
  have hφ : ∀ m m', φ (tmul M N m m') = v m * v' m' := fun _ _ => rfl
  refine ⟨φ, ⟨fun i t => ?_, fun j t => ?_⟩, hφ⟩
  · refine LinearMap.congr_fun (tensor_ext M N (f := φ ∘ₗ (M.tensor N).xl i) (g := l i • φ)
      fun m m' => ?_) t
    show v (M.xl i m) * v' m' = l i * (v m * v' m')
    rw [h.left, mul_assoc]
  · refine LinearMap.congr_fun (tensor_ext M N (f := φ ∘ₗ (M.tensor N).xr j) (g := r j • φ)
      fun m m' => ?_) t
    show v m * v' (N.xr j m') = r j * (v m * v' m')
    rw [h'.right]
    ring

/-- A point of a complex with the values `z` of further variables. -/
theorem IsPoint.extendScalars {M : GradedBimoduleComplex k wl wr} {l : ι → k} {r : μ → k}
    {v : M.carrier →ₗ[k] k} (h : IsPoint M l r v) (ws : σ → ℤ) (z : σ → k) :
    IsPoint (M.extendScalars ws) (Sum.elim l z) (Sum.elim r z)
      (LinearMap.mul' k k ∘ₗ TensorProduct.map v (MvPolynomial.aeval z).toLinearMap) := by
  have key : ∀ {τ : Type} (op : τ → M.carrier →ₗ[k] M.carrier) (w : τ → k)
      (_ : ∀ i m, v (op i m) = w i * v m) (x : τ ⊕ σ),
      (LinearMap.mul' k k ∘ₗ TensorProduct.map v (MvPolynomial.aeval z).toLinearMap) ∘ₗ
          extendedOp M op x =
        Sum.elim w z x •
          (LinearMap.mul' k k ∘ₗ TensorProduct.map v (MvPolynomial.aeval z).toLinearMap) := by
    refine fun op w hw x => TensorProduct.ext' fun m f => ?_
    rcases x with i | s
    · show v (op i m) * MvPolynomial.aeval z f = w i * (v m * MvPolynomial.aeval z f)
      rw [hw, mul_assoc]
    · show v m * MvPolynomial.aeval z (MvPolynomial.X s * f) =
        z s * (v m * MvPolynomial.aeval z f)
      rw [map_mul, MvPolynomial.aeval_X]
      ring
  exact ⟨fun x t => LinearMap.congr_fun (key M.xl l h.left x) t,
    fun x t => LinearMap.congr_fun (key M.xr r h.right x) t⟩

/-- A point after a change of variables. -/
theorem IsPoint.comap {M : GradedBimoduleComplex k wl wr} {l : ι → k} {r : μ → k}
    {v : M.carrier →ₗ[k] k} (h : IsPoint M l r v) {ι' μ' : Type} {wl' : ι' → ℤ} {wr' : μ' → ℤ}
    (f : ι' → ι) (g : μ' → μ) (hf : ∀ i, wl (f i) = wl' i) (hg : ∀ j, wr (g j) = wr' j) :
    IsPoint (M.comap f g hf hg) (l ∘ f) (r ∘ g) v :=
  ⟨fun i => h.left (f i), fun j => h.right (g j)⟩

variable {a b : ℕ} (i : Fin (min a b + 1))

/-- A point of the term `M_i` is one of the complex of the crossing. -/
theorem isPoint_positiveCrossing (P : SquareRing k a b i →ₐ[k] k) :
    IsPoint (positiveCrossing k a b) (fun x => P (leftValue k a b i x))
      (fun x => P (rightValue k a b i x)) (P.toLinearMap ∘ₗ LinearMap.proj i) :=
  ⟨fun x m => map_mul P (leftValue k a b i x) (m i),
    fun x m => map_mul P (rightValue k a b i x) (m i)⟩

/-- The same for the crossing of the other sign. -/
theorem isPoint_negativeCrossing (P : SquareRing k a b i →ₐ[k] k) :
    IsPoint (negativeCrossing k a b) (fun x => P (leftValue k a b i x))
      (fun x => P (rightValue k a b i x)) (P.toLinearMap ∘ₗ LinearMap.proj i) :=
  ⟨fun x m => map_mul P (leftValue k a b i x) (m i),
    fun x m => map_mul P (rightValue k a b i x) (m i)⟩

/-- The values of the left variables at a point of `M_i`. -/
theorem squarePoint_leftValue {i : ℕ} {v : SquareGen a b i → k}
    (hv : monicOf (fun r => v (.leftFirst r)) * monicOf (fun r => v (.leftSecond r)) =
      monicOf (fun r => v (.rightFirst r)) * monicOf (fun r => v (.rightSecond r)))
    (x : Fin a ⊕ Fin b) :
    squarePoint v hv (leftValue k a b i x) = leftImage (monicOf fun r => v (.common r))
      (monicOf fun r => v (.leftFirst r)) (monicOf fun r => v (.leftSecond r)) x := by
  change (squarePoint v hv).toRingHom _ = _
  rw [leftValue, map_leftImage]
  simp only [map_squarePoly_squarePoint]

/-- The values of the right variables at a point of `M_i`. -/
theorem squarePoint_rightValue {i : ℕ} {v : SquareGen a b i → k}
    (hv : monicOf (fun r => v (.leftFirst r)) * monicOf (fun r => v (.leftSecond r)) =
      monicOf (fun r => v (.rightFirst r)) * monicOf (fun r => v (.rightSecond r)))
    (x : Fin b ⊕ Fin a) :
    squarePoint v hv (rightValue k a b i x) = leftImage (monicOf fun r => v (.common r))
      (monicOf fun r => v (.rightFirst r)) (monicOf fun r => v (.rightSecond r)) x := by
  change (squarePoint v hv).toRingHom _ = _
  rw [rightValue, map_leftImage]
  simp only [map_squarePoly_squarePoint]

/-- Every term of a crossing has the origin: all variables vanish there. -/
theorem exists_squareOrigin : ∃ P : SquareRing k a b i →ₐ[k] k,
    (∀ x, P (leftValue k a b i x) = 0) ∧ ∀ x, P (rightValue k a b i x) = 0 := by
  have key : ∀ {m n r s : ℕ} (_ : r + s = m) (x : Fin m ⊕ Fin n),
      leftImage (X ^ r : k[X]) (X ^ s) (X ^ n) x = 0 := by
    rintro m n r s rfl (x | x)
    · rw [leftImage, Sum.elim_inl, ← pow_add, coeff_X_pow, if_neg x.isLt.ne]
    · rw [leftImage, Sum.elim_inr, coeff_X_pow, if_neg x.isLt.ne]
  refine ⟨squarePoint (fun _ => 0) ?_, fun x => ?_, fun x => ?_⟩
  · simp only [monicOf_zero, ← pow_add]
    congr 1
    omega
  · rw [squarePoint_leftValue]
    simp only [monicOf_zero]
    exact key (by omega) x
  · rw [squarePoint_rightValue]
    simp only [monicOf_zero]
    exact key (by omega) x

/-- On the term `M_0` the two strands can change places. -/
theorem exists_squarePoint_swap (z : Fin a ⊕ Fin b → k) : ∃ P : SquareRing k a b 0 →ₐ[k] k,
    (∀ x, P (leftValue k a b 0 x) = z x) ∧ ∀ x, P (rightValue k a b 0 x) = z x.swap := by
  let v : SquareGen a b 0 → k := fun g => match g with
    | .common _ => 0
    | .leftFirst r => z (.inl r)
    | .leftSecond r => z (.inr r)
    | .rightFirst r => z (.inr r)
    | .rightSecond r => z (.inl r)
  have key : ∀ {m n : ℕ} (c : Fin m ⊕ Fin n → k) (x : Fin m ⊕ Fin n),
      leftImage (monicOf fun _ : Fin 0 => (0 : k)) (monicOf fun r => c (.inl r))
        (monicOf fun r => c (.inr r)) x = c x := by
    rintro m n c (r | r)
    · rw [monicOf_zero, pow_zero, leftImage, Sum.elim_inl, one_mul, coeff_monicOf_fin]
    · rw [leftImage, Sum.elim_inr, coeff_monicOf_fin]
  exact ⟨squarePoint v (mul_comm _ _), fun x => (squarePoint_leftValue _ x).trans (key z x),
    fun x => (squarePoint_rightValue _ x).trans (key (z ∘ Sum.swap) x)⟩

/-- In the complex of a crossing of either sign, extended by further variables, the two strands can
change places. -/
theorem exists_isPoint_crossing (e : Bool) (ws : σ → ℤ) (u : Fin a ⊕ Fin b → k) (z : σ → k) :
    ∃ v : ((if e then positiveCrossing k a b else negativeCrossing k a b).extendScalars
        ws).carrier →ₗ[k] k, (∃ t, v t = 1) ∧
      IsPoint _ (Sum.elim u z) (Sum.elim (fun x => u x.swap) z) v := by
  obtain ⟨P, hl, hr⟩ := exists_squarePoint_swap u
  have key : ∀ (M : GradedBimoduleComplex k (pairWeight a b) (pairWeight b a))
      (v : M.carrier →ₗ[k] k) (_ : ∃ t, v t = 1) (_ : IsPoint M u (fun x => u x.swap) v),
      ∃ v : (M.extendScalars ws).carrier →ₗ[k] k, (∃ t, v t = 1) ∧
        IsPoint _ (Sum.elim u z) (Sum.elim (fun x => u x.swap) z) v := by
    rintro M v ⟨t, ht⟩ hv
    refine ⟨_, ⟨t ⊗ₜ 1, ?_⟩, hv.extendScalars ws z⟩
    show v t * MvPolynomial.aeval z (1 : MvPolynomial σ k) = 1
    rw [ht, map_one, one_mul]
  cases e
  · exact key _ _ ⟨(1 : CrossingModule k a b), map_one P⟩
      ((isPoint_negativeCrossing 0 P).congr hl hr)
  · exact key _ _ ⟨(1 : CrossingModule k a b), map_one P⟩
      ((isPoint_positiveCrossing 0 P).congr hl hr)

/-- On both terms of a crossing of colours one the two strands can go on in their slots. -/
theorem exists_squarePoint_straight (i : Fin (min 1 1 + 1)) (z : Fin 1 ⊕ Fin 1 → k) :
    ∃ P : SquareRing k 1 1 i →ₐ[k] k,
      (∀ x, P (leftValue k 1 1 i x) = z x) ∧ ∀ x, P (rightValue k 1 1 i x) = z x := by
  let v : SquareGen 1 1 i → k := fun g => match g with
    | .common _ => z (.inl 0)
    | .leftFirst _ => z (.inl 0)
    | .leftSecond _ => z (.inr 0)
    | .rightFirst _ => z (.inl 0)
    | .rightSecond _ => z (.inr 0)
  have key : ∀ (m n : ℕ) (_ : m = 0 ∧ n = 1 ∨ m = 1 ∧ n = 0) (x : Fin 1 ⊕ Fin 1),
      leftImage (monicOf fun _ : Fin m => z (.inl 0)) (monicOf fun _ : Fin n => z (.inl 0))
        (monicOf fun _ : Fin 1 => z (.inr 0)) x = z x := by
    rintro m n (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (r | r) <;> obtain rfl := Subsingleton.elim r 0 <;>
      simp [leftImage, monicOf]
  have hi : (i : ℕ) = 0 ∧ 1 - (i : ℕ) = 1 ∨ (i : ℕ) = 1 ∧ 1 - (i : ℕ) = 0 := by omega
  exact ⟨squarePoint v rfl, fun x => (squarePoint_leftValue _ x).trans (key _ _ hi x),
    fun x => (squarePoint_rightValue _ x).trans (key _ _ hi x)⟩

end FurtherTheory
