/-
Vectors of a module of the framed quiver that the reverses of the new arrows kill.
-/
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.CoordinateRing
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.FrameMoment
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.SimplePoints.StableFromSimple

/-!
# From the framed quiver to the quiver

On a vector killed by the reverses of the new arrows of the framed quiver, their factors in the
moment matrices are scalars: `q ^ 2` for the arrow into the vertex `v₀`, one for the others.  So if
the moment matrices of the framed quiver are scalars on this vector, then so are those of the quiver
itself.

* `FurtherProofs.QuiverAzumaya.ActsAs`: a matrix acts on a vector as a scalar.
* `FurtherProofs.QuiverAzumaya.actsAs_frameMoment`: the factors of the new arrows.
* `FurtherProofs.QuiverAzumaya.one_notMem_pointIdeal_of_frames`: such a vector over a point shows
  that the ideal of the point is not everything.
-/

noncomputable section

open Matrix QuantumGroup QuantumGroup.QuiverFrobenius SourceTargetQuiver
  FurtherTheory.QuiverAzumaya
open scoped Kronecker

namespace FurtherProofs.QuiverAzumaya

section Scalar

variable {R M : Type*} [Ring R] [Algebra ℂ R] [AddCommGroup M] [Module R M] {n : Type*} [Fintype n]
  [DecidableEq n]

/-- The matrix `A` acts on the vector `m` as the scalar `a`. -/
def ActsAs (A : Matrix n n R) (a : ℂ) (m : M) : Prop :=
  ∀ i k, A i k • m = algebraMap ℂ R (if i = k then a else 0) • m

variable {A B : Matrix n n R} {a b : ℂ} {m : M}

omit [Fintype n] in
/-- The identity matrix acts as one. -/
theorem actsAs_one : ActsAs (1 : Matrix n n R) 1 m := fun i k => by
  by_cases h : i = k
  · rw [if_pos h, h, Matrix.one_apply_eq, map_one]
  · rw [if_neg h, Matrix.one_apply_ne h, map_zero]

/-- A product acts as the product of the scalars. -/
theorem ActsAs.mul (hA : ActsAs A a m) (hB : ActsAs B b m) : ActsAs (A * B) (a * b) m := by
  intro i k
  have h : ∀ l, (A i l * B l k) • m = if l = k then algebraMap ℂ R b • A i k • m else 0 := by
    intro l
    rw [mul_smul, hB l k]
    by_cases h : l = k
    · rw [if_pos h, if_pos h, h, ← mul_smul, ← mul_smul, Algebra.commutes]
    · rw [if_neg h, if_neg h, map_zero, zero_smul, smul_zero]
  rw [Matrix.mul_apply, Finset.sum_smul, Finset.sum_congr rfl fun l _ => h l,
    Finset.sum_ite_eq' Finset.univ k, if_pos (Finset.mem_univ _), hA i k, ← mul_smul, ← map_mul]
  by_cases h' : i = k
  · rw [if_pos h', if_pos h', mul_comm]
  · rw [if_neg h', if_neg h', mul_zero]

/-- A left inverse acts as the inverse scalar. -/
theorem ActsAs.of_mul (hA : ActsAs A a m) (ha : a ≠ 0) (hAB : ActsAs (B * A) b m) :
    ActsAs B (b * a⁻¹) m := by
  intro i k
  have h : ∀ l, (B i l * A l k) • m = if l = k then algebraMap ℂ R a • B i k • m else 0 := by
    intro l
    rw [mul_smul, hA l k]
    by_cases h : l = k
    · rw [if_pos h, if_pos h, h, ← mul_smul, ← mul_smul, Algebra.commutes]
    · rw [if_neg h, if_neg h, map_zero, zero_smul, smul_zero]
  have e := hAB i k
  rw [Matrix.mul_apply, Finset.sum_smul, Finset.sum_congr rfl fun l _ => h l,
    Finset.sum_ite_eq' Finset.univ k, if_pos (Finset.mem_univ _)] at e
  have e' := congrArg (algebraMap ℂ R a⁻¹ • ·) e
  simp only [← mul_smul, ← map_mul] at e'
  rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul] at e'
  rw [e']
  by_cases h' : i = k
  · rw [if_pos h', if_pos h', mul_comm]
  · rw [if_neg h', if_neg h', mul_zero]

/-- An invertible matrix that acts as a scalar may be cancelled on the left. -/
theorem ActsAs.cancel (hA : ActsAs A a m) (ha : a ≠ 0) (hu : IsUnit A) (h : ActsAs (A * B) b m) :
    ActsAs B (a⁻¹ * b) m := by
  obtain ⟨A', hA'⟩ := hu.exists_left_inv
  have h' := (hA.of_mul (B := A') (b := 1) ha (hA' ▸ actsAs_one)).mul h
  rwa [← Matrix.mul_assoc, hA', Matrix.one_mul, one_mul] at h'

end Scalar

/-- The elements that take a vector to zero through a homomorphism form a left ideal. -/
theorem map_smul_eq_zero_of_mem_span {A R M : Type*} [Ring A] [Ring R] [AddCommGroup M] [Module R M]
    (π : A →+* R) {m : M} {S : Set A} (h : ∀ b ∈ S, π b • m = 0) {a : A}
    (ha : a ∈ Submodule.span A S) : π a • m = 0 := by
  induction ha using Submodule.span_induction with
  | mem b hb => exact h b hb
  | zero => rw [map_zero, zero_smul]
  | add a b _ _ ha hb => rw [map_add, add_smul, ha, hb, add_zero]
  | smul a b _ hb => rw [smul_eq_mul, map_mul, mul_smul, hb, smul_zero]

/-- Two homomorphisms from the coordinate ring that act equally on a module through the coordinate
functions act equally. -/
theorem map_smul_eq_of_gen {P : SourceTargetQuiver.{0, 0}} [DecidableEq P.I₀] [Fintype P.I₁]
    {δ : P.I₀ → ℕ} {R M : Type*} [Ring R] [Algebra ℂ R] [AddCommGroup M] [Module R M]
    {f : FramedCoordinateRing ℂ P δ →ₐ[ℂ] R} {x : FramedCoordinateRing ℂ P δ →ₐ[ℂ] ℂ}
    (h : ∀ a i k (m : M), f (FramedCoordinateRing.gen ℂ P δ a i k) • m =
      algebraMap ℂ R (x (FramedCoordinateRing.gen ℂ P δ a i k)) • m)
    (z : FramedCoordinateRing ℂ P δ) (m : M) : f z • m = algebraMap ℂ R (x z) • m := by
  let : Module ℂ M := Module.compHom M (algebraMap ℂ R)
  have : IsScalarTower ℂ R M := ⟨fun c r m => by
    rw [Algebra.smul_def, mul_smul]
    rfl⟩
  have e : (Algebra.lsmul ℂ ℂ M).comp f = (Algebra.ofId ℂ (Module.End ℂ M)).comp x :=
    framed_algHom_ext fun a i k => LinearMap.ext fun m => h a i k m
  exact congrArg (fun g => g z m) e

section Edge

variable {R M : Type*} [Ring R] [Algebra ℂ R] [AddCommGroup M] [Module R M] {q : ℂˣ} {m : M} {N : ℕ}

/-- The product `D X` of an arrow from a vertex of dimension one, on a vector killed by `D`. -/
theorem smul_of_isEdgePair {X : Matrix (Fin 1) (Fin N) R} {D : Matrix (Fin N) (Fin 1) R}
    (h : IsEdgePair q X D) (hD : ∀ i k, D i k • m = 0) (i k : Fin N) :
    (D i 0 * X 0 k) • m = algebraMap ℂ R (if i = k then (q : ℂ) else 0) • m := by
  have e := congrArg (· • m) (congrFun (congrFun h.dx (0, i)) (k, 0))
  have e₁ : (rMat q⁻¹ 1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) R) =
      ((q⁻¹ : ℂˣ) : ℂ) • (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) R) := by
    ext x y
    obtain rfl : x = y := Subsingleton.elim _ _
    have : x.1 = x.2 := Subsingleton.elim _ _
    simp [glRMatrix, this, Algebra.smul_def]
  have e₂ : ∀ Z : Matrix (Fin 1 × Fin N) (Fin N × Fin N) R,
      (Z * ((1 : Matrix (Fin N) (Fin N) R) ⊗ₖ D)) (0, i) (k, 0) • m = 0 := fun Z => by
    rw [Matrix.mul_apply, Finset.sum_smul]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [Matrix.kroneckerMap_apply, mul_smul, mul_smul, hD, smul_zero, smul_zero]
  have e₃ : (((1 : Matrix (Fin 1) (Fin 1) R) ⊗ₖ D) * (X ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) R)))
      (0, i) (k, 0) = D i 0 * X 0 k := by
    simp [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [e₁, Matrix.add_apply, add_smul, e₂, zero_add, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.smul_apply, e₃, flipMat, Matrix.of_apply, true_and] at e
  rw [← one_smul R (_ • m), ← map_one (algebraMap ℂ R), ← q.mul_inv, map_mul, mul_smul,
    ← mul_smul _ _ m, ← Algebra.smul_def, e]
  by_cases hik : i = k
  · rw [if_pos hik, if_pos hik, one_smul]
  · rw [if_neg hik, if_neg hik, zero_smul, smul_zero, map_zero, zero_smul]

/-- The factor at the target of an arrow from a vertex of dimension one, on a vector killed by its
reverse. -/
theorem ActsAs.of_isEdgePair {X : Matrix (Fin 1) (Fin N) R} {D : Matrix (Fin N) (Fin 1) R}
    (h : IsEdgePair q X D) (hD : ∀ i k, D i k • m = 0) :
    ActsAs (1 + ((q : ℂ) - ↑q⁻¹) • (D * X)) ((q : ℂ) ^ 2) m := by
  intro i k
  rw [Matrix.add_apply, add_smul, actsAs_one i k, Matrix.smul_apply, Algebra.smul_def, mul_smul,
    Matrix.mul_apply, Fin.sum_univ_one, smul_of_isEdgePair h hD, ← mul_smul, ← map_mul, ← add_smul,
    ← map_add]
  by_cases hik : i = k
  · rw [if_pos hik, if_pos hik, if_pos hik, sub_mul, q.inv_mul]
    ring_nf
  · rw [if_neg hik, if_neg hik, if_neg hik, mul_zero, add_zero]

end Edge

section Factor

variable {R M : Type*} [Ring R] [Algebra ℂ R] [AddCommGroup M] [Module R M] {m : M}

/-- The factor at the source of an arrow, on a vector killed by its reverse. -/
theorem actsAs_one_add {n l : Type*} [Fintype l] [DecidableEq n] (c : ℂ) (X : Matrix n l R)
    {D : Matrix l n R} (hD : ∀ i k, D i k • m = 0) : ActsAs (1 + c • (X * D)) 1 m := by
  intro i k
  rw [Matrix.add_apply, add_smul, actsAs_one i k, Matrix.smul_apply, Matrix.mul_apply,
    Algebra.smul_def, mul_smul, Finset.sum_smul, Finset.sum_eq_zero fun l _ => by
      rw [mul_smul, hD, smul_zero], smul_zero, add_zero]

end Factor

variable {Q : SourceTargetQuiver.{0, 0}} {d : Q.I₀ → ℕ} {v₀ : Q.I₀} [DecidableEq Q.I₀]

section Family

variable [LinearOrder Q.I₁] [LinearOrder (Frame d)] {q : ℂˣ} {B M : Type} [Ring B] [Algebra ℂ B]
  [AddCommGroup M] [Module B M]
  {G : (frameQuiver d v₀).MatrixFamily (frameDim d v₀) B}
  {Gs : ∀ e, Matrix (Fin (frameDim d v₀ ((frameQuiver d v₀).s e)))
    (Fin (frameDim d v₀ ((frameQuiver d v₀).s e))) B}
  {Gt : ∀ e, Matrix (Fin (frameDim d v₀ ((frameQuiver d v₀).t e)))
    (Fin (frameDim d v₀ ((frameQuiver d v₀).t e))) B}

/-- The factor of a new arrow at an old vertex, on a vector killed by the reverses. -/
theorem actsAs_arrowMoment (h : IsLocalizedFamily q G Gs Gt) {m : M}
    (hD : ∀ o i k, G (.inr (frame d v₀ o)) i k • m = 0) (v : Q.I₀) (o : Frame d) :
    ActsAs (arrowMoment ((q : ℂ) - ↑q⁻¹) G Gs Gt (Sum.inl v) (frame d v₀ o) :
      Matrix (Fin (d v)) (Fin (d v)) B) (if o = none ∧ v = v₀ then (q : ℂ) ^ 2 else 1) m := by
  rcases o with _ | i
  · have hs : (frameQuiver d v₀).s (frame d v₀ none) ≠ Sum.inl v := Sum.inr_ne_inl
    by_cases hv : v = v₀
    · subst hv
      have e₁ : targetFactor ((q : ℂ) - ↑q⁻¹) G (frame d v none) = _ := dif_neg hs
      have e₂ : arrowMoment ((q : ℂ) - ↑q⁻¹) G Gs Gt (Sum.inl v) (frame d v none) =
        targetFactor ((q : ℂ) - ↑q⁻¹) G (frame d v none) := (dif_neg hs).trans (dif_pos rfl)
      rw [if_pos ⟨rfl, rfl⟩, e₂, e₁]
      exact ActsAs.of_isEdgePair (h.edge (frame d v none) hs) (hD none)
    · have ht : (frameQuiver d v₀).t (frame d v₀ none) ≠ Sum.inl v :=
        Sum.inl_injective.ne (Ne.symm hv)
      have e : arrowMoment ((q : ℂ) - ↑q⁻¹) G Gs Gt (Sum.inl v) (frame d v₀ none) = _ :=
        (dif_neg hs).trans (dif_neg ht)
      rw [if_neg fun h => hv h.2, e]
      exact actsAs_one
  · have ht : ∀ w, (frameQuiver d v₀).t (frame d v₀ (some i)) ≠ Sum.inl w := fun _ =>
      Sum.inr_ne_inl
    rw [if_neg fun h => Option.some_ne_none i h.1]
    by_cases hv : i.1 = v
    · subst hv
      have hst : (frameQuiver d v₀).s (frame d v₀ (some i)) ≠
        (frameQuiver d v₀).t (frame d v₀ (some i)) := (ht _).symm
      have e₁ : sourceFactor ((q : ℂ) - ↑q⁻¹) G (frame d v₀ (some i)) = _ := dif_neg hst
      have e₂ : arrowMoment ((q : ℂ) - ↑q⁻¹) G Gs Gt (Sum.inl i.1) (frame d v₀ (some i)) =
        Gs (frame d v₀ (some i)) := (dif_pos rfl).trans (dif_neg (ht _))
      rw [e₂]
      have e₃ := h.mul_source (frame d v₀ (some i))
      rw [e₁] at e₃
      have e₄ := ActsAs.of_mul (b := 1) (actsAs_one_add ((q : ℂ) - ↑q⁻¹) _ (hD (some i)))
        one_ne_zero (e₃ ▸ actsAs_one)
      rwa [inv_one, mul_one] at e₄
    · have hs : (frameQuiver d v₀).s (frame d v₀ (some i)) ≠ Sum.inl v := Sum.inl_injective.ne hv
      have e : arrowMoment ((q : ℂ) - ↑q⁻¹) G Gs Gt (Sum.inl v) (frame d v₀ (some i)) = _ :=
        (dif_neg hs).trans (dif_neg (ht _))
      rw [e]
      exact actsAs_one

variable [Fintype Q.I₀]

/-- The factors of the new arrows at an old vertex, on a vector killed by the reverses. -/
theorem actsAs_frameMoment (h : IsLocalizedFamily q G Gs Gt) {m : M}
    (hD : ∀ o i k, G (.inr (frame d v₀ o)) i k • m = 0) (v : Q.I₀) :
    ActsAs (frameMoment ((q : ℂ) - ↑q⁻¹) G Gs Gt v) (if v = v₀ then (q : ℂ) ^ 2 else 1) m := by
  have key : ∀ l : List (Frame d), ActsAs ((l.map fun o =>
      (arrowMoment ((q : ℂ) - ↑q⁻¹) G Gs Gt (Sum.inl v) (frame d v₀ o) :
        Matrix (Fin (d v)) (Fin (d v)) B)).prod)
      (l.map fun o => if o = none ∧ v = v₀ then (q : ℂ) ^ 2 else 1).prod m := by
    intro l
    induction l with
    | nil => exact actsAs_one
    | cons o l ih =>
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
      exact (actsAs_arrowMoment h hD v o).mul ih
  have e : ∀ l : List (Frame d), l.Nodup → (∀ o, o ∈ l) → ActsAs ((l.map fun o =>
      (arrowMoment ((q : ℂ) - ↑q⁻¹) G Gs Gt (Sum.inl v) (frame d v₀ o) :
        Matrix (Fin (d v)) (Fin (d v)) B)).prod) (if v = v₀ then (q : ℂ) ^ 2 else 1) m := by
    intro l hl hl'
    have e := key l
    rw [← List.prod_toFinset _ hl, Finset.eq_univ_of_forall fun o => List.mem_toFinset.2 (hl' o)]
      at e
    by_cases hv : v = v₀ <;> simpa [hv] using e
  exact e _ (List.nodup_reverse.2 (Finset.sort_nodup _ _)) fun o =>
    List.mem_reverse.2 ((Finset.mem_sort _).2 (Finset.mem_univ o))

/-- The factors of the new arrows at an old vertex are invertible. -/
theorem isUnit_frameMoment (h : IsLocalizedFamily q G Gs Gt) (v : Q.I₀) :
    IsUnit (frameMoment ((q : ℂ) - ↑q⁻¹) G Gs Gt v) := by
  refine List.prod_isUnit fun N hN => ?_
  obtain ⟨o, -, rfl⟩ := List.mem_map.1 hN
  exact (isReflection_arrowMoment h (Sum.inl v) (frame d v₀ o)).2

end Family

variable [Fintype Q.I₀] [Fintype Q.I₁] [LinearOrder Q.I₁] [LinearOrder (Frame d)] {q : ℂˣ} {ℓ : ℕ}
  {hℓ : Odd ℓ} {hℓ1 : 1 < ℓ} {hq : IsPrimitiveRoot (q : ℂ) ℓ} {M : Type} [AddCommGroup M]
  [Module (DetLocalizedQuantumQuiverAlgebra q (frameQuiver d v₀) (frameDim d v₀)) M]

/-- **The ideal of a point is not everything** if a module of the framed quiver has, over the point,
a vector killed by the reverses of the new arrows on which the moment matrices are scalars. -/
theorem one_notMem_pointIdeal_of_frames {ξ : Q.I₀ → ℂˣ} {x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ}
    (hx : ∀ a i k (m : M), frobeniusEmbedding (frameQuiver d v₀) _ hℓ hℓ1 hq
        (oldFamily (FramedCoordinateRing.gen ℂ (frameQuiver d v₀) _) a i k) • m =
      algebraMap ℂ (DetLocalizedQuantumQuiverAlgebra q (frameQuiver d v₀) (frameDim d v₀))
        (x (FramedCoordinateRing.gen ℂ Q d a i k)) • m) {m : M} (hm : m ≠ 0)
    (hD : ∀ c i k, DetLocalizedQuantumQuiverAlgebra.gen q (frameQuiver d v₀) (frameDim d v₀)
      (.inr (frame d v₀ c)) i k • m = 0)
    (hμ : ∀ v i k, DetLocalizedQuantumQuiverAlgebra.momentMap q (frameQuiver d v₀) (frameDim d v₀)
        (Sum.inl v) i k • m =
      algebraMap ℂ (DetLocalizedQuantumQuiverAlgebra q (frameQuiver d v₀) (frameDim d v₀))
        (if i = k then (frameScalar v₀ q ξ v : ℂ) else 0) • m) :
    1 ∉ pointIdeal hℓ hℓ1 hq ξ x := by
  obtain ⟨π, -, hF, hπ⟩ := exists_oldHom (d := d) v₀ hℓ hℓ1 hq
  intro h1
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 h1
  have ha' : π a • m = 0 := map_smul_eq_zero_of_mem_span π.toRingHom (by
    rintro _ ⟨v, i, k, rfl⟩
    have hG := DetLocalizedQuantumQuiverAlgebra.isLocalizedFamily_gen (q := q)
      (Q := frameQuiver d v₀) (d := frameDim d v₀)
    have hN := actsAs_frameMoment hG hD v
    have h₁ : ActsAs (DetLocalizedQuantumQuiverAlgebra.momentMap q (frameQuiver d v₀)
      (frameDim d v₀) (Sum.inl v) : Matrix (Fin (d v)) (Fin (d v)) _) _ m := hμ v
    rw [hπ v] at h₁
    have h₂ := hN.cancel (by split_ifs <;> simp) (isUnit_frameMoment hG v) h₁ i k
    have e : (if v = v₀ then (q : ℂ) ^ 2 else 1)⁻¹ * (frameScalar v₀ q ξ v : ℂ) = ξ v := by
      unfold frameScalar
      split_ifs <;> simp
    rw [e] at h₂
    have e' : π ((DetLocalizedQuantumQuiverAlgebra.momentMap q Q d v - (ξ v : ℂ) •
        (1 : Matrix (Fin (d v)) (Fin (d v)) (DetLocalizedQuantumQuiverAlgebra q Q d))) i k) =
        ((DetLocalizedQuantumQuiverAlgebra.momentMap q Q d v).map π) i k -
          algebraMap ℂ _ (if i = k then (ξ v : ℂ) else 0) := by
      rw [Matrix.sub_apply, Matrix.smul_apply, map_sub, map_smul, Matrix.map_apply]
      by_cases hik : i = k
      · rw [if_pos hik, hik, Matrix.one_apply_eq, map_one, Algebra.smul_def, mul_one]
      · rw [if_neg hik, Matrix.one_apply_ne hik, map_zero, map_zero, smul_zero]
    refine (congrArg (· • m) e').trans ?_
    rw [sub_smul, h₂, sub_self]) ha
  have hb' : π b • m = 0 := map_smul_eq_zero_of_mem_span π.toRingHom (by
    rintro _ ⟨z, hz, rfl⟩
    refine (map_smul_eq_of_gen (f := π.comp (frobeniusEmbedding Q d hℓ hℓ1 hq)) (x := x)
      (fun a i k m => ?_) z m).trans (by rw [hz, map_zero, zero_smul])
    exact (congrArg (· • m) (hF a i k)).trans (hx a i k m)) hb
  refine hm ?_
  rw [← one_smul (DetLocalizedQuantumQuiverAlgebra q (frameQuiver d v₀) (frameDim d v₀)) m,
    ← map_one π, ← hab, map_add, add_smul, ha', hb', add_zero]

end FurtherProofs.QuiverAzumaya

end
