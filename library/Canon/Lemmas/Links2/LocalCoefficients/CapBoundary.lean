import Canon.Published2.LocalCoefficients.Cap

/-!
# The boundary of a cap product with local coefficients

For a cochain `c` of degree `q` and a chain `z` of degree `p + 1 + q` the boundary of the cap
product is `∂(c ∩ z) = c ∩ ∂z + (-1)ᵖ⁺¹ δc ∩ z`.
-/

universe u v w w'

open scoped TensorProduct

namespace Published2.LocalCoefficients

variable {R : Type v} [CommRing R] {X : Type u} [TopologicalSpace X]

variable (L : LocalSystem.{u, v, w} R X) (M : LocalSystem.{u, v, w'} R X)

/-- The front `p`-face of a standard simplex of dimension `n`. -/
noncomputable abbrev front {p q n : ℕ} (h : p + q = n) :
    C(stdSimplex ℝ (Fin (p + 1)), stdSimplex ℝ (Fin (n + 1))) :=
  simplexMap fun i => ⟨i, by omega⟩

/-- The back `q`-face of a standard simplex of dimension `n`. -/
noncomputable abbrev back {p q n : ℕ} (h : p + q = n) :
    C(stdSimplex ℝ (Fin (q + 1)), stdSimplex ℝ (Fin (n + 1))) :=
  simplexMap fun i => ⟨p + i, by omega⟩

open scoped Classical in
/-- The cap product with one simplex: the front face, with the value of the cochain on the
back face as a factor of the coefficient. -/
theorem cap_single {p q n : ℕ} (h : p + q = n) (c : Cochain L q)
    (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) (b : M.obj ⟨σ (stdSimplex.vertex 0)⟩) :
    cap L M h c (DFinsupp.single σ b) = DFinsupp.single (σ.comp (front h))
      (transport L σ (back h (stdSimplex.vertex 0)) (front h (stdSimplex.vertex 0))
          (c (σ.comp (back h))) ⊗ₜ[R]
        transport M σ (stdSimplex.vertex 0) (front h (stdSimplex.vertex 0)) b) :=
  evaluate_single L M _ _ c σ b

/-- The values of the inclusion of a face. -/
theorem val_succAbove {m : ℕ} (i : Fin (m + 1)) (k : Fin m) :
    (i.succAbove k : ℕ) = if (k : ℕ) < i then (k : ℕ) else k + 1 := by
  rw [Fin.succAbove]
  split_ifs <;> simp_all [Fin.lt_def]

/-- The faces of a simplex, in the sums that enter the boundary of a cap product. -/
theorem sum_faces {G : Type*} [AddCommGroup G] {p q n : ℕ} (h : p + 1 + q = n + 1)
    (T : (Fin (p + 1) → Fin (n + 2)) → (Fin (q + 1) → Fin (n + 2)) → G) :
    ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) •
        T (fun k => ⟨i.succAbove k, by omega⟩) (fun k => ⟨p + 1 + k, by omega⟩) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
          T (fun k => i.succAbove ⟨k, by omega⟩) (fun k => i.succAbove ⟨p + k, by omega⟩) +
        (-1 : ℤ) ^ (p + 1) • ∑ j : Fin (q + 2), (-1 : ℤ) ^ (j : ℕ) •
          T (fun k => ⟨k, by omega⟩) (fun k => ⟨p + j.succAbove k, by omega⟩) := by
  have hn : p + 1 + (q + 1) = n + 2 := by omega
  have e {f f' : Fin (p + 1) → Fin (n + 2)} {g g' : Fin (q + 1) → Fin (n + 2)}
      (hf : ∀ k, (f k : ℕ) = f' k) (hg : ∀ k, (g k : ℕ) = g' k) : T f g = T f' g' :=
    congrArg₂ T (funext fun k => Fin.ext (hf k)) (funext fun k => Fin.ext (hg k))
  rw [Fin.sum_univ_castSucc (n := p + 1), Fin.sum_univ_succ (n := q + 1),
    ← Equiv.sum_comp (finCongr hn), Fin.sum_univ_add (a := p + 1) (b := q + 1), smul_add,
    Finset.smul_sum, add_assoc (G := G)]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) ?_
  · refine congrArg₂ (· • ·) rfl (e (fun k => ?_) fun k => ?_)
    · refine (val_succAbove _ _).trans (.trans ?_ (val_succAbove _ _).symm)
      rfl
    · refine .trans ?_ ((val_succAbove _ _).trans (if_neg ?_)).symm
      · exact Nat.add_right_comm _ _ _
      · exact fun hk : p + (k : ℕ) < i => by omega
  · rw [add_left_comm (G := G), ← Finset.sum_add_distrib, Finset.sum_eq_zero, add_zero]
    · rw [Fin.val_zero, pow_zero, one_smul]
      refine congrArg₂ (· • ·) rfl (e (fun k => ?_) fun k => ?_)
      · exact (val_succAbove _ _).trans (if_pos k.2)
      · refine .trans ?_ (congrArg (p + ·) (val_succAbove _ _)).symm
        exact Nat.add_right_comm _ _ _
    · intro j _
      have h1 : (-1 : ℤ) ^ (p + 1) * (-1) ^ (j.succ : ℕ) = -(-1) ^ (p + 1 + (j : ℕ)) := by
        rw [← pow_add, Fin.val_succ, ← add_assoc, pow_succ, mul_neg_one]
      rw [smul_smul, h1, neg_smul, ← sub_eq_add_neg, sub_eq_zero]
      refine congrArg₂ (· • ·) rfl (e (fun k => ?_) fun k => ?_)
      · refine (val_succAbove _ _).trans (if_pos ?_)
        exact show (k : ℕ) < p + 1 + j by omega
      · refine (val_succAbove _ _).trans (.trans ?_ (congrArg (p + ·) (val_succAbove _ _)).symm)
        change (if p + (k : ℕ) < p + 1 + j then p + (k : ℕ) else p + k + 1) =
          p + if (k : ℕ) < j + 1 then (k : ℕ) else k + 1
        split_ifs <;> omega

/-- The operation of the cochain `c` for two maps of vertices. -/
noncomputable abbrev term {p q n : ℕ} (c : Cochain L q) (z : Chain M n) (f : Fin (p + 1) → Fin (n + 1))
    (g : Fin (q + 1) → Fin (n + 1)) : Chain (tensor L M) p :=
  evaluate L M (simplexMap f) (simplexMap g) c z

/-- The boundary of a cap product of degree `p + 1`:
`∂(c ∩ z) = c ∩ ∂z + (-1)ᵖ⁺¹ δc ∩ z`. -/
theorem boundary_cap {p q n : ℕ} (h : p + 1 + q = n + 1) (c : Cochain L q) (z : Chain M (n + 1)) :
    boundary (tensor L M) p (cap L M h c z) =
      cap L M (show p + q = n by omega) c (boundary M n z) +
        (-1 : ℤ) ^ (p + 1) • cap L M (show p + (q + 1) = n + 1 by omega) (coboundary L q c) z := by
  have h1 : boundary (tensor L M) p (cap L M h c z) = ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) •
      term L M c z (fun k => ⟨i.succAbove k, by omega⟩) (fun k => ⟨p + 1 + k, by omega⟩) := by
    rw [boundary, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.smul_apply, cap, ← LinearMap.comp_apply, along_evaluate, ← simplexMap_comp]
    rfl
  have h2 : cap L M (show p + q = n by omega) c (boundary M n z) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        term L M c z (fun k : Fin (p + 1) => i.succAbove ⟨k, by omega⟩)
          (fun k => i.succAbove ⟨p + k, by omega⟩) := by
    rw [boundary, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.smul_apply, map_zsmul, cap, ← LinearMap.comp_apply, evaluate_along,
      ← simplexMap_comp, ← simplexMap_comp]
    rfl
  have h3 : cap L M (show p + (q + 1) = n + 1 by omega) (coboundary L q c) z =
      ∑ j : Fin (q + 2), (-1 : ℤ) ^ (j : ℕ) •
        term L M c z (fun k : Fin (p + 1) => (⟨k, by omega⟩ : Fin (n + 2)))
          (fun k => ⟨p + j.succAbove k, by omega⟩) := by
    rw [coboundary, LinearMap.sum_apply, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [LinearMap.smul_apply, map_zsmul, LinearMap.smul_apply, cap, evaluate_coalong,
      ← simplexMap_comp]
    rfl
  rw [h1, h2, h3]
  exact sum_faces h (term L M c z)

end Published2.LocalCoefficients
