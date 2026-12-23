import Canon.Lemmas.Hecke.Seminormal.Filling
import Canon.Lemmas.Hecke.Seminormal.Formal

/-!
# Seminormal modules of the Hecke algebra

Let `q` be a generic parameter of a field `k` and `D` a finite convex set of cells (a Young
diagram or a skew diagram). The free module on the standard fillings of `D` with `m` entries
carries an action of the Hecke algebra `HeckeAlgebraB k (q - 1) q m`, the seminormal
representation `HeckeAlgebraB.Seminormal.rep`: the generator `T i` sends a standard filling `t`
to `a • t + (1 + a) • t'`, where `t'` is `t` with the entries `i`, `i + 1` exchanged, read as
zero if it is not standard, and `a = (1 + (q - 1) w') / (w' - w)` with `w`, `w'` the quantum
integers of the contents of the cells of the entries `i`, `i + 1`. At `q = 1` this is Young's
seminormal form of the representations of the symmetric group.

The relations are checked on the free module on all words in the cells, where they are
polynomial identities (`Canon.Lemmas.Hecke.Seminormal.Formal`), and transported to the standard
fillings along the projection that forgets the words that are not standard: this projection
commutes with the operators on the span of the column standard fillings, which the operators
preserve.
-/

namespace HeckeAlgebraB

namespace Seminormal

open TensorRep

variable {k : Type*} [Field k]

/-- The weight of a cell: the quantum integer of its content. -/
noncomputable def wt (q : k) (c : ℕ × ℕ) : k := qInt q (content c)

/-- If the content of a cell is one more than the content of another one, its weight is one
more than `q` times the other weight. -/
theorem wt_eq_of_content {q : k} (hq : q ≠ 0) {a b : ℕ × ℕ} (h : content a = content b + 1) :
    wt q a = 1 + q * wt q b := by
  unfold wt
  rw [h, qInt_add_one hq]

/-- For a generic parameter, cells of different contents have different weights. -/
theorem wt_ne_of_content_ne {q : k} (hq : IsGeneric q) {a b : ℕ × ℕ}
    (h : content a ≠ content b) : wt q a ≠ wt q b :=
  fun h' => h (hq.qInt_injective h')

/-- The off-diagonal seminormal coefficient vanishes at a pair of cells of which the first has
content one more than the second. -/
theorem wB_wt_eq_zero {q : k} (hq : IsGeneric q) {a b : ℕ × ℕ}
    (h : content a = content b + 1) : wB q (wt q) a b = 0 :=
  wB_eq_zero q (wt q) (wt_eq_of_content hq.1 h) (wt_ne_of_content_ne hq (by omega))

/-- The standard fillings of the set `D` of cells with `m` entries. -/
abbrev Std (D : Finset (ℕ × ℕ)) (m : ℕ) : Type := {t : Fin m → ℕ × ℕ // IsStd D t}

section Operators

variable (q : k) (D : Finset (ℕ × ℕ)) (m : ℕ)

open scoped Classical in
/-- The projection from the free module on all words in the cells onto the free module on the
standard fillings of `D`: words that are not standard fillings go to zero. -/
noncomputable def toStd : ((Fin m → ℕ × ℕ) →₀ k) →ₗ[k] (Std D m →₀ k) :=
  Finsupp.linearCombination k fun f : Fin m → ℕ × ℕ =>
    if h : IsStd D f then Finsupp.single (⟨f, h⟩ : Std D m) (1 : k) else 0

/-- The inclusion of the free module on the standard fillings of `D` into the free module on all
words in the cells. -/
noncomputable def ofStd : (Std D m →₀ k) →ₗ[k] ((Fin m → ℕ × ℕ) →₀ k) :=
  Finsupp.linearCombination k fun t : Std D m => bas t.1

/-- The projection of a standard filling is the corresponding basis vector. -/
theorem toStd_bas_of_isStd {f : Fin m → ℕ × ℕ} (h : IsStd D f) :
    toStd D m (bas f : (Fin m → ℕ × ℕ) →₀ k) = Finsupp.single (⟨f, h⟩ : Std D m) 1 := by
  simp [toStd, bas, h]

/-- The projection of a word that is not a standard filling is zero. -/
theorem toStd_bas_of_not_isStd {f : Fin m → ℕ × ℕ} (h : ¬ IsStd D f) :
    toStd D m (bas f : (Fin m → ℕ × ℕ) →₀ k) = 0 := by
  simp [toStd, bas, h]

/-- The inclusion sends a standard filling to the basis vector of its word. -/
theorem ofStd_single (t : Std D m) :
    ofStd D m (Finsupp.single t (1 : k)) = bas t.1 := by
  simp [ofStd]

/-- The operator of the `i`-th generator on the free module on all words in the cells: the
exchange operator at the positions `i`, `i + 1` with the seminormal coefficients. -/
noncomputable def fop (i : Fin (m - 1)) :
    ((Fin m → ℕ × ℕ) →₀ k) →ₗ[k] ((Fin m → ℕ × ℕ) →₀ k) :=
  xop (wA q (wt q)) (wB q (wt q)) (posL i) (posR i)

/-- The operator of the `i`-th generator on the free module on the standard fillings of `D`:
include into the words, apply the exchange operator, and project back. -/
noncomputable def sop (i : Fin (m - 1)) : Module.End k (Std D m →₀ k) :=
  toStd D m ∘ₗ fop q m i ∘ₗ ofStd D m

/-- The span of the column standard fillings of `D` in the free module on all words. -/
noncomputable def colSpan : Submodule k ((Fin m → ℕ × ℕ) →₀ k) :=
  Submodule.span k ((fun f => bas f) '' {f : Fin m → ℕ × ℕ | IsColStd D f})

variable {D m}

/-- The basis vector of a standard filling lies in the span of the column standard ones. -/
theorem bas_mem_colSpan (t : Std D m) : (bas t.1 : (Fin m → ℕ × ℕ) →₀ k) ∈ colSpan D m :=
  Submodule.subset_span ⟨t.1, t.2.isColStd, rfl⟩

variable {q}

/-- The right position of a generator comes directly after its left position. -/
theorem posR_val_eq (i : Fin (m - 1)) : (posR i : Fin m).val = (posL i : Fin m).val + 1 := rfl

/-- The operators of the generators preserve the span of the column standard fillings of a
convex set. -/
theorem fop_mem_colSpan (hq : IsGeneric q) (hD : (D : Set (ℕ × ℕ)).OrdConnected)
    (i : Fin (m - 1)) {v : (Fin m → ℕ × ℕ) →₀ k} (hv : v ∈ colSpan D m) :
    fop q m i v ∈ colSpan D m := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, hf, rfl⟩ := hx
    have hf' : IsColStd D f := hf
    simp only [fop, xop_bas]
    refine add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨f, hf, rfl⟩)) ?_
    by_cases hs : IsColStd D (f ∘ Equiv.swap (posL i) (posR i))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hs, rfl⟩)
    · rw [wB_wt_eq_zero hq (hf'.content_of_not_comp_swap hD (posR_val_eq i) hs), zero_smul]
      exact zero_mem _
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | smul a x _ hx =>
    rw [map_smul]
    exact Submodule.smul_mem _ _ hx

/-- On the span of the column standard fillings of a convex set, the projection onto the
standard fillings commutes with the operators of the generators. -/
theorem toStd_fop (hq : IsGeneric q) (hD : (D : Set (ℕ × ℕ)).OrdConnected)
    (i : Fin (m - 1)) {v : (Fin m → ℕ × ℕ) →₀ k} (hv : v ∈ colSpan D m) :
    toStd D m (fop q m i v) = sop q D m i (toStd D m v) := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, hf, rfl⟩ := hx
    have hf' : IsColStd D f := hf
    by_cases hs : IsStd D f
    · rw [toStd_bas_of_isStd D m hs, sop, LinearMap.comp_apply, LinearMap.comp_apply,
        ofStd_single]
    · rw [toStd_bas_of_not_isStd D m hs, map_zero]
      simp only [fop, xop_bas, map_add, map_smul, toStd_bas_of_not_isStd D m hs, smul_zero,
        zero_add]
      by_cases hs' : IsStd D (f ∘ Equiv.swap (posL i) (posR i))
      · rw [wB_wt_eq_zero hq (hf'.content_of_isStd_comp_swap hD (posR_val_eq i) hs hs'),
          zero_smul]
      · rw [toStd_bas_of_not_isStd D m hs', smul_zero]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | smul a x _ hx => rw [map_smul, map_smul, map_smul, map_smul, hx]

/-- The operators on the standard fillings, applied to a standard filling, are computed on the
words: one operator. -/
theorem sop_single (i : Fin (m - 1)) (t : Std D m) :
    sop q D m i (Finsupp.single t 1) = toStd D m (fop q m i (bas t.1)) := by
  rw [sop, LinearMap.comp_apply, LinearMap.comp_apply, ofStd_single]

/-- The operators on the standard fillings, applied to a standard filling, are computed on the
words: two operators. -/
theorem sop_sop_single (hq : IsGeneric q) (hD : (D : Set (ℕ × ℕ)).OrdConnected)
    (i j : Fin (m - 1)) (t : Std D m) :
    sop q D m i (sop q D m j (Finsupp.single t 1)) =
      toStd D m (fop q m i (fop q m j (bas t.1))) := by
  rw [sop_single, ← toStd_fop hq hD i (fop_mem_colSpan hq hD j (bas_mem_colSpan t))]

/-- The operators on the standard fillings, applied to a standard filling, are computed on the
words: three operators. -/
theorem sop_sop_sop_single (hq : IsGeneric q) (hD : (D : Set (ℕ × ℕ)).OrdConnected)
    (i j l : Fin (m - 1)) (t : Std D m) :
    sop q D m i (sop q D m j (sop q D m l (Finsupp.single t 1))) =
      toStd D m (fop q m i (fop q m j (fop q m l (bas t.1)))) := by
  rw [sop_sop_single hq hD, ← toStd_fop hq hD i
    (fop_mem_colSpan hq hD j (fop_mem_colSpan hq hD l (bas_mem_colSpan t)))]

/-- Two linear maps on the free module on the standard fillings agree when they agree on the
basis vectors. -/
theorem hom_ext_single {M : Type*} [AddCommMonoid M] [Module k M]
    {A B : (Std D m →₀ k) →ₗ[k] M} (h : ∀ t, A (Finsupp.single t 1) = B (Finsupp.single t 1)) :
    A = B :=
  Finsupp.lhom_ext' fun t => LinearMap.ext_ring (h t)

/-- The cells of two consecutive entries of a standard filling of a convex set have different
weights. -/
theorem wt_ne (hq : IsGeneric q) (hD : (D : Set (ℕ × ℕ)).OrdConnected) (t : Std D m)
    {i j : Fin m} (hij : j.val = i.val + 1) : wt q (t.1 i) ≠ wt q (t.1 j) :=
  wt_ne_of_content_ne hq (t.2.content_ne hD hij)

/-- The quadratic relation of the operators on the standard fillings of a convex set. -/
theorem sop_quadratic (hq : IsGeneric q) (hD : (D : Set (ℕ × ℕ)).OrdConnected)
    (i : Fin (m - 1)) :
    sop q D m i * sop q D m i = (q - 1) • sop q D m i + algebraMap k _ q := by
  rw [Module.algebraMap_end_eq_smul_id]
  apply hom_ext_single
  intro t
  rw [Module.End.mul_apply, sop_sop_single hq hD, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, LinearMap.id_apply, sop_single]
  simp only [fop]
  rw [wxop_quadratic_bas q (wt q) _ _ _ (wt_ne hq hD t (posR_val_eq i)), map_add, map_smul,
    map_smul, toStd_bas_of_isStd D m t.2]

/-- The braid relation of the operators on the standard fillings of a convex set. -/
theorem sop_braid (hq : IsGeneric q) (hD : (D : Set (ℕ × ℕ)).OrdConnected)
    (i j : Fin (m - 1)) (hij : j.val = Nat.succ i.val) :
    sop q D m i * sop q D m j * sop q D m i = sop q D m j * sop q D m i * sop q D m j := by
  apply hom_ext_single
  intro t
  rw [Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply,
    sop_sop_sop_single hq hD, sop_sop_sop_single hq hD]
  have h1 : (posL i : Fin m) ≠ posR i := by simp [posL, posR, Fin.ext_iff]
  have h2 : (posL i : Fin m) ≠ posR j := by simp [posL, posR, Fin.ext_iff]; omega
  have h3 : (posR i : Fin m) ≠ posR j := by simp [posR, Fin.ext_iff]; omega
  have h4 : (posL j : Fin m) = posR i := by simp [posL, posR, Fin.ext_iff]; omega
  simp only [fop, h4]
  rw [wxop_braid_bas q (wt q) h1 h2 h3 _ (wt_ne hq hD t (posR_val_eq i))
    (wt_ne hq hD t (by simp [posR]; omega))
    (wt_ne_of_content_ne hq (t.2.content_ne_two hD (by simp [posL, posR]; omega)))]

/-- The operators of two distant generators on the standard fillings of a convex set commute. -/
theorem sop_comm (hq : IsGeneric q) (hD : (D : Set (ℕ × ℕ)).OrdConnected)
    (i j : Fin (m - 1)) (hij : i.val + 2 ≤ j.val) :
    sop q D m i * sop q D m j = sop q D m j * sop q D m i := by
  apply hom_ext_single
  intro t
  rw [Module.End.mul_apply, Module.End.mul_apply, sop_sop_single hq hD, sop_sop_single hq hD]
  have h1 : (posL j : Fin m) ≠ posL i := by simp [posL, Fin.ext_iff]; omega
  have h2 : (posL j : Fin m) ≠ posR i := by simp [posL, posR, Fin.ext_iff]; omega
  have h3 : (posR j : Fin m) ≠ posL i := by simp [posL, posR, Fin.ext_iff]; omega
  have h4 : (posR j : Fin m) ≠ posR i := by simp [posR, Fin.ext_iff]; omega
  have := LinearMap.congr_fun (xop_comm (wA q (wt q)) (wB q (wt q)) h1 h2 h3 h4) (bas t.1)
  simp only [LinearMap.comp_apply] at this
  simp only [fop]
  rw [this]

end Operators

/-- The seminormal representation of the Hecke algebra with the relation
`T ^ 2 = (q - 1) T + q`, for a generic parameter `q`, on the free module on the standard
fillings of a finite convex set `D` of cells with `m` entries. -/
noncomputable def rep {q : k} (hq : IsGeneric q) {D : Finset (ℕ × ℕ)}
    (hD : (D : Set (ℕ × ℕ)).OrdConnected) (m : ℕ) :
    HeckeAlgebraB k (q - 1) q m →ₐ[k] Module.End k (Std D m →₀ k) :=
  lift (q - 1) q (sop q D m) (sop_quadratic hq hD) (sop_braid hq hD) (sop_comm hq hD)

/-- The seminormal representation sends a generator to its operator. -/
theorem rep_T {q : k} (hq : IsGeneric q) {D : Finset (ℕ × ℕ)}
    (hD : (D : Set (ℕ × ℕ)).OrdConnected) {m : ℕ} (i : Fin (m - 1)) :
    rep hq hD m (T (q - 1) q i) = sop q D m i :=
  lift_T _ _ _ _ _ _ i

end Seminormal

end HeckeAlgebraB
