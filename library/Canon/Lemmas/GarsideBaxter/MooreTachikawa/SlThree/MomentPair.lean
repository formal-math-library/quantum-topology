/-
Tangent vectors to the fibres of the moments of a pair of `3 × 3` matrices.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.StringHom
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# The moments of a pair of matrices

For `3 × 3` matrices `x`, `y` of determinant zero with `x * y` nilpotent, the pairs `(a, b)`
killed by the differentials of `x * y`, `y * x`, `det x` and `det y` are combinations of
infinitesimal motions by pairs fixing both products and of directions of lines along which both
products and both determinants are constant.  The proof takes a basis of strings of the odd
endomorphism made of `x` and `y`: at most one map between strings moves each determinant.

## Main definitions

* `GarsideBaxter.MooreTachikawa.SlThree.motionPairs`,
  `GarsideBaxter.MooreTachikawa.SlThree.linePairs`: the two kinds of pairs that span the kernel.

## Main results

* `GarsideBaxter.MooreTachikawa.SlThree.mem_span_motionPairs_linePairs`: they span the kernel.
-/

open Module Matrix

namespace GarsideBaxter.MooreTachikawa.SlThree

/-- A square matrix of size three over `ℂ`. -/
abbrev Mat₃ : Type := Matrix (Fin 3) (Fin 3) ℂ

/-- The space of an odd pair. -/
abbrev PairSpace : Type := (Fin 3 → ℂ) × (Fin 3 → ℂ)

/-- The infinitesimal motions of a pair that fix both products. -/
def motionPairs (x y : Mat₃) : Set (Mat₃ × Mat₃) :=
  {ab | ∃ p q : Mat₃, p * (x * y) = x * y * p ∧ q * (y * x) = y * x * q ∧
    ab = (p * x - x * q, q * y - y * p)}

/-- The directions of the lines through a pair along which both products and both determinants
are constant. -/
def linePairs (x y : Mat₃) : Set (Mat₃ × Mat₃) :=
  {ab | ab.1 * ab.2 = 0 ∧ ab.2 * ab.1 = 0 ∧ ab.1 * y + x * ab.2 = 0 ∧ ab.2 * x + y * ab.1 = 0 ∧
    (∀ s : ℂ, (x + s • ab.1).det = x.det) ∧ ∀ s : ℂ, (y + s • ab.2).det = y.det}

/-- The differential of the determinant vanishes on a direction of constant determinant. -/
theorem trace_adjugate_mul_eq_zero {x a : Mat₃} (h : ∀ s : ℂ, (x + s • a).det = x.det) :
    (adjugate x * a).trace = 0 := by
  have h1 := h 1
  have h2 := h (-1)
  have h3 := h 2
  have h4 := h (-2)
  simp [adjugate_fin_three, det_fin_three, trace_fin_three, vecMul, dotProduct,
    Fin.sum_univ_three] at h1 h2 h3 h4 ⊢
  linear_combination (2 / 3 : ℂ) * h1 - (2 / 3 : ℂ) * h2 - (1 / 12 : ℂ) * h3 + (1 / 12 : ℂ) * h4

/-- The determinant moved by a matrix of rank one. -/
theorem det_add_vecMulVec (x : Mat₃) (u f : Fin 3 → ℂ) :
    (x + vecMulVec u f).det = x.det + (adjugate x * vecMulVec u f).trace := by
  simp [adjugate_fin_three, det_fin_three, trace_fin_three, vecMul, dotProduct,
    Fin.sum_univ_three, vecMulVec_apply]
  ring

/-- The differential of the determinant vanishes on motions when the determinant does. -/
theorem trace_adjugate_mul_motion {x : Mat₃} (hx : x.det = 0) (p q : Mat₃) :
    (adjugate x * (p * x - x * q)).trace = 0 := by
  rw [Matrix.mul_sub, trace_sub, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc,
    mul_adjugate, hx, ← Matrix.mul_assoc, adjugate_mul, hx]
  simp

/-- The odd endomorphism of a pair. -/
noncomputable def pairHom (x y : Mat₃) : End ℂ PairSpace :=
  (y.toLin' ∘ₗ LinearMap.snd ℂ (Fin 3 → ℂ) (Fin 3 → ℂ)).prod
    (x.toLin' ∘ₗ LinearMap.fst ℂ (Fin 3 → ℂ) (Fin 3 → ℂ))

/-- The odd endomorphism at a vector. -/
theorem pairHom_apply (x y : Mat₃) (v : PairSpace) :
    pairHom x y v = (y *ᵥ v.2, x *ᵥ v.1) := rfl

/-- The involution of the space of a pair. -/
noncomputable def pairSign : End ℂ PairSpace :=
  (LinearMap.fst ℂ (Fin 3 → ℂ) (Fin 3 → ℂ)).prod (-LinearMap.snd ℂ (Fin 3 → ℂ) (Fin 3 → ℂ))

/-- The involution at a vector. -/
theorem pairSign_apply (v : PairSpace) : pairSign v = (v.1, -v.2) := rfl

/-- The two blocks of an endomorphism of the space of a pair that exchange the summands. -/
noncomputable def offBlocks : End ℂ PairSpace →ₗ[ℂ] Mat₃ × Mat₃ where
  toFun e := (LinearMap.toMatrix' (LinearMap.snd ℂ _ _ ∘ₗ e ∘ₗ LinearMap.inl ℂ _ _),
    LinearMap.toMatrix' (LinearMap.fst ℂ _ _ ∘ₗ e ∘ₗ LinearMap.inr ℂ _ _))
  map_add' e f := by simp [LinearMap.comp_add, LinearMap.add_comp]
  map_smul' c e := by simp [LinearMap.comp_smul, LinearMap.smul_comp]

/-- The first block on a vector. -/
theorem offBlocks_fst_mulVec (e : End ℂ PairSpace) (v : Fin 3 → ℂ) :
    (offBlocks e).1 *ᵥ v = (e (v, 0)).2 :=
  LinearMap.toMatrix'_mulVec _ v

/-- The second block on a vector. -/
theorem offBlocks_snd_mulVec (e : End ℂ PairSpace) (w : Fin 3 → ℂ) :
    (offBlocks e).2 *ᵥ w = (e (0, w)).1 :=
  LinearMap.toMatrix'_mulVec _ w

/-- The blocks of the endomorphism of a pair. -/
theorem offBlocks_pairHom (a b : Mat₃) : offBlocks (pairHom a b) = (a, b) := by
  refine Prod.ext (ext_of_mulVec_single fun i ↦ ?_) (ext_of_mulVec_single fun i ↦ ?_)
  · rw [offBlocks_fst_mulVec, pairHom_apply]
  · rw [offBlocks_snd_mulVec, pairHom_apply]

/-- An odd endomorphism is that of its blocks. -/
theorem pairHom_offBlocks {e : End ℂ PairSpace} (he : ∀ v, e (pairSign v) = -pairSign (e v)) :
    pairHom (offBlocks e).1 (offBlocks e).2 = e := by
  refine LinearMap.ext fun ⟨v, w⟩ ↦ ?_
  have h1 := he (v, 0)
  have h2 := he (0, w)
  simp only [pairSign_apply, neg_zero, Prod.neg_mk, neg_neg] at h1 h2
  rw [show ((0 : Fin 3 → ℂ), -w) = -(0, w) by simp, map_neg] at h2
  have hv : (e (v, 0)).1 = 0 := by
    have := congrArg Prod.fst h1
    simpa [eq_neg_iff_add_eq_zero, ← two_smul ℂ] using this
  have hw : (e (0, w)).2 = 0 := by
    have := congrArg Prod.snd h2
    simpa [neg_eq_iff_add_eq_zero, ← two_smul ℂ] using this
  have he' : e (v, w) = e (v, 0) + e (0, w) := by rw [← map_add]; simp
  rw [pairHom_apply, he', offBlocks_fst_mulVec, offBlocks_snd_mulVec]
  refine Prod.ext ?_ ?_ <;> simp [hv, hw]

variable {x y : Mat₃} {n : ℕ} {L : Fin n → ℕ} {u : Fin n → PairSpace}

/-- A map between strings moves `det x` only if it joins the one string that ends in the first
summand to the one that starts in the second, both of length one; then it does move it. -/
theorem det_line_or_bad (hu : IsStringBasis pairSign (pairHom x y) L u) (hx : x.det = 0)
    {i j : Fin n} {m : ℕ} (hij : i ≠ j) (hm : m < L j) (h : L j ≤ m + L i)
    (he : ∀ v, hu.stringHom i j m (pairSign v) = -pairSign (hu.stringHom i j m v)) :
    (∀ s : ℂ, (x + s • (offBlocks (hu.stringHom i j m)).1).det = x.det) ∨
      ((adjugate x * (offBlocks (hu.stringHom i j m)).1).trace ≠ 0 ∧ m = 0 ∧
        (0 < L i ∧ (((pairHom x y) ^ (L i - 1)) (u i)).2 = 0) ∧ (u j).1 = 0 ∧
        (∀ i', 0 < L i' → (((pairHom x y) ^ (L i' - 1)) (u i')).2 = 0 → i' = i) ∧
        ∀ j', 0 < L j' → (u j').1 = 0 → j' = j) := by
  rw [hx]
  set e := hu.stringHom i j m with hedef
  set a := (offBlocks e).1 with hadef
  set X := pairHom x y with hXdef
  have hblocks : ∀ v : Fin 3 → ℂ, e (v, 0) = (0, a *ᵥ v) := fun v ↦ by
    conv_lhs => rw [← pairHom_offBlocks he, pairHom_apply]
    simp [hadef]
  have hker : ∀ v : Fin 3 → ℂ, ∀ s : ℂ, v ≠ 0 → (X + s • e) (v, 0) = 0 →
      (x + s • a).det = 0 := fun v s hv hz ↦ by
    refine exists_mulVec_eq_zero_iff.1 ⟨v, hv, ?_⟩
    have := congrArg Prod.snd hz
    rw [LinearMap.add_apply, LinearMap.smul_apply, hblocks, hXdef, pairHom_apply] at this
    simpa [add_mulVec, smul_mulVec] using this
  have hend : ∀ i', 0 < L i' → (X ^ (L i' - 1)) (u i') ≠ 0 ∧ X ((X ^ (L i' - 1)) (u i')) = 0 :=
    fun i' hi' ↦ ⟨hu.linearIndependent.ne_zero ⟨i', ⟨L i' - 1, by omega⟩⟩, by
      rw [IsStringBasis.apply_pow_apply, hu.pow_apply_eq_zero (by omega)]⟩
  have happ : ∀ (l : Fin n) (k : ℕ), e ((X ^ k) (u l)) =
      if l = i then (-1 : ℂ) ^ k • (X ^ (m + k)) (u j) else 0 := hu.stringHom_apply h
  -- a second string ending in the first summand
  by_cases hA : ∃ i', 0 < L i' ∧ ((X ^ (L i' - 1)) (u i')).2 = 0 ∧ i' ≠ i
  · obtain ⟨i', hi', hp, hne⟩ := hA
    refine Or.inl fun s ↦ hker ((X ^ (L i' - 1)) (u i')).1 s ?_ ?_
    · exact fun hz ↦ (hend i' hi').1 (Prod.ext hz hp)
    · rw [show (((X ^ (L i' - 1)) (u i')).1, (0 : Fin 3 → ℂ)) = (X ^ (L i' - 1)) (u i') from
        Prod.ext rfl hp.symm, LinearMap.add_apply, LinearMap.smul_apply, happ, if_neg hne,
        smul_zero, (hend i' hi').2, add_zero]
  push Not at hA
  have hsgn := IsStringBasis.sigma_pow_apply hu (σ := pairSign) fun v ↦ by
    simp [hXdef, pairHom_apply, pairSign_apply, mulVec_neg]
  -- some string ends in the first summand, and so it is that of `i`
  obtain ⟨hLi, hpi⟩ : 0 < L i ∧ ((X ^ (L i - 1)) (u i)).2 = 0 := by
    obtain ⟨v, hv, hxv⟩ := exists_mulVec_eq_zero_iff.2 hx
    by_contra hc
    refine hv ?_
    have hmem := hu.mem_span_ends (z := (v, 0)) (by simp [hXdef, pairHom_apply, hxv])
    suffices Submodule.span ℂ {w | ∃ i, 0 < L i ∧ w = (X ^ (L i - 1)) (u i)} ≤
        LinearMap.ker (LinearMap.fst ℂ (Fin 3 → ℂ) (Fin 3 → ℂ)) from this hmem
    rw [Submodule.span_le]
    rintro _ ⟨l, hl, rfl⟩
    rcases hsgn l (L l - 1) with hl' | hl'
    · have h2 : ((X ^ (L l - 1)) (u l)).2 = 0 := by
        have := congrArg Prod.snd hl'
        simpa [pairSign_apply, neg_eq_iff_add_eq_zero, ← two_smul ℂ] using this
      obtain rfl := hA l hl h2
      exact absurd ⟨hl, h2⟩ hc
    · have := congrArg Prod.fst hl'
      simpa [pairSign_apply, eq_neg_iff_add_eq_zero, ← two_smul ℂ] using this
  rcases le_or_gt 2 (m + L i) with h2 | h2
  -- the end is corrected within the string `j`
  · refine Or.inl fun s ↦ ?_
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' h2
    set k := (X ^ (L i - 1)) (u i) with hkdef
    set w := (X ^ r) (u j) with hwdef
    set c := ((-1 : ℂ) ^ (L i - 1)) with hcdef
    have hek : e k = c • (X ^ (r + 1)) (u j) := by
      rw [happ, if_pos rfl, show m + (L i - 1) = r + 1 by omega]
    have hXw : X w = (X ^ (r + 1)) (u j) := IsStringBasis.apply_pow_apply X _ r
    have hew : e w = 0 := by rw [happ, if_neg hij.symm]
    have hk2 : k.2 = 0 := hpi
    have hk0 : k.1 ≠ 0 := fun hz ↦ (hend i hLi).1 (Prod.ext hz hk2)
    have hk : k = (k.1, (0 : Fin 3 → ℂ)) := Prod.ext rfl hk2
    rcases eq_or_ne ((X ^ (r + 1)) (u j)) 0 with hz | hz
    · refine hker k.1 s hk0 ?_
      rw [← hk, LinearMap.add_apply, LinearMap.smul_apply, hek, hz, smul_zero, smul_zero, add_zero]
      exact (hend i hLi).2
    have hz1 : ((X ^ (r + 1)) (u j)).1 = 0 := by
      have hc0 : c ≠ 0 := pow_ne_zero _ (by norm_num)
      have := congrArg Prod.fst hek
      rw [hk, hblocks] at this
      exact (smul_eq_zero.1 (by simpa using this.symm)).resolve_left hc0
    have hw2 : w.2 = 0 := by
      rcases hsgn j r with hs | hs
      · have := congrArg Prod.snd hs
        simpa [pairSign_apply, neg_eq_iff_add_eq_zero, ← two_smul ℂ] using this
      · -- otherwise the image of the end would lie in both summands
        have h1 : w.1 = 0 := by
          have := congrArg Prod.fst hs
          simpa [pairSign_apply, eq_neg_iff_add_eq_zero, ← two_smul ℂ] using this
        refine absurd (Prod.ext hz1 ?_) hz
        rw [← hXw, hXdef, pairHom_apply]
        simp [h1]
    have hkw : k - (s * c) • w = ((k - (s * c) • w).1, (0 : Fin 3 → ℂ)) :=
      Prod.ext rfl (by simp [hk2, hw2])
    refine hker (k - (s * c) • w).1 s (fun h0 ↦ ?_) ?_
    · have := congrArg (hu.basis.coord ⟨i, ⟨L i - 1, by omega⟩⟩)
        (show k - (s * c) • w = 0 from hkw.trans (Prod.ext h0 rfl))
      rw [map_zero, map_sub, map_smul, hkdef, hwdef, ← hu.basis_apply ⟨i, ⟨L i - 1, by omega⟩⟩,
        Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_same] at this
      rcases lt_or_ge r (L j) with hr' | hr'
      · rw [← hu.basis_apply ⟨j, ⟨r, hr'⟩⟩, Basis.coord_apply, Basis.repr_self,
          Finsupp.single_eq_of_ne (fun e ↦ hij (congrArg Sigma.fst e))] at this
        simp at this
      · rw [hu.pow_apply_eq_zero hr'] at this
        simp at this
    · rw [← hkw, LinearMap.add_apply, LinearMap.smul_apply, map_sub, map_sub, map_smul, map_smul,
        hXw, hew, hek, (hend i hLi).2, smul_zero, sub_zero, zero_sub, smul_smul, neg_add_cancel]
  obtain ⟨rfl, hLi1⟩ : m = 0 ∧ L i = 1 := by omega
  -- a second string starting in the second summand
  let φ : (j' : Fin n) → 0 < L j' → (Fin 3 → ℂ) →ₗ[ℂ] ℂ := fun j' hj' ↦
    hu.basis.coord ⟨j', ⟨0, hj'⟩⟩ ∘ₗ LinearMap.inr ℂ (Fin 3 → ℂ) (Fin 3 → ℂ)
  have hφX : ∀ (j' : Fin n) (hj' : 0 < L j') (v : Fin 3 → ℂ), φ j' hj' (x *ᵥ v) = 0 :=
    fun j' hj' v ↦ by
      have := hu.repr_apply_zero (v, 0) hj'
      simpa [φ, hXdef, pairHom_apply] using this
  have hdot : ∀ (ψ : (Fin 3 → ℂ) →ₗ[ℂ] ℂ) (z : Fin 3 → ℂ),
      (fun l ↦ ψ (Pi.single l 1)) ⬝ᵥ z = ψ z := fun ψ z ↦ by
    conv_rhs => rw [pi_eq_sum_univ' z]
    simp [dotProduct, map_sum, mul_comm]
  -- the image of the end of `i` is the start of `j`
  have hez : ∀ z, e z = hu.basis.repr z ⟨i, ⟨0, hLi⟩⟩ • u j := fun z ↦ by
    suffices e = (hu.basis.coord ⟨i, ⟨0, hLi⟩⟩).smulRight (u j) from
      LinearMap.congr_fun this z
    refine hu.basis.ext fun ⟨l, r⟩ ↦ ?_
    rw [LinearMap.smulRight_apply, Basis.coord_apply, Basis.repr_self, hu.basis_apply, happ]
    rcases eq_or_ne l i with rfl | hl
    · have hr : r = ⟨0, hLi⟩ := Fin.ext (by omega)
      subst hr
      simp
    · rw [if_neg hl, Finsupp.single_eq_of_ne (fun e ↦ hl (congrArg Sigma.fst e).symm), zero_smul]
  have hui : u i = ((u i).1, (0 : Fin 3 → ℂ)) := Prod.ext rfl (by simpa [hLi1] using hpi)
  have huj1 : (u j).1 = 0 := by
    have h1 := hez ((u i).1, 0)
    rw [hblocks, ← hui, show u i = hu.basis ⟨i, ⟨0, hLi⟩⟩ by simp [hu.basis_apply],
      Basis.repr_self, Finsupp.single_eq_same, one_smul] at h1
    rw [← h1]
  by_cases hB : ∃ j', 0 < L j' ∧ (u j').1 = 0 ∧ j' ≠ j
  · obtain ⟨j', hj', hp, hne⟩ := hB
    refine Or.inl fun s ↦ exists_vecMul_eq_zero_iff.1
      ⟨fun l ↦ φ j' hj' (Pi.single l 1), fun hz ↦ ?_, funext fun l ↦ ?_⟩
    · have h1 : φ j' hj' (u j').2 = 1 := by
        show hu.basis.coord _ (((0 : Fin 3 → ℂ)), (u j').2) = 1
        rw [show ((0 : Fin 3 → ℂ), (u j').2) = hu.basis ⟨j', ⟨0, hj'⟩⟩ from
          Prod.ext (by simp [hu.basis_apply, hp]) (by simp [hu.basis_apply]),
          Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_same]
      rw [← hdot, hz, zero_dotProduct] at h1
      exact zero_ne_one h1
    · rw [show ((fun l ↦ φ j' hj' (Pi.single l 1)) ᵥ* (x + s • a)) l =
        (fun l ↦ φ j' hj' (Pi.single l 1)) ⬝ᵥ ((x + s • a) *ᵥ Pi.single l 1) by
          simp [vecMul, dotProduct, mulVec_single], hdot, add_mulVec, smul_mulVec, map_add,
        map_smul, hφX, zero_add, Pi.zero_apply]
      have h0 : (0 : Fin 3 → ℂ) = 0 := rfl
      have h1 : φ j' hj' (a *ᵥ Pi.single l 1) = 0 := by
        show hu.basis.coord _ ((0 : Fin 3 → ℂ), a *ᵥ Pi.single l 1) = 0
        rw [← hblocks, hez, Basis.coord_apply, map_smul, Finsupp.smul_apply,
          show u j = hu.basis ⟨j, ⟨0, hm⟩⟩ by simp [hu.basis_apply], Basis.repr_self,
          Finsupp.single_eq_of_ne (fun e ↦ hne (congrArg Sigma.fst e)), smul_zero]
      rw [h1, smul_zero]
  push Not at hB
  refine Or.inr ⟨?_, rfl, ⟨hLi, hpi⟩, huj1, hA, hB⟩
  let f : Fin 3 → ℂ := fun l ↦ hu.basis.repr (Pi.single l 1, 0) ⟨i, ⟨0, hLi⟩⟩
  have hf : ∀ v : Fin 3 → ℂ, f ⬝ᵥ v = hu.basis.repr (v, 0) ⟨i, ⟨0, hLi⟩⟩ :=
    hdot (hu.basis.coord ⟨i, ⟨0, hLi⟩⟩ ∘ₗ LinearMap.inl ℂ (Fin 3 → ℂ) (Fin 3 → ℂ))
  have ha : a = vecMulVec (u j).2 f := ext_of_mulVec_single fun l ↦ by
    have h1 := congrArg Prod.snd ((hblocks (Pi.single l 1)).symm.trans (hez _))
    rw [vecMulVec_mulVec, hf, op_smul_eq_smul]
    exact h1
  rw [ha, ← zero_add (Matrix.trace _),
    show (0 : ℂ) + Matrix.trace _ = _ from congrArg (· + _) hx.symm,
    ← det_add_vecMulVec]
  refine fun h0 ↦ ?_
  obtain ⟨v, hv, hxv⟩ := exists_mulVec_eq_zero_iff.2 h0
  rw [add_mulVec, vecMulVec_mulVec, hf, op_smul_eq_smul] at hxv
  set c := hu.basis.repr (v, 0) ⟨i, ⟨0, hLi⟩⟩
  have hc : c = 0 := by
    have h1 := congrArg (φ j hm) hxv
    rw [map_add, map_smul, hφX, zero_add, map_zero] at h1
    have h2 : φ j hm (u j).2 = 1 := by
      show hu.basis.coord _ ((0 : Fin 3 → ℂ), (u j).2) = 1
      rw [show ((0 : Fin 3 → ℂ), (u j).2) = hu.basis ⟨j, ⟨0, hm⟩⟩ from
        Prod.ext (by simp [hu.basis_apply, huj1]) (by simp [hu.basis_apply]),
        Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_same]
    simpa [h2] using h1
  have hXv : X (v, 0) = 0 := by
    rw [hc, zero_smul, add_zero] at hxv
    simp [hXdef, pairHom_apply, hxv]
  obtain ⟨t, rfl⟩ : ∃ t : ℂ, t • (u i).1 = v := by
    suffices Submodule.span ℂ {w | ∃ i, 0 < L i ∧ w = (X ^ (L i - 1)) (u i)} ≤
        (ℂ ∙ (u i).1).comap (LinearMap.fst ℂ (Fin 3 → ℂ) (Fin 3 → ℂ)) from
      Submodule.mem_span_singleton.1 (this (hu.mem_span_ends hXv))
    rw [Submodule.span_le]
    rintro _ ⟨l, hl, rfl⟩
    rcases hsgn l (L l - 1) with hl' | hl'
    · have h2 : ((X ^ (L l - 1)) (u l)).2 = 0 := by
        have := congrArg Prod.snd hl'
        simpa [pairSign_apply, neg_eq_iff_add_eq_zero, ← two_smul ℂ] using this
      obtain rfl := hA l hl h2
      simp [hLi1, Submodule.mem_span_singleton_self]
    · have h1 : ((X ^ (L l - 1)) (u l)).1 = 0 := by
        have := congrArg Prod.fst hl'
        simpa [pairSign_apply, eq_neg_iff_add_eq_zero, ← two_smul ℂ] using this
      simp [h1]
  refine hv ?_
  have h3 : c = t := by
    show hu.basis.repr (t • (u i).1, (0 : Fin 3 → ℂ)) _ = t
    rw [show ((t • (u i).1, (0 : Fin 3 → ℂ)) : PairSpace) = t • hu.basis ⟨i, ⟨0, hLi⟩⟩ from
      (by rw [hu.basis_apply]; conv_rhs => rw [show (X ^ 0) (u i) = u i from rfl, hui]
          simp), map_smul, Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
      smul_eq_mul, mul_one]
  rw [← h3, hc, zero_smul]

/-- Exchanging the two summands exchanges the powers of the endomorphisms of a pair. -/
theorem pow_pairHom_swap (x y : Mat₃) (k : ℕ) (v : PairSpace) :
    (pairHom y x ^ k) v.swap = ((pairHom x y ^ k) v).swap := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', End.mul_apply, End.mul_apply, ih]
    rfl

/-- Exchanging the two summands gives a string basis of the exchanged pair. -/
theorem isStringBasis_swap (hu : IsStringBasis pairSign (pairHom x y) L u) :
    IsStringBasis pairSign (pairHom y x) L (Prod.swap ∘ u) := by
  let τ : PairSpace ≃ₗ[ℂ] PairSpace := LinearEquiv.prodComm ℂ _ _
  have hpow := pow_pairHom_swap x y
  have hrange : (fun p : Σ i, Fin (L i) ↦ (pairHom y x ^ (p.2 : ℕ)) ((Prod.swap ∘ u) p.1)) =
      τ ∘ fun p : Σ i, Fin (L i) ↦ (pairHom x y ^ (p.2 : ℕ)) (u p.1) := funext fun p ↦ hpow _ _
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, ?_, ?_⟩
  · have hσ : pairSign (u i).swap = -(pairSign (u i)).swap := by simp [pairSign_apply]
    rcases hu.eigen i with e | e
    · exact Or.inr (hσ.trans (by rw [e]; rfl))
    · exact Or.inl (hσ.trans (by rw [e]; simp))
  · exact (hpow _ _).trans (by rw [hu.pow_eq_zero i]; rfl)
  · rw [hrange]
    exact hu.linearIndependent.map' τ.toLinearMap τ.ker
  · rw [hrange, Set.range_comp, ← LinearEquiv.coe_coe, ← Submodule.map_span, hu.span_eq_top,
      Submodule.map_top, LinearEquiv.range]

/-- Exchanging the two summands exchanges the blocks of the maps between strings. -/
theorem stringHom_swap (hu : IsStringBasis pairSign (pairHom x y) L u) {i j : Fin n} {m : ℕ}
    (h : L j ≤ m + L i) (v : PairSpace) :
    (isStringBasis_swap hu).stringHom i j m v.swap = (hu.stringHom i j m v).swap := by
  let τ : PairSpace →ₗ[ℂ] PairSpace := (LinearEquiv.prodComm ℂ _ _).toLinearMap
  have hpow := pow_pairHom_swap x y
  suffices (isStringBasis_swap hu).stringHom i j m ∘ₗ τ = τ ∘ₗ hu.stringHom i j m from
    LinearMap.congr_fun this v
  refine hu.basis.ext fun ⟨l, k⟩ ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hu.basis_apply, hu.stringHom_apply h]
  show (isStringBasis_swap hu).stringHom i j m ((pairHom x y ^ (k : ℕ)) (u l)).swap = _
  rw [← hpow]
  refine ((isStringBasis_swap hu).stringHom_apply h l k).trans ?_
  split_ifs
  · rw [map_smul]
    exact congrArg _ (hpow _ _)
  · exact (map_zero τ).symm

/-- **The kernel of the differentials of the moments and determinants of a pair.** -/
theorem mem_span_motionPairs_linePairs {x y a b : Mat₃} (hxy : IsNilpotent (x * y))
    (hx : x.det = 0) (hy : y.det = 0) (h₁ : a * y + x * b = 0) (h₂ : b * x + y * a = 0)
    (ha : (adjugate x * a).trace = 0) (hb : (adjugate y * b).trace = 0) :
    (a, b) ∈ Submodule.span ℂ (motionPairs x y ∪ linePairs x y) := by
  set T := Submodule.span ℂ (motionPairs x y ∪ linePairs x y)
  have hσ : ∀ v, pairSign (pairSign v) = v := fun v ↦ by simp [pairSign_apply]
  have hX : ∀ (x y : Mat₃) v, pairSign (pairHom x y v) = -pairHom x y (pairSign v) := fun x y v ↦ by
    simp [pairHom_apply, pairSign_apply, mulVec_neg]
  have hnil : IsNilpotent (pairHom x y) := by
    obtain ⟨k, hk⟩ := hxy
    have hsq : ∀ r v, (pairHom x y ^ (2 * r)) v = (((y * x) ^ r) *ᵥ v.1, ((x * y) ^ r) *ᵥ v.2) := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        intro v
        rw [Nat.mul_succ, pow_succ, pow_succ, End.mul_apply, End.mul_apply, ih, pairHom_apply,
          pairHom_apply, pow_succ, pow_succ]
        simp [mulVec_mulVec]
    refine ⟨2 * (k + 1), LinearMap.ext fun v ↦ ?_⟩
    rw [hsq, pow_succ' (x * y), hk, show (y * x) ^ (k + 1) = y * (x * y) ^ k * x by
      clear hk hsq
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ (y * x), ih, pow_succ (x * y)]; simp only [Matrix.mul_assoc], hk]
    simp
  obtain ⟨n, L, u, hu⟩ := exists_isStringBasis hσ (hX x y) hnil
  have heps : ∀ i, ∃ ε : ℂ, pairSign (u i) = ε • u i ∧ ε * ε = 1 := fun i ↦ (hu.eigen i).elim
    (fun e ↦ ⟨1, by rw [one_smul, e], one_mul 1⟩)
    (fun e ↦ ⟨-1, by rw [neg_one_smul, e], by ring⟩)
  choose ε hε hε1 using heps
  have hmem : pairHom a b ∈ Submodule.span ℂ {e | ∃ i j m, L j ≤ m + L i ∧ m < L j ∧
      ε j * (-1) ^ m = -ε i ∧ e = hu.stringHom i j m} :=
    hu.mem_of_anticomm (hX x y) (fun v ↦ by simp [pairHom_apply, pairSign_apply, mulVec_neg])
      (fun v ↦ by
        simp only [pairHom_apply, Prod.neg_mk, mulVec_mulVec, ← neg_mulVec]
        rw [eq_neg_of_add_eq_zero_left h₂, eq_neg_of_add_eq_zero_left h₁]) hε
  -- the maps between distinct strings, outside `T` only if they move a determinant
  let D : Mat₃ × Mat₃ →ₗ[ℂ] ℂ × ℂ :=
    (traceLinearMap (Fin 3) ℂ ℂ ∘ₗ LinearMap.mulLeft ℂ (adjugate x) ∘ₗ
      LinearMap.fst ℂ Mat₃ Mat₃).prod
    (traceLinearMap (Fin 3) ℂ ℂ ∘ₗ LinearMap.mulLeft ℂ (adjugate y) ∘ₗ
      LinearMap.snd ℂ Mat₃ Mat₃)
  have hD : ∀ q, D q = ((adjugate x * q.1).trace, (adjugate y * q.2).trace) := fun q ↦ rfl
  have hDT : T ≤ LinearMap.ker D := by
    refine Submodule.span_le.2 ?_
    rintro ⟨p, q⟩ (⟨r, r', -, -, e⟩ | ⟨-, -, -, -, h, h'⟩)
    · rw [SetLike.mem_coe, LinearMap.mem_ker, hD, e, trace_adjugate_mul_motion hx,
        trace_adjugate_mul_motion hy]
      rfl
    · rw [SetLike.mem_coe, LinearMap.mem_ker, hD, trace_adjugate_mul_eq_zero h,
        trace_adjugate_mul_eq_zero h']
      rfl
  let S : Set (Mat₃ × Mat₃) := {q | ∃ i j m, L j ≤ m + L i ∧ m < L j ∧
    ε j * (-1) ^ m = -ε i ∧ q = offBlocks (hu.stringHom i j m)}
  let hu' := isStringBasis_swap hu
  have key : ∀ q ∈ S, q ∈ T ∨ ((D q).1 ≠ 0 ∨ (D q).2 ≠ 0) ∧
      ∃ i j, L j ≤ 0 + L i ∧ q = offBlocks (hu.stringHom i j 0) ∧
      0 < L j ∧
      ((D q).1 ≠ 0 → (0 < L i ∧ ((pairHom x y ^ (L i - 1)) (u i)).2 = 0) ∧ (u j).1 = 0 ∧
        (∀ i', 0 < L i' → ((pairHom x y ^ (L i' - 1)) (u i')).2 = 0 → i' = i) ∧
        ∀ j', 0 < L j' → (u j').1 = 0 → j' = j) ∧
      ((D q).2 ≠ 0 → (0 < L i ∧ ((pairHom y x ^ (L i - 1)) (u i).swap).2 = 0) ∧
        (u j).swap.1 = 0 ∧
        (∀ i', 0 < L i' → ((pairHom y x ^ (L i' - 1)) (u i').swap).2 = 0 → i' = i) ∧
        ∀ j', 0 < L j' → (u j').swap.1 = 0 → j' = j) := by
    rintro q ⟨i, j, m, h, hm, hpar, rfl⟩
    set e := hu.stringHom i j m
    have hodd := hu.stringHom_odd (hX x y) h (hε i) (hε j) hpar
    have hanti := hu.stringHom_anticomm h
    have hblk : e = pairHom (offBlocks e).1 (offBlocks e).2 := (pairHom_offBlocks hodd).symm
    rcases eq_or_ne i j with rfl | hij
    · obtain ⟨ξ, hξσ, hξX, hξ⟩ := hu.exists_commutator (hX x y) (hε i) hpar (hε1 i)
      have h0 : ∀ v, (ξ (v, 0)).2 = 0 ∧ (ξ ((0 : Fin 3 → ℂ), v)).1 = 0 := fun v ↦ by
        have h1 := congrArg Prod.snd (hξσ (v, 0))
        have h2 := congrArg Prod.fst (hξσ (0, v))
        rw [pairSign_apply, pairSign_apply] at h1 h2
        rw [show ((0 : Fin 3 → ℂ), -v) = -(0, v) by simp, map_neg] at h2
        constructor
        · simpa [neg_eq_iff_add_eq_zero, ← two_smul ℂ] using h1
        · simpa [eq_neg_iff_add_eq_zero, ← two_smul ℂ] using h2
      obtain ⟨q, hl⟩ : ∃ q : Mat₃, ∀ v, ξ (v, 0) = (q *ᵥ v, 0) :=
        ⟨LinearMap.toMatrix' (LinearMap.fst ℂ _ _ ∘ₗ ξ ∘ₗ LinearMap.inl ℂ _ _), fun v ↦ by
          rw [LinearMap.toMatrix'_mulVec]
          exact Prod.ext rfl (h0 v).1⟩
      obtain ⟨p, hr⟩ : ∃ p : Mat₃, ∀ v, ξ (0, v) = (0, p *ᵥ v) :=
        ⟨LinearMap.toMatrix' (LinearMap.snd ℂ _ _ ∘ₗ ξ ∘ₗ LinearMap.inr ℂ _ _), fun v ↦ by
          rw [LinearMap.toMatrix'_mulVec]
          exact Prod.ext (h0 v).2 rfl⟩
      refine Or.inl (Submodule.subset_span (Or.inl ⟨p, q, ?_⟩))
      refine ⟨ext_iff_mulVec.2 fun k ↦ ?_, ext_iff_mulVec.2 fun k ↦ ?_,
        Prod.ext (ext_iff_mulVec.2 fun k ↦ ?_) (ext_iff_mulVec.2 fun k ↦ ?_)⟩
      · have := congrArg Prod.snd (hξX (0, k))
        simpa [pairHom_apply, hr, ← mulVec_mulVec] using this
      · have := congrArg Prod.fst (hξX (k, 0))
        simpa [pairHom_apply, hl, ← mulVec_mulVec] using this
      · rw [offBlocks_fst_mulVec, show e (k, 0) = _ from hξ _]
        simp [pairHom_apply, hl, hr, sub_mulVec, ← mulVec_mulVec]
      · rw [offBlocks_snd_mulVec, show e (0, k) = _ from hξ _]
        simp [pairHom_apply, hl, hr, sub_mulVec, ← mulVec_mulVec]
    have hsw : offBlocks (hu'.stringHom i j m) = ((offBlocks e).2, (offBlocks e).1) :=
      Prod.ext (ext_iff_mulVec.2 fun k ↦ by
          rw [offBlocks_fst_mulVec, offBlocks_snd_mulVec]
          exact congrArg Prod.snd (stringHom_swap hu h ((0 : Fin 3 → ℂ), k)))
        (ext_iff_mulVec.2 fun k ↦ by
          rw [offBlocks_snd_mulVec, offBlocks_fst_mulVec]
          exact congrArg Prod.fst (stringHom_swap hu h (k, (0 : Fin 3 → ℂ))))
    have hodd' : ∀ v, hu'.stringHom i j m (pairSign v) = -pairSign (hu'.stringHom i j m v) := by
      intro v
      rw [← Prod.swap_swap v,
        show pairSign v.swap.swap = (-pairSign v.swap).swap by simp [pairSign_apply],
        stringHom_swap hu h, stringHom_swap hu h, map_neg, hodd]
      simp [pairSign_apply]
    rcases det_line_or_bad hu hx hij hm h hodd with hA | ⟨hA, rfl, hAp, hAs, hAi, hAj⟩ <;>
      rcases det_line_or_bad hu' hy hij hm h hodd' with hB | ⟨hB, hm0, hBp, hBs, hBi, hBj⟩
    · rw [hsw] at hB
      refine Or.inl (Submodule.subset_span (Or.inr ⟨?_, ?_, ?_, ?_, hA, hB⟩))
      · refine ext_iff_mulVec.2 fun k ↦ ?_
        have := congrArg (fun f ↦ (f ((0 : Fin 3 → ℂ), k)).2)
          (hu.stringHom_mul_self h hij)
        rw [show hu.stringHom i j m = e from rfl, hblk] at this
        simpa [pairHom_apply, ← mulVec_mulVec] using this
      · refine ext_iff_mulVec.2 fun k ↦ ?_
        have := congrArg (fun f ↦ (f (k, (0 : Fin 3 → ℂ))).1)
          (hu.stringHom_mul_self h hij)
        rw [show hu.stringHom i j m = e from rfl, hblk] at this
        simpa [pairHom_apply, ← mulVec_mulVec] using this
      · refine ext_iff_mulVec.2 fun k ↦ ?_
        have := congrArg Prod.snd (hanti ((0 : Fin 3 → ℂ), k))
        rw [show hu.stringHom i j m = e from rfl, hblk] at this
        simpa [pairHom_apply, add_mulVec, ← mulVec_mulVec,
          eq_neg_iff_add_eq_zero] using this
      · refine ext_iff_mulVec.2 fun k ↦ ?_
        have := congrArg Prod.fst (hanti (k, (0 : Fin 3 → ℂ)))
        rw [show hu.stringHom i j m = e from rfl, hblk] at this
        simpa [pairHom_apply, add_mulVec, ← mulVec_mulVec,
          eq_neg_iff_add_eq_zero] using this
    · subst hm0
      rw [hsw] at hB
      exact Or.inr ⟨Or.inr hB, i, j, h, rfl, hm,
        fun hne ↦ absurd (trace_adjugate_mul_eq_zero hA) hne, fun _ ↦ ⟨hBp, hBs, hBi, hBj⟩⟩
    · rw [hsw] at hB
      exact Or.inr ⟨Or.inl hA, i, j, h, rfl, hm, fun _ ↦ ⟨hAp, hAs, hAi, hAj⟩,
        fun hne ↦ absurd (trace_adjugate_mul_eq_zero hB) hne⟩
    · exact Or.inr ⟨Or.inl hA, i, j, h, rfl, hm, fun _ ↦ ⟨hAp, hAs, hAi, hAj⟩,
        fun _ ↦ ⟨hBp, hBs, hBi, hBj⟩⟩
  -- at most one element outside `T` moves each determinant
  have hfst : ∀ q ∈ S, ∀ q' ∈ S, (D q).1 ≠ 0 → (D q').1 ≠ 0 → q = q' := by
    intro q hq q' hq' hne hne'
    rcases key q hq with hT | ⟨-, i, j, -, rfl, hLj, hA, -⟩
    · exact absurd (congrArg Prod.fst (LinearMap.mem_ker.1 (hDT hT))) hne
    rcases key q' hq' with hT | ⟨-, i', j', -, rfl, hLj', hA', -⟩
    · exact absurd (congrArg Prod.fst (LinearMap.mem_ker.1 (hDT hT))) hne'
    obtain ⟨⟨hLi, hpi⟩, hpj, -, -⟩ := hA hne
    obtain ⟨-, -, hi', hj'⟩ := hA' hne'
    rw [hi' i hLi hpi, hj' j hLj hpj]
  have hsnd : ∀ q ∈ S, ∀ q' ∈ S, (D q).2 ≠ 0 → (D q').2 ≠ 0 → q = q' := by
    intro q hq q' hq' hne hne'
    rcases key q hq with hT | ⟨-, i, j, -, rfl, hLj, -, hB⟩
    · exact absurd (congrArg Prod.snd (LinearMap.mem_ker.1 (hDT hT))) hne
    rcases key q' hq' with hT | ⟨-, i', j', -, rfl, hLj', -, hB'⟩
    · exact absurd (congrArg Prod.snd (LinearMap.mem_ker.1 (hDT hT))) hne'
    obtain ⟨⟨hLi, hpi⟩, hpj, -, -⟩ := hB hne
    obtain ⟨-, -, hi', hj'⟩ := hB' hne'
    rw [hi' i hLi hpi, hj' j hLj hpj]
  classical
  let qA : Mat₃ × Mat₃ := if hq : ∃ q ∈ S, (D q).1 ≠ 0 then hq.choose else 0
  let qB : Mat₃ × Mat₃ := if hq : ∃ q ∈ S, (D q).2 ≠ 0 then hq.choose else 0
  have hqA : qA = 0 ∨ qA ∈ S ∧ (D qA).1 ≠ 0 := by
    by_cases hq : ∃ q ∈ S, (D q).1 ≠ 0
    · exact Or.inr (by simpa [qA, hq] using hq.choose_spec)
    · exact Or.inl (by simp [qA, hq])
  have hqB : qB = 0 ∨ qB ∈ S ∧ (D qB).2 ≠ 0 := by
    by_cases hq : ∃ q ∈ S, (D q).2 ≠ 0
    · exact Or.inr (by simpa [qB, hq] using hq.choose_spec)
    · exact Or.inl (by simp [qB, hq])
  have hS : Submodule.span ℂ S ≤ T ⊔ Submodule.span ℂ {qA, qB} := by
    refine Submodule.span_le.2 fun q hq ↦ ?_
    rcases key q hq with hT | ⟨hne | hne, -⟩
    · exact Submodule.mem_sup_left hT
    · have hex : ∃ q ∈ S, (D q).1 ≠ 0 := ⟨q, hq, hne⟩
      refine Submodule.mem_sup_right (Submodule.subset_span (Or.inl ?_))
      simp only [qA, dif_pos hex]
      exact hfst q hq _ hex.choose_spec.1 hne hex.choose_spec.2
    · have hex : ∃ q ∈ S, (D q).2 ≠ 0 := ⟨q, hq, hne⟩
      refine Submodule.mem_sup_right (Submodule.subset_span (Or.inr ?_))
      simp only [qB, dif_pos hex]
      exact hsnd q hq _ hex.choose_spec.1 hne hex.choose_spec.2
  have hab : (a, b) ∈ Submodule.span ℂ S := by
    rw [← offBlocks_pairHom a b]
    refine Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span offBlocks hmem)
    rintro _ ⟨_, ⟨i, j, m, h, hm, hpar, rfl⟩, rfl⟩
    exact ⟨i, j, m, h, hm, hpar, rfl⟩
  obtain ⟨t, ht, r, hr, htr⟩ := Submodule.mem_sup.1 (hS hab)
  obtain ⟨cA, cB, rfl⟩ := Submodule.mem_span_pair.1 hr
  have hDab : D (a, b) = 0 := by rw [hD, ha, hb]; rfl
  have hD0 : cA • D qA + cB • D qB = 0 := by
    have h := congrArg D htr
    rwa [map_add, LinearMap.mem_ker.1 (hDT ht), zero_add, map_add, map_smul, map_smul,
      hDab] at h
  suffices cA • qA + cB • qB = 0 by rwa [← htr, this, add_zero]
  by_cases hAB : qA = qB
  · rw [hAB, ← add_smul] at hD0 ⊢
    rcases hqB with h0 | ⟨-, hne⟩
    · rw [h0, smul_zero]
    · rw [(smul_eq_zero.1 (congrArg Prod.snd hD0 : (cA + cB) • (D qB).2 = 0)).resolve_right hne,
        zero_smul]
  have hA2 : (D qA).2 = 0 := by
    by_contra hne
    rcases hqA with h0 | ⟨hmA, hA1⟩
    · exact hne (by rw [h0, map_zero]; rfl)
    rcases hqB with h0 | ⟨hmB, hB2⟩
    · exact absurd h0 (by
        have hex : ∃ q ∈ S, (D q).2 ≠ 0 := ⟨qA, hmA, hne⟩
        intro e
        have := hex.choose_spec.2
        simp only [qB, dif_pos hex] at e
        exact this (by rw [e, map_zero]; rfl))
    exact hAB (hsnd _ hmA _ hmB hne hB2)
  have hcB : cB • qB = 0 := by
    rcases hqB with h0 | ⟨-, hB2⟩
    · rw [h0, smul_zero]
    · have : cB * (D qB).2 = 0 := by simpa [hA2] using congrArg Prod.snd hD0
      rw [(mul_eq_zero.1 this).resolve_right hB2, zero_smul]
  rcases hqA with h0 | ⟨-, hA1⟩
  · rw [hcB, h0, smul_zero, add_zero]
  · have h1 := congrArg Prod.fst hD0
    rw [← map_smul D cB, hcB, map_zero, add_zero] at h1
    rw [(smul_eq_zero.1 (h1 : cA • (D qA).1 = 0)).resolve_right hA1, hcB, zero_smul, add_zero]

end GarsideBaxter.MooreTachikawa.SlThree
