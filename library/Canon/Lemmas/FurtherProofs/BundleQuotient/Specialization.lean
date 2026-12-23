/-
Linear relations between functions with parameters, and their specialisations.
-/
import Canon.Lemmas.AffineGroup.TorsorLifting.SplitForms
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Vanishing

/-!
# Relations specialise

Let `R` be an algebra over a field, `z` a point of `R` with values in the field and `ψ` one with
values in a larger field, such that the functions that vanish at `ψ` vanish at `z`.  Spaces of
solutions of linear equations with coefficients in `R` are then not smaller at `z` than at `ψ`.

## Main results

* `BundleQuotient.finrank_le_of_forall_exists`: a comparison of dimensions over two fields.
* `BundleQuotient.exists_sum_smul_eq_zero`: relations between functions with parameters specialise.
* `BundleQuotient.card_le_finrank_of_mul_mul`: so do linear equations for matrices.
* `BundleQuotient.exists_sum_smul_eq_zero_of_torsor`: so do relations between functions on a torsor.
-/

open Module TensorProduct

universe u

namespace BundleQuotient

/-- Independent specialisations of vectors of functions come from independent vectors. -/
theorem linearIndependent_algHom_comp {k R E ι κ : Type*} [Field k] [CommRing R] [Algebra k R]
    [Field E] [Algebra k E] {z : R →ₐ[k] k} {ψ : R →ₐ[k] E} (h : ∀ r, ψ r = 0 → z r = 0)
    [Finite ι] {y : ι → κ → R} (hy : LinearIndependent k fun i q ↦ z (y i q)) :
    LinearIndependent E fun i q ↦ ψ (y i q) := by
  classical
  cases nonempty_fintype ι
  have hspan : Submodule.span k (Set.range fun q ↦
      (∑ j, z (y j q) • LinearMap.proj j : Dual k (ι → k))) = ⊤ :=
    Submodule.span_eq_top_of_ne_zero fun c hc ↦ by
      by_contra! hq
      refine hc (funext (Fintype.linearIndependent_iff.1 hy c (funext fun q ↦ ?_)))
      simpa [mul_comm] using hq _ ⟨q, rfl⟩
  have hW : ∀ i : ι, ∃ w : κ →₀ k, ∀ j, (w.sum fun q r ↦ r * z (y j q)) =
      (1 : Matrix ι ι k) i j := fun i ↦ by
    obtain ⟨w, hw⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1
      (hspan ▸ Submodule.mem_top (x := (LinearMap.proj i : Dual k (ι → k))))
    refine ⟨w, fun j ↦ ?_⟩
    have h1 := LinearMap.congr_fun hw (Pi.single j 1)
    simpa [Finsupp.sum, Pi.single_apply, Matrix.one_apply] using h1
  choose W hW using hW
  let m : Matrix ι ι R := Matrix.of fun i j ↦ (W i).sum fun q r ↦ r • y j q
  have hm : z.mapMatrix m = 1 := Matrix.ext fun i j ↦ by
    rw [← hW i j]
    simp [m, Finsupp.sum]
  have hdet : (ψ.mapMatrix m).det ≠ 0 := fun h0 ↦ by
    have h1 := h m.det (by rw [AlgHom.map_det, h0])
    rw [AlgHom.map_det, hm, Matrix.det_one] at h1
    exact one_ne_zero h1
  refine Fintype.linearIndependent_iff.2 fun c hc ↦ congrFun
    (Matrix.eq_zero_of_mulVec_eq_zero hdet (funext fun i ↦ ?_))
  have h1 : ∀ q, ∑ j, c j * ψ (y j q) = 0 := fun q ↦ by simpa using congrFun hc q
  simp only [Matrix.mulVec, dotProduct, AlgHom.mapMatrix_apply, Matrix.map_apply, m,
    Matrix.of_apply, Finsupp.sum, map_sum, map_smul, Finset.sum_mul, Pi.zero_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun q _ ↦ ?_
  rw [← smul_zero ((W i) q), ← h1 q, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_mul_assoc, mul_comm]

/-- A space over a field is not larger than one which contains, for every vector of the first, a
vector with zeros at the same places. -/
theorem finrank_le_of_forall_exists {k E ι : Type*} [Field k] [Field E] [Fintype ι]
    {W : Submodule E (ι → E)} {U : Submodule k (ι → k)}
    (h : ∀ c ∈ W, c ≠ 0 → ∃ c' ∈ U, c' ≠ 0 ∧ ∀ i, c i = 0 → c' i = 0) :
    finrank E W ≤ finrank k U := by
  classical
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' k (U.mkQ ∘ Pi.basisFun k ι)
  have : Finite κ := Finite.of_injective a ha
  cases nonempty_fintype κ
  rw [Set.range_comp U.mkQ, ← Submodule.map_span, (Pi.basisFun k ι).span_eq, Submodule.map_top,
    Submodule.range_mkQ] at hspan
  have hli' : LinearIndependent E fun j ↦ W.mkQ (Pi.single (a j) 1) := by
    refine Fintype.linearIndependent_iff.2 fun c hc j₀ ↦ by_contra fun h0 ↦ ?_
    have hC : ∀ i, (∑ j, c j • Pi.single (a j) (1 : E)) (a i) = c i := fun i ↦ by
      simp [Pi.single_apply, ha.eq_iff]
    obtain ⟨c', hc', hne, hs⟩ := h (∑ j, c j • Pi.single (a j) (1 : E))
      ((Submodule.Quotient.mk_eq_zero W).1 (by
        rw [← Submodule.mkQ_apply, map_sum]
        simpa only [map_smul] using hc))
      fun h1 ↦ h0 ((hC j₀).symm.trans (congrFun h1 _))
    have h1 : ∑ j, c' (a j) • Pi.single (a j) (1 : k) = c' := funext fun i ↦ by
      by_cases hi : ∃ j, a j = i
      · obtain ⟨j, rfl⟩ := hi
        simp [Pi.single_apply, ha.eq_iff]
      · push Not at hi
        rw [hs i (by simp [fun j ↦ (hi j).symm])]
        simp [fun j ↦ (hi j).symm]
    refine hne (h1.symm.trans (Finset.sum_eq_zero fun j _ ↦ ?_))
    rw [Fintype.linearIndependent_iff.1 hli (fun j ↦ c' (a j)) ?_ j, zero_smul]
    have h2 : U.mkQ c' = 0 := (Submodule.Quotient.mk_eq_zero U).2 hc'
    rw [← h1, map_sum] at h2
    simpa only [map_smul, Function.comp_apply, Pi.basisFun_apply] using h2
  have h1 := hli'.fintype_card_le_finrank
  have h2 := finrank_span_eq_card hli
  rw [hspan, finrank_top] at h2
  have h3 := W.finrank_quotient_add_finrank
  have h4 := U.finrank_quotient_add_finrank
  rw [finrank_fintype_fun_eq_card] at h3 h4
  omega

/-- Independent solutions of linear equations over a larger field are at most as many as the
dimension of a space which contains, for every solution, a vector with zeros at the same places. -/
theorem card_le_finrank {k E M ι κ J : Type*} [Field k] [Field E] [CommRing M] (σ : E →+* M)
    [Fintype ι] [Fintype J] {c : J → ι → E} (hc : LinearIndependent E c) {Y : ι → κ → M}
    (hY : ∀ j q, ∑ i, σ (c j i) * Y i q = 0) {U : Submodule k (ι → k)}
    (h : ∀ c : ι → E, c ≠ 0 → (∀ q, ∑ i, σ (c i) * Y i q = 0) →
      ∃ c' ∈ U, c' ≠ 0 ∧ ∀ i, c i = 0 → c' i = 0) : Fintype.card J ≤ finrank k U := by
  rw [← finrank_span_eq_card hc]
  refine finrank_le_of_forall_exists fun c₀ hc₀ h0 ↦ h c₀ h0 fun q ↦ ?_
  obtain ⟨r, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 hc₀
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  simp only [mul_assoc, ← Finset.mul_sum, hY, mul_zero]

/-- The coordinates of a function with parameters in a basis of the functions. -/
theorem basis_repr_map {k R E A s : Type*} [Field k] [CommRing R] [Algebra k R]
    [CommRing E] [Algebra k E] [CommRing A] [Algebra k A] (b : Basis s k A) (ψ : R →ₐ[k] E)
    (x : R ⊗[k] A) (j : s) : (Algebra.TensorProduct.basis E b).repr
      (Algebra.TensorProduct.map ψ (AlgHom.id k A) x) j =
        ψ ((Algebra.TensorProduct.basis R b).repr x j) := by
  induction x with
  | zero => simp
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
  | tmul r a => simp [Algebra.TensorProduct.basis_repr_tmul]

/-- **Relations** between functions with parameters **specialise.** -/
theorem exists_sum_smul_eq_zero {k R E A ι κ : Type*} [Field k] [CommRing R] [Algebra k R]
    [Field E] [Algebra k E] [CommRing A] [Algebra k A] {z : R →ₐ[k] k} {ψ : R →ₐ[k] E}
    (h : ∀ r, ψ r = 0 → z r = 0) [Fintype ι] {y : ι → κ → R ⊗[k] A} {c : ι → E} (hc : c ≠ 0)
    (hy : ∀ q, ∑ i, c i • Algebra.TensorProduct.map ψ (AlgHom.id k A) (y i q) = 0) :
    ∃ c' : ι → k, c' ≠ 0 ∧ (∀ i, c i = 0 → c' i = 0) ∧
      ∀ q, ∑ i, c' i • Algebra.TensorProduct.map z (AlgHom.id k A) (y i q) = 0 := by
  classical
  by_contra! hne
  let b := Basis.ofVectorSpace k A
  let y' (i : {i // c i ≠ 0}) (p : κ × _) : R :=
    (Algebra.TensorProduct.basis R b).repr (y i p.1) p.2
  have h1 : LinearIndependent k fun i p ↦ z (y' i p) := by
    refine Fintype.linearIndependent_iff.2 fun g hg ↦ ?_
    by_contra! h0
    obtain ⟨i₀, hi₀⟩ := h0
    let c' : ι → k := fun i ↦ if hi : c i ≠ 0 then g ⟨i, hi⟩ else 0
    obtain ⟨q, hq⟩ := hne c' (fun h0 ↦ hi₀ (by simpa [c', i₀.2] using congrFun h0 i₀))
      fun i hi ↦ by simp [c', hi]
    refine hq ((Algebra.TensorProduct.basis k b).repr.injective (Finsupp.ext fun j ↦ ?_))
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
      basis_repr_map]
    refine (Fintype.sum_of_injective _ Subtype.val_injective (fun i ↦ g i • z (y' i (q, j))) _
      (fun i hi ↦ ?_) fun i ↦ ?_).symm.trans (by simpa using congrFun hg (q, j))
    · have h3 : c i = 0 := by simpa using hi
      simp [c', h3]
    · simp [c', i.2, y']
  have h2 := Fintype.linearIndependent_iff.1 (linearIndependent_algHom_comp h h1) (fun i ↦ c i)
    (funext fun p ↦ ?_)
  · refine hc (funext fun i ↦ by_contra fun hi ↦ hi (h2 ⟨i, hi⟩))
  · have h3 := DFunLike.congr_fun (congrArg (Algebra.TensorProduct.basis E b).repr (hy p.1)) p.2
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
      basis_repr_map] at h3
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply]
    refine (Fintype.sum_of_injective _ Subtype.val_injective _ _ (fun i hi ↦ ?_) fun i ↦ rfl).trans
      h3
    have h4 : c i = 0 := by simpa using hi
    rw [h4, zero_smul]

theorem mul_mul_apply_eq_sum {m S : Type*} [Fintype m] [CommRing S] (X N Y : Matrix m m S)
    (s t : m) : (X * N * Y) s t = ∑ i : m × m, N i.1 i.2 * (X s i.1 * Y i.2 t) := by
  simp only [Matrix.mul_apply, Finset.sum_mul, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Linear equations for matrices specialise.** -/
theorem card_le_finrank_of_mul_mul {k R E A J β m : Type*} [Field k] [CommRing R] [Algebra k R]
    [Field E] [Algebra k E] [CommRing A] [Algebra k A] {z : R →ₐ[k] k} {ψ : R →ₐ[k] E}
    (h : ∀ r, ψ r = 0 → z r = 0) [Fintype m] [Fintype J] (P Q : β → Matrix m m (R ⊗[k] A))
    {M : J → Matrix m m E} (hM : LinearIndependent E M)
    (hPQ : ∀ j b, (P b).map (Algebra.TensorProduct.map ψ (AlgHom.id k A)) *
      (M j).map (algebraMap E (E ⊗[k] A)) *
        (Q b).map (Algebra.TensorProduct.map ψ (AlgHom.id k A)) = 0)
    {U : Submodule k (Matrix m m k)}
    (hU : ∀ N : Matrix m m k, (∀ b, (P b).map (Algebra.TensorProduct.map z (AlgHom.id k A)) *
      N.map (algebraMap k (k ⊗[k] A)) *
        (Q b).map (Algebra.TensorProduct.map z (AlgHom.id k A)) = 0) → N ∈ U) :
    Fintype.card J ≤ finrank k U := by
  let y (i : m × m) (q : β × m × m) : R ⊗[k] A := P q.1 q.2.1 i.1 * Q q.1 i.2 q.2.2
  let e := (Matrix.ofLinearEquiv k).symm.trans (LinearEquiv.curry k k m m).symm
  let e' := (Matrix.ofLinearEquiv E).symm.trans (LinearEquiv.curry E E m m).symm
  rw [← LinearEquiv.finrank_map_eq e]
  refine card_le_finrank (algebraMap E (E ⊗[k] A)) (hM.map' e'.toLinearMap e'.ker)
    (Y := fun i q ↦ Algebra.TensorProduct.map ψ (AlgHom.id k A) (y i q)) (fun j q ↦ ?_)
    fun c hc hy ↦ ?_
  · simp only [y, map_mul]
    exact (mul_mul_apply_eq_sum _ _ _ _ _).symm.trans
      (congrFun (congrFun (hPQ j q.1) q.2.1) q.2.2)
  · obtain ⟨c', h1, h2, h3⟩ := exists_sum_smul_eq_zero h (y := y) hc fun q ↦ by
      simpa only [Algebra.smul_def] using hy q
    simp only [y, map_mul, Algebra.smul_def] at h3
    exact ⟨c', (Submodule.mem_map_equiv _).2 (hU _ fun b ↦ Matrix.ext fun s t ↦
      (mul_mul_apply_eq_sum _ _ _ s t).trans (h3 (b, s, t))), h1, h2⟩

/-- Matrices that are independent over a field are so over a larger one. -/
theorem linearIndependent_mul_map {k E J m : Type*} [Field k] [Field E] [Algebra k E] [Fintype m]
    [DecidableEq m] [Finite J] (Γ : (Matrix m m E)ˣ) {N : J → Matrix m m k}
    (hN : LinearIndependent k N) :
    LinearIndependent E fun j ↦ Γ.1 * (N j).map (algebraMap k E) := by
  cases nonempty_fintype J
  let e := (Matrix.ofLinearEquiv k).symm.trans (LinearEquiv.curry k k m m).symm
  have h1 := linearIndependent_algHom_comp (R := k) (z := AlgHom.id k k) (ψ := Algebra.ofId k E)
    (fun r hr ↦ (algebraMap k E).injective (hr.trans (map_zero _).symm))
    (y := fun j (q : m × m) ↦ N j q.1 q.2) (hN.map' e.toLinearMap e.ker)
  refine Fintype.linearIndependent_iff.2 fun c hc ↦ Fintype.linearIndependent_iff.1 h1 c
    (funext fun q ↦ ?_)
  have h2 : ∑ j, c j • (N j).map (algebraMap k E) = 0 := Γ.isUnit.mul_left_cancel (by
    simpa only [Finset.mul_sum, Matrix.mul_smul, mul_zero] using hc)
  simpa [Matrix.sum_apply] using congrFun (congrFun h2 q.1) q.2

open HopfAlgebra (AffineTorsor)

/-- **Relations between functions on a torsor specialise.** -/
theorem exists_sum_smul_eq_zero_of_torsor {k H R E A : Type u} [Field k] [CommRing H]
    [HopfAlgebra k H] [CommRing R] [Algebra k R] [Field E] [Algebra k E] [CommRing A] [Algebra k A]
    {z : R →ₐ[k] k} {ψ : R →ₐ[k] E} (h : ∀ r, ψ r = 0 → z r = 0)
    {P : AffineTorsor k H (R ⊗[k] A)} {P₁ : AffineTorsor k H (E ⊗[k] A)}
    {P₀ : AffineTorsor k H (k ⊗[k] A)}
    (q₁ : AffineTorsor.Hom (Algebra.TensorProduct.map ψ (AlgHom.id k A)) P P₁)
    (q₀ : AffineTorsor.Hom (Algebra.TensorProduct.map z (AlgHom.id k A)) P P₀) {ι κ : Type*}
    [Fintype ι] [Finite κ] {y : ι → κ → P} {c : ι → E} (hc : c ≠ 0)
    (hy : ∀ l, ∑ i, algebraMap _ P₁ (c i ⊗ₜ[k] (1 : A)) * q₁.toAlgHom (y i l) = 0) :
    ∃ c' : ι → k, c' ≠ 0 ∧ (∀ i, c i = 0 → c' i = 0) ∧
      ∀ l, ∑ i, c' i • q₀.toAlgHom (y i l) = 0 := by
  classical
  cases nonempty_fintype κ
  let _ : Algebra (R ⊗[k] A) (E ⊗[k] A) :=
    (Algebra.TensorProduct.map ψ (AlgHom.id k A)).toAlgebra
  obtain ⟨e, he⟩ := q₁.exists_equiv_tmul
  have := P.isTorsor.faithfullyFlat
  have : Module.Flat (R ⊗[k] A) (κ → P) :=
    Module.Flat.of_linearEquiv (DFinsupp.linearEquivFunOnFintype (M := fun _ : κ ↦ P)).symm
  have h0 : ∑ i, (c i ⊗ₜ[k] (1 : A)) ⊗ₜ[R ⊗[k] A] y i = 0 := by
    refine (TensorProduct.piRight (R ⊗[k] A) (R ⊗[k] A) (E ⊗[k] A) fun _ : κ ↦ P).injective
      (funext fun l ↦ e.injective ?_)
    simp [he, hy]
  obtain ⟨m, a, w, hw, ha⟩ := vanishesTrivially_of_sum_tmul_eq_zero_of_rTensor_injective _
    (Module.Flat.rTensor_preserves_injective_linearMap _ (Submodule.subtype_injective _)) h0
  obtain ⟨c', hc', hs, h1⟩ := exists_sum_smul_eq_zero h (y := a) hc fun j ↦ by
    rw [← ha j]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Algebra.smul_def (a i j), Algebra.smul_def (c i), mul_comm]
    rfl
  refine ⟨c', hc', hs, fun l ↦ ?_⟩
  have h2 : ∀ i, q₀.toAlgHom (y i l) = ∑ j, algebraMap _ P₀
      (Algebra.TensorProduct.map z (AlgHom.id k A) (a i j)) * q₀.toAlgHom (w j l) := fun i ↦ by
    simp [hw i, Algebra.smul_def, q₀.map_algebraMap]
  simp only [h2, Finset.smul_sum, ← smul_mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [← Finset.sum_mul]
  have h3 := congrArg (algebraMap _ P₀) (h1 j)
  simp only [Algebra.smul_def, map_sum, map_mul, map_zero,
    ← IsScalarTower.algebraMap_apply k (k ⊗[k] A) P₀] at h3
  simp only [Algebra.smul_def, h3, zero_mul]

end BundleQuotient
