import Canon.Lemmas.AffineGroup.ContainsCentraliser
import Canon.Lemmas.LanglandsStatement.LocalSystems.GenusOne.SectionOperators
import Canon.Lemmas.SatakeTheory.Braiding.Homogeneous

/-!
# Eigensections of the centre

Let a subgroup of an affine group contain the centraliser of its centre, and consider the bundle of
the larger Lie algebra for a torsor of the subgroup on a curve. The centre of the subgroup and a
connection act on its global sections. If some section does not lie in the smaller Lie algebra,
there is a common eigenvector modulo that on which the centre does not act by zero. The eigenvalues
of the centre are constants.

## Main results

* `HopfAlgebra.AffineTorsor.mem_range_of_constantRow`: eigenvalues of the centre are constants.
* `HopfAlgebra.ContainsCentraliser.sum_eq_zero`: sections that the centre carries into the smaller
  Lie algebra lie in it.
* `ClassicalLanglands.BunG.TwoChartTorsor.exists_centralEigensection`: the eigenvector.
-/

noncomputable section

open TensorProduct Module
open HopfAlgebra (AffineTorsor PointDerivation adjointCoact antipode ContainsCentraliser)
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

attribute [local instance] AffineTorsor.rowsModule

/-- Commuting endomorphisms have a common eigenvector modulo a stable subspace. -/
theorem Module.End.exists_forall_sub_smul_mem {K V ι : Type*} [Field K] [IsAlgClosed K]
    [AddCommGroup V] [Module K V] [Module.Finite K V] {W : Submodule K V} (hW : W ≠ ⊤)
    {f : ι → End K V} (hf : ∀ i j, Commute (f i) (f j)) (hfW : ∀ i, ∀ w ∈ W, f i w ∈ W) :
    ∃ v ∉ W, ∃ μ : ι → K, ∀ i, f i v - μ i • v ∈ W := by
  have : Nontrivial (V ⧸ W) := Submodule.Quotient.nontrivial_iff.2 hW
  obtain ⟨v, hv, μ, h⟩ := SatakeTheory.exists_forall_apply_eq_smul (fun i ↦ W.mapQ W (f i) (hfW i))
    fun i j ↦ Submodule.linearMap_qext _ (LinearMap.ext fun v ↦
      congrArg W.mkQ (LinearMap.congr_fun (hf i j) v))
  obtain ⟨v, rfl⟩ := W.mkQ_surjective v
  exact ⟨v, fun hv' ↦ hv ((Submodule.Quotient.mk_eq_zero W).2 hv'), μ, fun i ↦
    (Submodule.Quotient.eq W).1 (h i)⟩

namespace HopfAlgebra

section Centre

variable {k M B : Type u} [Field k] [CommRing M] [HopfAlgebra k M] [Algebra.FiniteType k M]
  [CommRing B] [Algebra k B] {m : ℕ} {d : Fin m → Fin m → M}
  {b : Basis (Fin m) k (PointDerivation k M)}
  (hb : ∀ j, adjointCoact k M (b j) = ∑ i, b i ⊗ₜ d i j)
  {v ζ : Fin (finrank k (LieAlgebra.center k (PointDerivation k M))) → Fin m → k}
  (hζ : ∀ p i, ∑ j, ζ p j • d i j = algebraMap k M (ζ p i))
  (hd : ∀ p q, ∑ i, v p i * ζ q i = if p = q then 1 else 0) {ξ : Fin m → k}
  (hξ : ∀ i, ∑ j, ξ j • d i j = algebraMap k M (ξ i))

include hb hζ hd hξ in
/-- Fixed vectors are combinations of a basis of the centre. -/
theorem eq_sum_of_fixed : ξ = ∑ p, (∑ i, v p i * ξ i) • ζ p := by
  have h {w : Fin m → k} (hw : ∀ i, ∑ j, w j • d i j = algebraMap k M (w i)) :
      b.equivFun.symm w ∈ LieAlgebra.center k (PointDerivation k M) :=
    mem_center_of_adjointCoact_eq (by
      simp only [b.equivFun_symm_apply, map_sum, map_smul, hb, Finset.smul_sum, sum_tmul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp only [← tmul_smul, ← tmul_sum, hw]
        rw [Algebra.algebraMap_eq_smul_one, tmul_smul, smul_tmul'])
  refine b.equivFun.symm.injective (sub_eq_zero.1 (eq_zero_of_mem_center hb hζ hd
    (sub_mem (h hξ) (by
      simp only [map_sum, map_smul]
      exact sum_mem fun p _ ↦ Submodule.smul_mem _ _ (h (hζ p)))) fun p ↦ ?_))
  rw [← map_sub]
  have h₁ (w : Fin m → k) (i) : b.repr (b.equivFun.symm w) i = w i :=
    congrFun (b.equivFun.apply_symm_apply w) i
  have h₂ (q) : v p ⬝ᵥ ζ q = if p = q then 1 else 0 := hd p q
  simp only [h₁]
  change v p ⬝ᵥ (ξ - ∑ q, (v q ⬝ᵥ ξ) • ζ q) = 0
  simp [dotProduct_sub, dotProduct_sum, dotProduct_smul, h₂]

include hd in
/-- An element on which a central element of the Lie algebra does not act by zero. -/
theorem AffineTorsor.exists_constantRow_ne_zero {T : AffineTorsor k M B} {y : T.A}
    (h : T.rowDerivation hb (T.constantRow hξ) y ≠ 0) :
    ∃ p, T.rowDerivation hb (T.constantRow (hζ p)) y ≠ 0 := by
  by_contra! h0
  refine h ?_
  have e : T.constantRow hξ = ∑ p, (∑ i, v p i * ξ i) • T.constantRow (hζ p) := by
    refine Subtype.ext (funext fun i ↦ ?_)
    rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
    change algebraMap k T.A (ξ i) = ∑ p, (∑ i, v p i * ξ i) • algebraMap k T.A (ζ p i)
    have h₁ := congrFun (eq_sum_of_fixed hb hζ hd hξ) i
    rw [Finset.sum_apply] at h₁
    rw [h₁, map_sum]
    exact Finset.sum_congr rfl fun p _ ↦ (map_mul _ _ _).trans (Algebra.smul_def _ _).symm
  rw [e, map_sum]
  refine (map_sum ((Pi.evalAddMonoidHom (fun _ ↦ T.A) y).comp
    (Derivation.coeFnAddMonoidHom (R := k) (A := T.A) (M := T.A))) _ _).trans
      (Finset.sum_eq_zero fun p _ ↦ ?_)
  change T.rowDerivation hb ((∑ i, v p i * ξ i) • T.constantRow (hζ p)) y = 0
  rw [map_smul]
  exact (congrArg (_ • ·) (h0 p)).trans (smul_zero _)

/-- Eigenvalues of the centre on the bundles of a torsor are constants. -/
theorem AffineTorsor.mem_range_of_constantRow [IsAlgClosed k] {K : Type u} [Field K] [Algebra k K]
    {T : AffineTorsor k M (K ⊗[k] B)} {n : ℕ} {c : Fin n → Fin n → M} (x : T.rows c) {l : Fin n → k}
    (h0 : ∑ j, l j • (x : Fin n → T.A) j ≠ 0) {χ : K}
    (h : T.rowDerivation hb (T.constantRow hξ) (∑ j, l j • (x : Fin n → T.A) j) =
      algebraMap (K ⊗[k] B) T.A (χ ⊗ₜ 1) * ∑ j, l j • (x : Fin n → T.A) j) :
    χ ∈ Set.range (algebraMap k K) := by
  let Z := T.rowDerivation hb (T.constantRow hξ)
  let W := Submodule.span k (Set.range (x : Fin n → T.A))
  have hW (w) (hw : w ∈ W) : Z w ∈ W := by
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨j, rfl⟩ := hw
      have hj := (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).1 x.2 j
      simp only [Z, AffineTorsor.rowDerivation_constantRow, hj, map_sum, LinearMap.lTensor_tmul,
        TensorProduct.rid_tmul]
      exact sum_mem fun i _ ↦ W.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
    | zero => simp
    | add v w _ _ hv hw => simpa using add_mem hv hw
    | smul r w _ hw => simpa using W.smul_mem r hw
  let _ : Algebra K T.A := ((algebraMap (K ⊗[k] B) T.A).comp (algebraMap K (K ⊗[k] B))).toAlgebra
  have : IsScalarTower k K T.A := .of_algebraMap_eq fun r ↦ by
    rw [IsScalarTower.algebraMap_apply k (K ⊗[k] B) T.A, IsScalarTower.algebraMap_apply k K]
    rfl
  let N : Submodule k T.A := W ⊓ LinearMap.eqLocus (Z : T.A →ₗ[k] T.A)
    (LinearMap.mulLeft k (algebraMap (K ⊗[k] B) T.A (χ ⊗ₜ 1)))
  have hN : IsIntegral k χ := by
    refine isIntegral_of_smul_mem_submodule N ?_ ?_ χ fun w hw ↦ ?_
    · refine (Submodule.ne_bot_iff N).2 ⟨_, ⟨sum_mem fun j _ ↦ W.smul_mem _
        (Submodule.subset_span ⟨j, rfl⟩), h⟩, h0⟩
    · have : FiniteDimensional k W := .span_of_finite k (Set.finite_range _)
      exact Module.Finite.iff_fg.1 (Submodule.finiteDimensional_inf_left _ _)
    · have hw' : χ • w = Z w := (Algebra.smul_def χ w).trans hw.2.symm
      refine ⟨hw' ▸ hW w hw.1, ?_⟩
      change Z (algebraMap (K ⊗[k] B) T.A (χ ⊗ₜ 1) * w) =
        algebraMap (K ⊗[k] B) T.A (χ ⊗ₜ 1) * (algebraMap (K ⊗[k] B) T.A (χ ⊗ₜ 1) * w)
      have h0 : Z (algebraMap (K ⊗[k] B) T.A (χ ⊗ₜ 1)) = 0 := formDerivation_algebraMap _ _
      rw [Derivation.leibniz, h0, smul_zero, add_zero, smul_eq_mul]
      exact congrArg _ hw.2
  exact hN.mem_range_algebraMap_of_minpoly_splits (K := k) (IsAlgClosed.splits _)

end Centre

variable {k H M B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing M] [HopfAlgebra k M]
  [CommRing B] [Algebra k B] {n m : ℕ} {d : Fin n → Fin n → H} {d' : Fin m → Fin m → M}
  {b : Basis (Fin n) k (PointDerivation k H)} {b' : Basis (Fin m) k (PointDerivation k M)}
  [Algebra.FiniteType k H] [Algebra.FiniteType k M]
  (hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)
  (hb' : ∀ j, adjointCoact k M (b' j) = ∑ i, b' i ⊗ₜ d' i j)
  {T : AffineTorsor k M B} {π : H →ₐc[k] M}

include hb in
/-- The bracket in the coordinates of a basis. -/
theorem PointDerivation.lie_basis (ξ : PointDerivation k H) (i : Fin n) :
    ⁅ξ, b i⁆ = ∑ j, PointDerivation.toForm k H ξ (d j i) • b j := by
  refine (lieAction_adjointComodule _ _).symm.trans
    ((congrArg (fun z ↦ TensorProduct.rid k _ (LinearMap.lTensor _ _ z)) (hb i)).trans ?_)
  simp only [map_sum, LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
  rfl

include hb in
/-- The vertical derivation of a constant row acts on the rows of a larger group by the opposite of
the bracket. -/
theorem AffineTorsor.sum_constantRow {ξ : Fin m → k}
    (hξ : ∀ i, ∑ j, ξ j • d' i j = algebraMap k M (ξ i))
    (x : T.rows fun i l ↦ π (antipode k (d l i))) (θ : T.A →ₗ[k] k) :
    ∑ j, θ (T.rowDerivation hb' (T.constantRow hξ) ((x : Fin n → T.A) j)) • b j =
      -⁅PointDerivation.map π (∑ i, ξ i • b' i), ∑ j, θ ((x : Fin n → T.A) j) • b j⁆ := by
  have h (j) := (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).1 x.2 j
  simp only [AffineTorsor.rowDerivation_constantRow]
  generalize ∑ i, ξ i • b' i = ζ
  simp only [h, map_sum, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul, lie_sum,
    lie_smul, PointDerivation.lie_basis hb, Finset.smul_sum, Finset.sum_smul,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [← PointDerivation.toForm_map, PointDerivation.toForm_antipode, smul_eq_mul, neg_mul, neg_smul,
    mul_comm, mul_smul]

include hb hb' in
/-- Rows that the centre carries into the smaller Lie algebra lie in it. -/
theorem ContainsCentraliser.sum_eq_zero [IsAlgClosed k] [CharZero k]
    [ConnectedSpace (PrimeSpectrum M)] (hc : ContainsCentraliser π)
    (x : T.rows fun i l ↦ π (antipode k (d l i)))
    (h : ∀ (ξ : Fin m → k) (hξ : ∀ i, ∑ j, ξ j • d' i j = algebraMap k M (ξ i)),
      ∀ l : Dual k (PointDerivation k H), (∀ η, l (PointDerivation.map π η) = 0) →
        ∑ j, l (b j) • T.rowDerivation hb' (T.constantRow hξ) ((x : Fin n → T.A) j) = 0)
    {l : Dual k (PointDerivation k H)} (hl : ∀ η, l (PointDerivation.map π η) = 0) :
    ∑ j, l (b j) • (x : Fin n → T.A) j = 0 := by
  refine (Module.forall_dual_apply_eq_zero_iff k _).1 fun θ ↦ ?_
  obtain ⟨η, hη⟩ := hc (∑ j, θ ((x : Fin n → T.A) j) • b j) fun ζ hζ ↦ by
    refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff
      (PointDerivation.map π).range.toSubmodule _).1 fun l' hl' ↦ ?_
    have h₁ := congrArg l' (AffineTorsor.sum_constantRow hb hb'
      (sum_repr_smul_of_mem_center hb' hζ) x θ)
    rw [map_neg, b'.sum_repr] at h₁
    refine neg_eq_zero.1 (h₁.symm.trans ?_)
    have h₂ := congrArg θ (h _ (sum_repr_smul_of_mem_center hb' hζ) l' fun η ↦
      (Submodule.mem_dualAnnihilator _).1 hl' _ ⟨η, rfl⟩)
    simp only [map_sum, map_smul, smul_eq_mul, map_zero] at h₂ ⊢
    exact (Finset.sum_congr rfl fun j _ ↦ mul_comm _ _).trans h₂
  have h₃ := hl η
  rw [show PointDerivation.map π η = _ from hη] at h₃
  simp only [map_sum, map_smul, smul_eq_mul] at h₃ ⊢
  exact (Finset.sum_congr rfl fun j _ ↦ mul_comm _ _).trans h₃

end HopfAlgebra

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H M K : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [CommRing M] [HopfAlgebra k M] [Algebra.FiniteType k M] [Field K] [Algebra k K]
  {C : TwoChartCurve k} {F : C.CoordinateFields} {U : TwoChartTorsor M C K} {π : H →ₐc[k] M}
  {n m : ℕ} {b : Basis (Fin n) k (PointDerivation k H)} {d : Fin n → Fin n → H}
  (hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)
  {b' : Basis (Fin m) k (PointDerivation k M)} {d' : Fin m → Fin m → M}
  (hb' : ∀ j, adjointCoact k M (b' j) = ∑ i, b' i ⊗ₜ d' i j)

include hb in
/-- Sections that the centre carries into the smaller Lie algebra lie in it. -/
private theorem sectionValue_eq_zero [IsAlgClosed k] [CharZero k]
    [ConnectedSpace (PrimeSpectrum M)] (hc : ContainsCentraliser π) {c : Fin n → Fin n → M}
    (hcd : c = fun i l ↦ π (antipode k (d l i))) {x : LinearMap.ker (U.cechBase c 0)}
    (h : ∀ (ξ : Fin m → k) (hξ : ∀ i, ∑ j, ξ j • d' i j = algebraMap k M (ξ i)),
      ∀ l : Dual k (PointDerivation k H), (∀ η, l (PointDerivation.map π η) = 0) →
        U.P.rowDerivation hb' (U.P.constantRow hξ) (U.sectionValue c (fun j ↦ l (b j)) x) = 0)
    {l : Dual k (PointDerivation k H)} (hl : ∀ η, l (PointDerivation.map π η) = 0) :
    U.sectionValue c (fun j ↦ l (b j)) x = 0 := by
  subst hcd
  refine hc.sum_eq_zero hb hb' (U.ι₀.mapRows x.1.1) (fun ξ hξ l' hl' ↦ ?_) hl
  have h₁ := h ξ hξ l' hl'
  rw [show U.sectionValue _ (fun j ↦ l' (b j)) x = ∑ j, l' (b j) •
    ((U.ι₀.mapRows x.1.1 : U.P.rows fun i l ↦ π (antipode k (d l i))) : Fin n → U.P.A) j from rfl,
    map_sum] at h₁
  exact (Finset.sum_congr rfl fun j _ ↦ (Derivation.map_smul _ _ _).symm).trans h₁

include hb in
/-- Eigenvectors of all central elements. -/
private theorem exists_eigensection_aux [IsAlgClosed k] [CharZero k]
    [ConnectedSpace (PrimeSpectrum M)] [IsAlgClosed K] (hc : ContainsCentraliser π)
    (hF : F.g = 1) (D : U.Connection F) {c : Fin n → Fin n → M}
    (hcd : c = fun i l ↦ π (antipode k (d l i))) {x : LinearMap.ker (U.cechBase c 0)}
    {l : Dual k (PointDerivation k H)} (hl : ∀ ξ, l (PointDerivation.map π ξ) = 0)
    (hx : U.sectionValue c (fun j ↦ l (b j)) x ≠ 0) :
    ∃ (x : LinearMap.ker (U.cechBase c 0)) (l : Fin n → k) (μ : K)
      (χ : {ξ : Fin m → k // ∀ i, ∑ j, ξ j • d' i j = algebraMap k M (ξ i)} → K),
      U.sectionValue c l x ≠ 0 ∧ D.conn (U.sectionValue c l x) =
        algebraMap (K ⊗[k] C.A) U.P.A (μ ⊗ₜ 1) * U.sectionValue c l x ∧
      (∀ ξ, U.P.rowDerivation hb' (U.P.constantRow ξ.2) (U.sectionValue c l x) =
        algebraMap (K ⊗[k] C.A) U.P.A (χ ξ ⊗ₜ 1) * U.sectionValue c l x) ∧ ∃ ξ, χ ξ ≠ 0 := by
  have hcc : FDComod.IsComatrix (k := k) c := hcd ▸ LanglandsSpectral.isComatrix_comp π
    (FDComod.isComatrix_of_coact (M := HopfAlgebra.adjointComodule k H) hb).transpose_antipode
  let S := LinearMap.ker (U.cechBase c 0)
  let g := (PointDerivation.map π).range.toSubmodule
  have hg {l} (hl : l ∈ g.dualAnnihilator) (ξ) : l (PointDerivation.map π ξ) = 0 :=
    (Submodule.mem_dualAnnihilator _).1 hl _ ⟨ξ, rfl⟩
  have hg' {l} (hl : ∀ ξ, l (PointDerivation.map π ξ) = 0) : l ∈ g.dualAnnihilator :=
    (Submodule.mem_dualAnnihilator _).2 (by rintro _ ⟨ξ, rfl⟩; exact hl ξ)
  let W : Submodule K S :=
    { carrier := {x | ∀ l ∈ g.dualAnnihilator, U.sectionValue c (fun j ↦ l (b j)) x = 0}
      add_mem' := fun hx hy l hl ↦ by rw [map_add, hx l hl, hy l hl, add_zero]
      zero_mem' := fun l _ ↦ map_zero _
      smul_mem' := fun r x hx l hl ↦ by rw [sectionValue_smul, hx l hl, mul_zero] }
  have : Module.Finite K S := U.finite_ker_cechBase hcc 0
  have hW : W ≠ ⊤ := fun h ↦ hx ((h.ge Submodule.mem_top : x ∈ W) l (hg' hl))
  refine (D.exists_operators c hb' hF).elim fun f hf ↦ ?_
  have hfW (i) : ∀ w ∈ W, f i w ∈ W := fun w hw l hl ↦ by
    rcases i with _ | ξ
    · rw [hf.2.1, hw l hl, map_zero]
    · rw [hf.2.2, hw l hl, map_zero]
  refine (End.exists_forall_sub_smul_mem (K := K) (V := S) (W := W) hW (f := f) hf.1 hfW).elim
    fun v hv ↦ ?_
  obtain ⟨hv, μ, h⟩ := hv
  have key (i) {l} (hl : l ∈ g.dualAnnihilator) : U.sectionValue c (fun j ↦ l (b j)) (f i v) =
      algebraMap (K ⊗[k] C.A) U.P.A (μ i ⊗ₜ 1) * U.sectionValue c (fun j ↦ l (b j)) v := by
    rw [← sectionValue_smul, ← sub_eq_zero, ← map_sub]
    exact h i l hl
  have hv' : ∃ l ∈ g.dualAnnihilator, U.sectionValue c (fun j ↦ l (b j)) v ≠ 0 := by
    by_contra! hv'
    exact hv hv'
  obtain ⟨l, hl, hz⟩ := hv'
  refine ⟨v, fun j ↦ l (b j), μ none, fun ξ ↦ μ (some ξ), hz, ?_, fun ξ ↦ ?_, ?_⟩
  · exact (hf.2.1 _ _).symm.trans (key _ hl)
  · exact (hf.2.2 _ _ _).symm.trans (key _ hl)
  · by_contra! h0
    refine hz (sectionValue_eq_zero hb hb' hc hcd (fun ξ hξ l' hl' ↦ ?_) (hg hl))
    have h₁ : algebraMap (K ⊗[k] C.A) U.P.A (μ (some ⟨ξ, hξ⟩) ⊗ₜ 1) = 0 := by
      have h₂ : μ (some ⟨ξ, hξ⟩) = 0 := h0 ⟨ξ, hξ⟩
      rw [h₂, TensorProduct.zero_tmul, map_zero]
    exact (hf.2.2 ⟨ξ, hξ⟩ _ _).symm.trans ((key _ (hg' hl')).trans (mul_eq_zero_of_left h₁ _))

/-- Eigenvalues of the centre on sections are constants. -/
private theorem exists_smul_eq [IsAlgClosed k] {c : Fin n → Fin n → M}
    {x : LinearMap.ker (U.cechBase c 0)} {l : Fin n → k} (hx : U.sectionValue c l x ≠ 0)
    {ξ : Fin m → k} (hξ : ∀ i, ∑ j, ξ j • d' i j = algebraMap k M (ξ i)) {χ : K}
    (h : U.P.rowDerivation hb' (U.P.constantRow hξ) (U.sectionValue c l x) =
      algebraMap (K ⊗[k] C.A) U.P.A (χ ⊗ₜ 1) * U.sectionValue c l x) :
    ∃ r : k, U.P.rowDerivation hb' (U.P.constantRow hξ) (U.sectionValue c l x) =
      r • U.sectionValue c l x := by
  have hx' : ∑ j, l j • ((U.ι₀.mapRows x.1.1 : U.P.rows c) : Fin n → U.P.A) j =
    U.sectionValue c l x := rfl
  obtain ⟨r, rfl⟩ : χ ∈ Set.range (algebraMap k K) :=
    AffineTorsor.mem_range_of_constantRow hb' hξ (U.ι₀.mapRows x.1.1) (hx'.trans_ne hx)
      (by rw [hx', h])
  have hr : algebraMap (K ⊗[k] C.A) U.P.A (algebraMap k K r ⊗ₜ 1) = algebraMap k U.P.A r :=
    (IsScalarTower.algebraMap_apply k (K ⊗[k] C.A) U.P.A r).symm
  exact ⟨r, h.trans ((congrArg (· * _) hr).trans (Algebra.smul_def r _).symm)⟩

include hb in
/-- **Eigenvectors of the centre** among the sections of the bundle of a larger Lie algebra, if some
section does not lie in the smaller one. -/
theorem exists_centralEigensection [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum M)]
    [IsAlgClosed K] (hc : ContainsCentraliser π) (hF : F.g = 1) (D : U.Connection F)
    {c : Fin n → Fin n → M} (hcd : c = fun i l ↦ π (antipode k (d l i)))
    {v ζ : Fin (finrank k (LieAlgebra.center k (PointDerivation k M))) → Fin m → k}
    (hζ : ∀ p i, ∑ j, ζ p j • d' i j = algebraMap k M (ζ p i))
    (hd : ∀ p q, ∑ i, v p i * ζ q i = if p = q then 1 else 0) {x : LinearMap.ker (U.cechBase c 0)}
    {l : Dual k (PointDerivation k H)} (hl : ∀ ξ, l (PointDerivation.map π ξ) = 0)
    (hx : U.sectionValue c (fun j ↦ l (b j)) x ≠ 0) :
    ∃ (x : LinearMap.ker (U.cechBase c 0)) (l : Fin n → k) (μ : K)
      (χ : Fin (finrank k (LieAlgebra.center k (PointDerivation k M))) → k),
      U.sectionValue c l x ≠ 0 ∧ D.conn (U.sectionValue c l x) =
        algebraMap (K ⊗[k] C.A) U.P.A (μ ⊗ₜ 1) * U.sectionValue c l x ∧
      (∀ q, U.P.rowDerivation hb' (U.P.constantRow (hζ q)) (U.sectionValue c l x) =
        χ q • U.sectionValue c l x) ∧ ∃ p, χ p ≠ 0 := by
  refine (exists_eigensection_aux hb hb' hc hF D hcd hl hx).elim fun x e ↦ e.elim fun l e ↦
    e.elim fun μ e ↦ e.elim fun χ e ↦ ?_
  choose r hr using fun q ↦ exists_smul_eq hb' e.1 (hζ q) (e.2.2.1 ⟨ζ q, hζ q⟩)
  refine ⟨x, l, μ, r, e.1, e.2.1, hr, e.2.2.2.elim fun ξ hξ ↦ ?_⟩
  have hu : IsUnit (algebraMap (K ⊗[k] C.A) U.P.A (χ ξ ⊗ₜ 1)) :=
    ((isUnit_iff_ne_zero.2 hξ).map (algebraMap K (K ⊗[k] C.A))).map _
  refine (AffineTorsor.exists_constantRow_ne_zero hb' hζ hd ξ.2 fun h0 ↦
    e.1 (hu.mul_right_eq_zero.1 ((e.2.2.1 ξ).symm.trans h0))).imp fun p hp h0 ↦ hp ?_
  rw [hr, h0, zero_smul]

end ClassicalLanglands.BunG.TwoChartTorsor
