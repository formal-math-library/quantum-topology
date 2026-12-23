import Canon.Lemmas.LanglandsStatement.LocalSystems.GenusOne.CentralEigensections
import Canon.Lemmas.LanglandsStatement.LocalSystems.GenusOne.GlobalField
import Canon.Lemmas.LanglandsStatement.LocalSystems.GenusOne.InducedChart
import Canon.Lemmas.LanglandsStatement.LocalSystems.GenusOne.SubmersiveEigensections

/-!
# Sections of a generic torsor in genus one

On a curve of genus one let a torsor of a reductive subgroup with connection be submersive over a
large field, with no more sections of its adjoint bundle than the centre of the Lie algebra. If the
subgroup contains the centraliser of its centre, the bundle of the larger Lie algebra has no more
sections either: another section would give one on which the connection and the centre act by
scalars, and the torsor has no such sections.

## Main definitions

* `ClassicalLanglands.Picard.TwoChartCurve.CoordinateFields.scale`: fields on the charts times
  functions with which they agree.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.finrank_sections_le_of_isSubmersive`
-/

noncomputable section

open TensorProduct Module
open HopfAlgebra (AffineTorsor PointDerivation adjointCoact antipode ContainsCentraliser
  IsReductive)
open ClassicalLanglands.Picard (TwoChartCurve)
open LanglandsStatement.ProjectiveLine (baseDerivation)
open SatakeTheory.CoarseFunctor (IsSubmersive)

universe u

attribute [local instance] AffineTorsor.rowsModule

/-- A simple derivation times a unit is simple. -/
theorem Derivation.IsSimple.units_smul {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    {D : Derivation k A A} (h : D.IsSimple) (u : Aˣ) : ((u : A) • D).IsSimple where
  eq_top I hI := h.eq_top I fun a ha ↦ by
    simpa using I.mul_mem_left (↑u⁻¹ : A) (hI a ha)
  mem_range a ha := h.mem_range a (u.isUnit.mul_left_cancel (by simpa using ha))

/-- A connection multiplied by a function on the base. -/
theorem HopfAlgebra.AffineTorsor.IsConnectionOver.smul {k H B : Type u} [Field k] [CommRing H]
    [HopfAlgebra k H] [CommRing B] [Algebra k B] {T : AffineTorsor k H B} {D : Derivation k B B}
    {δ : Derivation k T.A T.A} (h : T.IsConnectionOver D δ) (u : B) :
    T.IsConnectionOver (u • D) (algebraMap B T.A u • δ) where
  isEquivariant := LinearMap.ext fun a ↦ by
    have h₁ : T.coaction.coact (algebraMap B T.A u * δ a) =
        (algebraMap B T.A u ⊗ₜ 1) * δ.toLinearMap.rTensor H (T.coaction.coact a) := by
      rw [T.isAlgebraCoaction.coact_mul, T.isTorsor.isInvariantOver u]
      exact congrArg _ (h.isEquivariant.apply a).symm
    refine Eq.trans ?_ h₁.symm
    change LinearMap.rTensor H (algebraMap B T.A u • δ).toLinearMap (T.coaction.coact a) = _
    induction T.coaction.coact a with
    | zero => simp
    | add x y hx hy => simp only [map_add, mul_add, hx, hy]
    | tmul x g => simp [Algebra.smul_def]
  apply_algebraMap b := by simp [h.apply_algebraMap, Algebra.smul_def]

namespace ClassicalLanglands.Picard.TwoChartCurve.CoordinateFields

variable {k : Type u} [Field k] {C : TwoChartCurve k} (E : C.CoordinateFields) {u₀ : C.A₀ˣ}
  {u₁ : C.A₁ˣ} (hu : C.i₀ u₀ = E.g * C.i₁ u₁)

/-- Fields on the charts times functions with which they agree on the overlap. -/
def scale : C.CoordinateFields where
  D₀ := (u₀ : C.A₀) • E.D₀
  D₁ := (u₁ : C.A₁) • E.D₁
  D := C.i₁ u₁ • E.D
  g := 1
  map₀ a := by
    simp only [Derivation.smul_apply, smul_eq_mul, E.map₀, map_mul, hu, Units.val_one, one_mul]
    ring
  map₁ a := by simp [E.map₁]

end ClassicalLanglands.Picard.TwoChartCurve.CoordinateFields

/-- A connection over the fields, times the functions. -/
theorem ClassicalLanglands.BunG.TwoChartTorsor.Connection.exists_scale {k H R : Type u} [Field k]
    [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R] {C : TwoChartCurve k}
    {E : C.CoordinateFields} {u₀ : C.A₀ˣ} {u₁ : C.A₁ˣ} (hu : C.i₀ u₀ = E.g * C.i₁ u₁)
    {T : BunG.TwoChartTorsor H C R} (D : T.Connection E) :
    Nonempty (T.Connection (E.scale hu)) := by
  have h (A : Type u) [CommRing A] [Algebra k A] (u : A) (D : Derivation k A A) :
      (1 ⊗ₜ[k] u : R ⊗[k] A) • baseDerivation R D = baseDerivation R (u • D) :=
    Derivation.ext fun x ↦ by
      induction x with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul r a => simp
  exact ⟨{
    conn₀ := algebraMap (R ⊗[k] C.A₀) T.P₀.A (1 ⊗ₜ (u₀ : C.A₀)) • D.conn₀
    conn₁ := algebraMap (R ⊗[k] C.A₁) T.P₁.A (1 ⊗ₜ (u₁ : C.A₁)) • D.conn₁
    conn := algebraMap (R ⊗[k] C.A) T.P.A (1 ⊗ₜ C.i₁ u₁) • D.conn
    isConnection₀ := h _ (u₀ : C.A₀) E.D₀ ▸ D.isConnection₀.smul _
    isConnection₁ := h _ (u₁ : C.A₁) E.D₁ ▸ D.isConnection₁.smul _
    isConnection := h _ (C.i₁ u₁) E.D ▸ D.isConnection.smul _
    isRestriction₀ a := by
      rw [Derivation.smul_apply, D.isRestriction₀, smul_eq_mul, Derivation.smul_apply, smul_eq_mul,
        map_mul, T.ι₀.map_algebraMap, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
      refine congrArg (· * _) (congrArg _ ?_)
      simp [TwoChartCurve.CoordinateFields.scale, hu, mul_comm]
    isRestriction₁ a := by
      rw [Derivation.smul_apply, D.isRestriction₁, smul_eq_mul, Derivation.smul_apply, smul_eq_mul,
        map_mul, T.ι₁.map_algebraMap, map_one, one_mul, one_mul]
      simp }⟩

namespace ClassicalLanglands.BunG

section Rows

variable {k H M B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing M] [HopfAlgebra k M]
  [CommRing B] [Algebra k B] {π : H →ₐc[k] M} {n m : ℕ}
  {b : Basis (Fin n) k (PointDerivation k H)} {d : Fin n → Fin n → H}
  {b' : Basis (Fin m) k (PointDerivation k M)} {d' : Fin m → Fin m → M} {N : Fin m → Fin n → k}
  (hN : ∀ i j, ∑ l, N i l * b.repr (PointDerivation.map π (b' j)) l = if i = j then 1 else 0)

include hN in
/-- Coordinates in a Lie subalgebra. -/
theorem eq_sum_repr_smul {T : Type*} [AddCommGroup T] [Module k T] {x : Fin n → T}
    (h : ∀ l : Dual k (PointDerivation k H), (∀ ξ, l (PointDerivation.map π ξ) = 0) →
      ∑ j, l (b j) • x j = 0) (i : Fin n) :
    x i = ∑ j, b.repr (PointDerivation.map π (b' j)) i • ∑ l, N j l • x l := by
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff k _).1 fun θ ↦ ?_)
  obtain ⟨η, hη⟩ : ∑ l, θ (x l) • b l ∈ (PointDerivation.map π).range.toSubmodule :=
    (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun l hl ↦ by
      have h₁ := congrArg θ (h l fun ξ ↦ (Submodule.mem_dualAnnihilator _).1 hl _ ⟨ξ, rfl⟩)
      simpa [mul_comm] using h₁
  have h₁ (i) : θ (x i) = ∑ j, b'.repr η j * b.repr (PointDerivation.map π (b' j)) i := by
    have h₂ := congrArg (fun v ↦ b.repr v i) hη
    have h₃ : PointDerivation.map π η = ∑ j, b'.repr η j • PointDerivation.map π (b' j) := by
      conv_lhs => rw [← b'.sum_repr η]
      simp only [map_sum, map_smul]
    simp only [LieHom.coe_toLinearMap, h₃] at h₂
    simpa [Finsupp.single_apply] using h₂.symm
  have h₂ (j) : ∑ l, N j l * θ (x l) = b'.repr η j := by
    simp only [h₁, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_left_comm (N j _), ← Finset.mul_sum, hN]
    simp
  rw [map_sub, h₁, map_sum, sub_eq_zero]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [map_smul, map_sum, ← h₂, smul_eq_mul, mul_comm]
    simp only [map_smul, smul_eq_mul]

variable [Algebra.FiniteType k H] [Algebra.FiniteType k M]
  (hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)
  (hb' : ∀ j, adjointCoact k M (b' j) = ∑ i, b' i ⊗ₜ d' i j)

include hN hb hb' in
/-- Rows of a Lie algebra with values in a smaller one are rows of that. -/
theorem sum_smul_mem_rows {T : AffineTorsor k M B} (x : T.rows fun i l ↦ π (antipode k (d l i)))
    (h : ∀ l : Dual k (PointDerivation k H), (∀ ξ, l (PointDerivation.map π ξ) = 0) →
      ∑ j, l (b j) • (x : Fin n → T.A) j = 0) :
    (fun i ↦ ∑ l, N i l • (x : Fin n → T.A) l) ∈ T.rows fun i l ↦ antipode k (d' l i) := by
  have hx := (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).1 x.2
  have hy := eq_sum_repr_smul hN h
  obtain ⟨y, hy'⟩ : ∃ y : Fin m → T.A, ∀ i, ∑ l, N i l • (x : Fin n → T.A) l = y i :=
    ⟨_, fun _ ↦ rfl⟩
  simp only [hy'] at hy ⊢
  refine (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).2 fun i ↦ ?_
  have h₁ (l) (j) : ∑ p, b.repr (PointDerivation.map π (b' j)) p • π (antipode k (d l p)) =
      ∑ q, b.repr (PointDerivation.map π (b' q)) l • antipode k (d' q j) := by
    have h₂ := congrArg (antipode k) (sum_repr_map_smul (π := π) hb hb' j l)
    simp only [map_sum, map_smul] at h₂
    refine (Finset.sum_congr rfl fun p _ ↦ congrArg _ ?_).trans h₂.symm
    exact (LanglandsSpectral.antipode_bialgHom_apply π (d l p)).symm
  have h₂ (l) : T.coaction.coact ((x : Fin n → T.A) l) =
      ∑ j, y j ⊗ₜ ∑ q, b.repr (PointDerivation.map π (b' q)) l • antipode k (d' q j) := by
    simp only [← h₁]
    refine (hx l).trans ((Finset.sum_congr rfl fun p _ ↦
      congrArg (· ⊗ₜ[k] π (antipode k (d l p))) (hy p)).trans ?_)
    simp only [sum_tmul, smul_tmul, tmul_sum]
    exact Finset.sum_comm
  have h₃ (j) : ∑ l, N i l • ∑ q, b.repr (PointDerivation.map π (b' q)) l • antipode k (d' q j) =
      antipode k (d' i j) := by
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, hN]
    simp
  rw [← hy', map_sum]
  simp only [map_smul, h₂, Finset.smul_sum (s := Finset.univ (α := Fin m)), ← tmul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← tmul_sum, ← h₃]
  simp only [Finset.smul_sum]

end Rows

namespace TwoChartTorsor

section Sections

variable {k H M K : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [CommRing M] [HopfAlgebra k M] [Algebra.FiniteType k M] [Field K] [Algebra k K]
  {C : TwoChartCurve k} {F : C.CoordinateFields} {U : TwoChartTorsor M C K} {π : H →ₐc[k] M}
  {n m : ℕ} {b : Basis (Fin n) k (PointDerivation k H)} {d : Fin n → Fin n → H}
  (hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)
  {b' : Basis (Fin m) k (PointDerivation k M)} {d' : Fin m → Fin m → M}
  (hb' : ∀ j, adjointCoact k M (b' j) = ∑ i, b' i ⊗ₜ d' i j)

include hb hb' in
/-- If the sections of the bundle of a Lie algebra have values in a smaller one, they are not more
than the sections of the bundle of that. -/
theorem finrank_ker_cechBase_le (hπ : Function.Surjective π) {c : Fin n → Fin n → M}
    (hcd : c = fun i l ↦ π (antipode k (d l i)))
    (h : ∀ l : Dual k (PointDerivation k H), (∀ ξ, l (PointDerivation.map π ξ) = 0) →
      ∀ x : LinearMap.ker (U.cechBase c 0), U.sectionValue c (fun j ↦ l (b j)) x = 0) :
    finrank K (LinearMap.ker (U.cechBase c 0)) ≤
      finrank K (LinearMap.ker (U.cechBase (fun i l ↦ antipode k (d' l i)) 0)) := by
  obtain ⟨N, hN⟩ := exists_sum_mul_repr hπ b b'
  have := U.finite_ker_cechBase (c := fun i l ↦ antipode k (d' l i))
    (FDComod.isComatrix_of_coact (M := HopfAlgebra.adjointComodule k M) hb').transpose_antipode 0
  have h₀ (x : LinearMap.ker (U.cechBase c 0)) (l : Dual k (PointDerivation k H))
      (hl : ∀ ξ, l (PointDerivation.map π ξ) = 0) :
      ∑ j, l (b j) • (x.1.1 : Fin n → U.P₀.A) j = 0 := by
    refine U.ι₀.injective (C.res₀_injective K) ?_
    rw [map_zero, map_sum]
    exact (Finset.sum_congr rfl fun j _ ↦ map_smul U.ι₀.toAlgHom _ _).trans (h l hl x)
  have h₁ (x : LinearMap.ker (U.cechBase c 0)) (l : Dual k (PointDerivation k H))
      (hl : ∀ ξ, l (PointDerivation.map π ξ) = 0) :
      ∑ j, l (b j) • (x.1.2 : Fin n → U.P₁.A) j = 0 := by
    refine U.ι₁.injective (C.res₁_injective K) ?_
    rw [map_zero, map_sum]
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans (h l hl x)
    rw [map_smul U.ι₁.toAlgHom, ← mem_ker_cechBase_zero.1 x.2]
  subst hcd
  let f : LinearMap.ker (U.cechBase (fun i l ↦ π (antipode k (d l i))) 0) →ₗ[K]
      LinearMap.ker (U.cechBase (fun i l ↦ antipode k (d' l i)) 0) :=
    { toFun x := ⟨(⟨_, sum_smul_mem_rows hN hb hb' x.1.1 (h₀ x)⟩,
        ⟨_, sum_smul_mem_rows hN hb hb' x.1.2 (h₁ x)⟩), mem_ker_cechBase_zero.2 fun j ↦ by
          simp only [map_sum, map_smul, mem_ker_cechBase_zero.1 x.2]⟩
      map_add' x y := Subtype.ext (Prod.ext
        (Subtype.ext (funext fun j ↦ by simp [smul_add, Finset.sum_add_distrib]))
        (Subtype.ext (funext fun j ↦ by simp [smul_add, Finset.sum_add_distrib])))
      map_smul' r x := Subtype.ext (Prod.ext (Subtype.ext (funext fun j ↦ by
          change ∑ l, N j l • algebraMap K (K ⊗[k] C.A₀) r • (x.1.1 : Fin n → U.P₀.A) l =
            algebraMap K (K ⊗[k] C.A₀) r • ∑ l, N j l • (x.1.1 : Fin n → U.P₀.A) l
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun l _ ↦ smul_comm _ _ _))
        (Subtype.ext (funext fun j ↦ by
          change ∑ l, N j l • algebraMap K (K ⊗[k] C.A₁) r • (x.1.2 : Fin n → U.P₁.A) l =
            algebraMap K (K ⊗[k] C.A₁) r • ∑ l, N j l • (x.1.2 : Fin n → U.P₁.A) l
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun l _ ↦ smul_comm _ _ _))) }
  refine LinearMap.finrank_le_finrank_of_injective (f := f) fun x y e ↦ ?_
  have e₀ (j) : ∑ l, N j l • (x.1.1 : Fin n → U.P₀.A) l = ∑ l, N j l • (y.1.1 : Fin n → U.P₀.A) l :=
    congrFun (congrArg (fun y ↦ y.1.1.1) e) j
  have e₁ (j) : ∑ l, N j l • (x.1.2 : Fin n → U.P₁.A) l = ∑ l, N j l • (y.1.2 : Fin n → U.P₁.A) l :=
    congrFun (congrArg (fun y ↦ y.1.2.1) e) j
  refine Subtype.ext (Prod.ext (Subtype.ext (funext fun i ↦ ?_))
    (Subtype.ext (funext fun i ↦ ?_)))
  · rw [eq_sum_repr_smul hN (h₀ x), eq_sum_repr_smul hN (h₀ y)]
    simp only [e₀]
  · rw [eq_sum_repr_smul hN (h₁ x), eq_sum_repr_smul hN (h₁ y)]
    simp only [e₁]

include hb hb' in
/-- **Sections over a submersive torsor** whose adjoint bundle has only central sections lie in the
smaller Lie algebra. -/
theorem sectionValue_eq_zero_of_isSubmersive [IsAlgClosed k] [CharZero k]
    [ConnectedSpace (PrimeSpectrum M)] [IsAlgClosed K] (hM : IsReductive k M)
    (hc : ContainsCentraliser π) (hF : F.g = 1) (h₀ : F.D₀.IsSimple) (h₁ : F.D₁.IsSimple)
    (hg : LinearMap.range C.i₀.toLinearMap ⊔ LinearMap.range C.i₁.toLinearMap ≠ ⊤)
    (hU : IsSubmersive U) (D : U.Connection F)
    (s : finrank K (LinearMap.ker (U.cechBase (fun i l ↦ antipode k (d' l i)) 0)) ≤
      finrank k (LieAlgebra.center k (PointDerivation k M))) {c : Fin n → Fin n → M}
    (hcd : c = fun i l ↦ π (antipode k (d l i))) {l : Dual k (PointDerivation k H)}
    (hl : ∀ ξ, l (PointDerivation.map π ξ) = 0) (x : LinearMap.ker (U.cechBase c 0)) :
    U.sectionValue c (fun j ↦ l (b j)) x = 0 := by
  by_contra hx
  have hcc : FDComod.IsComatrix (k := k) c := hcd ▸ LanglandsSpectral.isComatrix_comp π
    (FDComod.isComatrix_of_coact (M := HopfAlgebra.adjointComodule k H) hb).transpose_antipode
  have hcc' : FDComod.IsComatrix (k := k) fun i l ↦ antipode k (d' l i) :=
    (FDComod.isComatrix_of_coact (M := HopfAlgebra.adjointComodule k M) hb').transpose_antipode
  refine (hM.exists_centralFrame hb').elim fun v ⟨ζ, hv, hζ, hd⟩ ↦ ?_
  refine (exists_centralEigensection hb hb' hc hF D hcd hζ hd hl hx).elim fun x e ↦ e.elim
    fun l e ↦ e.elim fun μ e ↦ e.elim fun χ e ↦ e.2.2.2.elim fun p hp ↦ ?_
  exact hg (D.eq_top_of_eigensection hb' hζ hv hd hcc' s hcc hF h₀ h₁ hU e.1 e.2.1 e.2.2.1 hp)

end Sections

/-- **Generic sections**: over a submersive torsor whose adjoint bundle has only central sections
the bundle of a larger Lie algebra has no others if the smaller group contains the centraliser of
its centre. -/
theorem finrank_sections_le_of_isSubmersive {k H M : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [CommRing M] [HopfAlgebra k M]
    [Algebra.FiniteType k M] [ConnectedSpace (PrimeSpectrum M)] (hM : IsReductive k M)
    {C : TwoChartCurve k} {E : C.CoordinateFields} (hE : E.IsDual) (hg : finrank k (C.A ⧸
      (LinearMap.range C.i₀.toLinearMap ⊔ LinearMap.range C.i₁.toLinearMap)) = 1)
    {π : H →ₐc[k] M} (hπ : Function.Surjective π) (hc : ContainsCentraliser π) {n m : ℕ}
    {b : Basis (Fin n) k (PointDerivation k H)} {d : Fin n → Fin n → H}
    (hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)
    {b' : Basis (Fin m) k (PointDerivation k M)} {d' : Fin m → Fin m → M}
    (hb' : ∀ j, adjointCoact k M (b' j) = ∑ i, b' i ⊗ₜ d' i j)
    {K : Type u} [Field K] [IsAlgClosed K] [Algebra k K] {U : TwoChartTorsor M C K}
    (hU : IsSubmersive U) (D : U.Connection E)
    (s : finrank K (LinearMap.ker (U.cechBase (fun i l ↦ antipode k (d' l i)) 0)) ≤
      finrank k (LieAlgebra.center k (PointDerivation k M))) :
    finrank K (LinearMap.ker (U.cechBase (fun i l ↦ π (antipode k (d l i))) 0)) ≤
      finrank k (LieAlgebra.center k (PointDerivation k M)) := by
  obtain ⟨u₀, u₁, hu⟩ := exists_globalField hE hg
  obtain ⟨D'⟩ := D.exists_scale hu
  have := C.finiteType₀
  have := C.finiteType₁
  obtain ⟨⟨φ₀, e₀, hφ₀⟩, φ₁, e₁, hφ₁⟩ := hE
  have htop : LinearMap.range C.i₀.toLinearMap ⊔ LinearMap.range C.i₁.toLinearMap ≠ ⊤ := fun h ↦ by
    have := Submodule.Quotient.subsingleton_iff.2 h
    rw [finrank_zero_of_subsingleton] at hg
    exact zero_ne_one hg
  exact (finrank_ker_cechBase_le hb hb' hπ rfl fun l hl x ↦
    sectionValue_eq_zero_of_isSubmersive hb hb' hM hc rfl
      ((Derivation.isSimple_of_etale e₀ hφ₀).units_smul u₀)
      ((Derivation.isSimple_of_etale e₁ hφ₁).units_smul u₁) htop hU D' s rfl hl x).trans s

end TwoChartTorsor

end ClassicalLanglands.BunG
