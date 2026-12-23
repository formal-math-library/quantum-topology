/-
Nilpotent sections of the adjoint bundle of a torsor.
-/
import Canon.Lemmas.LanglandsStatement.LocalSystems.GenericallySimple.LieDeformation
import Canon.Lemmas.LanglandsStatement.LocalSystems.VeryStable.Basic

/-!
# Nilpotent sections of the adjoint bundle

A nilpotent section of the adjoint bundle of a torsor acts on the associated bundles by nilpotent
operators. So its values in the Lie algebra are nilpotent, and a section with central values is
nilpotent only if it is zero, when the group is reductive.

## Main results

* `HopfAlgebra.AffineTorsor.IsNilpotentRow.mapRows`: maps of torsors keep nilpotent sections.
* `HopfAlgebra.AffineTorsor.IsNilpotentRow.isNilpotent_adjointAction`: the operators are nilpotent.
* `HopfAlgebra.AffineTorsor.IsNilpotentRow.isNilpotent_ad_liePart`: so are the values.
* `HopfAlgebra.AffineTorsor.IsNilpotentRow.eq_zero_of_liePart_eq_zero`: central sections.
-/

noncomputable section

open LieAlgebra (IsCentralSplitting)
open Module TensorProduct

universe u

namespace HopfAlgebra.AffineTorsor

variable {k H B B' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B'] {n : ℕ}
  {b : Basis (Fin n) k (PointDerivation k H)}

namespace IsNilpotentRow

/-- **Maps of torsors keep nilpotent sections** of the adjoint bundle. -/
theorem mapRows {d : Fin n → Fin n → H} {hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j}
    {P : AffineTorsor k H B} {P' : AffineTorsor k H B'} {φ : B →ₐ[k] B'}
    {v : P.rows fun i l ↦ antipode k (d l i)} (hv : P.IsNilpotentRow hb v) (g : Hom φ P P') :
    P'.IsNilpotentRow hb (g.mapRows v) := fun a ↦ by
  let D : P'.A →ₗ[k] P'.A := (P'.rowDerivation hb (g.mapRows v)).toLinearMap
  have hD (N : ℕ) (a : P'.A) : (P'.rowDerivation hb (g.mapRows v))^[N] a = (D ^ N) a :=
    (Module.End.pow_apply D N a).symm
  simp only [hD]
  induction a using g.induction_on with
  | zero => exact ⟨0, rfl⟩
  | add x y hx hy =>
    obtain ⟨m, hm⟩ := hx
    obtain ⟨l, hl⟩ := hy
    refine ⟨m + l, ?_⟩
    rw [map_add, pow_add, End.mul_apply _ _ y, hl, map_zero, add_zero, ← pow_add, add_comm, pow_add,
      End.mul_apply, hm, map_zero]
  | mul r a =>
    obtain ⟨N, hN⟩ := hv a
    refine ⟨N, ?_⟩
    have h1 (N : ℕ) : (D ^ N) (algebraMap B' P'.A r * g.toAlgHom a) =
        algebraMap B' P'.A r * g.toAlgHom ((P.rowDerivation hb v)^[N] a) := by
      induction N with
      | zero => rfl
      | succ N ih =>
        rw [pow_succ', End.mul_apply, ih, Function.iterate_succ_apply', g.apply_rowDerivation]
        change P'.rowDerivation hb (g.mapRows v) _ = _
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul,
          show P'.rowDerivation hb _ (algebraMap _ _ r) = 0 from
            AffineTorsor.formDerivation_algebraMap _ r, mul_zero, add_zero]
    rw [h1, hN, map_zero, mul_zero]

variable {F : Type u} [Field F] [Algebra k F] {Q : AffineTorsor k H F} (p : Q.A →ₐ[F] F)
  {hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ FDComod.coeff (adjointComodule k H) b i j}
  {v : Q.rows (adjointCoeff b)} (hv : Q.IsNilpotentRow hb v)

include hv

/-- **Nilpotent sections act by nilpotent operators** on the associated bundles. -/
theorem isNilpotent_adjointAction {m : ℕ} {c : Fin m → Fin m → H}
    (hc : FDComod.IsComatrix (k := k) c) : IsNilpotent (Q.adjointAction b hc v) := by
  have : Module.Finite F (Q.rows c) := Q.isTorsor.finite_equivariantRows hc
  refine Module.End.isNilpotent_iff_of_finite.2 fun w ↦ ?_
  have h (N : ℕ) (j : Fin m) : (Q.rowDerivation hb v)^[N] ((w : Fin m → Q) j) =
      (((Q.adjointAction b hc v) ^ N) w : Fin m → Q) j := by
    induction N with
    | zero => rfl
    | succ N ih =>
      rw [Function.iterate_succ_apply', ih, Q.rowDerivation_apply_row hb hc, pow_succ',
        End.mul_apply]
  choose N hN using fun j ↦ hv ((w : Fin m → Q) j)
  refine ⟨∑ j, N j, Subtype.ext (funext fun j ↦ ?_)⟩
  rw [← h, ← Finset.sum_erase_add _ _ (Finset.mem_univ j), Function.iterate_add_apply, hN]
  exact Function.iterate_fixed (map_zero _) _

variable {S : Type u} [LieRing S] [LieAlgebra k S] {π : PointDerivation k H →ₗ⁅k⁆ S}
  {ι : S →ₗ[k] PointDerivation k H} {κ : Type*} [Fintype κ] {χ : κ → Dual k (PointDerivation k H)}
  (hπ : IsCentralSplitting π ι χ)

include hπ

/-- **The values of nilpotent sections** are nilpotent elements of the Lie algebra. -/
theorem isNilpotent_ad_liePart : IsNilpotent (LieAlgebra.ad F (F ⊗[k] S) (Q.liePart p b π v)) := by
  let A := Q.adjointAction b
    (FDComod.isComatrix_coeff (adjointComodule k H) b).transpose_antipode v
  obtain ⟨N, hN⟩ : IsNilpotent A := hv.isNilpotent_adjointAction _
  have h (N : ℕ) (w : Q.rows (adjointCoeff b)) : Q.liePart p b π ((A ^ N) w) =
      ((-LieAlgebra.ad F (F ⊗[k] S) (Q.liePart p b π v)) ^ N) (Q.liePart p b π w) := by
    induction N with
    | zero => rfl
    | succ N ih =>
      rw [pow_succ', End.mul_apply, pow_succ', End.mul_apply, ← ih]
      exact Q.liePart_adjointAction p b (π := π) v _
  refine isNilpotent_neg_iff.1 ⟨N, LinearMap.ext fun s ↦ ?_⟩
  have h1 := h N (Q.lieSection p b ι s)
  rw [hN, Q.liePart_lieSection p b hπ, LinearMap.zero_apply, map_zero] at h1
  exact h1.symm

variable [CharZero k] [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)]

/-- **Nilpotent sections with central values** are zero. -/
theorem eq_zero_of_liePart_eq_zero (hH : IsReductive k H) (h : Q.liePart p b π v = 0) : v = 0 := by
  let x (l : Fin n) : F := p ((v : Fin n → Q) l)
  let ξ (θ : Dual k F) : PointDerivation k H := ∑ l, θ (x l) • b l
  have hξ (θ) : ξ θ ∈ LieAlgebra.center k (PointDerivation k H) := by
    have h1 : π (ξ θ) = 0 := by
      have h2 := congrArg (fun t ↦ TensorProduct.lid k S (θ.rTensor S t))
        ((Q.liePart_apply p b v).symm.trans h)
      simpa [ξ, x] using h2
    refine (LieModule.mem_maxTrivSubmodule k _ _ _).2 fun y ↦ hπ.nondegenerate.1 _ fun z ↦ ?_
    simp [← hπ.killingForm_apply, LieHom.map_lie, h1, hπ.functional_lie]
  have h0 (θ) : ξ θ = 0 := hH.eq_zero_of_forall_simple fun Z hZ ↦ by
    let e := finBasis k Z
    have hc := FDComod.isComatrix_coeff Z e
    let m (i j) : F := ∑ l, PointDerivation.toForm k H (b l) (FDComod.coeff Z e i j) • x l
    have hm (θ : Dual k F) (i j) : θ (m i j) = e.repr (FDComod.lieAction Z (ξ θ) (e j)) i := by
      have h1 : FDComod.lieAction Z (ξ θ) (e j) =
          ∑ i, PointDerivation.toForm k H (ξ θ) (FDComod.coeff Z e i j) • e i :=
        FDComod.act_basis _ Z e j
      rw [h1]
      simp [m, ξ, Finsupp.single_apply, mul_comm]
    let i₀ : Fin (finrank k Z) := ⟨0, Nat.pos_of_ne_zero (FDComod.finrank_ne_zero_of_simple Z)⟩
    have hm' (i j) : m i j = if j = i then m i₀ i₀ else 0 := by
      refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff k _).1 fun θ ↦ ?_)
      obtain ⟨a, ha⟩ := hH.exists_lieAction_eq_smul_of_mem_center (hξ θ) Z
      split_ifs with hij <;> simp [hm, ha, hij]
    have hp (N : ℕ) (w : Q.rows (FDComod.coeff Z e)) (j : Fin (finrank k Z)) :
        p ((((Q.adjointAction b hc v) ^ N) w : Fin (finrank k Z) → Q) j) =
          m i₀ i₀ ^ N * p ((w : Fin (finrank k Z) → Q) j) := by
      induction N with
      | zero => simp
      | succ N ih =>
        have h1 (w : Q.rows (FDComod.coeff Z e)) :
            p ((Q.adjointAction b hc v w : Fin (finrank k Z) → Q) j) =
              ∑ i, m i j * p ((w : Fin (finrank k Z) → Q) i) := by
          refine (congrArg p (Q.adjointAction_apply b hc v w j)).trans ?_
          simp only [map_sum, m, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
          rw [p.map_smul_of_tower, map_mul, smul_mul_assoc]
          rfl
        rw [pow_succ', End.mul_apply, h1, pow_succ', mul_assoc, ← ih]
        simp [hm' _ j]
    obtain ⟨N, hN⟩ := hv.isNilpotent_adjointAction hc
    obtain ⟨w, hw⟩ := (Q.bijective_comp p hc).2 (Pi.single i₀ 1)
    have h1 := hp N w i₀
    rw [hN, show p ((w : Fin (finrank k Z) → Q) i₀) = 1 by
      simpa using congrFun hw i₀] at h1
    have h2 : m i₀ i₀ = 0 := IsReduced.eq_zero _ ⟨N, by simpa using h1.symm⟩
    refine e.ext fun j ↦ e.repr.injective (Finsupp.ext fun i ↦ ?_)
    rw [← hm, hm', h2, ite_self, map_zero]
    simp
  have hx : x = 0 := funext fun l ↦ (Module.forall_dual_apply_eq_zero_iff k (x l)).1 fun θ ↦ by
    have h1 := congrArg (fun t ↦ b.repr t l) (h0 θ)
    simpa [ξ, Finsupp.single_apply] using h1
  have hc := (FDComod.isComatrix_coeff (adjointComodule k H) b).transpose_antipode
  exact (Q.bijective_comp p hc).1 (hx.trans (map_zero _).symm)

end IsNilpotentRow

end HopfAlgebra.AffineTorsor
