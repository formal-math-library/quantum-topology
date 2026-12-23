/-
The action of the adjoint bundle of a torsor on an associated bundle.
-/
import Canon.Lemmas.AffineGroup.TorsorLifting.AdjointRows
import Canon.Lemmas.ClassicalLanglands.BunG.Family

/-!
# The action of the adjoint bundle

For a torsor `P` under `G = Spec H` and a comatrix `c` a section `∑ a l • e l` of the adjoint bundle
acts on the rows of `c` by `v ↦ (j ↦ ∑ v i * a l * (e l) (c i j))`.

## Main definitions and results

* `HopfAlgebra.adjointCoeff`: the comatrix of the adjoint bundle.
* `HopfAlgebra.AffineTorsor.adjointAction`: the action.
* `HopfAlgebra.AffineTorsor.injective_adjointAction`: it is faithful if the coefficients generate
  the functions on the group.
-/

noncomputable section

open Coalgebra TensorProduct WithConv

universe u

namespace HopfAlgebra

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {n : ℕ} {c : Fin n → Fin n → H}

/-- The antipode of a commutative Hopf algebra is an involution. -/
theorem antipode_antipode_of_comm (a : H) : antipode k (antipode k a) = a :=
  congrArg (fun f : WithConv (H →ₐ[k] H) ↦ f.ofConv a) (inv_inv (toConv (AlgHom.id k H)))

/-- Conjugation of the coefficients of a representation. -/
theorem conjugationAlgHom_coeff (hc : FDComod.IsComatrix (k := k) c) (i j : Fin n) :
    conjugationAlgHom k H (c i j) =
      ∑ s, ∑ t, c s t ⊗ₜ[k] (c i s * antipode k (c t j)) := by
  have h : conjugationAlgHom k H (c i j) =
      (toConv (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H) *
        toConv (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] H) *
          toConv ((Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H).comp
            (antipodeAlgHom k H))).ofConv (c i j) := by
    unfold conjugationAlgHom
    simp only [Units.val_mul, Points.val_ofAlgHom]
    rfl
  rw [h, AlgHom.convMul_apply, hc.1, map_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Algebra.TensorProduct.lift_tmul, AlgHom.convMul_apply, hc.1, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp

variable [Algebra.FiniteType k H] {d : ℕ} (e : Module.Basis (Fin d) k (adjointComodule k H))

/-- The comatrix of the adjoint bundle: that of the contragredient of the adjoint representation. -/
abbrev adjointCoeff (i l : Fin d) : H :=
  antipode k (FDComod.coeff (adjointComodule k H) e l i)

/-- The derivatives of the coefficients of a representation under the adjoint representation. -/
theorem sum_toForm_smul_coeff (hc : FDComod.IsComatrix (k := k) c) (m : Fin d) (i j : Fin n) :
    ∑ l, PointDerivation.toForm k H (e l) (c i j) • FDComod.coeff (adjointComodule k H) e l m =
      ∑ s, ∑ t, PointDerivation.toForm k H (e m) (c s t) • (c i s * antipode k (c t j)) := by
  let ξ (l : Fin d) : PointDerivation k H := e l
  have h : evalTensor k H H (∑ l, ξ l ⊗ₜ[k] FDComod.coeff (adjointComodule k H) e l m) (c i j) =
      conjugatedForm (e m) (c i j) :=
    (congrArg (fun z ↦ evalTensor k H H z (c i j))
      (FDComod.coact_basis (adjointComodule k H) e m).symm).trans
        (LinearMap.congr_fun (evalTensor_adjointCoact (e m)) (c i j))
  rw [map_sum, LinearMap.sum_apply] at h
  refine h.trans ((conjugatedForm_apply _ _).trans ?_)
  simp [conjugationAlgHom_coeff hc]

/-- The derivatives of the coefficients are equivariant. -/
theorem sum_toForm_smul_adjointCoeff (hc : FDComod.IsComatrix (k := k) c) (m : Fin d)
    (s j : Fin n) :
    ∑ i, ∑ l, PointDerivation.toForm k H (e l) (c i j) • (adjointCoeff e m l * c s i) =
      ∑ t, PointDerivation.toForm k H (e m) (c s t) • c t j := by
  have h (i : Fin n) : ∑ l, PointDerivation.toForm k H (e l) (c i j) • adjointCoeff e m l =
      ∑ s, ∑ t, PointDerivation.toForm k H (e m) (c s t) • (antipode k (c i s) * c t j) := by
    have h := congrArg (antipodeAlgHom k H) (sum_toForm_smul_coeff e hc m i j)
    simpa [antipode_mul_distrib, antipode_antipode_of_comm] using h
  simp only [← smul_mul_assoc, ← Finset.sum_mul, h]
  simp only [Finset.sum_mul, smul_mul_assoc]
  have hy (y t : Fin n) : ∑ x, antipode k (c x y) * c t j * c s x = if s = y then c t j else 0 := by
    have h := congrArg (· * c t j) (hc.sum_mul_antipode s y)
    rw [Finset.sum_mul, ite_mul, one_mul, zero_mul] at h
    exact h ▸ Finset.sum_congr rfl fun x _ ↦ by ring
  rw [Finset.sum_comm, Finset.sum_eq_single s, Finset.sum_comm]
  · simp only [← Finset.smul_sum, hy, if_true]
  · intro y _ hys
    rw [Finset.sum_comm]
    simp only [← Finset.smul_sum, hy, if_neg hys.symm, smul_zero, Finset.sum_const_zero]
  · simp

namespace AffineTorsor

variable {B : Type u} [CommRing B] [Algebra k B] (P : AffineTorsor k H B)

/-- The action of the adjoint bundle on an associated bundle. -/
def adjointAction (hc : FDComod.IsComatrix (k := k) c) :
    P.rows (adjointCoeff e) →ₗ[B] P.rows c →ₗ[B] P.rows c :=
  LinearMap.mk₂ B (fun a v ↦ ⟨fun j ↦ ∑ i, ∑ l, PointDerivation.toForm k H (e l) (c i j) •
    ((a : Fin d → P) l * (v : Fin n → P) i), by
      refine (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).2 fun j ↦ ?_
      have ha := (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).1 a.2
      have hv := (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).1 v.2
      have h (m : Fin d) (s : Fin n) := congrArg
        (fun z ↦ ((a : Fin d → P) m * (v : Fin n → P) s) ⊗ₜ[k] z)
        (sum_toForm_smul_adjointCoeff e hc m s j)
      simp only [map_sum, map_smul, P.isAlgebraCoaction.coact_mul, ha, hv, Finset.sum_mul_sum,
        Algebra.TensorProduct.tmul_mul_tmul, Finset.smul_sum, sum_tmul, tmul_sum, ← smul_tmul',
        tmul_smul] at h ⊢
      rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm, Finset.sum_comm]
      refine (Finset.sum_congr rfl fun m _ ↦ (Finset.sum_congr rfl fun i _ ↦
        Finset.sum_comm).trans (Finset.sum_comm.trans (Finset.sum_congr rfl fun s _ ↦ h m s))).trans
          ((Finset.sum_congr rfl fun m _ ↦ Finset.sum_comm).trans (Finset.sum_comm.trans
            (Finset.sum_congr rfl fun t _ ↦ Finset.sum_comm)))⟩)
    (fun a a' v ↦ Subtype.ext (funext fun j ↦ by
      simp [add_mul, Finset.sum_add_distrib]))
    (fun b a v ↦ Subtype.ext (funext fun j ↦ by
      simp [Finset.smul_sum, smul_comm b]))
    (fun a v v' ↦ Subtype.ext (funext fun j ↦ by
      simp [mul_add, Finset.sum_add_distrib]))
    fun b a v ↦ Subtype.ext (funext fun j ↦ by
      simp [Finset.smul_sum, smul_comm b])

/-- The coordinates of the action. -/
theorem adjointAction_apply (hc : FDComod.IsComatrix (k := k) c) (a : P.rows (adjointCoeff e))
    (v : P.rows c) (j : Fin n) : (P.adjointAction e hc a v : Fin n → P) j =
      ∑ i, ∑ l, PointDerivation.toForm k H (e l) (c i j) •
        ((a : Fin d → P) l * (v : Fin n → P) i) :=
  rfl

/-- Maps of torsors keep the action. -/
theorem Hom.mapRows_adjointAction {B' : Type u} [CommRing B'] [Algebra k B'] {φ : B →ₐ[k] B'}
    {P : AffineTorsor k H B} {P' : AffineTorsor k H B'} (f : Hom φ P P')
    (hc : FDComod.IsComatrix (k := k) c) (a : P.rows (adjointCoeff e)) (v : P.rows c) :
    f.mapRows (P.adjointAction e hc a v) = P'.adjointAction e hc (f.mapRows a) (f.mapRows v) :=
  Subtype.ext (funext fun j ↦ by simp [mapRows, adjointAction_apply])

omit [Algebra.FiniteType k H] in
/-- The sections of an associated bundle span all rows over the torsor. -/
theorem span_rows (hc : FDComod.IsComatrix (k := k) c) :
    Submodule.span P (P.rows c : Set (Fin n → P)) = ⊤ := by
  refine eq_top_iff.2 fun w _ ↦ ?_
  obtain ⟨z, rfl⟩ := (P.isTorsor.bijective_rowsMap hc).2 w
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact zero_mem _
  | add x y hx hy => rw [map_add]; exact add_mem (hx trivial) (hy trivial)
  | tmul b v =>
    rw [RightComodule.IsAlgebraCoaction.IsTorsor.rowsMap_tmul]
    exact Submodule.smul_mem _ b (Submodule.subset_span v.2)

omit [Algebra.FiniteType k H] in
/-- The values of the sections at a point of the torsor span all rows. -/
theorem span_range_comp (hc : FDComod.IsComatrix (k := k) c) {K : Type*} [CommRing K]
    (p : P →+* K) : Submodule.span K (Set.range fun v : P.rows c ↦ p ∘ (v : Fin n → P)) = ⊤ := by
  have h (w : Fin n → P) :
      p ∘ w ∈ Submodule.span K (Set.range fun v : P.rows c ↦ p ∘ (v : Fin n → P)) := by
    have hw : w ∈ Submodule.span P (P.rows c : Set (Fin n → P)) :=
      P.span_rows hc ▸ Submodule.mem_top
    induction hw using Submodule.span_induction with
    | mem w hw => exact Submodule.subset_span ⟨⟨w, hw⟩, rfl⟩
    | zero => exact (funext fun _ ↦ map_zero p : p ∘ (0 : Fin n → P) = 0) ▸ zero_mem _
    | add x y _ _ hx hy =>
      exact (funext fun _ ↦ map_add p _ _ : p ∘ (x + y) = p ∘ x + p ∘ y) ▸ add_mem hx hy
    | smul b x _ hx =>
      exact (funext fun _ ↦ map_mul p _ _ : p ∘ (b • x) = p b • (p ∘ x)) ▸ Submodule.smul_mem _ _ hx
  rw [eq_top_iff, ← (Pi.basisFun K (Fin n)).span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  have hi : p ∘ Pi.single i 1 = Pi.basisFun K (Fin n) i := by
    ext j
    simp [Pi.single_apply, apply_ite p]
  exact hi ▸ h _

/-- **The action is faithful** if the coefficients generate the functions on the group. -/
theorem injective_adjointAction (hc : FDComod.IsComatrix (k := k) c)
    (h : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤) :
    Function.Injective (P.adjointAction e hc) := by
  refine (injective_iff_map_eq_zero _).2 fun a ha ↦ Subtype.ext ?_
  refine RightComodule.formOfRow_injective e ((LinearMap.ext fun f ↦ ?_).trans (map_zero _).symm)
  have hδ := RightComodule.isPointedDerivation_formOfRow e (a : Fin d → P)
  have hf : f ∈ Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) :=
    h ▸ Algebra.mem_top
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨⟨i, j⟩, rfl⟩ := hf
    have h (w : Fin n → P) :
        ∑ i, RightComodule.formOfRow e (a : Fin d → P) (c i j) * w i = 0 := by
      have hw : w ∈ Submodule.span P (P.rows c : Set (Fin n → P)) :=
        P.span_rows hc ▸ Submodule.mem_top
      induction hw using Submodule.span_induction with
      | mem w hw =>
        have h := congrFun (congrArg Subtype.val (LinearMap.congr_fun ha (⟨w, hw⟩ : P.rows c))) j
        rw [adjointAction_apply] at h
        refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans h
        refine (congrArg (· * w i) (RightComodule.formOfRow_apply e _ _)).trans ?_
        simp only [Finset.sum_mul, smul_mul_assoc]
        rfl
      | zero => simp
      | add x y _ _ hx hy => simp [mul_add, Finset.sum_add_distrib, hx, hy]
      | smul b x _ hx =>
        simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ b, ← Finset.mul_sum, hx, mul_zero]
    simpa [Pi.single_apply] using h (Pi.single i 1)
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, hδ.map_one, smul_zero, LinearMap.zero_apply]
  | add x y _ _ hx hy => rw [map_add, hx, hy, LinearMap.zero_apply, LinearMap.zero_apply,
      LinearMap.zero_apply, add_zero]
  | mul x y _ _ hx hy => rw [hδ, hx, hy]; simp

end AffineTorsor

end HopfAlgebra
