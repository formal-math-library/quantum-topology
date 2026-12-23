/-
Torsors from a ring with operators and a family of points of the group.
-/
import Canon.Lemmas.AffineGroup.Cohomological.Localization
import Canon.Lemmas.AffineGroup.MatrixEmbedding
import Canon.Lemmas.AffineGroup.Torsor.Trivial
import Canon.Lemmas.ClassicalLanglands.BunG.Family
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.PointEmbedding

/-!
# Twisted torsors

Let operators `a γ` act on a ring `M` over the ring `B` of their invariants and let `ρ γ` be points
of the group `G = Spec H` over `B`.  The functions `F` on `G` with values in `M` with
`a γ F = F (ρ γ ·)` are a torsor over `B` if every representation of `G` has finitely many such
vectors and covectors which are dual bases.

## Main definitions

* `UnitaryBundles.twisted a ρ`: the functions.
* `UnitaryBundles.IsFramed a ρ`: the condition.
* `UnitaryBundles.IsFramed.torsor`: the torsor.

## Main results

* `UnitaryBundles.IsFramed.exists_isTorsor`: it is a torsor.
* `UnitaryBundles.IsFramed.exists_hom`: maps.
* `UnitaryBundles.IsFramed.mem_rows_iff`: the sections of the associated bundles.
-/

noncomputable section

open TensorProduct Coalgebra RightComodule HopfAlgebra

universe u

namespace UnitaryBundles

variable {k H B M : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  [CommRing M] [Algebra k M] [Algebra B M] [IsScalarTower k B M] {Γ : Type*}

variable (M) in
/-- Translation of the functions on the group by a point `g`: `m ⊗ h ↦ ∑ m g(h₁) ⊗ h₂`. -/
def translate (g : H →ₐ[k] B) : M ⊗[k] H →ₐ[B] M ⊗[k] H :=
  Algebra.TensorProduct.lift Algebra.TensorProduct.includeLeft
    ((Algebra.TensorProduct.map ((IsScalarTower.toAlgHom k B M).comp g) (AlgHom.id k H)).comp
      (Bialgebra.comulAlgHom k H)) fun _ _ => Commute.all _ _

/-- The functions on the twisted torsor. -/
def twisted (a : Γ → M →ₐ[B] M) (ρ : Γ → H →ₐ[k] B) : Subalgebra B (M ⊗[k] H) :=
  ⨅ γ, AlgHom.equalizer (Algebra.TensorProduct.map (a γ) (AlgHom.id k H)) (translate M (ρ γ))

/-- Translation of a function, as a map on the first factor of its coproduct. -/
theorem translate_tmul (g : H →ₐ[k] B) (m : M) (h : H) : translate M g (m ⊗ₜ h) =
    (LinearMap.mulLeft k m ∘ₗ ((IsScalarTower.toAlgHom k B M).comp g).toLinearMap).rTensor H
      (comul h) := by
  rw [translate, Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply]
  induction comul (R := k) h using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, mul_add, hx, hy]
  | tmul x y => simp

/-- The action of the group on the functions with values in a ring. -/
theorem cofree_coact_tmul (m : M) (h : H) : (cofree k H M).coact (m ⊗ₜ h) =
    (TensorProduct.assoc k M H H).symm (m ⊗ₜ comul h) := by
  rw [cofree, IsAlgebraCoaction.tensor_coact_tmul]
  change _ * Algebra.TensorProduct.map _ _ (comul h) = _
  induction comul (R := k) h using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, mul_add, tmul_add, hx, hy]
  | tmul x y => simp

/-- Maps of the values commute with the action. -/
theorem isEquivariant_map {M' : Type u} [CommRing M'] [Algebra k M'] (F : M →ₐ[k] M') :
    (cofree k H M).IsEquivariant (cofree k H M')
      (Algebra.TensorProduct.map F (AlgHom.id k H)).toLinearMap := by
  refine TensorProduct.ext' fun m h => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    Algebra.TensorProduct.map_tmul, AlgHom.id_apply, cofree_coact_tmul, cofree_coact_tmul]
  induction comul (R := k) h using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, tmul_add, hx, hy]
  | tmul x y => simp

/-- Translations commute with the action. -/
theorem isEquivariant_translate (g : H →ₐ[k] B) : (cofree k H M).IsEquivariant (cofree k H M)
    ((translate M g).restrictScalars k).toLinearMap := by
  refine TensorProduct.ext' fun m h => ?_
  set L := LinearMap.mulLeft k m ∘ₗ ((IsScalarTower.toAlgHom k B M).comp g).toLinearMap
  have h1 : ∀ z : H ⊗[k] H, ((translate M g).restrictScalars k).toLinearMap.rTensor H
      ((TensorProduct.assoc k M H H).symm (m ⊗ₜ z)) =
        (TensorProduct.assoc k M H H).symm (L.rTensor (H ⊗[k] H)
          (TensorProduct.assoc k H H H (comul.rTensor H z))) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, tmul_add, hx, hy]
    | tmul x y =>
      rw [TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul]
      change translate M g (m ⊗ₜ x) ⊗ₜ y = _
      rw [translate_tmul]
      induction comul (R := k) x using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, add_tmul, hx, hy]
      | tmul x y => simp [L]
  have h2 : ∀ z : H ⊗[k] H, (cofree k H M).coact (L.rTensor H z) =
      (TensorProduct.assoc k M H H).symm (L.rTensor (H ⊗[k] H) (comul.lTensor H z)) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => simp [cofree_coact_tmul]
  rw [LinearMap.comp_apply, cofree_coact_tmul, h1, Coalgebra.coassoc_apply, ← h2]
  exact congrArg _ (translate_tmul g m h).symm

variable {a : Γ → M →ₐ[B] M} {ρ : Γ → H →ₐ[k] B}

/-- The functions on the twisted torsor are those on which every operator is a translation. -/
theorem mem_twisted {x : M ⊗[k] H} : x ∈ twisted a ρ ↔
    ∀ γ, Algebra.TensorProduct.map (a γ) (AlgHom.id k H) x = translate M (ρ γ) x := by
  simp [twisted, Algebra.mem_iInf, AlgHom.mem_equalizer]

/-- Equivariant vectors give functions on the twisted torsor. -/
theorem sum_mem_twisted {n : ℕ} {c : Fin n → Fin n → H} {h : Fin n → H}
    (hh : ∀ i, comul (R := k) (h i) = ∑ l, c i l ⊗ₜ[k] h l) {s : Fin n → M}
    (hs : ∀ γ j, a γ (s j) = ∑ l, s l * algebraMap B M (ρ γ (c l j))) :
    ∑ i, s i ⊗ₜ[k] h i ∈ twisted a ρ := by
  refine mem_twisted.2 fun γ => ?_
  simp only [map_sum, Algebra.TensorProduct.map_tmul, hs, sum_tmul, translate_tmul, hh]
  rw [Finset.sum_comm]
  simp

/-- The functions on the twisted torsor are stable under the group. -/
theorem isStable_twisted : (cofree k H M).IsStable
    (Subalgebra.toSubmodule ((twisted a ρ).restrictScalars k)) := by
  intro x hx
  refine (mem_range_rTensor_iff_contract _ _).2 fun φ => mem_twisted.2 fun γ => ?_
  have h1 := rid_lTensor_rTensor
    (Algebra.TensorProduct.map ((a γ).restrictScalars k) (AlgHom.id k H)).toLinearMap φ
      ((cofree k H M).coact x)
  have h2 := rid_lTensor_rTensor ((translate M (ρ γ)).restrictScalars k).toLinearMap φ
      ((cofree k H M).coact x)
  rw [(isEquivariant_map _).apply] at h1
  rw [(isEquivariant_translate _).apply] at h2
  refine h1.symm.trans (Eq.trans ?_ h2)
  exact congrArg (fun y => TensorProduct.rid k _ (φ.lTensor _ ((cofree k H M).coact y)))
    (mem_twisted.1 hx γ)

/-- The base is the ring of invariants, and for every representation there are finitely many
equivariant vectors and covectors that are dual bases. -/
structure IsFramed (a : Γ → M →ₐ[B] M) (ρ : Γ → H →ₐ[k] B) : Prop where
  injective : Function.Injective (algebraMap B M)
  mem_range : ∀ m, (∀ γ, a γ m = m) → m ∈ Set.range (algebraMap B M)
  exists_dual : ∀ {n : ℕ} {c : Fin n → Fin n → H}, FDComod.IsComatrix (k := k) c →
    ∃ (r : ℕ) (f φ : Fin r → Fin n → M),
      (∀ γ i j, a γ (f i j) = ∑ l, f i l * algebraMap B M (ρ γ (c l j))) ∧
      (∀ γ i l, ∑ j, algebraMap B M (ρ γ (c l j)) * a γ (φ i j) = φ i l) ∧
      ∀ l j, ∑ i, f i l * φ i j = if l = j then 1 else 0

namespace IsFramed

omit [Algebra k M] [IsScalarTower k B M] in
/-- Equivariant covectors are equivariant vectors of the dual representation. -/
theorem apply_covector {n : ℕ} {c : Fin n → Fin n → H} (hc : FDComod.IsComatrix (k := k) c)
    {φ : Fin n → M} {γ : Γ} (hφ : ∀ l, ∑ j, algebraMap B M (ρ γ (c l j)) * a γ (φ j) = φ l)
    (j : Fin n) : a γ (φ j) = ∑ l, φ l * algebraMap B M (ρ γ (antipode k (c j l))) := by
  have h1 : ∀ i, ∑ l, algebraMap B M (ρ γ (antipode k (c j l))) * algebraMap B M (ρ γ (c l i)) =
      if j = i then 1 else 0 := fun i => by
    have h2 := congrArg (fun x => algebraMap B M (ρ γ x)) (hc.sum_antipode_mul j i)
    simp only [map_sum, map_mul] at h2
    rw [h2]
    split_ifs <;> simp
  calc a γ (φ j) = ∑ i, (if j = i then 1 else 0) * a γ (φ i) := by simp
    _ = ∑ i, ∑ l, algebraMap B M (ρ γ (antipode k (c j l))) *
          (algebraMap B M (ρ γ (c l i)) * a γ (φ i)) :=
        Finset.sum_congr rfl fun i _ => by simp only [← h1, Finset.sum_mul, mul_assoc]
    _ = _ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ => by rw [← Finset.mul_sum, hφ, mul_comm]

/-- The twisted functions are stable under the group, which acts freely on them, and the constants
among them are those of the base. -/
theorem isTorsorOrder (h : IsFramed a ρ) : IsTorsorOrder (twisted a ρ) where
  isStable := isStable_twisted
  mem_range x hx := h.mem_range x fun γ => by
    have h1 := congrArg (legContract (counit (R := k) (A := H))) (mem_twisted.1 hx γ)
    simpa [translate_tmul, Algebra.TensorProduct.one_def] using h1
  free y := by
    obtain ⟨W, hW, _, hst⟩ := (RightComodule.self k H).exists_finite_stable y
    obtain ⟨n, c, hc, hle⟩ := exists_comatrix_of_isStable hst
    obtain ⟨r, f, φ, hf, hφ, hd⟩ := h.exists_dual hc
    refine (Submodule.span_le (p := (Subalgebra.toSubmodule (orderShear (twisted a ρ)).range).comap
      (TensorProduct.mk k (M ⊗[k] H) H 1))).2 ?_ (hle hW)
    rintro _ ⟨⟨i, j⟩, rfl⟩
    have h1 : ∀ q, colCoord k c (φ q) i ∈ (twisted a ρ).restrictScalars k := fun q => by
      have h2 := sum_mem_twisted (c := fun i l => antipode k (c l i))
        (h := fun l => antipode k (c i l)) (fun l => ?_) fun γ => apply_covector hc (hφ γ q)
      · simpa [colCoord, Matrix.mulVec, dotProduct, groupMatrixInv, mul_comm] using h2
      · exact hc.transpose_antipode.1 l i
    have h2 : ∀ q, rowCoord k c (f q) j ∈ (twisted a ρ).restrictScalars k := fun q => by
      have h3 := sum_mem_twisted (fun l => hc.1 l j) fun γ => hf γ q
      simpa [rowCoord, Matrix.vecMul, dotProduct, groupMatrix] using h3
    refine ⟨∑ q, ⟨_, h1 q⟩ ⊗ₜ ⟨_, h2 q⟩, ?_⟩
    have h3 : ∑ q, Matrix.vecMulVec (φ q) (f q) = 1 := by
      ext i j
      simp [Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.one_apply, mul_comm (φ _ _), hd,
        eq_comm]
    change orderShear (twisted a ρ) _ = 1 ⊗ₜ c i j
    simp only [map_sum, orderShear_tmul, cofree_coact_rowCoord hc, Finset.mul_sum,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    rw [Finset.sum_comm]
    simp only [← sum_tmul, sum_colCoord_mul_rowCoord hc h3, ite_tmul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]

variable {μ : H →ₗ[k] k}

/-- **The twisted functions are a torsor.** -/
theorem exists_isTorsor (h : IsFramed a ρ) (hμ : IsNormalizedIntegral μ) :
    ∃ (Q : RightComodule k H (twisted a ρ)) (hQ : Q.IsAlgebraCoaction), hQ.IsTorsor B ∧
      Q.IsEquivariant ((isAlgebraCoaction_trivialAlgebra (k := k) (H := H) (A := M)).tensor
        (isAlgebraCoaction_regular k H)) ((twisted a ρ).val.restrictScalars k).toLinearMap :=
  have := (faithfulSMul_iff_algebraMap_injective B M).2 h.injective
  ⟨h.isTorsorOrder.action, h.isTorsorOrder.isAlgebraCoaction_action,
    h.isTorsorOrder.isTorsor_action hμ, LinearMap.ext h.isTorsorOrder.map_action_coact⟩

/-- The twisted torsor. -/
def torsor (h : IsFramed a ρ) (hμ : IsNormalizedIntegral μ) : AffineTorsor k H B where
  A := twisted a ρ
  coaction := (h.exists_isTorsor hμ).choose
  isAlgebraCoaction := (h.exists_isTorsor hμ).choose_spec.choose
  isTorsor := (h.exists_isTorsor hμ).choose_spec.choose_spec.1

/-- A function on the torsor as a function on the group with values in `M`. -/
def value (h : IsFramed a ρ) (hμ : IsNormalizedIntegral μ) : h.torsor hμ →ₐ[B] M ⊗[k] H :=
  (twisted a ρ).val

/-- The action on the torsor is the one on the functions. -/
theorem rTensor_value_coact (h : IsFramed a ρ) (hμ : IsNormalizedIntegral μ) (x : h.torsor hμ) :
    ((h.value hμ).restrictScalars k).toLinearMap.rTensor H ((h.torsor hμ).coaction.coact x) =
      (cofree k H M).coact (h.value hμ x) :=
  (h.exists_isTorsor hμ).choose_spec.choose_spec.2.apply x

/-- Tensors over the torsor are determined by their values. -/
theorem injective_rTensor_value (h : IsFramed a ρ) (hμ : IsNormalizedIntegral μ) :
    Function.Injective (((h.value hμ).restrictScalars k).toLinearMap.rTensor H) :=
  Module.Flat.rTensor_preserves_injective_linearMap _ Subtype.val_injective

variable {B' M' : Type u} [CommRing B'] [Algebra k B'] [CommRing M'] [Algebra k M'] [Algebra B' M']
  [IsScalarTower k B' M'] {a' : Γ → M' →ₐ[B'] M'} {ρ' : Γ → H →ₐ[k] B'}

/-- Maps of the rings that commute with the operators give maps of the torsors. -/
theorem exists_hom (h : IsFramed a ρ) (h' : IsFramed a' ρ') (hμ : IsNormalizedIntegral μ)
    {ψ : B →ₐ[k] B'} {F : M →ₐ[k] M'} (hF : ∀ b, F (algebraMap B M b) = algebraMap B' M' (ψ b))
    (ha : ∀ γ m, F (a γ m) = a' γ (F m)) (hρ : ∀ γ, ψ.comp (ρ γ) = ρ' γ) :
    ∃ f : AffineTorsor.Hom ψ (h.torsor hμ) (h'.torsor hμ), ∀ x, h'.value hμ (f.toAlgHom x) =
      Algebra.TensorProduct.map F (AlgHom.id k H) (h.value hμ x) := by
  have h1 : ∀ (γ : Γ) (x : M ⊗[k] H), Algebra.TensorProduct.map F (AlgHom.id k H)
      (translate M (ρ γ) x) = translate M' (ρ' γ) (Algebra.TensorProduct.map F (AlgHom.id k H) x) :=
    fun γ x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul m y =>
      rw [translate_tmul, Algebra.TensorProduct.map_tmul, translate_tmul, AlgHom.id_apply]
      induction comul (R := k) y using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul x y => simp [hF, ← hρ]
  have h2 : ∀ (γ : Γ) (x : M ⊗[k] H), Algebra.TensorProduct.map F (AlgHom.id k H)
      (Algebra.TensorProduct.map (a γ) (AlgHom.id k H) x) =
        Algebra.TensorProduct.map (a' γ) (AlgHom.id k H)
          (Algebra.TensorProduct.map F (AlgHom.id k H) x) := fun γ x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul m y => simp [ha]
  let f : twisted a ρ →ₐ[k] twisted a' ρ' :=
    { toFun x := ⟨Algebra.TensorProduct.map F (AlgHom.id k H) x,
        mem_twisted.2 fun γ => by rw [← h2, ← h1, mem_twisted.1 x.2 γ]⟩
      map_one' := Subtype.ext (map_one _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' x y := Subtype.ext (map_add _ _ _)
      map_mul' x y := Subtype.ext (map_mul _ _ _)
      commutes' r := Subtype.ext (AlgHom.commutes _ r) }
  refine ⟨⟨f, LinearMap.ext fun x => h'.injective_rTensor_value hμ ?_, fun b => Subtype.ext ?_⟩,
    fun x => rfl⟩
  · refine (LinearMap.rTensor_comp_apply ..).symm.trans ((LinearMap.rTensor_comp_apply H
      (Algebra.TensorProduct.map F (AlgHom.id k H)).toLinearMap
        ((h.value hμ).restrictScalars k).toLinearMap _).trans ?_)
    rw [h.rTensor_value_coact hμ, (isEquivariant_map F).apply]
    exact (h'.rTensor_value_coact hμ (f x)).symm
  · exact congrArg (· ⊗ₜ[k] (1 : H)) (hF b)

/-- **The sections of the associated bundles** are the equivariant vectors. -/
theorem mem_rows_iff (h : IsFramed a ρ) (hμ : IsNormalizedIntegral μ) {n : ℕ}
    {c : Fin n → Fin n → H} (hc : FDComod.IsComatrix (k := k) c) (v : Fin n → h.torsor hμ) :
    v ∈ (h.torsor hμ).rows c ↔ ∃ s : Fin n → M,
      (∀ γ j, a γ (s j) = ∑ l, s l * algebraMap B M (ρ γ (c l j))) ∧
        ∀ j, h.value hμ (v j) = ∑ i, s i ⊗ₜ c i j := by
  have hv : ∀ v : Fin n → h.torsor hμ, v ∈ (h.torsor hμ).rows c ↔
      ∀ j, (cofree k H M).coact (h.value hμ (v j)) = ∑ i, h.value hμ (v i) ⊗ₜ c i j := fun v => by
    refine (IsAlgebraCoaction.mem_equivariantRows _ _).trans (forall_congr' fun j => ?_)
    rw [← (h.injective_rTensor_value hμ).eq_iff, h.rTensor_value_coact hμ]
    simp
  refine (hv v).trans ⟨fun h1 => ?_, fun ⟨s, _, hs⟩ j => ?_⟩
  · have h2 : ∀ x : M ⊗[k] H, (legContract (counit (R := k) (A := H))).rTensor H
        ((cofree k H M).coact x) = x := fun x => by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul m y =>
        have h3 : ∀ z : H ⊗[k] H, (legContract (counit (R := k) (A := H))).rTensor H
            ((TensorProduct.assoc k M H H).symm (m ⊗ₜ z)) =
              m ⊗ₜ TensorProduct.lid k H ((counit (R := k) (A := H)).rTensor H z) := fun z => by
          induction z using TensorProduct.induction_on with
          | zero => simp
          | add x y hx hy => simp only [map_add, tmul_add, hx, hy]
          | tmul x y => simp [smul_tmul']
        rw [cofree_coact_tmul, h3, rTensor_counit_comul, TensorProduct.lid_tmul, one_smul]
    have h3 : ∀ j, h.value hμ (v j) =
        ∑ i, legContract (counit (R := k) (A := H)) (h.value hμ (v i)) ⊗ₜ c i j := fun j => by
      rw [← h2 (h.value hμ (v j)), h1 j]
      simp
    refine ⟨_, fun γ j => ?_, h3⟩
    have h4 := congrArg (legContract (counit (R := k) (A := H))) (mem_twisted.1 (v j).2 γ)
    rw [show ((v j).1 : M ⊗[k] H) = _ from h3 j] at h4
    simpa [translate_tmul, hc.1, hc.2] using h4
  · simp only [hs, map_sum, cofree_coact_tmul, hc.1, tmul_sum, sum_tmul]
    rw [Finset.sum_comm]
    simp

end IsFramed

end UnitaryBundles
