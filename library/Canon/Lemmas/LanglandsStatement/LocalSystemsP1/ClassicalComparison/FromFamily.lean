/-
The connection of a family of torsors over the classical points.
-/
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ClassicalComparison.ThickeningRetraction
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ClassicalComparison.ToFamily

/-!
# The connection of a family

A family gives a torsor on the chart at the chart point `τ`. Its two maps to the first thickening,
along the inclusion and along the displaced coordinate, differ by a first order term, which is
an equivariant derivation: the connection. All maps out of `τ` then differ by its Taylor series:
a displacement of order `n + 2` embeds in one of order `n + 1` followed by one of first order,
with a linear retraction as `n + 1` is invertible. Maps of families give horizontal maps.

## Main definitions

* `LanglandsStatement.ProjectiveLine.TorsorFamily.chartConnection`
* `LanglandsStatement.ProjectiveLine.TorsorFamily.fromFamily`

## Main results

* `LanglandsStatement.ProjectiveLine.TorsorFamily.map_eq_taylor`
-/

noncomputable section

open CategoryTheory DerivedGeometry DerivedGeometry.DeRhamLine DerivedGeometry.DeRhamLine.LinePoint
open HopfAlgebra RightComodule
open scoped TensorProduct

universe u

namespace LanglandsStatement.ProjectiveLine

section Values

variable {k : Type u} [CommRing k] {R : Type u} [CommRing R] [Algebra k R]

/-- A linear map linear over two algebra maps stays so on the values. -/
theorem lTensor_map_mul {A B C : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    [CommRing C] [Algebra k C] {i : A →ₐ[k] B} {j : A →ₐ[k] C} {φ : B →ₗ[k] C}
    (h : ∀ a b, φ (i a * b) = j a * φ b) (x : R ⊗[k] A) (y : R ⊗[k] B) :
    φ.lTensor R (Algebra.TensorProduct.map (AlgHom.id k R) i x * y) =
      Algebra.TensorProduct.map (AlgHom.id k R) j x * φ.lTensor R y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, add_mul, hx, hx']
  | tmul r a =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, mul_add, hy, hy']
    | tmul r' b => simp [h]

variable {z : LinePoint k}

/-- The coefficient of `e ^ i` on the values at a thickening. -/
def valuesCoeff (R : Type u) [CommRing R] [Algebra k R] (z : LinePoint k) (m i : ℕ) :
    R ⊗[k] (z.thickening m).alg →ₗ[k] R ⊗[k] z.alg :=
  ((Thickening.coeff k z.alg m i).restrictScalars k :
    (z.thickening m).alg →ₗ[k] z.alg).lTensor R

/-- The displacement of a thickening, in the values. -/
def valuesEps (R : Type u) [CommRing R] [Algebra k R] (z : LinePoint k) (m : ℕ) :
    R ⊗[k] (z.thickening m).alg :=
  1 ⊗ₜ Thickening.eps k z.alg m

/-- The coefficients are linear over the values at the point. -/
theorem valuesCoeff_mul (m i : ℕ) (x : R ⊗[k] z.alg) (c : R ⊗[k] (z.thickening m).alg) :
    valuesCoeff R z m i (valuesMap R (toThickening z m) x * c) = x * valuesCoeff R z m i c := by
  have h := lTensor_map_mul (R := R) (i := (toThickening z m).toAlgHom) (j := AlgHom.id k z.alg)
    (φ := ((Thickening.coeff k z.alg m i).restrictScalars k :
      (z.thickening m).alg →ₗ[k] z.alg))
    (fun a b ↦ by
      exact ((congrArg (Thickening.coeff k z.alg m i)
        (Algebra.smul_def a (show Thickening k z.alg m from b)).symm).trans
        (map_smul _ _ _)).trans (smul_eq_mul _ _)) x c
  rw [Algebra.TensorProduct.map_id] at h
  exact h

/-- The values at the first thickening are the dual numbers. -/
theorem values_thickening_two (c : R ⊗[k] (z.thickening 2).alg) :
    valuesMap R (toThickening z 2) (valuesCoeff R z 2 0 c) +
      valuesMap R (toThickening z 2) (valuesCoeff R z 2 1 c) * valuesEps R z 2 = c := by
  induction c using TensorProduct.induction_on with
  | zero => simp
  | add c d hc hd => simp only [map_add, add_mul]; rw [add_add_add_comm, hc, hd]
  | tmul r b =>
    have hb : algebraMap z.alg (Thickening k z.alg 2) (Thickening.coeff k z.alg 2 0 b) +
        algebraMap z.alg (Thickening k z.alg 2) (Thickening.coeff k z.alg 2 1 b) *
          Thickening.eps k z.alg 2 = b := by
      simpa [Finset.sum_range_succ] using Thickening.sum_coeff (k := k) (m := 2) b
    have h : ∀ {B : Type u} [CommRing B] [Algebra k B] (x y e : B),
        r ⊗ₜ[k] x + r ⊗ₜ[k] y * ((1 : R) ⊗ₜ[k] e) = r ⊗ₜ[k] (x + y * e) := fun x y e ↦ by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, TensorProduct.tmul_add]
    exact (h _ _ _).trans (congrArg (r ⊗ₜ[k] ·) hb)

/-- The coefficients of the powers of the displacement. -/
theorem valuesCoeff_tmul_eps {m i : ℕ} (hi : i < m) (r : R) (j : ℕ) :
    valuesCoeff R z m i (r ⊗ₜ (Thickening.eps k z.alg m ^ j : Thickening k z.alg m)) =
      if i = j then r ⊗ₜ 1 else 0 := by
  show r ⊗ₜ Thickening.coeff k z.alg m i (Thickening.eps k z.alg m ^ j) = _
  rw [Thickening.coeff_eps_pow hi]
  split <;> simp

/-- The square of the first displacement vanishes. -/
theorem valuesEps_sq : valuesEps R z 2 * valuesEps R z 2 = 0 := by
  show (1 : R) ⊗ₜ[k] Thickening.eps k z.alg 2 * (1 : R) ⊗ₜ[k] Thickening.eps k z.alg 2 = _
  have h : Thickening.eps k z.alg 2 * Thickening.eps k z.alg 2 = 0 := by
    rw [← sq, Thickening.eps_pow]
  rw [Algebra.TensorProduct.tmul_mul_tmul]
  exact (congrArg ((1 * 1 : R) ⊗ₜ[k] ·) h).trans (TensorProduct.tmul_zero _ _)

end Values

namespace TorsorFamily

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {R : Type u} [CommRing R] [Algebra k R]
  {E : ObjectProperty (LinePoint k)} {τ : LinePoint k}

/-- The chart point among the members. -/
abbrev chartPt (hτ : IsChartPoint E τ) : E.FullSubcategory := ⟨τ, hτ.mem⟩

/-- A thickening among the members. -/
abbrev thickPt (hτ : IsChartPoint E τ) (z : E.FullSubcategory) (m : ℕ) : E.FullSubcategory :=
  ⟨z.obj.thickening m, hτ.thickening_mem z.property m⟩

/-- The inclusion into a thickening. -/
abbrev inclHom (hτ : IsChartPoint E τ) (z : E.FullSubcategory) (m : ℕ) : z ⟶ thickPt hτ z m :=
  ObjectProperty.homMk (toThickening z.obj m)

/-- The displaced map into a thickening of the chart point. -/
abbrev shiftHom (hτ : IsChartPoint E τ) (m : ℕ) : chartPt hτ ⟶ thickPt hτ (chartPt hτ) m :=
  ObjectProperty.homMk (ChartConnection.pointHom hτ (thickPt hτ (chartPt hτ) m))

variable (hτ : IsChartPoint E τ) (S : TorsorFamily H R E)

/-- A map in the family at a composite. -/
theorem map_comp_apply {z w v : E.FullSubcategory} (f : z ⟶ w) (g : w ⟶ v)
    (a : (S.torsor z).A) : (S.map g).toAlgHom ((S.map f).toAlgHom a) = (S.map (f ≫ g)).toAlgHom a :=
  (DFunLike.congr_fun (S.map_comp f g) a).symm

/-- The first order part of the displaced map. -/
theorem exists_firstOrder :
    ∃ δ : Derivation k (S.torsor (chartPt hτ)).A (S.torsor (chartPt hτ)).A,
      ((S.torsor (chartPt hτ)).coaction.IsEquivariant (S.torsor (chartPt hτ)).coaction
          δ.toLinearMap ∧
        (∀ r : R, δ (algebraMap (R ⊗[k] τ.alg) (S.torsor (chartPt hτ)).A (r ⊗ₜ 1)) = 0) ∧
        δ (algebraMap (R ⊗[k] τ.alg) (S.torsor (chartPt hτ)).A (1 ⊗ₜ τ.pt)) = 1) ∧
      ∀ a, (S.map (shiftHom hτ 2)).toAlgHom a = (S.map (inclHom hτ (chartPt hτ) 2)).toAlgHom a +
        valuesEps R τ 2 • (S.map (inclHom hτ (chartPt hτ) 2)).toAlgHom (δ a) := by
  let T := S.torsor (chartPt hτ)
  let U := S.torsor (thickPt hτ (chartPt hτ) 2)
  let F := S.map (inclHom hτ (chartPt hτ) 2)
  let Fs := S.map (shiftHom hτ 2)
  obtain ⟨L₀, hL₀⟩ := F.exists_linearMap (AffineTorsor.Hom.id T) (valuesCoeff R τ 2 0)
    (valuesCoeff_mul 2 0)
  obtain ⟨L, hL⟩ := F.exists_linearMap (AffineTorsor.Hom.id T) (valuesCoeff R τ 2 1)
    (valuesCoeff_mul 2 1)
  let ε' : R ⊗[k] (τ.thickening 2).alg := valuesEps R τ 2
  have hx : ∀ x : U.A, F.toAlgHom (L₀ x) + ε' • F.toAlgHom (L x) = x := by
    refine F.induction_target (by simp) (fun x y hx hy ↦ ?_) fun c a ↦ ?_
    · simp only [map_add, smul_add]
      rw [add_add_add_comm, hx, hy]
    · rw [hL₀, hL, map_mul, map_mul, F.map_algebraMap, F.map_algebraMap, Algebra.smul_def,
        ← mul_assoc, ← map_mul, ← add_mul, ← map_add, mul_comm ε']
      exact congrArg (fun b ↦ algebraMap _ U.A b * F.toAlgHom a) (values_thickening_two c)
  -- the coefficients of the expansion
  have hc : ∀ i < 2, valuesCoeff R τ 2 i 1 = (if i = 0 then 1 else 0) ∧
      valuesCoeff R τ 2 i ε' = if i = 1 then 1 else 0 := fun i hi ↦ by
    have h0 := valuesCoeff_tmul_eps (R := R) (z := τ) hi 1 0
    have h1 := valuesCoeff_tmul_eps (R := R) (z := τ) hi 1 1
    rw [pow_zero] at h0
    rw [pow_one] at h1
    exact ⟨h0.trans (by simp [Algebra.TensorProduct.one_def]),
      h1.trans (by simp [Algebra.TensorProduct.one_def])⟩
  have hL₀F : ∀ a, L₀ (F.toAlgHom a) = a := fun a ↦ by
    have := hL₀ 1 a
    rw [(hc 0 two_pos).1, if_pos rfl, map_one, map_one, one_mul, one_mul] at this
    exact this
  have hLF : ∀ a, L (F.toAlgHom a) = 0 := fun a ↦ by
    have := hL 1 a
    rw [(hc 1 one_lt_two).1, if_neg one_ne_zero, map_one, map_zero, one_mul, zero_mul] at this
    exact this
  have hLεF : ∀ a, L (ε' • F.toAlgHom a) = a := fun a ↦ by
    have := hL ε' a
    rw [(hc 1 one_lt_two).2, if_pos rfl, map_one, one_mul] at this
    rw [Algebra.smul_def]
    exact this
  -- the projection to the chart point
  obtain ⟨q, ⟨hqi, hqc⟩, -⟩ := Thickening.existsUnique_lift (m := 2) (AlgHom.id k τ.alg)
    (coord k τ.alg) (by rw [AlgHom.id_apply, sub_self, zero_pow two_ne_zero])
  have hqpt : q (τ.thickening 2).pt = τ.pt :=
    (congrArg q (coord_alg (τ.thickening 2)).symm).trans (hqc.trans (coord_alg τ))
  let q' : thickPt hτ (chartPt hτ) 2 ⟶ chartPt hτ := ObjectProperty.homMk
    ⟨q, by
      have h0 : q (coord k (Thickening k τ.alg 2)) - coord k τ.alg = 0 := sub_eq_zero.2 hqc
      exact h0.symm ▸ IsNilpotent.zero⟩
  have hqF : ∀ a, (S.map q').toAlgHom (F.toAlgHom a) = a := fun a ↦ by
    have hid : inclHom hτ (chartPt hτ) 2 ≫ q' = 𝟙 (chartPt hτ) :=
      InducedCategory.hom_ext (LinePoint.hom_ext hqi)
    rw [map_comp_apply, hid, S.map_id]
    rfl
  have hqε : valuesMap R q'.hom ε' = 0 := by
    have h : q (Thickening.eps k τ.alg 2) = 0 := by
      have h' := hqc
      rw [Thickening.coord_eq, map_add,
        show q (algebraMap _ _ (coord k τ.alg)) = coord k τ.alg from AlgHom.congr_fun hqi _] at h'
      exact add_eq_left.1 h'
    exact (congrArg ((1 : R) ⊗ₜ[k] ·) h).trans (TensorProduct.tmul_zero _ _)
  have hq : ∀ x, L₀ x = (S.map q').toAlgHom x := fun x ↦ by
    conv_rhs => rw [← hx x, map_add, Algebra.smul_def, map_mul, (S.map q').map_algebraMap, hqε,
      map_zero, zero_mul, add_zero, hqF]
  have hL₀s : ∀ a, L₀ (Fs.toAlgHom a) = a := fun a ↦ by
    have hid : shiftHom hτ 2 ≫ q' = 𝟙 (chartPt hτ) := InducedCategory.hom_ext (hτ.hom_ext (by
      show q'.hom.toAlgHom
        ((ChartConnection.pointHom hτ (thickPt hτ (chartPt hτ) 2)).toAlgHom τ.pt) = τ.pt
      rw [ChartConnection.pointHom_pt]
      exact hqpt))
    rw [hq, map_comp_apply, hid, S.map_id]
    rfl
  let D : T.A →ₗ[k] T.A := L ∘ₗ Fs.toAlgHom.toLinearMap
  have hs : ∀ a, Fs.toAlgHom a = F.toAlgHom a + ε' • F.toAlgHom (D a) := fun a ↦ by
    conv_lhs => rw [← hx (Fs.toAlgHom a), hL₀s]
    rfl
  have hleib : ∀ a b, D (a * b) = a • D b + b • D a := fun a b ↦ by
    have h : Fs.toAlgHom (a * b) =
        F.toAlgHom (a * b) + ε' • F.toAlgHom (a • D b + b • D a) := by
      rw [map_mul, hs, hs]
      simp only [Algebra.smul_def, Algebra.algebraMap_self_apply, map_mul, map_add]
      linear_combination (F.toAlgHom (D a) * F.toAlgHom (D b)) *
        ((map_mul (algebraMap _ U.A) ε' ε').symm.trans
          ((congrArg _ valuesEps_sq).trans (map_zero _)))
    show L (Fs.toAlgHom (a * b)) = _
    rw [h, map_add, hLF, hLεF, zero_add]
  refine ⟨Derivation.mk' D hleib, ⟨?_, fun r ↦ ?_, ?_⟩, hs⟩
  · -- equivariance
    let M : T.A →ₗ[k] U.A := (ε' • F.toAlgHom.toLinearMap : T.A →ₗ[k] U.A)
    have hM : U.coaction.coact ∘ₗ M = M.rTensor H ∘ₗ T.coaction.coact := by
      refine LinearMap.ext fun a ↦ ?_
      have hU : U.coaction.coact (ε' • F.toAlgHom a) = ε' • U.coaction.coact (F.toAlgHom a) :=
        map_smul (U.isAlgebraCoaction.relAlgHom U.isTorsor.isInvariantOver) _ _
      refine hU.trans ((congrArg (ε' • ·) (F.isEquivariant.apply a).symm).trans ?_)
      show _ = M.rTensor H (T.coaction.coact a)
      induction T.coaction.coact a using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, smul_add, hx, hy]
      | tmul x c => simp [M, TensorProduct.smul_tmul']
    have hsum : Fs.toAlgHom.toLinearMap = F.toAlgHom.toLinearMap + M ∘ₗ D :=
      LinearMap.ext hs
    refine LinearMap.ext fun a ↦ ?_
    show D.rTensor H (T.coaction.coact a) = T.coaction.coact (D a)
    have h := Fs.isEquivariant.apply a
    rw [show U.coaction.coact (Fs.toAlgHom.toLinearMap a) = F.toAlgHom.toLinearMap.rTensor H
        (T.coaction.coact a) + M.rTensor H (T.coaction.coact (D a)) by
      rw [hsum, LinearMap.add_apply, map_add, F.isEquivariant.apply, LinearMap.comp_apply]
      exact congrArg _ (LinearMap.congr_fun hM (D a)),
      hsum, LinearMap.rTensor_add, LinearMap.add_apply, LinearMap.rTensor_comp_apply] at h
    have h' := congrArg (L.rTensor H) (add_left_cancel h)
    have hLM : ∀ x, L.rTensor H (M.rTensor H x) = x := fun x ↦ by
      rw [← LinearMap.rTensor_comp_apply, show L ∘ₗ M = LinearMap.id from LinearMap.ext hLεF,
        LinearMap.rTensor_id_apply]
    rw [hLM, hLM] at h'
    exact h'
  · show L (Fs.toAlgHom (algebraMap _ T.A (r ⊗ₜ 1))) = 0
    have he : valuesMap R (shiftHom hτ 2).hom (r ⊗ₜ (1 : τ.alg)) =
        r ⊗ₜ (1 : (τ.thickening 2).alg) :=
      congrArg (r ⊗ₜ[k] ·) (map_one (shiftHom hτ 2).hom.toAlgHom)
    have h0 := valuesCoeff_tmul_eps (R := R) (z := τ) one_lt_two r 0
    rw [pow_zero, if_neg one_ne_zero] at h0
    have := hL (r ⊗ₜ (1 : (τ.thickening 2).alg)) 1
    rw [map_one, map_one, mul_one, mul_one] at this
    rw [Fs.map_algebraMap, he, this]
    exact (congrArg (algebraMap _ T.A) h0).trans (map_zero _)
  · show L (Fs.toAlgHom (algebraMap _ T.A (1 ⊗ₜ τ.pt))) = 1
    have he : valuesMap R (shiftHom hτ 2).hom ((1 : R) ⊗ₜ τ.pt) =
        valuesMap R (inclHom hτ (chartPt hτ) 2).hom (1 ⊗ₜ τ.pt) + ε' := by
      show (1 : R) ⊗ₜ (ChartConnection.pointHom hτ _).toAlgHom τ.pt = _
      rw [ChartConnection.pointHom_pt]
      exact (congrArg ((1 : R) ⊗ₜ[k] ·) (pt_thickening τ 2)).trans (TensorProduct.tmul_add _ _ _)
    rw [Fs.map_algebraMap, he, map_add, ← F.map_algebraMap, Algebra.algebraMap_eq_smul_one
      (A := U.A) ε', ← map_one F.toAlgHom, map_add, hLF, hLεF, zero_add]

/-- The connection of a family. -/
def chartDeriv : Derivation k (S.torsor (chartPt hτ)).A (S.torsor (chartPt hτ)).A :=
  (S.exists_firstOrder hτ).choose

/-- **The torsor with connection of a family.** -/
def chartConnection : ChartConnection H R τ where
  torsor := S.torsor (chartPt hτ)
  isLocallyTrivial := S.isLocallyTrivial (chartPt hτ)
  deriv := S.chartDeriv hτ
  equivariant := (S.exists_firstOrder hτ).choose_spec.1.1
  deriv_scalar := (S.exists_firstOrder hτ).choose_spec.1.2.1
  deriv_coord := (S.exists_firstOrder hτ).choose_spec.1.2.2

/-- The displaced map to the first thickening. -/
theorem shift_apply (a : (S.torsor (chartPt hτ)).A) :
    (S.map (shiftHom hτ 2)).toAlgHom a = (S.map (inclHom hτ (chartPt hτ) 2)).toAlgHom a +
      valuesEps R τ 2 •
        (S.map (inclHom hτ (chartPt hτ) 2)).toAlgHom (S.chartDeriv hτ a) :=
  (S.exists_firstOrder hτ).choose_spec.2 a

/-- The connection is determined by the displaced map. -/
theorem eq_deriv_of_shift {a b : (S.torsor (chartPt hτ)).A}
    (h : (S.map (shiftHom hτ 2)).toAlgHom a = (S.map (inclHom hτ (chartPt hτ) 2)).toAlgHom a +
      valuesEps R τ 2 • (S.map (inclHom hτ (chartPt hτ) 2)).toAlgHom b) :
    b = S.chartDeriv hτ a := by
  obtain ⟨L, hL⟩ := (S.map (inclHom hτ (chartPt hτ) 2)).exists_linearMap
    (AffineTorsor.Hom.id (S.torsor (chartPt hτ))) (valuesCoeff R τ 2 1) (valuesCoeff_mul 2 1)
  have h1 := valuesCoeff_tmul_eps (R := R) (z := τ) one_lt_two 1 1
  rw [pow_one, if_pos rfl] at h1
  have hLε : ∀ c, L (valuesEps R τ 2 • (S.map (inclHom hτ (chartPt hτ) 2)).toAlgHom c) = c :=
    fun c ↦ by
      rw [Algebra.smul_def, hL]
      exact (congrArg (fun x ↦ algebraMap _ (S.torsor (chartPt hτ)).A x * c)
        (h1.trans Algebra.TensorProduct.one_def.symm)).trans (by rw [map_one, one_mul])
  rw [← hLε b, ← hLε (S.chartDeriv hτ a)]
  exact congrArg L (add_left_cancel (h.symm.trans (S.shift_apply hτ a)))

/-- **Maps of families give horizontal maps.** -/
def fromFamily : TorsorFamily H R E ⥤ ChartConnection H R τ where
  obj S := S.chartConnection hτ
  map {S S'} α :=
    { map := α.app (chartPt hτ)
      map_deriv := fun a ↦ S'.eq_deriv_of_shift hτ (by
        have hs : (S'.map (shiftHom hτ 2)).toAlgHom ((α.app (chartPt hτ)).toAlgHom a) =
            (α.app _).toAlgHom ((S.map (shiftHom hτ 2)).toAlgHom a) :=
          DFunLike.congr_fun (α.naturality (shiftHom hτ 2)) a
        have hi : ∀ b, (S'.map (inclHom hτ (chartPt hτ) 2)).toAlgHom
            ((α.app (chartPt hτ)).toAlgHom b) =
            (α.app _).toAlgHom ((S.map (inclHom hτ (chartPt hτ) 2)).toAlgHom b) :=
          DFunLike.congr_fun (α.naturality (inclHom hτ (chartPt hτ) 2))
        refine hs.trans ?_
        rw [S.shift_apply hτ a, map_add]
        refine congrArg₂ (· + ·) (hi a).symm ?_
        rw [Algebra.smul_def, map_mul, (α.app _).map_algebraMap, AlgHom.id_apply,
          Algebra.smul_def]
        exact congrArg _ (hi _).symm) }
  map_id _ := rfl
  map_comp _ _ := rfl

section Taylor

variable [CharZero k] [Algebra ℚ R]

omit [CharZero k] in
/-- Maps out of the chart point that differ by a first order displacement. -/
theorem map_eq_taylor_of_sq {w : E.FullSubcategory} (p p' : chartPt hτ ⟶ w)
    (h : (p'.hom.toAlgHom τ.pt - p.hom.toAlgHom τ.pt) ^ 2 = 0)
    (a : (S.torsor (chartPt hτ)).A) :
    (S.map p').toAlgHom a = taylor
      (S.chartDeriv hτ : (S.torsor (chartPt hτ)).A →ₗ[k] (S.torsor (chartPt hτ)).A)
      ((1 : R) ⊗ₜ[k] (p'.hom.toAlgHom τ.pt - p.hom.toAlgHom τ.pt)) (S.map p).toAlgHom.toLinearMap a := by
  obtain ⟨g, ⟨hgi, hgc⟩, -⟩ := Thickening.existsUnique_lift (m := 2) p.hom.toAlgHom
    (p'.hom.toAlgHom τ.pt) (by rwa [coord_alg])
  let g' : thickPt hτ (chartPt hτ) 2 ⟶ w := ObjectProperty.homMk ⟨g, by
    have := isNilpotent_pt p'.hom
    rw [← hgc, ← coord_alg w.obj] at this
    exact this⟩
  have hi : inclHom hτ (chartPt hτ) 2 ≫ g' = p :=
    InducedCategory.hom_ext (LinePoint.hom_ext hgi)
  have hs : shiftHom hτ 2 ≫ g' = p' := InducedCategory.hom_ext (hτ.hom_ext (by
    show g'.hom.toAlgHom
      ((ChartConnection.pointHom hτ (thickPt hτ (chartPt hτ) 2)).toAlgHom τ.pt) = _
    rw [ChartConnection.pointHom_pt]
    exact (congrArg g (coord_alg (τ.thickening 2)).symm).trans hgc))
  have he : valuesMap R g'.hom (valuesEps R τ 2) =
      (1 : R) ⊗ₜ[k] (p'.hom.toAlgHom τ.pt - p.hom.toAlgHom τ.pt) := by
    refine congrArg ((1 : R) ⊗ₜ[k] ·) (?_ : g (Thickening.eps k τ.alg 2) = _)
    have h2 := hgc
    rw [Thickening.coord_eq, map_add,
      show g (algebraMap _ _ (coord k τ.alg)) = p.hom.toAlgHom (coord k τ.alg) from
        AlgHom.congr_fun hgi _, coord_alg τ] at h2
    exact eq_sub_of_add_eq' h2
  have h2 : ((1 : R) ⊗ₜ[k] (p'.hom.toAlgHom τ.pt - p.hom.toAlgHom τ.pt)) ^ 2 = 0 := by
    rw [Algebra.TensorProduct.tmul_pow, h, TensorProduct.tmul_zero]
  rw [taylor_apply _ h2, Finset.sum_range_succ, Finset.sum_range_one]
  rw [← hs, ← map_comp_apply, S.shift_apply hτ, map_add, map_comp_apply, hi, Algebra.smul_def,
    map_mul, (S.map g').map_algebraMap, map_comp_apply, hi, he, hs]
  simp [dividedPow, Algebra.smul_def, ← Algebra.TensorProduct.one_def]

/-- The inductive step on the universal displacement of order `n + 2`. -/
theorem map_shift_eq_taylor (n : ℕ)
    (ih : ∀ {w : E.FullSubcategory} (p p' : chartPt hτ ⟶ w) (a : (S.torsor (chartPt hτ)).A),
      (p'.hom.toAlgHom τ.pt - p.hom.toAlgHom τ.pt) ^ (n + 1) = 0 →
      (S.map p').toAlgHom a = taylor
        (S.chartDeriv hτ : (S.torsor (chartPt hτ)).A →ₗ[k] (S.torsor (chartPt hτ)).A)
        ((1 : R) ⊗ₜ[k] (p'.hom.toAlgHom τ.pt - p.hom.toAlgHom τ.pt))
        (S.map p).toAlgHom.toLinearMap a)
    (a : (S.torsor (chartPt hτ)).A) :
    (S.map (shiftHom hτ (n + 1 + 1))).toAlgHom a = taylor
      (S.chartDeriv hτ : (S.torsor (chartPt hτ)).A →ₗ[k] (S.torsor (chartPt hτ)).A)
      (valuesEps R τ (n + 1 + 1))
      (S.map (inclHom hτ (chartPt hτ) (n + 1 + 1))).toAlgHom.toLinearMap a := by
  let d := (S.chartDeriv hτ :
    (S.torsor (chartPt hτ)).A →ₗ[k] (S.torsor (chartPt hτ)).A)
  let τ₁ := thickPt hτ (chartPt hτ) (n + 1)
  let W := thickPt hτ τ₁ 2
  let i₂ := inclHom hτ τ₁ 2
  let p₀ : chartPt hτ ⟶ W := inclHom hτ (chartPt hτ) (n + 1) ≫ i₂
  let p₁ : chartPt hτ ⟶ W := shiftHom hτ (n + 1) ≫ i₂
  let p₂ : chartPt hτ ⟶ W := ObjectProperty.homMk (ChartConnection.pointHom hτ W)
  let E₁ : W.obj.alg := i₂.hom.toAlgHom (Thickening.eps k τ.alg (n + 1))
  let E₂ : W.obj.alg := Thickening.eps k τ₁.obj.alg 2
  have hE₁ : E₁ ^ (n + 1) = 0 :=
    (map_pow _ _ _).symm.trans ((congrArg _ Thickening.eps_pow).trans (map_zero _))
  have hE₂ : E₂ ^ 2 = 0 := Thickening.eps_pow
  have h₁₀ : p₁.hom.toAlgHom τ.pt - p₀.hom.toAlgHom τ.pt = E₁ := by
    show i₂.hom.toAlgHom ((ChartConnection.pointHom hτ τ₁).toAlgHom τ.pt) -
      i₂.hom.toAlgHom ((toThickening τ (n + 1)).toAlgHom τ.pt) = _
    rw [ChartConnection.pointHom_pt, ← map_sub]
    refine congrArg i₂.hom.toAlgHom ?_
    exact (congrArg (· - _) (pt_thickening τ (n + 1))).trans (add_sub_cancel_left _ _)
  have hW : W.obj.pt = p₁.hom.toAlgHom τ.pt + E₂ := by
    show _ = i₂.hom.toAlgHom ((ChartConnection.pointHom hτ τ₁).toAlgHom τ.pt) + _
    rw [ChartConnection.pointHom_pt]
    exact pt_thickening τ₁.obj 2
  have h₂₁ : p₂.hom.toAlgHom τ.pt - p₁.hom.toAlgHom τ.pt = E₂ := by
    show (ChartConnection.pointHom hτ W).toAlgHom τ.pt - _ = _
    rw [ChartConnection.pointHom_pt, hW, add_sub_cancel_left]
  have hlift : (W.obj.pt - p₀.hom.toAlgHom (coord k τ.alg)) ^ (n + 1 + 1) = 0 := by
    rw [coord_alg, hW, add_comm (p₁.hom.toAlgHom τ.pt), add_sub_assoc, h₁₀]
    exact (Commute.all _ _).add_pow_eq_zero_of_add_le_succ_of_pow_eq_zero hE₂ hE₁ (by omega)
  obtain ⟨j, ⟨hji, hjc⟩, -⟩ := Thickening.existsUnique_lift (m := n + 1 + 1) p₀.hom.toAlgHom
    W.obj.pt hlift
  let j' : thickPt hτ (chartPt hτ) (n + 1 + 1) ⟶ W := ObjectProperty.homMk ⟨j, by
    have h0 : j (coord k (Thickening k τ.alg (n + 1 + 1))) - coord k W.obj.alg = 0 := by
      rw [hjc, coord_alg, sub_self]
    exact h0.symm ▸ IsNilpotent.zero⟩
  have hji' : inclHom hτ (chartPt hτ) (n + 1 + 1) ≫ j' = p₀ :=
    InducedCategory.hom_ext (LinePoint.hom_ext hji)
  have hjs : shiftHom hτ (n + 1 + 1) ≫ j' = p₂ := InducedCategory.hom_ext (hτ.hom_ext (by
    show j'.hom.toAlgHom
      ((ChartConnection.pointHom hτ (thickPt hτ (chartPt hτ) (n + 1 + 1))).toAlgHom τ.pt) =
      (ChartConnection.pointHom hτ W).toAlgHom τ.pt
    rw [ChartConnection.pointHom_pt, ChartConnection.pointHom_pt]
    exact (congrArg j (coord_alg (τ.thickening _)).symm).trans hjc))
  have hje : j (Thickening.eps k τ.alg (n + 1 + 1)) = E₁ + E₂ := by
    have h2 := hjc
    rw [Thickening.coord_eq, map_add,
      show j (algebraMap _ _ (coord k τ.alg)) = p₀.hom.toAlgHom (coord k τ.alg) from
        AlgHom.congr_fun hji _, coord_alg τ, hW, ← sub_add_cancel (p₁.hom.toAlgHom τ.pt)
          (p₀.hom.toAlgHom τ.pt), h₁₀] at h2
    linear_combination h2
  obtain ⟨r, hr, hrj⟩ :=
    Thickening.exists_retraction n j (fun b ↦ AlgHom.congr_fun hji b) hje
  have hinj : Function.Injective (S.map j').toAlgHom :=
    (S.map (inclHom hτ (chartPt hτ) (n + 1 + 1))).injective_of_retraction (S.map j')
      (r.lTensor R) (fun b y ↦ by
        have hjv : valuesMap R j'.hom (valuesMap R (inclHom hτ (chartPt hτ) (n + 1 + 1)).hom b) =
            Algebra.TensorProduct.map (AlgHom.id k R)
              (j.comp (toThickening τ (n + 1 + 1)).toAlgHom) b :=
          (ChartConnection.valuesMap_comp _ j'.hom b).symm
        rw [hjv]
        exact lTensor_map_mul (i := j.comp (toThickening τ (n + 1 + 1)).toAlgHom)
          (j := (toThickening τ (n + 1 + 1)).toAlgHom) hr b y)
      fun c ↦ by
        induction c using TensorProduct.induction_on with
        | zero => exact (congrArg (r.lTensor R) (map_zero _)).trans (map_zero (r.lTensor R))
        | add c c' hc hc' =>
          refine ((congrArg (r.lTensor R) (map_add _ c c')).trans (map_add (r.lTensor R) _ _)).trans ?_
          exact congrArg₂ (· + ·) hc hc'
        | tmul t b => exact congrArg (t ⊗ₜ[k] ·) (hrj b)
  refine hinj ?_
  have hnil : IsNilpotent (valuesEps R τ (n + 1 + 1)) :=
    IsNilpotent.map ⟨n + 1 + 1, Thickening.eps_pow⟩
      (Algebra.TensorProduct.includeRight : Thickening k τ.alg (n + 1 + 1) →ₐ[k] _)
  have hι : ∀ x : W.obj.alg, IsNilpotent x → IsNilpotent ((1 : R) ⊗ₜ[k] x : R ⊗[k] W.obj.alg) :=
    fun x hx ↦ hx.map (Algebra.TensorProduct.includeRight : W.obj.alg →ₐ[k] R ⊗[k] W.obj.alg)
  have hl : (S.map j').toAlgHom.toLinearMap ∘ₗ
      (S.map (inclHom hτ (chartPt hτ) (n + 1 + 1))).toAlgHom.toLinearMap =
      (S.map p₀).toAlgHom.toLinearMap := by
    rw [← hji']
    exact LinearMap.ext (S.map_comp_apply _ _)
  refine Eq.trans ?_ (LinearMap.congr_fun ((S.map j').map_taylor_toLinearMap d
    (S.map (inclHom hτ (chartPt hτ) (n + 1 + 1))).toAlgHom.toLinearMap hnil) a).symm
  rw [map_comp_apply, hjs, hl,
    show valuesMap R j'.hom (valuesEps R τ (n + 1 + 1)) = (1 : R) ⊗ₜ[k] (E₁ + E₂) from
      congrArg ((1 : R) ⊗ₜ[k] ·) hje]
  have hsq := S.map_eq_taylor_of_sq hτ p₁ p₂ (by rw [h₂₁]; exact hE₂) a
  rw [h₂₁] at hsq
  rw [hsq, show (S.map p₁).toAlgHom.toLinearMap =
      taylor d ((1 : R) ⊗ₜ[k] E₁) (S.map p₀).toAlgHom.toLinearMap from
    LinearMap.ext fun b ↦ by
      have h := ih p₀ p₁ b (by rw [h₁₀]; exact hE₁)
      rwa [h₁₀] at h,
    taylor_taylor d (hι E₁ ⟨_, hE₁⟩) (hι E₂ ⟨_, hE₂⟩), ← TensorProduct.tmul_add]

/-- **The family is the Taylor series of its connection.** -/
theorem map_eq_taylor {w : E.FullSubcategory} (p p' : chartPt hτ ⟶ w)
    (a : (S.torsor (chartPt hτ)).A) :
    (S.map p').toAlgHom a = taylor
      (S.chartDeriv hτ : (S.torsor (chartPt hτ)).A →ₗ[k] (S.torsor (chartPt hτ)).A)
      ((1 : R) ⊗ₜ[k] (p'.hom.toAlgHom τ.pt - p.hom.toAlgHom τ.pt))
      (S.map p).toAlgHom.toLinearMap a := by
  let d := (S.chartDeriv hτ :
    (S.torsor (chartPt hτ)).A →ₗ[k] (S.torsor (chartPt hτ)).A)
  suffices key : ∀ (n : ℕ) {w : E.FullSubcategory} (p p' : chartPt hτ ⟶ w)
      (a : (S.torsor (chartPt hτ)).A),
      (p'.hom.toAlgHom τ.pt - p.hom.toAlgHom τ.pt) ^ (n + 1) = 0 →
      (S.map p').toAlgHom a = taylor d ((1 : R) ⊗ₜ[k] (p'.hom.toAlgHom τ.pt -
        p.hom.toAlgHom τ.pt)) (S.map p).toAlgHom.toLinearMap a by
    obtain ⟨n, hn⟩ : IsNilpotent (p'.hom.toAlgHom τ.pt - p.hom.toAlgHom τ.pt) := by
      rw [← sub_sub_sub_cancel_right _ _ w.obj.pt]
      exact (Commute.all _ _).isNilpotent_sub (isNilpotent_pt p'.hom) (isNilpotent_pt p.hom)
    exact key n p p' a (by rw [pow_succ, hn, zero_mul])
  intro n
  induction n with
  | zero =>
    intro w p p' a h
    rw [pow_one] at h
    obtain rfl : p' = p := InducedCategory.hom_ext (hτ.hom_ext (sub_eq_zero.1 h))
    rw [h, TensorProduct.tmul_zero, taylor_zero]
    rfl
  | succ n ih =>
    intro w p p' a h
    -- it suffices to treat the thickening
    obtain ⟨g, ⟨hgi, hgc⟩, -⟩ := Thickening.existsUnique_lift (m := n + 1 + 1) p.hom.toAlgHom
      (p'.hom.toAlgHom τ.pt) (by rwa [coord_alg])
    let W := thickPt hτ (chartPt hτ) (n + 1 + 1)
    let g' : W ⟶ w := ObjectProperty.homMk ⟨g, by
      have := isNilpotent_pt p'.hom
      rw [← hgc, ← coord_alg w.obj] at this
      exact this⟩
    have hi : inclHom hτ (chartPt hτ) (n + 1 + 1) ≫ g' = p :=
      InducedCategory.hom_ext (LinePoint.hom_ext hgi)
    have hs : shiftHom hτ (n + 1 + 1) ≫ g' = p' := InducedCategory.hom_ext (hτ.hom_ext (by
      show g'.hom.toAlgHom ((ChartConnection.pointHom hτ W).toAlgHom τ.pt) = _
      rw [ChartConnection.pointHom_pt]
      exact (congrArg g (coord_alg (τ.thickening _)).symm).trans hgc))
    have hW : ∀ a, (S.map (shiftHom hτ (n + 1 + 1))).toAlgHom a = taylor d
        (valuesEps R τ (n + 1 + 1))
        (S.map (inclHom hτ (chartPt hτ) (n + 1 + 1))).toAlgHom.toLinearMap a :=
      S.map_shift_eq_taylor hτ n ih
    have hnil : IsNilpotent (valuesEps R τ (n + 1 + 1)) :=
      IsNilpotent.map ⟨n + 1 + 1, Thickening.eps_pow⟩
        (Algebra.TensorProduct.includeRight : Thickening k τ.alg (n + 1 + 1) →ₐ[k] _)
    rw [← hs, ← map_comp_apply, hW]
    refine (LinearMap.congr_fun ((S.map g').map_taylor_toLinearMap d
      (S.map (inclHom hτ (chartPt hτ) (n + 1 + 1))).toAlgHom.toLinearMap hnil) a).trans ?_
    have he : valuesMap R g'.hom (valuesEps R τ (n + 1 + 1)) =
        (1 : R) ⊗ₜ[k] ((shiftHom hτ (n + 1 + 1) ≫ g').hom.toAlgHom τ.pt -
          p.hom.toAlgHom τ.pt) := by
      rw [hs]
      refine congrArg ((1 : R) ⊗ₜ[k] ·) (?_ : g (Thickening.eps k τ.alg (n + 1 + 1)) = _)
      have h2 := hgc
      rw [Thickening.coord_eq, map_add,
        show g (algebraMap _ _ (coord k τ.alg)) = p.hom.toAlgHom (coord k τ.alg) from
          AlgHom.congr_fun hgi _, coord_alg τ] at h2
      exact eq_sub_of_add_eq' h2
    have hl : (S.map g').toAlgHom.toLinearMap ∘ₗ
        (S.map (inclHom hτ (chartPt hτ) (n + 1 + 1))).toAlgHom.toLinearMap =
        (S.map p).toAlgHom.toLinearMap := by
      rw [← hi]
      exact LinearMap.ext (S.map_comp_apply _ _)
    rw [he, hl]

end Taylor

end TorsorFamily

end LanglandsStatement.ProjectiveLine

end
