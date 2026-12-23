import Canon.Lemmas.GarsideBaxter.QChar.LoopWeight

/-!
# The coproduct on the degree one part of the Borel algebra

An action of the Borel algebra on `V ⊗ W` with `Δe = e ⊗ k + 1 ⊗ e` on all affine nodes sends an
element `A` of weight `μ` raised from `e_0` to `A ⊗ k^μ + 1 ⊗ A + ∑_a e_a ⊗ ε_a [A, f_a]` modulo
maps that raise the first factor by two.

## Main statements

* `GarsideBaxter.QChar.IsBorelTensor.eZero_mem_shapeSpace`: the base point.
* `GarsideBaxter.QChar.IsBorelTensor.raise_mem_shapeSpace`: the step of raising.
-/

open Module TensorProduct QuantumGroup QuantumGroup.QuantumAffine
open QuantumAffine (endTensor endTensor_mul endTensor_mem tensorMaps IsFiltration adRaise
  adRaise_apply mem_adWeight adWeight)

namespace GarsideBaxter.QChar

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

section Extend

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- A linear extension to the loop algebra of a map on the Borel algebra. -/
noncomputable def extendBorel (φ : borel C q →ₐ[ℂ] A) : QuantumLoop C q →ₗ[ℂ] A :=
  (LinearMap.exists_extend (p := Subalgebra.toSubmodule (borel C q)) φ.toLinearMap).choose

/-- The extension agrees with the map on the Borel algebra. -/
theorem extendBorel_apply (φ : borel C q →ₐ[ℂ] A) {u : QuantumLoop C q} (hu : u ∈ borel C q) :
    extendBorel φ u = φ ⟨u, hu⟩ :=
  LinearMap.congr_fun (LinearMap.exists_extend (p := Subalgebra.toSubmodule (borel C q))
    φ.toLinearMap).choose_spec ⟨u, hu⟩

/-- The extension respects products in the Borel algebra. -/
theorem extendBorel_mul (φ : borel C q →ₐ[ℂ] A) {u w : QuantumLoop C q} (hu : u ∈ borel C q)
    (hw : w ∈ borel C q) : extendBorel φ (u * w) = extendBorel φ u * extendBorel φ w := by
  rw [extendBorel_apply φ hu, extendBorel_apply φ hw, extendBorel_apply φ (mul_mem hu hw),
    ← map_mul]
  rfl

/-- The extension sends one to one. -/
theorem extendBorel_one (φ : borel C q →ₐ[ℂ] A) : extendBorel φ 1 = 1 :=
  (extendBorel_apply φ (one_mem _)).trans (map_one φ)

end Extend

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [Module (borel C q) V]
  [IsScalarTower ℂ (borel C q) V] [AddCommGroup W] [Module ℂ W]
  [Module (borel C q) W] [IsScalarTower ℂ (borel C q) W]

variable (C q V) in
/-- The action on a Borel module, extended linearly to the loop algebra. -/
noncomputable def loopAct : QuantumLoop C q →ₗ[ℂ] End ℂ V :=
  extendBorel (Algebra.lsmul ℂ ℂ V)

variable (C q) in
/-- An action of the Borel algebra on `V ⊗ W` by `Δe = e ⊗ k + 1 ⊗ e`, `Δk = k ⊗ k`. -/
structure IsBorelTensor (ρ : borel C q →ₐ[ℂ] End ℂ (V ⊗[ℂ] W)) (l : List I) (j : I) : Prop where
  /-- The path to the highest root. -/
  path : IsHighestRootPath C l j
  /-- The coproduct of `k_i^{±1}`. -/
  kk : ∀ s i, ρ (Borel.k C q s i) = endTensor ℂ V W (Algebra.lsmul ℂ ℂ V (Borel.k C q s i))
    (Algebra.lsmul ℂ ℂ W (Borel.k C q s i))
  /-- The coproduct of `e_i`. -/
  ee : ∀ i, ρ (Borel.e C q i) =
    endTensor ℂ V W (Algebra.lsmul ℂ ℂ V (Borel.e C q i))
        (Algebra.lsmul ℂ ℂ W (Borel.k C q 1 i)) +
      endTensor ℂ V W 1 (Algebra.lsmul ℂ ℂ W (Borel.e C q i))
  /-- The coproduct of `e_0`. -/
  eZero : ρ ⟨toLoop C q (QuantumAffine.eZero C q l j), toLoop_eZero_mem_borel path⟩ =
    endTensor ℂ V W
        (Algebra.lsmul ℂ ℂ V (⟨toLoop C q (QuantumAffine.eZero C q l j),
          toLoop_eZero_mem_borel path⟩ : borel C q))
        (Algebra.lsmul ℂ ℂ W (Borel.kZero C q 1)) +
      endTensor ℂ V W 1
        (Algebra.lsmul ℂ ℂ W (⟨toLoop C q (QuantumAffine.eZero C q l j),
          toLoop_eZero_mem_borel path⟩ : borel C q))

variable (C q) in
/-- A filtration of the maps of a Borel module in which an element of weight `μ` has degree at
least the height of `μ`. -/
structure IsRootFiltration (F : ℤ → Submodule ℂ (End ℂ V)) : Prop extends IsFiltration F where
  /-- The degree of an element of weight `μ`. -/
  weight_mem : ∀ (μ : I → ℤ) (u : QuantumLoop C q), u ∈ borel C q → u ∈ loopWeight C q μ →
    loopAct C q V u ∈ F (∑ i, μ i)

namespace IsRootFiltration

variable {F : ℤ → Submodule ℂ (End ℂ V)} (hF : IsRootFiltration C q F)
include hF

/-- The `x⁺_{i,0}` have degree one. -/
theorem e_mem (i : I) : loopAct C q V (toLoop C q (x C q 1 i 0)) ∈ F 1 := by
  simpa using hF.weight_mem _ _ (Borel.toLoop_x_zero_mem_borel i) (x_mem_loopWeight 1 i 0)

omit [Module (borel C q) W] [IsScalarTower ℂ (borel C q) W] in
/-- A second factor alone has degree zero. -/
theorem one_endTensor_mem (b : End ℂ W) : endTensor ℂ V W 1 b ∈ tensorMaps (F 0) ⊤ :=
  endTensor_mem hF.one_mem Submodule.mem_top

end IsRootFiltration

variable (C q V W) in
/-- The distance of `ρ A` from `A ⊗ k^μ + 1 ⊗ A + ∑_a e_a ⊗ ε_a [A, f_a]`. -/
noncomputable def shapeDefect (ρ : borel C q →ₐ[ℂ] End ℂ (V ⊗[ℂ] W)) (μ : I → ℤ) :
    QuantumLoop C q →ₗ[ℂ] End ℂ (V ⊗[ℂ] W) :=
  extendBorel ρ -
    ((endTensor ℂ V W).flip (loopAct C q W (loopKMon C q μ)) ∘ₗ loopAct C q V +
      endTensor ℂ V W 1 ∘ₗ loopAct C q W +
      ∑ a, endTensor ℂ V W (loopAct C q V (toLoop C q (x C q 1 a 0))) ∘ₗ loopAct C q W ∘ₗ
        loopF C q a)

/-- The value of `shapeDefect`. -/
theorem shapeDefect_apply (ρ : borel C q →ₐ[ℂ] End ℂ (V ⊗[ℂ] W)) (μ : I → ℤ)
    (A : QuantumLoop C q) :
    shapeDefect C q V W ρ μ A = extendBorel ρ A -
      (endTensor ℂ V W (loopAct C q V A) (loopAct C q W (loopKMon C q μ)) +
        endTensor ℂ V W 1 (loopAct C q W A) +
        ∑ a, endTensor ℂ V W (loopAct C q V (toLoop C q (x C q 1 a 0)))
          (loopAct C q W (loopF C q a A))) := by
  simp [shapeDefect, LinearMap.sum_apply]

variable (C q V W) in
/-- The elements of weight `μ` of the Borel algebra, with all `ε_a [A, f_a]` in it, whose
coproduct has the shape `A ⊗ k^μ + 1 ⊗ A + ∑_a e_a ⊗ ε_a [A, f_a]` modulo raising by two. -/
noncomputable def shapeSpace (F : ℤ → Submodule ℂ (End ℂ V))
    (ρ : borel C q →ₐ[ℂ] End ℂ (V ⊗[ℂ] W)) (μ : I → ℤ) : Submodule ℂ (QuantumLoop C q) :=
  loopWeight C q μ ⊓ Subalgebra.toSubmodule (borel C q) ⊓
    (⨅ a, (Subalgebra.toSubmodule (borel C q)).comap (loopF C q a)) ⊓
    (tensorMaps (F 2) ⊤).comap (shapeDefect C q V W ρ μ)

/-- Membership of `shapeSpace`. -/
theorem mem_shapeSpace {F : ℤ → Submodule ℂ (End ℂ V)}
    {ρ : borel C q →ₐ[ℂ] End ℂ (V ⊗[ℂ] W)} {μ : I → ℤ} {A : QuantumLoop C q} :
    A ∈ shapeSpace C q V W F ρ μ ↔ A ∈ loopWeight C q μ ∧ A ∈ borel C q ∧
      (∀ a, loopF C q a A ∈ borel C q) ∧ shapeDefect C q V W ρ μ A ∈ tensorMaps (F 2) ⊤ := by
  simp [shapeSpace, Submodule.mem_inf, Submodule.mem_iInf, and_assoc]

namespace IsBorelTensor

variable {ρ : borel C q →ₐ[ℂ] End ℂ (V ⊗[ℂ] W)} {l : List I} {j : I}
  (H : IsBorelTensor C q ρ l j) {F : ℤ → Submodule ℂ (End ℂ V)} (hF : IsRootFiltration C q F)
include H hF

/-- **A step of raising.** -/
theorem raise_mem_shapeSpace (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i)) (i : I) {μ : I → ℤ}
    {A : QuantumLoop C q} (hA : A ∈ shapeSpace C q V W F ρ μ) :
    toLoop C q (x C q 1 i 0) * A -
        ((qPow C q i ^ (-C.toWeight μ i) : ℂˣ) : ℂ) • (A * toLoop C q (x C q 1 i 0)) ∈
      shapeSpace C q V W F ρ (μ + Pi.single i 1) := by
  obtain ⟨hw, hb, hY, hd⟩ := mem_shapeSpace.1 hA
  set c : ℂ := ((qPow C q i ^ (-C.toWeight μ i) : ℂˣ) : ℂ)
  set e := toLoop C q (x C q 1 i 0)
  set k := toLoop C q (k C q 1 i)
  have he : e ∈ borel C q := Borel.toLoop_x_zero_mem_borel i
  have hk : k ∈ borel C q := Borel.toLoop_k_mem_borel 1 i
  have hewt : e ∈ loopWeight C q (Pi.single i 1) := by simpa using x_mem_loopWeight 1 i 0
  have hY' : ∀ a, loopF C q a (e * A - c • (A * e)) = e * loopF C q a A -
      c • (loopF C q a A * e) + if a = i then k * A - c • (A * k) else 0 := fun a =>
    loopF_commutator_step hq i a hw
  refine mem_shapeSpace.2 ⟨?_, sub_mem (mul_mem he hb) (Subalgebra.smul_mem _ (mul_mem hb he) c),
    fun a => ?_, ?_⟩
  · refine sub_mem ?_ (Submodule.smul_mem _ _ (mul_mem_loopWeight hw hewt))
    rw [add_comm]
    exact mul_mem_loopWeight hewt hw
  · rw [hY']
    refine add_mem (sub_mem (mul_mem he (hY a)) (Subalgebra.smul_mem _ (mul_mem (hY a) he) c)) ?_
    split_ifs
    · exact sub_mem (mul_mem hk hb) (Subalgebra.smul_mem _ (mul_mem hb hk) c)
    · exact zero_mem _
  rw [shapeDefect_apply] at hd ⊢
  set R := extendBorel ρ A -
    (endTensor ℂ V W (loopAct C q V A) (loopAct C q W (loopKMon C q μ)) +
      endTensor ℂ V W 1 (loopAct C q W A) +
      ∑ a, endTensor ℂ V W (loopAct C q V (toLoop C q (x C q 1 a 0)))
        (loopAct C q W (loopF C q a A))) with hR
  set Δe := extendBorel ρ e with hΔe
  have hΔe' : Δe = endTensor ℂ V W (loopAct C q V e) (loopAct C q W k) +
      endTensor ℂ V W 1 (loopAct C q W e) := by
    rw [hΔe, loopAct, loopAct, extendBorel_apply _ he, extendBorel_apply _ he,
      extendBorel_apply _ he, extendBorel_apply _ hk]
    exact H.ee i
  have heF : endTensor ℂ V W (loopAct C q V e) (loopAct C q W k) ∈ tensorMaps (F 1) ⊤ :=
    endTensor_mem (hF.e_mem i) Submodule.mem_top
  have hΔF : Δe ∈ tensorMaps (F 0) ⊤ := by
    rw [hΔe']
    exact add_mem (QuantumAffine.tensorMaps_mono (hF.anti (by norm_num)) le_rfl heF)
      (hF.one_endTensor_mem _)
  have hleft : ∀ a, endTensor ℂ V W (loopAct C q V e) (loopAct C q W k) *
      endTensor ℂ V W (loopAct C q V (toLoop C q (x C q 1 a 0)))
        (loopAct C q W (loopF C q a A)) ∈ tensorMaps (F 2) ⊤ := fun a =>
    hF.tensorMaps_mul (by norm_num) heF (endTensor_mem (hF.e_mem a) Submodule.mem_top)
  have hright : ∀ a, endTensor ℂ V W (loopAct C q V (toLoop C q (x C q 1 a 0)))
        (loopAct C q W (loopF C q a A)) *
      endTensor ℂ V W (loopAct C q V e) (loopAct C q W k) ∈ tensorMaps (F 2) ⊤ := fun a =>
    hF.tensorMaps_mul (by norm_num) (endTensor_mem (hF.e_mem a) Submodule.mem_top) heF
  have hrest : Δe * R - c • (R * Δe) ∈ tensorMaps (F 2) ⊤ :=
    sub_mem (hF.tensorMaps_mul (m := 0) (n := 2) (by norm_num) hΔF hd)
      (Submodule.smul_mem _ _ (hF.tensorMaps_mul (m := 2) (n := 0) (by norm_num) hd hΔF))
  have hK : (loopKMon C q (μ + Pi.single i 1) : QuantumLoop C q) = loopKMon C q μ * k := by
    rw [loopKMon_add, Units.val_mul, loopKMon_single]
  have hkK : loopAct C q W k * loopAct C q W (loopKMon C q μ) =
      loopAct C q W (loopKMon C q μ) * loopAct C q W k := by
    rw [loopAct, ← extendBorel_mul _ hk (loopKMon_mem_borel μ),
      ← extendBorel_mul _ (loopKMon_mem_borel μ) hk, loopKMon_val]
    simp only [k, ← map_mul, (commute_k_kWeight 1 i μ).eq]
  have heK : loopAct C q W e * loopAct C q W (loopKMon C q μ) =
      c • (loopAct C q W (loopKMon C q μ) * loopAct C q W e) := by
    rw [loopAct, ← extendBorel_mul _ he (loopKMon_mem_borel μ),
      ← extendBorel_mul _ (loopKMon_mem_borel μ) he, ← map_smul, e_mul_loopKMon]
  have hVA : loopAct C q V (e * A) = loopAct C q V e * loopAct C q V A ∧
      loopAct C q V (A * e) = loopAct C q V A * loopAct C q V e :=
    ⟨extendBorel_mul _ he hb, extendBorel_mul _ hb he⟩
  have hWA : loopAct C q W (e * A) = loopAct C q W e * loopAct C q W A ∧
      loopAct C q W (A * e) = loopAct C q W A * loopAct C q W e :=
    ⟨extendBorel_mul _ he hb, extendBorel_mul _ hb he⟩
  have hWY : ∀ a, loopAct C q W (loopF C q a (e * A - c • (A * e))) =
      loopAct C q W e * loopAct C q W (loopF C q a A) -
        c • (loopAct C q W (loopF C q a A) * loopAct C q W e) +
        if a = i then loopAct C q W k * loopAct C q W A -
          c • (loopAct C q W A * loopAct C q W k) else 0 := fun a => by
    rw [hY', map_add, map_sub, map_smul, apply_ite (loopAct C q W), map_zero, map_sub, map_smul]
    simp only [loopAct, extendBorel_mul _ he (hY a), extendBorel_mul _ (hY a) he,
      extendBorel_mul _ hk hb, extendBorel_mul _ hb hk]
  convert add_mem hrest ((tensorMaps (F 2) ⊤).sum_mem (t := Finset.univ) fun a _ =>
    sub_mem (hleft a) (Submodule.smul_mem _ c (hright a))) using 1
  simp only [hWY, map_add, apply_ite (endTensor ℂ V W _), map_zero, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    extendBorel_mul _ he hb, extendBorel_mul _ hb he, ← hΔe, hVA, hWA, hK]
  rw [show loopAct C q W ((loopKMon C q μ : QuantumLoop C q) * k) =
    loopAct C q W (loopKMon C q μ) * loopAct C q W k from
      extendBorel_mul _ (loopKMon_mem_borel μ) hk,
    show extendBorel ρ A = R + (endTensor ℂ V W (loopAct C q V A) (loopAct C q W (loopKMon C q μ)) +
      endTensor ℂ V W 1 (loopAct C q W A) +
      ∑ a, endTensor ℂ V W (loopAct C q V (toLoop C q (x C q 1 a 0)))
        (loopAct C q W (loopF C q a A))) from by rw [hR]; abel, hΔe']
  simp only [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, smul_add, Finset.smul_sum,
    Finset.sum_sub_distrib, endTensor_mul, one_mul, mul_one, map_smul, hkK, heK,
    Finset.sum_add_distrib, e]
  module

omit hF in
/-- **The base point**: `e_0` has the shape of its weight. -/
theorem eZero_mem_shapeSpace
    (hlow : ∀ a, Commute (toLoop C q (QuantumAffine.eZero C q l j))
      (toLoop C q (x C q (-1) a 0)))
    (hwt : toLoop C q (QuantumAffine.eZero C q l j) ∈ loopWeight C q (-pathSum l j)) :
    toLoop C q (QuantumAffine.eZero C q l j) ∈ shapeSpace C q V W F ρ (-pathSum l j) := by
  have hb := toLoop_eZero_mem_borel (q := q) H.path
  have h0 : ∀ a, loopF C q a (toLoop C q (QuantumAffine.eZero C q l j)) = 0 := fun a => by
    rw [loopF_apply, (hlow a).eq, sub_self, smul_zero]
  refine mem_shapeSpace.2 ⟨hwt, hb, fun a => (h0 a).symm ▸ zero_mem _, ?_⟩
  have hK : (⟨(loopKMon C q (-pathSum l j) : QuantumLoop C q), loopKMon_mem_borel _⟩ : borel C q) =
      Borel.kZero C q 1 := Subtype.ext <| by
    change toLoop C q _ = toLoop C q _
    rw [kWeight, H.path.2]
    congr 3
    ext x
    simp
  have he := H.eZero
  rw [shapeDefect_apply]
  simp only [h0, map_zero, Finset.sum_const_zero, add_zero, loopAct, extendBorel_apply _ hb,
    extendBorel_apply _ (loopKMon_mem_borel (C := C) (q := q) (-pathSum l j)), hK, he, sub_self,
    zero_mem]

end IsBorelTensor

end GarsideBaxter.QChar
