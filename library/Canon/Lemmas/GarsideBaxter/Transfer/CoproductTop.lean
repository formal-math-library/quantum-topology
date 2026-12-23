/-
The coproduct of the lowering currents at a top vector.
-/
import Canon.Lemmas.GarsideBaxter.QChar.Triangular
import Canon.Lemmas.GarsideBaxter.Transfer.GradingTwist
import Canon.Lemmas.GarsideBaxter.Transfer.SeriesIntertwiner

/-!
# The coproduct of `x⁻_{i,r}` at a top vector

Modulo maps that raise the first factor, the coproduct `Δe = e ⊗ k + 1 ⊗ e` sends `x⁻_{i,r+1}` to
`x⁻_{i,r+1} ⊗ 1 + ∑ φ⁺_{i,a} ⊗ x⁻_{i,b+1}`.  A vector with no weight of larger height above it is
killed by those maps, so there the values of the opposite coproduct on `V(a) ⊗ W`, and of the
coproduct with the top vector in `W`, are exactly these sums.

## Main statements

* `GarsideBaxter.Transfer.opCoproductEnd_lowering_top`.
* `GarsideBaxter.Transfer.coproductEnd_lowering_top`.
-/

open Module TensorProduct QuantumGroup QuantumGroup.QuantumAffine
open QuantumAffine (endTensor endTensor_apply apply_mem_of_tensorMaps mem_adWeight)
open GarsideBaxter.Borel (rootWeight scaleBorel eNought)

namespace GarsideBaxter.Transfer

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

section raising

variable (C q) (A : Type*) [AddCommGroup A] [Module ℂ A] [Module (borel C q) A]
  [IsScalarTower ℂ (borel C q) A]

/-- The maps that send each weight space into the sum of those higher by roots of height at least
`n`. -/
noncomputable def rootRaisingMaps (n : ℤ) : Submodule ℂ (End ℂ A) where
  carrier := {a | ∀ ω, ∀ v ∈ QuantumAffine.Borel.weightSpace C q A ω,
    a v ∈ ⨆ γ ∈ {γ : I → ℤ | n ≤ ∑ i, γ i},
      QuantumAffine.Borel.weightSpace C q A (ω * rootWeight C q γ)}
  add_mem' ha hb ω v hv := add_mem (ha ω v hv) (hb ω v hv)
  zero_mem' _ _ _ := zero_mem _
  smul_mem' c _ ha ω v hv := Submodule.smul_mem _ c (ha ω v hv)

/-- They form a filtration in which an element of weight `μ` has degree `∑ μ`. -/
theorem isRootFiltration_rootRaisingMaps :
    QChar.IsRootFiltration C q (rootRaisingMaps C q A) where
  anti m n hmn a ha ω v hv :=
    (biSup_mono fun γ hγ => le_trans hmn hγ :
      (⨆ γ ∈ {γ : I → ℤ | n ≤ ∑ i, γ i}, QuantumAffine.Borel.weightSpace C q A
          (ω * rootWeight C q γ)) ≤
        ⨆ γ ∈ {γ : I → ℤ | m ≤ ∑ i, γ i}, QuantumAffine.Borel.weightSpace C q A
          (ω * rootWeight C q γ)) (ha ω v hv)
  mul_mem {m n a b} ha hb ω v hv := by
    refine (iSup₂_le fun γ hγ w hw => ?_ :
      (⨆ γ ∈ {γ : I → ℤ | n ≤ ∑ i, γ i}, QuantumAffine.Borel.weightSpace C q A
          (ω * rootWeight C q γ)) ≤
        (⨆ γ ∈ {γ : I → ℤ | m + n ≤ ∑ i, γ i}, QuantumAffine.Borel.weightSpace C q A
          (ω * rootWeight C q γ)).comap a) (hb ω v hv)
    refine (iSup₂_le fun δ hδ => ?_ :
      (⨆ δ ∈ {δ : I → ℤ | m ≤ ∑ i, δ i}, QuantumAffine.Borel.weightSpace C q A
          (ω * rootWeight C q γ * rootWeight C q δ)) ≤
        ⨆ γ ∈ {γ : I → ℤ | m + n ≤ ∑ i, γ i}, QuantumAffine.Borel.weightSpace C q A
          (ω * rootWeight C q γ)) (ha _ w hw)
    rw [mul_assoc, ← Borel.rootWeight_add]
    refine le_iSup₂_of_le (γ + δ) ?_ le_rfl
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Finset.sum_add_distrib] at hγ hδ ⊢
    omega
  one_mem ω v hv :=
    Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem (by simp) (by simpa using hv))
  weight_mem μ u hu hμ ω v hv := by
    refine Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem
      (show μ ∈ {γ : I → ℤ | ∑ i, μ i ≤ ∑ i, γ i} by simp) ?_)
    rw [QChar.loopAct_eq_act hu]
    exact Borel.act_apply_mem_weightSpace hu (mem_adWeight.1 hμ) hv

end raising

variable (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)
include hC hind hq

/-- The value of `x⁻_{i,r+1}` at a top vector of the first factor, for an action on `A ⊗ B` by
`Δe = e ⊗ k + 1 ⊗ e`. -/
theorem lowering_tmul_of_top {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B]
    [Module ℂ B] (f : borel C q →ₐ[ℂ] End ℂ A) (g : borel C q →ₐ[ℂ] End ℂ B)
    (ρ : borel C q →ₐ[ℂ] End ℂ (A ⊗[ℂ] B))
    (hk : ∀ s i, ρ (QuantumAffine.Borel.k C q s i) = endTensor ℂ A B
      (f (QuantumAffine.Borel.k C q s i)) (g (QuantumAffine.Borel.k C q s i)))
    (he : ∀ i, ρ (QuantumAffine.Borel.e C q i) =
      endTensor ℂ A B (f (QuantumAffine.Borel.e C q i)) (g (QuantumAffine.Borel.k C q 1 i)) +
        endTensor ℂ A B 1 (g (QuantumAffine.Borel.e C q i)))
    {p : {p : List I × I // IsHighestRootPath C p.1 p.2}}
    (he0 : ρ (eNought C q p) =
      endTensor ℂ A B (f (eNought C q p)) (g (QuantumAffine.Borel.kZero C q 1)) +
        endTensor ℂ A B 1 (g (eNought C q p)))
    {ω : I → ℂˣ} {u : A} (hu : ∀ i, f (QuantumAffine.Borel.k C q 1 i) u = (ω i : ℂ) • u)
    (htop : ∀ γ : I → ℤ, 0 < ∑ i, γ i → ∀ u' : A,
      (∀ i, f (QuantumAffine.Borel.k C q 1 i) u' =
        ((ω * rootWeight C q γ : I → ℂˣ) i : ℂ) • u') → u' = 0)
    (i : I) (hx : ∀ n : ℕ, toLoop C q (x C q (-1) i ((n + 1 : ℕ) : ℤ)) ∈ borel C q)
    (hφ : ∀ n : ℕ, toLoop C q (phi C q 1 i (n : ℤ)) ∈ borel C q) (r : ℕ) (b : B) :
    ρ ⟨_, hx r⟩ (u ⊗ₜ b) = f ⟨_, hx r⟩ u ⊗ₜ b +
      ∑ mn ∈ Finset.HasAntidiagonal.antidiagonal r,
        f ⟨_, hφ mn.1⟩ u ⊗ₜ g ⟨_, hx mn.2⟩ b := by
  let _ : Module (borel C q) A := Module.compHom A f.toRingHom
  let _ : Module (borel C q) B := Module.compHom B g.toRingHom
  have : IsScalarTower ℂ (borel C q) A :=
    ⟨fun c y v => (LinearMap.congr_fun (map_smul f c y) v : _)⟩
  have : IsScalarTower ℂ (borel C q) B :=
    ⟨fun c y v => (LinearMap.congr_fun (map_smul g c y) v : _)⟩
  have hq' := Borel.not_isOfFinOrder_qPow (C := C) hq
  obtain ⟨⟨l, j⟩, hp⟩ := p
  have HT : QChar.IsBorelTensor C q ρ l j := ⟨hp, hk, he, he0⟩
  have h := HT.x_succ_sub_mem (isRootFiltration_rootRaisingMaps C q A) hC hq'
    (QChar.adF_lowerWord_eq_zero hC hind hq hp) (QChar.x_one_mem_of_lowerWord_mem hC hind hq hp)
    i r
  rw [QChar.extendBorel_apply _ (hx r)] at h
  have h0 := apply_mem_of_tensorMaps (X := ⊥) (LinearMap.applyₗ (u ⊗ₜ b)) (fun a ha c _ => by
    have hau : a u = 0 := by
      refine (Submodule.mem_bot ℂ).1 ((iSup₂_le fun γ hγ u' hu' => ?_ :
        (⨆ γ ∈ {γ : I → ℤ | 1 ≤ ∑ i, γ i}, QuantumAffine.Borel.weightSpace C q A
          (ω * rootWeight C q γ)) ≤ ⊥) (ha ω u (Borel.mem_weightSpace_iff.2 hu)))
      exact (Submodule.mem_bot ℂ).2
        (htop γ (by simpa [Int.lt_iff_add_one_le] using hγ) u' (Borel.mem_weightSpace_iff.1 hu'))
    simp [endTensor_apply, hau]) h
  rw [Submodule.mem_bot, LinearMap.applyₗ_apply_apply, LinearMap.sub_apply, sub_eq_zero] at h0
  rw [h0, LinearMap.add_apply, LinearMap.sum_apply]
  simp only [QChar.loopAct, QChar.extendBorel_apply _ (hx _), QChar.extendBorel_apply _ (hφ _),
    endTensor_apply, TensorProduct.map_tmul]
  rfl

omit hC hind hq in
/-- The coproduct of the element `e_0` along the path of a pair of node zero. -/
theorem IsNodeCoproduct.exists_map_eNought {Δ : borel C q →ₐ[ℂ] borel C q ⊗[ℂ] borel C q}
    {e₀ : borel C q} {f₀ : QuantumLoop C q} (hΔ : IsNodeCoproduct e₀ Δ)
    (hp : IsNodeZeroPair C q e₀ f₀) : ∃ p, Δ (eNought C q p) =
      eNought C q p ⊗ₜ 1 + QuantumAffine.Borel.kZero C q 1 ⊗ₜ eNought C q p := by
  obtain ⟨l, j, hlj, ⟨c, hc⟩, -, -⟩ := isNodeZeroPair_iff.1 hp
  refine ⟨⟨(l, j), hlj⟩, ?_⟩
  have h : eNought C q ⟨(l, j), hlj⟩ = ((c⁻¹ : ℂˣ) : ℂ) • nodeE C q e₀ none :=
    Subtype.ext <| by
      rw [Subalgebra.coe_smul, nodeE, hc, smul_smul, Units.inv_mul, one_smul]
      rfl
  rw [h, map_smul, hΔ.map_nodeE, smul_add, smul_tmul', ← tmul_smul]
  rfl

omit hC hind hq in
/-- A node coproduct makes the `k_i^{±1}` group-like. -/
theorem IsNodeCoproduct.map_k {Δ : borel C q →ₐ[ℂ] borel C q ⊗[ℂ] borel C q} {e₀ : borel C q}
    (hΔ : IsNodeCoproduct e₀ Δ) (s : ℤˣ) (i : I) :
    Δ (QuantumAffine.Borel.k C q s i) =
      QuantumAffine.Borel.k C q s i ⊗ₜ QuantumAffine.Borel.k C q s i := by
  rw [show QuantumAffine.Borel.k C q s i = _ from nodeK_eq_torus (C := C) (q := q) s (some i)]
  exact hΔ.map_torus _

variable {Δ : borel C q →ₐ[ℂ] borel C q ⊗[ℂ] borel C q} {e₀ : borel C q} {f₀ : QuantumLoop C q}
  (hΔ : IsNodeCoproduct e₀ Δ) (hp : IsNodeZeroPair C q e₀ f₀)
  {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (borel C q) V]
  [IsScalarTower ℂ (borel C q) V] {W : TypeOneModule C q}
include hΔ hp

/-- **The opposite coproduct of `x⁻_{i,r+1}` on `V(a) ⊗ W` at a top vector of `V`.** -/
theorem opCoproductEnd_lowering_top (a : ℂˣ) {ω : I → ℂˣ} {v : V}
    (hv : v ∈ QuantumAffine.Borel.weightSpace C q V ω)
    (htop : ∀ γ : I → ℤ, 0 < ∑ i, γ i →
      QuantumAffine.Borel.weightSpace C q V (ω * rootWeight C q γ) = ⊥)
    (i : I) (r : ℕ) (hx : toLoop C q (x C q (-1) i ((r + 1 : ℕ) : ℤ)) ∈ borel C q) (w : W) :
    opCoproductEnd Δ V W a ⟨_, hx⟩ (v ⊗ₜ w) =
      (a : ℂ) ^ (r + 1) • (Borel.xMinus C q V i ((r + 1 : ℕ) : ℤ) v ⊗ₜ w) +
        ∑ mn ∈ Finset.HasAntidiagonal.antidiagonal r,
          (a : ℂ) ^ mn.1 • (Borel.phiPlus C q V i mn.1 v ⊗ₜ
            W.loopEnd (toLoop C q (x C q (-1) i ((mn.2 + 1 : ℕ) : ℤ))) w) := by
  obtain ⟨p, hp0⟩ := hΔ.exists_map_eNought hp
  have hX : ∀ n : ℕ, toLoop C q (x C q (-1) i ((n + 1 : ℕ) : ℤ)) ∈ borel C q := fun n =>
    Borel.xMinus_mem_borel hC hind hq i (by omega)
  have hΦ : ∀ n : ℕ, toLoop C q (phi C q 1 i (n : ℤ)) ∈ borel C q := fun n =>
    Borel.phi_mem_borel hC hind hq i _
  let f := (Algebra.lsmul ℂ ℂ V).comp (scaleBorel a : borel C q ≃ₐ[ℂ] borel C q).toAlgHom
  let g := W.loopEnd.comp (borel C q).val
  have hfk : ∀ i (u : V), f (QuantumAffine.Borel.k C q 1 i) u =
      QuantumAffine.Borel.k C q 1 i • u := fun i u => by
    change scaleBorel a (QuantumAffine.Borel.k C q 1 i) • u = _
    rw [scaleBorel_k]
  refine (lowering_tmul_of_top hC hind hq f g (opCoproductEnd Δ V W a) (fun s j => ?_) (fun j => ?_)
    (p := p) ?_ (ω := ω) (u := v) (fun j => ?_) (fun γ hγ u hu => ?_) i hX hΦ r w).trans ?_
  · refine TensorProduct.ext' fun u w => ?_
    simp [opCoproductEnd, hΔ.map_k, f, g, endTensor_apply]
  · refine TensorProduct.ext' fun u w => ?_
    simp [opCoproductEnd, show Δ (QuantumAffine.Borel.e C q j) = _ from hΔ.map_nodeE (some j),
      nodeE, nodeK, f, g, endTensor_apply, add_comm]
  · refine TensorProduct.ext' fun u w => ?_
    simp [opCoproductEnd, hp0, f, g, endTensor_apply, add_comm]
  · rw [hfk]
    exact Borel.mem_weightSpace_iff.1 hv j
  · refine (Submodule.mem_bot ℂ).1 (htop γ hγ ▸ Borel.mem_weightSpace_iff.2 fun j => ?_)
    rw [← hfk]
    exact hu j
  · have hsx : ∀ n : ℕ, scaleBorel a ⟨_, hX n⟩ = (a : ℂ) ^ (n + 1) • ⟨_, hX n⟩ := fun n =>
      Subtype.ext (by simp [← zpow_natCast])
    have hsφ : ∀ n : ℕ, scaleBorel a ⟨_, hΦ n⟩ = (a : ℂ) ^ n • ⟨_, hΦ n⟩ := fun n =>
      Subtype.ext (by simp)
    simp only [f, g, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hsx, hsφ, map_smul,
      LinearMap.smul_apply, smul_tmul', Borel.xMinus, Borel.phiPlus, Borel.act_apply (hX _),
      Borel.act_apply (hΦ _)]
    rfl

/-- **The coproduct of `x⁻_{i,r+1}` on `V(a) ⊗ W` at a top vector of `W`.** -/
theorem coproductEnd_lowering_top (a : ℂˣ) {z : I → ℤ} {w : W}
    (hw : w ∈ QuantumAffine.weightSpace C q W z)
    (htop : ∀ γ : I → ℤ, 0 < ∑ i, γ i →
      QuantumAffine.weightSpace C q W (z + C.toWeight γ) = ⊥)
    (i : I) (r : ℕ) (hx : toLoop C q (x C q (-1) i ((r + 1 : ℕ) : ℤ)) ∈ borel C q) (v : V) :
    coproductEnd Δ V W a ⟨_, hx⟩ (v ⊗ₜ w) =
      v ⊗ₜ W.loopEnd (toLoop C q (x C q (-1) i ((r + 1 : ℕ) : ℤ))) w +
        ∑ mn ∈ Finset.HasAntidiagonal.antidiagonal r,
          (a : ℂ) ^ (mn.2 + 1) • (Borel.xMinus C q V i ((mn.2 + 1 : ℕ) : ℤ) v ⊗ₜ
            W.loopEnd (toLoop C q (phi C q 1 i (mn.1 : ℤ))) w) := by
  obtain ⟨p, hp0⟩ := hΔ.exists_map_eNought hp
  have hX : ∀ n : ℕ, toLoop C q (x C q (-1) i ((n + 1 : ℕ) : ℤ)) ∈ borel C q := fun n =>
    Borel.xMinus_mem_borel hC hind hq i (by omega)
  have hΦ : ∀ n : ℕ, toLoop C q (phi C q 1 i (n : ℤ)) ∈ borel C q := fun n =>
    Borel.phi_mem_borel hC hind hq i _
  let f := W.loopEnd.comp (borel C q).val
  let g := (Algebra.lsmul ℂ ℂ V).comp (scaleBorel a : borel C q ≃ₐ[ℂ] borel C q).toAlgHom
  let ρ : borel C q →ₐ[ℂ] End ℂ (W ⊗[ℂ] V) :=
    (LinearEquiv.conjAlgEquiv ℂ (TensorProduct.comm ℂ V W)).toAlgHom.comp (coproductEnd Δ V W a)
  have hfk : ∀ j (u : W), f (QuantumAffine.Borel.k C q 1 j) u =
      QuantumAffine.k C q 1 j • u := fun j u => Baxter.loopEnd_toLoop_apply W _ u
  have h := lowering_tmul_of_top hC hind hq f g ρ (fun s j => ?_) (fun j => ?_) (p := p) ?_
    (ω := QuantumAffine.Borel.weightCharacter C q z) (u := w) (fun j => ?_) (fun γ hγ u hu => ?_)
    i hX hΦ r v
  · have h' := congrArg (TensorProduct.comm ℂ W V) h
    rw [show ρ ⟨_, hx⟩ (w ⊗ₜ v) =
      TensorProduct.comm ℂ V W (coproductEnd Δ V W a ⟨_, hx⟩ (v ⊗ₜ w)) from rfl] at h'
    simp only [TensorProduct.comm_comm, map_add, map_sum, TensorProduct.comm_tmul] at h'
    rw [h']
    have hsx : ∀ n : ℕ, scaleBorel a ⟨_, hX n⟩ = (a : ℂ) ^ (n + 1) • ⟨_, hX n⟩ := fun n =>
      Subtype.ext (by simp [← zpow_natCast])
    simp only [f, g, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hsx, map_smul,
      LinearMap.smul_apply, smul_tmul', Borel.xMinus, Borel.act_apply (hX _)]
    rfl
  · refine TensorProduct.ext' fun u w => ?_
    simp [ρ, coproductEnd, hΔ.map_k, f, g, endTensor_apply]
  · refine TensorProduct.ext' fun u w => ?_
    simp [ρ, coproductEnd, show Δ (QuantumAffine.Borel.e C q j) = _ from hΔ.map_nodeE (some j),
      nodeE, nodeK, f, g, endTensor_apply, add_comm]
  · refine TensorProduct.ext' fun u w => ?_
    simp [ρ, coproductEnd, hp0, f, g, endTensor_apply, add_comm]
  · rw [hfk]
    exact hw j
  · refine (Submodule.mem_bot ℂ).1 (htop γ hγ ▸ fun j => ?_)
    rw [← hfk, hu j, rootWeight, Pi.mul_apply, QuantumAffine.Borel.weightCharacter,
      QuantumAffine.Borel.weightCharacter, Pi.add_apply, zpow_add]

end GarsideBaxter.Transfer
