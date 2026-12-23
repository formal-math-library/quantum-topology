import Canon.Lemmas.GarsideBaxter.Borel.Action
import Canon.Lemmas.GarsideBaxter.Borel.DrinfeldModes
import Canon.Lemmas.GarsideBaxter.Borel.Weights
import Canon.Lemmas.GarsideBaxter.QChar.TensorSeries

/-!
# Triangularity on weight spaces

A height on weights that rises by one along each simple root filters the maps of a module over
the Borel algebra.  So on a tensor product `V ⊗ W` with `Δe = e ⊗ k + 1 ⊗ e` each `φ⁺_{i,n}` is the
mode of the product of the two series up to a map that sends `V_a ⊗ W` to higher `V_b ⊗ W`.

## Main statements

* `GarsideBaxter.QChar.exists_weightHeight`.
* `GarsideBaxter.QChar.exists_triangular_phi`.
-/

open Module TensorProduct QuantumGroup QuantumGroup.QuantumAffine
open QuantumAffine (raisingMaps endTensor tensorMaps apply_mem_of_tensorMaps
  isFiltration_raisingMaps mem_raisingMaps_of_shift mem_adWeight)
open GarsideBaxter.Borel (rootWeight act phiPlus)

namespace GarsideBaxter.QChar

variable {I : Type} [Fintype I] {C : CartanDatum I} {q : ℂˣ}

/-- The relation of differing by an element of the root lattice. -/
def rootCoset (C : CartanDatum I) (q : ℂˣ) : Setoid (I → ℂˣ) where
  r a b := ∃ β : I → ℤ, b = a * rootWeight C q β
  iseqv :=
    { refl := fun a => ⟨0, by simp⟩
      symm := fun ⟨β, h⟩ => ⟨-β, by
        rw [h, Borel.rootWeight_neg, mul_inv_cancel_right]⟩
      trans := fun ⟨β, h⟩ ⟨γ, h'⟩ => ⟨β + γ, by
        rw [h', h, Borel.rootWeight_add, mul_assoc]⟩ }

/-- **A height on the weights.** It rises by `∑ β` along `ᾱ^β`. -/
theorem exists_weightHeight (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q) :
    ∃ H : (I → ℂˣ) → ℚ, ∀ ω (β : I → ℤ), H (ω * rootWeight C q β) = H ω + ∑ i, (β i : ℚ) := by
  have h : ∀ ω : I → ℂˣ,
      ∃ β : I → ℤ, ω = (Quotient.mk (rootCoset C q) ω).out * rootWeight C q β :=
    fun ω => Quotient.mk_out (s := rootCoset C q) ω
  choose b hb using h
  refine ⟨fun ω => ∑ i, (b ω i : ℚ), fun ω β => ?_⟩
  have hcls : Quotient.mk (rootCoset C q) (ω * rootWeight C q β) = Quotient.mk _ ω :=
    (Quotient.sound (s := rootCoset C q) ⟨β, rfl⟩).symm
  have heq : b (ω * rootWeight C q β) = b ω + β := by
    refine Borel.rootWeight_injective hC hq
      (mul_left_cancel (a := (Quotient.mk (rootCoset C q) ω).out) ?_)
    have h1 := hb (ω * rootWeight C q β)
    rw [hcls] at h1
    rw [← h1, Borel.rootWeight_add, ← mul_assoc, ← hb ω]
  simp [heq, Finset.sum_add_distrib]

variable [DecidableEq I]

variable (C q) in
/-- The vectors of height `h`: the sum of the weight spaces of the weights of that height. -/
noncomputable def weightHeightSpace (H : (I → ℂˣ) → ℚ) (V : Type*) [AddCommGroup V] [Module ℂ V]
    [Module (borel C q) V] [IsScalarTower ℂ (borel C q) V] (h : ℚ) : Submodule ℂ V :=
  ⨆ ω ∈ {ω : I → ℂˣ | H ω = h}, QuantumAffine.Borel.weightSpace C q V ω

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [Module (borel C q) V]
  [IsScalarTower ℂ (borel C q) V] [AddCommGroup W] [Module ℂ W]
  [Module (borel C q) W] [IsScalarTower ℂ (borel C q) W]

/-- The linear extension agrees with the extension by zero on the Borel algebra. -/
theorem loopAct_eq_act {u : QuantumLoop C q} (hu : u ∈ borel C q) :
    loopAct C q V u = act C q V u := by
  rw [loopAct, extendBorel_apply _ hu]
  exact (Borel.act_coe (⟨u, hu⟩ : borel C q)).symm

/-- Raising by the height is a filtration in which an element of weight `μ` has degree `∑ μ`. -/
theorem isRootFiltration_weightHeight {H : (I → ℂˣ) → ℚ}
    (hH : ∀ ω (β : I → ℤ), H (ω * rootWeight C q β) = H ω + ∑ i, (β i : ℚ)) :
    IsRootFiltration C q (raisingMaps (weightHeightSpace C q H V)) :=
  { isFiltration_raisingMaps with
    weight_mem := fun μ u hu hμ => mem_raisingMaps_of_shift fun h => by
      change weightHeightSpace C q H V h ≤ (weightHeightSpace C q H V _).comap (loopAct C q V u)
      refine iSup₂_le fun ω hω v hv => ?_
      rw [Submodule.mem_comap, loopAct_eq_act hu]
      refine Submodule.mem_iSup_of_mem (ω * rootWeight C q μ) (Submodule.mem_iSup_of_mem ?_
        (Borel.act_apply_mem_weightSpace hu (mem_adWeight.1 hμ) hv))
      rw [Set.mem_ofPred_eq, hH, hω, Int.cast_sum] }

/-- The bracket along a path to the highest root is killed by every `ad f`. -/
theorem adF_lowerWord_eq_zero (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) {l : List I} {j : I} (hp : IsHighestRootPath C l j) (b : I) :
    Borel.adF C q b (Borel.lowerWord C q l j) = 0 := by
  rw [Borel.lowerWord_eq_eZero_mul]
  exact Borel.toLoop_adF_highest hC hind hq hp b

/-- The bracket along a path to the highest root generates every `x⁻_{m,1}` under the `ad e`. -/
theorem x_one_mem_of_lowerWord_mem (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) {l : List I} {j : I} (hp : IsHighestRootPath C l j)
    (S : Submodule ℂ (QuantumLoop C q)) (hS : ∀ b, ∀ y ∈ S, Borel.adE C q b y ∈ S)
    (hy : Borel.lowerWord C q l j ∈ S) (m : I) : toLoop C q (x C q (-1) m 1) ∈ S :=
  Adjoint.foldr_x_mem_of_adE_stable Borel.toLoop_cHalf hC (Borel.not_isOfFinOrder_qPow hq) hind hp
    S hS hy [] m

/-- **Triangularity of the Cartan series on weight spaces.** -/
theorem exists_triangular_phi (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) {H : (I → ℂˣ) → ℚ}
    (hH : ∀ ω (β : I → ℤ), H (ω * rootWeight C q β) = H ω + ∑ i, (β i : ℚ))
    (ρ : borel C q →ₐ[ℂ] End ℂ (V ⊗[ℂ] W))
    (hk : ∀ s i, ρ (QuantumAffine.Borel.k C q s i) = TensorProduct.map
      (Algebra.lsmul ℂ ℂ V (QuantumAffine.Borel.k C q s i))
      (Algebra.lsmul ℂ ℂ W (QuantumAffine.Borel.k C q s i)))
    (he : ∀ i, ρ (QuantumAffine.Borel.e C q i) =
      TensorProduct.map (Algebra.lsmul ℂ ℂ V (QuantumAffine.Borel.e C q i))
        (Algebra.lsmul ℂ ℂ W (QuantumAffine.Borel.k C q 1 i)) +
      TensorProduct.map 1 (Algebra.lsmul ℂ ℂ W (QuantumAffine.Borel.e C q i)))
    (he0 : ∀ l j (hp : IsHighestRootPath C l j),
      ρ ⟨toLoop C q (eZero C q l j), toLoop_eZero_mem_borel hp⟩ =
        TensorProduct.map (Algebra.lsmul ℂ ℂ V (⟨toLoop C q (eZero C q l j),
            toLoop_eZero_mem_borel hp⟩ : borel C q))
          (Algebra.lsmul ℂ ℂ W (QuantumAffine.Borel.kZero C q 1)) +
        TensorProduct.map 1 (Algebra.lsmul ℂ ℂ W (⟨toLoop C q (eZero C q l j),
            toLoop_eZero_mem_borel hp⟩ : borel C q)))
    (i : I) (n : ℕ) (hφ : toLoop C q (phi C q 1 i (n : ℤ)) ∈ borel C q) (a : I → ℂˣ)
    {z : V ⊗[ℂ] W} (hz : z ∈ LinearMap.range
      (TensorProduct.map (QuantumAffine.Borel.weightSpace C q V a).subtype LinearMap.id)) :
    ρ ⟨_, hφ⟩ z - ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal n,
        TensorProduct.map (phiPlus C q V i ab.1) (phiPlus C q W i ab.2) z ∈
      ⨆ b ∈ {b : I → ℂˣ | H a < H b}, LinearMap.range
        (TensorProduct.map (QuantumAffine.Borel.weightSpace C q V b).subtype LinearMap.id) := by
  obtain ⟨l, j, hp⟩ := Borel.exists_isHighestRootPath hC hind hq
  have hq' := Borel.not_isOfFinOrder_qPow (C := C) hq
  have HT : IsBorelTensor C q ρ l j := ⟨hp, hk, he, he0 l j hp⟩
  set F := raisingMaps (weightHeightSpace C q H V)
  have hF : IsRootFiltration C q F := isRootFiltration_weightHeight hH
  have hmain := HT.phi_sub_mem hF hC hq' (adF_lowerWord_eq_zero hC hind hq hp)
    (x_one_mem_of_lowerWord_mem hC hind hq hp) i n
  have hphi := HT.phi_mem_borel hF hC hq' (adF_lowerWord_eq_zero hC hind hq hp)
    (x_one_mem_of_lowerWord_mem hC hind hq hp) i
  rw [extendBorel_apply _ hφ] at hmain
  have hval : ρ ⟨_, hφ⟩ z - ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal n,
      TensorProduct.map (phiPlus C q V i ab.1) (phiPlus C q W i ab.2) z =
      (ρ ⟨_, hφ⟩ - ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal n,
        endTensor ℂ V W (loopAct C q V (toLoop C q (phi C q 1 i (ab.1 : ℤ))))
          (loopAct C q W (toLoop C q (phi C q 1 i (ab.2 : ℤ))))) z := by
    rw [LinearMap.sub_apply, LinearMap.sum_apply]
    simp only [loopAct_eq_act (hphi _), phiPlus, QuantumAffine.endTensor_apply]
  rw [hval]
  refine apply_mem_of_tensorMaps (LinearMap.applyₗ z) (fun f hf g _ => ?_) hmain
  clear hval
  obtain ⟨u, rfl⟩ := hz
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add u w hu hw => simp only [map_add] at *; exact add_mem hu hw
  | tmul v w =>
    have hle : (⨆ h' ∈ Set.Ici (H a + ((1 : ℤ) : ℚ)), weightHeightSpace C q H V h') ≤
        (⨆ b ∈ {b : I → ℂˣ | H a < H b}, LinearMap.range
          (TensorProduct.map (QuantumAffine.Borel.weightSpace C q V b).subtype LinearMap.id)).comap
          ((TensorProduct.mk ℂ V W).flip (g w)) :=
      iSup₂_le fun h' hh' => iSup₂_le fun b hb p hp =>
        Submodule.mem_iSup_of_mem b (Submodule.mem_iSup_of_mem
          (show H a < H b from hb ▸ lt_of_lt_of_le (lt_add_of_pos_right _ (by norm_num))
            (Set.mem_Ici.1 hh')) ⟨⟨p, hp⟩ ⊗ₜ g w, rfl⟩)
    have hv : (v : V) ∈ weightHeightSpace C q H V (H a) :=
      Submodule.mem_iSup_of_mem a (Submodule.mem_iSup_of_mem rfl v.2)
    simpa [QuantumAffine.endTensor_apply] using hle (hf _ _ hv)

end GarsideBaxter.QChar
