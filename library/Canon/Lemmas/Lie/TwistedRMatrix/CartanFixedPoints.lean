import Canon.Lemmas.Lie.TrigonometricRMatrix.HighestRootUnique
import Canon.Lemmas.Lie.TrigonometricRMatrix.LoopLabels
import Canon.Lemmas.Lie.TrigonometricRMatrix.LoopLines
import Canon.Lemmas.Lie.TwistedRMatrix.CoxeterTriple

/-!
# Coxeter automorphisms with a Cartan subalgebra of fixed points

Let the fixed points of a Coxeter automorphism of a simple Lie algebra be a Cartan subalgebra; this
is the case of the trivial automorphism of the Dynkin diagram. Then the root spaces have degrees
between zero and the Coxeter number, which define a positive system of affine roots, and this system
is the standard one for some base. So the simple weights of the automorphism are the labels of the
extended diagram: the simple roots of the base and minus its highest root.

## Main results

* `FurtherNotions.IsCoxeterAutomorphism.exists_simpleWeights_eq_range`: the simple weights.
-/

noncomputable section

open Module LieModule LieAlgebra LieAlgebra.IsKilling LieAlgebra.BelavinDrinfeld

namespace LieAlgebra.IsKilling

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
  {H : LieSubalgebra ℂ g} [H.IsCartanSubalgebra]

/-- A base of the roots, along an automorphism of the Cartan subalgebra that permutes the roots. -/
theorem exists_base_height_eq (b : (rootSystem H).Base) (e : H ≃ₗ[ℂ] H) (σ : H.root ≃ H.root)
    (hσ : ∀ (β : H.root) (x : H), (σ β).1 (e x) = β.1 x) :
    ∃ b' : (rootSystem H).Base, ∀ β, b'.height β = b.height (σ β) := by
  classical
  have hroot : ∀ β, (rootSystem H).root β = e.dualMap ((rootSystem H).root (σ β)) := fun β ↦
    LinearMap.ext fun x ↦ (hσ β x).symm
  let s : Set H.root := σ.symm '' b.support
  have himage : (rootSystem H).root '' s =
      (e.dualMap : Dual ℂ H →+ Dual ℂ H) '' ((rootSystem H).root '' b.support) := by
    rw [Set.image_image, Set.image_image]
    refine Set.image_congr fun β _ ↦ ?_
    rw [hroot, Equiv.apply_symm_apply]
    rfl
  have hli : LinearIndepOn ℂ (rootSystem H).root s := by
    refine LinearIndepOn.image_of_comp σ.symm _ ?_
    rw [show (rootSystem H).root ∘ σ.symm = e.dualMap ∘ (rootSystem H).root from funext fun β ↦ by
      rw [Function.comp_apply, hroot, Equiv.apply_symm_apply]; rfl]
    exact b.linearIndepOn_root.map_injOn (e.dualMap : Dual ℂ H →ₗ[ℂ] Dual ℂ H)
      e.dualMap.injective.injOn
  have hsp : ∀ β, (rootSystem H).root β ∈ AddSubmonoid.closure ((rootSystem H).root '' s) ∨
      -(rootSystem H).root β ∈ AddSubmonoid.closure ((rootSystem H).root '' s) := fun β ↦ by
    rw [himage, ← AddMonoidHom.map_mclosure, hroot, ← map_neg]
    exact (b.root_mem_or_neg_mem (σ β)).imp (AddSubmonoid.mem_map_of_mem _)
      (AddSubmonoid.mem_map_of_mem _)
  have hsupp : (RootPairing.Base.mk' (rootSystem H) s hli hsp).support =
      b.support.map σ.symm.toEmbedding :=
    Finset.coe_injective (by rw [Finset.coe_map]; exact Set.Finite.coe_toFinset _)
  refine ⟨RootPairing.Base.mk' (rootSystem H) s hli hsp, fun β ↦ ?_⟩
  obtain ⟨f, -, -, hf⟩ := b.exists_root_eq_sum_int (σ β)
  rw [b.height_eq_sum hf, RootPairing.Base.height_eq_sum (f := fun j ↦ f (σ j)), hsupp,
    Finset.sum_map]
  · simp
  · rw [hsupp, Finset.sum_map, hroot, hf, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_zsmul, Equiv.coe_toEmbedding, hroot (σ.symm j), Equiv.apply_symm_apply]

end LieAlgebra.IsKilling

namespace FurtherNotions.IsCoxeterAutomorphism

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsSimple ℂ g]
  {C : g ≃ₗ⁅ℂ⁆ g} {h : ℕ} {H : LieSubalgebra ℂ g} [H.IsCartanSubalgebra]
  (hC : IsCoxeterAutomorphism C h H)
include hC

/-- A root space lies in one degree. -/
theorem exists_rootSpace_le (β : H.root) :
    ∃ n : ℤ, (rootSpace H β.1).toSubmodule ≤ coxeterDegree C h n := by
  obtain ⟨x, hx, hx0⟩ := β.1.exists_ne_zero
  have hCx : C x ∈ rootSpace H β.1 := weightSpace_le_genWeightSpace g _ ((mem_weightSpace ..).2
    fun k ↦ by
      change ⁅(k : g), C x⁆ = _
      conv_lhs => rw [← (hC.mem_iff k).1 k.2, ← LieEquiv.map_lie,
        show ⁅(k : g), x⁆ = β.1 k • x from lie_eq_smul_of_mem_rootSpace hx k, map_smul])
  obtain ⟨c, hc⟩ := exists_smul_eq_of_mem_rootSpace (H.isNonZero_coe_root β) hx hx0 hCx
  have hpow : ∀ k : ℕ, ((C : g →ₗ[ℂ] g) ^ k) x = c ^ k • x := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul]
      change _ • C x = _
      rw [← hc, smul_smul, pow_succ]
  have hch : c ^ h = 1 := smul_left_injective ℂ hx0 (by
    simp only [← hpow, hC.pow_eq_one, Module.End.one_apply, one_smul])
  have := NeZero.mk hC.ne_zero
  obtain ⟨i, -, rfl⟩ := (Complex.isPrimitiveRoot_exp h hC.ne_zero).eq_pow_of_pow_eq_one hch
  exact ⟨i, rootSpace_le_of_mem_submodule hx hx0 (mem_coxeterDegree.2 (by rw [← hc, zpow_natCast]))⟩

/-- The degrees of the root spaces can be chosen additively. -/
theorem exists_degree (b : (rootSystem H).Base) :
    ∃ deg : H.root → ℤ, (∃ a : H, ∀ β : H.root, (deg β : ℂ) = β.1 a) ∧
      ∀ β : H.root, (rootSpace H β.1).toSubmodule ≤ coxeterDegree C h (deg β) := by
  classical
  have hV := hC.isPrincipalGrading.grading
  choose r hr using hC.exists_rootSpace_le
  obtain ⟨a, ha⟩ : ∃ a : H, ∀ i : b.support, i.1.1 a = (r i.1 : ℂ) := by
    refine ⟨(Module.evalEquiv ℂ H).symm
      (b.toWeightBasis.constr ℂ fun i : b.support ↦ (r i.1 : ℂ)), fun i ↦ ?_⟩
    have := Module.apply_evalEquiv_symm_apply ℂ H (b.toWeightBasis i)
      (b.toWeightBasis.constr ℂ fun i : b.support ↦ (r i.1 : ℂ))
    rwa [Basis.constr_basis, RootPairing.Base.toWeightBasis_apply] at this
  suffices ∀ β : H.root, ∃ n : ℤ, (n : ℂ) = β.1 a ∧
      (rootSpace H β.1).toSubmodule ≤ coxeterDegree C h n by
    choose deg h1 h2 using this
    exact ⟨deg, ⟨a, h1⟩, h2⟩
  intro β
  induction β using b.induction_add with
  | h₀ i ih =>
    obtain ⟨n, hn, hle⟩ := ih
    let := (rootSystem H).indexNeg
    rw [← RootPairing.indexNeg_neg]
    have hcoe : ((-i).1 : H → ℂ) = -(i.1 : H → ℂ) :=
      congrArg DFunLike.coe (BelavinDrinfeldTriple.root_neg i)
    refine ⟨-n, by rw [Int.cast_neg, hn, congrFun hcoe a]; rfl, ?_⟩
    obtain ⟨x, hx, hx0⟩ := i.1.exists_ne_zero
    obtain ⟨y, hy, hxy⟩ := exists_mem_rootSpace_neg_killingForm_eq_one hx hx0
    rw [← hcoe] at hy
    refine (hr (-i)).trans_eq (hV.eq_of_dvd ?_)
    rw [sub_neg_eq_add, add_comm]
    by_contra hd
    exact one_ne_zero (hxy.symm.trans (hV.form_eq_zero hd (hle hx) (hr (-i) hy)))
  | h₁ i hi => exact ⟨r i, (ha ⟨i, hi⟩).symm, hr i⟩
  | h₂ i j k hk ih hj =>
    obtain ⟨n, hn, hle⟩ := ih
    have hk' : (k.1 : H → ℂ) = i.1 + j.1 := funext fun h ↦ by
      simpa using LinearMap.congr_fun hk h
    refine ⟨n + r j, ?_, ?_⟩
    · rw [Int.cast_add, hn, congrFun hk' a, Pi.add_apply, ha ⟨j, hj⟩]
    · obtain ⟨u, hu, v, hv, huv⟩ :=
        exists_lie_ne_zero_of_add (H.isNonZero_coe_root i) (β := j.1) hk'
      refine rootSpace_le_of_mem_submodule ?_ huv (hV.lie_mem (hle hu) (hr j hv))
      rw [hk']
      exact lie_mem_genWeightSpace_of_mem_genWeightSpace hu hv

/-- The degrees of the root spaces between zero and the Coxeter number, for a base in which their
positive system of affine roots is the standard one. -/
theorem exists_degree_lt : ∃ (b : (rootSystem H).Base) (D : H.root → ℤ) (a : H),
    (∀ β, 0 < D β ∧ D β < h ∧ (rootSpace H β.1).toSubmodule ≤ coxeterDegree C h (D β)) ∧
      ∀ β, (D β : ℂ) = β.1 a + h * startLevel b β := by
  classical
  have hV := hC.isPrincipalGrading
  have hh : (0 : ℤ) < h := by have := hC.ne_zero; omega
  obtain ⟨b₀⟩ := RootPairing.nonempty_base (rootSystem H)
  obtain ⟨θ₀, hθ₀, -⟩ := existsUnique_forall_height_le b₀
  obtain ⟨deg, ⟨a, ha⟩, hdeg⟩ := hC.exists_degree b₀
  let q (β : H.root) : ℤ := -(deg β / h)
  let D (β : H.root) : ℤ := deg β + h * q β
  have hD : ∀ β, 0 < D β ∧ D β < h ∧ (rootSpace H β.1).toSubmodule ≤ coxeterDegree C h (D β) := by
    intro β
    have hDβ : D β = deg β % h := by
      simp only [D, q]
      rw [Int.emod_def]
      ring
    refine ⟨?_, hDβ ▸ Int.emod_lt_of_pos _ hh, ?_⟩
    · refine hDβ ▸ (Int.emod_nonneg _ hh.ne').lt_of_ne' fun h0 ↦ ?_
      obtain ⟨x, hx, hx0⟩ := β.1.exists_ne_zero
      have hxH : x ∈ H := hV.mem_of_zero x (hV.grading.eq_of_dvd (m := deg β) (n := 0)
        (by simpa using Int.dvd_of_emod_eq_zero h0) ▸ hdeg β hx)
      refine H.isNonZero_coe_root β (funext fun k ↦ (smul_eq_zero.1 ?_).resolve_right hx0)
      rw [← lie_eq_smul_of_mem_rootSpace hx k]
      exact hC.lie_eq_zero k k.2 x hxH
    · rw [hV.grading.add_mul_period]
      exact hdeg β
  have hq : IsLevelFunction q :=
    { neg := fun {α β} hαβ ↦ by
        have h1 : deg β = -deg α := Int.cast_injective (α := ℂ) (by
          push_cast
          rw [ha, ha]
          exact LinearMap.congr_fun hαβ a)
        have h2 : h * (q α + q β) = D α + D β := by simp only [D]; rw [h1]; ring
        have h3 := hD α
        have h4 := hD β
        have h5 : 0 < q α + q β := (mul_pos_iff_of_pos_left hh).1 (by omega)
        have h6 : q α + q β < 2 := lt_of_mul_lt_mul_left (a := (h : ℤ)) (by omega) hh.le
        omega
      add := fun {α β γ} hγ ↦ by
        have h1 : deg γ = deg α + deg β := Int.cast_injective (α := ℂ) (by
          push_cast
          rw [ha, ha, ha]
          exact LinearMap.congr_fun hγ a)
        have h2 : h * (q γ - q α - q β) = D γ - D α - D β := by simp only [D]; rw [h1]; ring
        have h3 := hD α
        have h4 := hD β
        have h5 := hD γ
        have h6 : q γ - q α - q β < 1 := lt_of_mul_lt_mul_left (a := (h : ℤ)) (by omega) hh.le
        omega }
  obtain ⟨-, e, t, -, hσ⟩ := exists_standard_level hθ₀ hq
  choose σ hσ hqσ using hσ
  have hσi : Function.Injective σ := fun α β h ↦ Subtype.ext (DFunLike.coe_injective
    (funext fun x ↦ by rw [← hσ α x, ← hσ β x, h]))
  obtain ⟨b, hb⟩ := exists_base_height_eq b₀ e
    (Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hσi)) hσ
  refine ⟨b, D, a + (h : ℂ) • t, hD, fun β ↦ ?_⟩
  have hlev : startLevel b β = startLevel b₀ (σ β) := by
    simp only [startLevel, RootPairing.Base.isPos_iff, hb]
    rfl
  rw [hlev, map_add, map_smul, ← hqσ, ← ha, smul_eq_mul]
  simp only [D]
  push_cast
  ring

/-- The simple weights are the roots of degree one. -/
theorem mem_simpleWeights_iff {D : H.root → ℤ}
    (hD : ∀ β, 0 < D β ∧ D β < h ∧ (rootSpace H β.1).toSubmodule ≤ coxeterDegree C h (D β))
    (γ : Dual ℂ H) : γ ∈ simpleWeights hC ↔ ∃ β : H.root, (rootSystem H).root β = γ ∧ D β = 1 := by
  have hV := hC.isPrincipalGrading
  obtain ⟨t, ht, htγ⟩ := hV.exists_killingForm_eq γ
  rw [simpleWeights, Set.mem_ofPred_eq, coxeterWeightSpace_eq htγ]
  constructor
  · intro hne
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hγ0 : γ ≠ 0 := fun h0 ↦ hV.ne_zero_of_isLoopWeight_one ⟨ht, hne⟩
      (hV.eq_zero_of_forall_killingForm ht fun k hk ↦ (htγ ⟨k, hk⟩).trans (by rw [h0]; rfl))
    have hxγ : x ∈ rootSpace H (γ : H → ℂ) := weightSpace_le_genWeightSpace g _
      ((mem_weightSpace ..).2 fun k ↦ ((mem_loopWeight.1 hx).2 k k.2).trans (by rw [htγ]))
    let χ : Weight ℂ H g := ⟨γ, fun h ↦ hx0 (by simpa [h] using hxγ)⟩
    have hχ : χ.IsNonZero := fun e ↦ hγ0 (DFunLike.coe_injective e)
    let β : H.root := ⟨χ, by simpa [LieSubalgebra.root] using hχ⟩
    refine ⟨β, rfl, ?_⟩
    have h1 := smul_left_injective ℂ hx0 ((mem_coxeterDegree.1 ((hD β).2.2 hxγ)).symm.trans
      (mem_coxeterDegree.1 (mem_loopWeight.1 hx).1))
    have h2 := ((Complex.isPrimitiveRoot_exp h hC.ne_zero).zpow_eq_one_iff_dvd (D β - 1)).1 (by
      rw [zpow_sub₀ (Complex.exp_ne_zero _), h1, div_self (zpow_ne_zero _ (Complex.exp_ne_zero _))])
    have h3 := Int.eq_zero_of_dvd_of_nonneg_of_lt (by have := hD β; omega)
      (by have := hD β; omega) h2
    omega
  · rintro ⟨β, rfl, hβ⟩
    obtain ⟨x, hx, hx0⟩ := β.1.exists_ne_zero
    refine (isLoopWeight_of_mem ht (mem_loopWeight.2 ⟨hβ ▸ (hD β).2.2 hx, fun k hk ↦ ?_⟩) hx0).2
    rw [htγ ⟨k, hk⟩]
    exact lie_eq_smul_of_mem_rootSpace hx ⟨k, hk⟩

/-- **The simple weights of the extended diagram.** If the fixed points of a Coxeter automorphism of
a simple Lie algebra are a Cartan subalgebra, then its simple weights are the simple roots of a base
and minus the highest root, and its Coxeter number is one more than the height of that root. -/
theorem exists_simpleWeights_eq_range :
    ∃ (b : (rootSystem H).Base) (θ : H.root) (hθ : ∀ β : H.root, b.height β ≤ b.height θ),
      simpleWeights hC = Set.range (extendedSimpleRoot b θ hθ) ∧ (h : ℤ) = b.height θ + 1 := by
  classical
  obtain ⟨b, D, a, hD, hDa⟩ := hC.exists_degree_lt
  obtain ⟨θ, hθ, -⟩ := existsUnique_forall_height_le b
  have hlab : ∀ β, D β = 1 → ∃ o, β = labelIndex b θ o := fun β hβ ↦ by
    by_contra! hne
    obtain ⟨γ, o, hγ, hlev⟩ := exists_level_decomposition hθ hne
    have h1 : D β = D γ + D (labelIndex b θ o) := Int.cast_injective (α := ℂ) (by
      have := LinearMap.congr_fun hγ a
      simp only [rootSystem_root_apply, LinearMap.add_apply, Weight.toLinear_apply] at this
      push_cast
      rw [hDa, hDa, hDa, hlev, this]
      push_cast
      ring)
    have h2 := hD γ
    have h3 := hD (labelIndex b θ o)
    omega
  have hall : ∀ o, D (labelIndex b θ o) = 1 := by
    obtain ⟨γ, hγ, hlabel⟩ := hC.exists_labelling
    have := hC.finite_simpleWeights
    have := Fintype.ofFinite (simpleWeights hC)
    obtain ⟨m, hm, hsum, -⟩ := hC.isPrincipalGrading.exists_relation hlabel
    have ho : ∀ δ : simpleWeights hC, ∃ o, extendedSimpleRoot b θ hθ o = δ ∧
        D (labelIndex b θ o) = 1 := fun δ ↦ by
      obtain ⟨β, hβ, h1⟩ := (hC.mem_simpleWeights_iff hD δ).1 δ.2
      obtain ⟨o, rfl⟩ := hlab β h1
      exact ⟨o, (root_labelIndex o).symm.trans hβ, h1⟩
    choose o ho ho1 using ho
    by_contra! ⟨o₀, ho₀⟩
    let c (p : Option b.support) : ℕ := ∑ δ with o δ = p, m δ
    have hc := eq_zero_of_sum_extendedSimpleRoot hθ (fun p ↦ (c p : ℂ)) (o₀ := o₀) ?_ ?_
    · obtain ⟨δ⟩ := hC.nonempty_simpleWeights
      have h1 : c (o δ) = 0 := Nat.cast_eq_zero.1 (congrFun hc (o δ))
      exact (hm δ).ne' (Finset.sum_eq_zero_iff.1 h1 δ (by simp))
    · have h1 : ∀ p, (c p : ℂ) • extendedSimpleRoot b θ hθ p =
          ∑ δ with o δ = p, (m δ : ℂ) • (δ : Dual ℂ H) := fun p ↦ by
        rw [Nat.cast_sum, Finset.sum_smul]
        exact Finset.sum_congr rfl fun δ hδ ↦ by rw [← ho, (Finset.mem_filter.1 hδ).2]
      rw [Finset.sum_congr rfl fun p _ ↦ h1 p, Finset.sum_fiberwise]
      refine LinearMap.ext fun k ↦ ?_
      have h2 := congrArg (fun v ↦ killingForm ℂ g v k) hsum
      simpa [hγ] using h2
    · exact Nat.cast_eq_zero.2 (Finset.sum_eq_zero fun δ hδ ↦
        absurd ((Finset.mem_filter.1 hδ).2 ▸ ho1 δ) ho₀)
  refine ⟨b, θ, hθ, ?_, ?_⟩
  · ext γ
    rw [hC.mem_simpleWeights_iff hD]
    constructor
    · rintro ⟨β, rfl, hβ⟩
      obtain ⟨o, rfl⟩ := hlab β hβ
      exact ⟨o, (root_labelIndex o).symm⟩
    · rintro ⟨o, rfl⟩
      exact ⟨_, root_labelIndex o, hall o⟩
  · have h1 : ∀ i : b.support, i.1.1 a = 1 := fun i ↦ by
      have := hDa i.1
      rw [show D i.1 = 1 from hall (some i),
        startLevel_of_pos b (b.isPos_of_mem_support i.2)] at this
      simpa using this.symm
    have h2 : (b.height θ : ℂ) = θ.1 a := by
      rw [height_eq_sum_rootCoef b θ, apply_eq_sum_rootCoef b θ a]
      simp [h1]
    have h3 := hDa (labelIndex b θ none)
    rw [hall none, (startLevel_labelIndex (N := 0) (deg := 0) hθ none).1, Pi.single_eq_same,
      show (labelIndex b θ none).1 a = -θ.1 a from
        LinearMap.congr_fun (root_labelIndex (hθ := hθ) none) a, ← h2] at h3
    refine Int.cast_injective (α := ℂ) ?_
    push_cast at h3 ⊢
    linear_combination -h3

end FurtherNotions.IsCoxeterAutomorphism
