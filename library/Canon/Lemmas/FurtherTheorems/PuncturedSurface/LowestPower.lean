/-
Powers of the lowest coefficients of the boundary matrices.
-/
import Canon.Lemmas.ChainFactorization.CharacterVarietyFrobenius.TraceInvariants
import Canon.Lemmas.FurtherTheory.CharacterVariety.MomentFamily
import Canon.Lemmas.FurtherTheorems.PuncturedSurface.ExtremalBraiding
import Canon.Lemmas.FurtherTheorems.PuncturedSurface.LowestCoefficient
import Canon.Lemmas.FurtherTheorems.PuncturedSurface.LowestVector
import Canon.Lemmas.ShortProofs.CharacterVariety.Finite.SmallImage

/-!
# Powers of the lowest coefficients of the boundary matrices

The coefficient of the matrices of a loop at a vector of lowest degree `x` depends on `x` alone, and
those of the degrees `x` and `y` have the one of the degree `x + y` as product.  So the power with
exponent the order of `q` of a lowest coefficient of the boundary matrices is the value of the
quantum Frobenius map at the classical one.

* `FurtherTheorems.PuncturedSurface.coef_eq_of_isLowestVector`: the coefficient depends on the degree.
* `FurtherTheorems.PuncturedSurface.coef_pow_of_isLowestVector`: its powers.
* `FurtherTheorems.PuncturedSurface.coef_momentMatrix_pow`: the power of the order of `q`.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup ChainFactorization
open ChainFactorization.ClassicalCharacterVariety
open ShortProofs.CharacterVariety.Model FurtherTheory.CharacterVariety

noncomputable section

namespace FurtherTheorems.PuncturedSurface

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {B : Type*} [Ring B] [Algebra ℂ B]

/-- A vector of degree `x` is a lowest vector when there are no degrees below `x`. -/
theorem IsBottom.isLowestVector {V : FreeLusztigRep G ℂ q} {x : Λ} (hV : IsBottom V x) {v : V.obj.V}
    (hv : v ∈ V.obj.weight x) : IsLowestVector V.obj x v := by
  refine ⟨hv, fun i r hr => ?_⟩
  have h := V.obj.F_mem i r x v hv
  have hr' : Finsupp.single i (r : ℤ) ≠ 0 := by simpa using hr
  have h0 := hV (Finsupp.single i (r : ℤ)) (by simp) hr'
  rw [Finsupp.linearCombination_single, natCast_zsmul] at h0
  rwa [h0, Submodule.mem_bot] at h

/-- There are no degrees below `x` when all degrees are at least `x`. -/
theorem IsLow.isBottom {V : FreeLusztigRep G ℂ q} {x : Λ} (hV : IsLow V x) : IsBottom V x := by
  intro ν h0 hν
  by_contra h
  obtain ⟨μ, hμ, e⟩ := hV _ h
  rw [sub_eq_iff_eq_add, add_assoc, left_eq_add, ← map_add] at e
  have h1 : μ + ν = 0 := G.linearCombination_root_injective (e.trans (map_zero _).symm)
  exact hν (le_antisymm (by rw [← h1]; exact le_add_of_nonneg_left hμ) h0)

/-- **The coefficient at a lowest vector depends on its degree alone.** -/
theorem coef_eq_of_isLowestVector
    {X : ∀ V : FreeLusztigRep G ℂ q, Module.End ℂ V.obj.V ⊗[ℂ] B}
    (hX : ∀ {V W : FreeLusztigRep G ℂ q} (f : V ⟶ W), EndIntertwines f.hom.1 (X V) (X W))
    {V W : FreeLusztigRep G ℂ q} {x : Λ} {v : V.obj.V} {w : W.obj.V}
    (hv : IsLowestVector V.obj x v) (hw : IsLowestVector W.obj x w)
    {φ : Module.Dual ℂ V.obj.V} (hφ : ∀ y ≠ x, ∀ u ∈ V.obj.weight y, φ u = 0)
    {ψ : Module.Dual ℂ W.obj.V} (hψ : ∀ y ≠ x, ∀ u ∈ W.obj.weight y, ψ u = 0)
    (h : φ v = ψ w) : coef (X V) v φ = coef (X W) w ψ := by
  let p : SmallImage.prodFree V W ⟶ V :=
    ⟨⟨LinearMap.fst ℂ V.obj.V W.obj.V, fun _ => rfl, fun _ _ h => h.1⟩⟩
  let r : SmallImage.prodFree V W ⟶ W :=
    ⟨⟨LinearMap.snd ℂ V.obj.V W.obj.V, fun _ => rfl, fun _ _ h => h.2⟩⟩
  have hvw : IsLowestVector (SmallImage.prodFree V W).obj x (v, w) :=
    ⟨⟨hv.1, hw.1⟩, fun i n hn => Prod.ext (hv.2 i n hn) (hw.2 i n hn)⟩
  obtain ⟨M, f, u, hu, hux, -, hM⟩ := exists_raisedObj hvw
  have h1 : (f ≫ p).hom.1 u = v := congrArg Prod.fst hu
  have h2 : (f ≫ r).hom.1 u = w := congrArg Prod.snd hu
  have e : φ ∘ₗ (f ≫ p).hom.1 = ψ ∘ₗ (f ≫ r).hom.1 := M.obj.linearMap_ext fun y t ht => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    by_cases hy : y = x
    · subst hy
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (hM t ht)
      rw [map_smul, map_smul, map_smul, map_smul, h1, h2, h]
    · rw [hφ y hy _ ((f ≫ p).hom.2.2 y t ht), hψ y hy _ ((f ≫ r).hom.2.2 y t ht)]
  calc coef (X V) v φ = coef (X V) ((f ≫ p).hom.1 u) φ := by rw [h1]
    _ = coef (X M) u (φ ∘ₗ (f ≫ p).hom.1) := (hX (f ≫ p)).coef_eq u φ
    _ = coef (X M) u (ψ ∘ₗ (f ≫ r).hom.1) := by rw [e]
    _ = coef (X W) ((f ≫ r).hom.1 u) ψ := ((hX (f ≫ r)).coef_eq u ψ).symm
    _ = coef (X W) w ψ := by rw [h2]

/-- The degrees of a tensor product are sums of degrees. -/
theorem IsLow.tensor {V W : FreeLusztigRep G ℂ q} {x y : Λ} (hV : IsLow V x) (hW : IsLow W y) :
    IsLow (V ⊗ W) (x + y) := by
  intro z hz
  by_contra! hcon
  refine hz ((Submodule.eq_bot_iff _).2 fun t ht => ?_)
  refine Submodule.tensorGrading_induction (p := fun t => t = 0) rfl ?_
    (fun s t hs ht => by rw [hs, ht, add_zero]) (fun c t ht => by rw [ht, smul_zero]) ht
  rintro a b rfl v hv w hw
  by_cases ha : V.obj.weight a = ⊥
  · rw [ha, Submodule.mem_bot] at hv
    rw [hv, TensorProduct.zero_tmul]
  by_cases hb : W.obj.weight b = ⊥
  · rw [hb, Submodule.mem_bot] at hw
    rw [hw, TensorProduct.tmul_zero]
  obtain ⟨ν, hν, rfl⟩ := hV a ha
  obtain ⟨μ, hμ, rfl⟩ := hW b hb
  exact absurd (by rw [map_add]; abel) (hcon (ν + μ) (add_nonneg hν hμ))

section Fusion

variable (D : RibbonDatum G ℂ q) {V W : FreeLusztigRep G ℂ q} {x y : Λ}
  {v : V.obj.V} {w : W.obj.V} {φ : Module.Dual ℂ V.obj.V} {ψ : Module.Dual ℂ W.obj.V}

/-- A product of linear forms of lowest degree after the R-matrix. -/
theorem dualDistrib_rMatrix (hW : IsBottom W y) (hφ : ∀ z ≠ x, ∀ u ∈ V.obj.weight z, φ u = 0)
    (hψ : ∀ z ≠ y, ∀ u ∈ W.obj.weight z, ψ u = 0) :
    TensorProduct.dualDistrib ℂ V.obj.V W.obj.V (φ ⊗ₜ[ℂ] ψ) ∘ₗ rMatrix D V W =
      (((D.bicharacter x y)⁻¹ : ℂˣ) : ℂ) •
        TensorProduct.dualDistrib ℂ V.obj.V W.obj.V (φ ⊗ₜ[ℂ] ψ) := by
  have h : ∀ t : V.obj.V ⊗[ℂ] W.obj.V,
      TensorProduct.dualDistrib ℂ V.obj.V W.obj.V (φ ⊗ₜ[ℂ] ψ) t =
        φ (formFst V ψ (TensorProduct.comm ℂ V.obj.V W.obj.V t)) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [mul_comm]
    | add s t hs ht => simp only [map_add, hs, ht]
  refine TensorProduct.ext' fun a b => ?_
  refine LinearMap.congr_fun (V.obj.linearMap_ext
    (f := (TensorProduct.dualDistrib ℂ V.obj.V W.obj.V (φ ⊗ₜ[ℂ] ψ) ∘ₗ rMatrix D V W) ∘ₗ
      (TensorProduct.mk ℂ _ _).flip b)
    (g := (((D.bicharacter x y)⁻¹ : ℂˣ) : ℂ) •
      TensorProduct.dualDistrib ℂ V.obj.V W.obj.V (φ ⊗ₜ[ℂ] ψ) ∘ₗ
        (TensorProduct.mk ℂ _ _).flip b) fun z a ha => ?_) a
  change TensorProduct.dualDistrib ℂ V.obj.V W.obj.V (φ ⊗ₜ[ℂ] ψ) (rMatrix D V W (a ⊗ₜ[ℂ] b)) =
    (((D.bicharacter x y)⁻¹ : ℂˣ) : ℂ) • (φ a * ψ b)
  rw [h]
  change φ (formFst V ψ (rMatrixOp D W V (b ⊗ₜ[ℂ] a))) = _
  rw [formFst_rMatrixOp_bottom D hW hψ b ha, map_smul, map_smul, smul_eq_mul (ψ b),
    mul_comm (ψ b)]
  by_cases hz : z = x
  · rw [hz, bicharacter_symm]
  · rw [hφ z hz a ha, zero_mul, smul_zero, smul_zero]

/-- The coefficient of the two factors with the R-matrix in between, at a vector and a linear form
of lowest degrees. -/
theorem coef_leftFactor_rMatrix_rightFactor (hV : IsBottom V x) (hv : v ∈ V.obj.weight x)
    (hψ : ∀ z ≠ y, ∀ u ∈ W.obj.weight z, ψ u = 0) (S : Module.End ℂ V.obj.V ⊗[ℂ] B)
    (T : Module.End ℂ W.obj.V ⊗[ℂ] B) :
    coef (leftFactor W.obj.V S * Slot.sc B (rMatrix D V W) * rightFactor V.obj.V T) (v ⊗ₜ[ℂ] w)
        (TensorProduct.dualDistrib ℂ V.obj.V W.obj.V (φ ⊗ₜ[ℂ] ψ)) =
      (((D.bicharacter x y)⁻¹ : ℂˣ) : ℂ) • (coef S v φ * coef T w ψ) := by
  have key : ∀ (e : Module.End ℂ V.obj.V) (u : W.obj.V),
      TensorProduct.dualDistrib ℂ V.obj.V W.obj.V (φ ⊗ₜ[ℂ] ψ)
        (e.rTensor W.obj.V (rMatrix D V W (v ⊗ₜ[ℂ] u))) =
          (((D.bicharacter x y)⁻¹ : ℂˣ) : ℂ) • (φ (e v) * ψ u) := fun e u => by
    refine LinearMap.congr_fun (W.obj.linearMap_ext
      (f := TensorProduct.dualDistrib ℂ V.obj.V W.obj.V (φ ⊗ₜ[ℂ] ψ) ∘ₗ e.rTensor W.obj.V ∘ₗ
        rMatrix D V W ∘ₗ TensorProduct.mk ℂ _ _ v)
      (g := (((D.bicharacter x y)⁻¹ : ℂˣ) : ℂ) • φ (e v) • ψ) fun z u hu => ?_) u
    change TensorProduct.dualDistrib ℂ V.obj.V W.obj.V (φ ⊗ₜ[ℂ] ψ)
        (e.rTensor W.obj.V (rMatrix D V W (v ⊗ₜ[ℂ] u))) =
          (((D.bicharacter x y)⁻¹ : ℂˣ) : ℂ) • (φ (e v) * ψ u)
    rw [rMatrix_bottom D hV hv hu, map_smul, map_smul]
    by_cases hz : z = y
    · rw [hz]
      rfl
    · change _ • (φ (e v) * ψ u) = _
      rw [hψ z hz u hu, mul_zero, smul_zero, smul_zero]
  induction S using TensorProduct.induction_on with
  | zero => simp [coef]
  | tmul e a =>
    induction T using TensorProduct.induction_on with
    | zero => simp [coef]
    | tmul f b =>
      have h : leftFactor W.obj.V (e ⊗ₜ[ℂ] a) * Slot.sc B (rMatrix D V W) *
          rightFactor V.obj.V (f ⊗ₜ[ℂ] b) =
            (e.rTensor W.obj.V ∘ₗ rMatrix D V W ∘ₗ f.lTensor V.obj.V) ⊗ₜ[ℂ] (a * b) := by
        simp only [leftFactor, rightFactor, Slot.sc, Algebra.TensorProduct.map_tmul,
          Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
        rfl
      rw [h, coef_tmul, coef_tmul, coef_tmul, LinearMap.comp_apply, LinearMap.comp_apply,
        LinearMap.lTensor_tmul, key, smul_mul_smul_comm, smul_assoc]
    | add s t hs ht =>
      simp only [coef, map_add, LinearMap.add_apply, mul_add, smul_add, hs, ht] at *
  | add s t hs ht => simp only [coef, map_add, LinearMap.add_apply, add_mul, smul_add, hs, ht] at *

/-- **The product of two coefficients of lowest degree is one.** -/
theorem coef_tensor_of_isBottom
    {X : ∀ V : FreeLusztigRep G ℂ q, Module.End ℂ V.obj.V ⊗[ℂ] B} (hX : IsLoopFamily (rFamily D) X)
    (hV : IsBottom V x) (hW : IsBottom W y) (hv : v ∈ V.obj.weight x)
    (hφ : ∀ z ≠ x, ∀ u ∈ V.obj.weight z, φ u = 0) (hψ : ∀ z ≠ y, ∀ u ∈ W.obj.weight z, ψ u = 0) :
    coef (tensorValue X V W) (v ⊗ₜ[ℂ] w)
        (TensorProduct.dualDistrib ℂ V.obj.V W.obj.V (φ ⊗ₜ[ℂ] ψ)) =
      coef (X V) v φ * coef (X W) w ψ := by
  have h1 : ∀ T : Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V) ⊗[ℂ] B,
      coef (Slot.sc B (rMatrix D V W) * T) (v ⊗ₜ[ℂ] w)
        (TensorProduct.dualDistrib ℂ V.obj.V W.obj.V (φ ⊗ₜ[ℂ] ψ)) =
      (((D.bicharacter x y)⁻¹ : ℂˣ) : ℂ) • coef T (v ⊗ₜ[ℂ] w)
        (TensorProduct.dualDistrib ℂ V.obj.V W.obj.V (φ ⊗ₜ[ℂ] ψ)) := fun T => by
    induction T using TensorProduct.induction_on with
    | zero => simp [coef]
    | tmul e a =>
      have h := LinearMap.congr_fun (dualDistrib_rMatrix D hW hφ hψ) (e (v ⊗ₜ[ℂ] w))
      rw [LinearMap.comp_apply] at h
      rw [Slot.sc, Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.tmul_mul_tmul,
        one_mul, coef_tmul, coef_tmul, Module.End.mul_apply, h, LinearMap.smul_apply, smul_assoc]
    | add s t hs ht =>
      simp only [coef, map_add, LinearMap.add_apply, mul_add, smul_add, hs, ht] at *
  have h := congrArg (fun T => coef T (v ⊗ₜ[ℂ] w)
    (TensorProduct.dualDistrib ℂ V.obj.V W.obj.V (φ ⊗ₜ[ℂ] ψ))) (hX.fusion V W)
  exact smul_right_injective B (Units.ne_zero (D.bicharacter x y)⁻¹) ((h1 _).symm.trans
    (h.trans (coef_leftFactor_rMatrix_rightFactor D hV hv hψ (X V) (X W))))

end Fusion

/-- **The powers of a coefficient of lowest degree** are the coefficients of the multiples of the
degree. -/
theorem coef_pow_of_isLowestVector (D : RibbonDatum G ℂ q)
    {X : ∀ V : FreeLusztigRep G ℂ q, Module.End ℂ V.obj.V ⊗[ℂ] B} (hX : IsLoopFamily (rFamily D) X)
    {V W : FreeLusztigRep G ℂ q} {x : Λ} {n : ℕ} {v : V.obj.V} {w : W.obj.V}
    (hv : IsLowestVector V.obj x v) (hw : IsLowestVector W.obj (n • x) w)
    {φ : Module.Dual ℂ V.obj.V} (hφ : ∀ y ≠ x, ∀ u ∈ V.obj.weight y, φ u = 0)
    {ψ : Module.Dual ℂ W.obj.V} (hψ : ∀ y ≠ n • x, ∀ u ∈ W.obj.weight y, ψ u = 0)
    (h : φ v = 1) (h' : ψ w = 1) : coef (X V) v φ ^ n = coef (X W) w ψ := by
  obtain ⟨M, f, u, hu, hux, hM, -⟩ := exists_raisedObj hv
  have hφ' : ∀ y ≠ x, ∀ t ∈ M.obj.weight y, (φ ∘ₗ f.hom.1) t = 0 := fun y hy t ht =>
    hφ y hy _ (f.hom.2.2 y t ht)
  have e : coef (X V) v φ = coef (X M) u (φ ∘ₗ f.hom.1) := by
    rw [← hu]
    exact (hX.natural f).coef_eq u φ
  suffices hn : ∀ n : ℕ, ∃ (Z : FreeLusztigRep G ℂ q) (z : Z.obj.V) (χ : Module.Dual ℂ Z.obj.V),
      IsLow Z (n • x) ∧ z ∈ Z.obj.weight (n • x) ∧ (∀ y ≠ n • x, ∀ u ∈ Z.obj.weight y, χ u = 0) ∧
        χ z = 1 ∧ coef (X Z) z χ = coef (X M) u (φ ∘ₗ f.hom.1) ^ n by
    obtain ⟨Z, z, χ, hZ, hz, hχ, h1, h2⟩ := hn n
    rw [e, ← h2]
    exact coef_eq_of_isLowestVector hX.natural (hZ.isBottom.isLowestVector hz) hw hχ hψ
      (h1.trans h'.symm)
  intro n
  induction n with
  | zero =>
    refine ⟨𝟙_ _, (1 : ℂ), (LinearMap.id : ℂ →ₗ[ℂ] ℂ), fun y hy => ⟨0, le_rfl, ?_⟩, ?_,
      fun y hy u hu => ?_, rfl, ?_⟩
    · by_contra hne
      rw [zero_smul, map_zero, zero_add] at hne
      exact hy (singleDegree_of_ne ℂ ℂ hne)
    · rw [zero_smul]
      exact (singleDegree_self ℂ ℂ (0 : Λ)).ge trivial
    · rw [zero_smul] at hy
      exact eq_zero_of_mem_singleDegree ℂ ℂ hy hu
    · rw [hX.unit, pow_zero]
      exact (coef_one (1 : ℂ) (LinearMap.id : ℂ →ₗ[ℂ] ℂ)).trans (map_one _)
  | succ n ih =>
    obtain ⟨Z, z, χ, hZ, hz, hχ, h1, h2⟩ := ih
    refine ⟨Z ⊗ M, z ⊗ₜ[ℂ] u, TensorProduct.dualDistrib ℂ Z.obj.V M.obj.V (χ ⊗ₜ[ℂ] (φ ∘ₗ f.hom.1)),
      ?_, ?_, fun y hy t ht => ?_, ?_, ?_⟩
    · rw [succ_nsmul]
      exact hZ.tensor hM
    · rw [succ_nsmul]
      exact Submodule.tmul_mem_tensorGrading hz hux
    · refine Submodule.tensorGrading_induction (p := fun t => TensorProduct.dualDistrib ℂ _ _
        (χ ⊗ₜ[ℂ] (φ ∘ₗ f.hom.1)) t = 0) (map_zero _) ?_
        (fun s t hs ht => by rw [map_add, hs, ht, add_zero])
        (fun c t ht => by rw [map_smul, ht, smul_zero]) ht
      rintro a b rfl s hs t ht
      rw [TensorProduct.dualDistrib_apply]
      by_cases ha : a = n • x
      · rw [hφ' b (fun hb => hy (by rw [ha, hb, succ_nsmul])) t ht, mul_zero]
      · rw [hχ a ha s hs, zero_mul]
    · exact (TensorProduct.dualDistrib_apply _ _ _ _).trans
        (by rw [h1, LinearMap.comp_apply, hu, h, mul_one])
    · rw [pow_succ, ← h2]
      exact coef_tensor_of_isBottom D hX hZ.isBottom hM.isBottom hz hχ hφ'

section Frobenius

variable (hq : G.IsFrobeniusOrder q)

/-- A vector of lowest weight is a lowest vector of the pull-back. -/
theorem isLowestVector_pullFree (V : ClassicalRep G ℂ) [Module.Finite ℂ V.V] {x : Λ} {v : V.V}
    (hv : v ∈ V.weight x) (hV : ∀ ν : I →₀ ℤ, 0 ≤ ν → ν ≠ 0 →
      V.weight (x - Finsupp.linearCombination ℤ G.root ν) = ⊥) :
    IsLowestVector (IsFrobeniusMap.pullFree hq V).obj (orderOf q • x) v := by
  have hF := ReductiveDatum.isQuantumFrobenius_quantumFrobenius_of_isFrobeniusOrder hq
  refine ⟨ReductiveDatum.IsQuantumFrobenius.weightSpace_le_pullbackWeight V.ρ x hv,
    fun i r hr => ?_⟩
  change V.ρ (G.quantumFrobenius q (RestrictedUq.F G.latticeDatum ℂ q i r)) v = 0
  by_cases hd : orderOf q ∣ r
  · obtain ⟨m, rfl⟩ := hd
    have h0 := hV (Finsupp.single i (m : ℤ)) (by simp) (by simpa using right_ne_zero_of_mul hr)
    have h := ReductiveDatum.IsQuantumFrobenius.ι_f_pow_mem_weightSpace V.ρ i m hv
    rw [Finsupp.linearCombination_single, natCast_zsmul] at h0
    rwa [mul_comm, hF.map_F_mul hq, ← Submodule.mem_bot ℂ, ← h0]
  · rw [hF.map_F_of_not_dvd i hd, map_zero, LinearMap.zero_apply]

variable {D : RibbonDatum G ℂ q} {g : ℕ}
  {Fr : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] moduliAlgebra D g}

/-- **The power of a lowest coefficient of the boundary matrices** with exponent the order of `q` is
the value of the quantum Frobenius map at the lowest coefficient on `G`. -/
theorem coef_momentMatrix_pow (hD : D.qRoot ^ orderOf q = 1) (hFr : IsFrobeniusMap D g Fr)
    {V : FreeLusztigRep G ℂ q} {x : Λ} {v : V.obj.V} (hv : IsLowestVector V.obj x v)
    {φ : Module.Dual ℂ V.obj.V} (hφ : ∀ w ≠ x, ∀ u ∈ V.obj.weight w, φ u = 0) (h1 : φ v = 1)
    {c : ClassicalFunctions G} (hc : IsLowestCoefficient x c) :
    coef (momentMatrix D g V) v φ ^ orderOf q = Fr (momentMap (ClassicalFunctions G) g c) := by
  obtain ⟨hq, -⟩ := id hFr
  obtain ⟨U, _, u, ψ, hu, hψ1, hψ, hU, rfl⟩ := hc
  rw [coef_pow_of_isLowestVector D (isLoopFamily_momentMatrix D g) hv
    (isLowestVector_pullFree hq U hu hU) hφ (ψ := ψ) (fun y hy t ht => ?_) h1 hψ1]
  · rw [← IsFrobeniusMap.map_momentMap hq U hFr (RibbonDatum.bicharacter_nsmul_left hD)]
    exact (entriesOf_map Fr _ _).trans (congrArg Fr ((entriesOf_map _ _ _).trans
      (congrArg (momentMap (ClassicalFunctions G) g) (entriesOf_coeffMatrix_applyₗ U u ψ))))
  · refine ReductiveDatum.IsQuantumFrobenius.pullbackWeight_induction U.ρ
      (P := LinearMap.ker ψ) ht fun z hz s hs => hψ z (fun e => hy (by rw [← hz, e])) s hs

end Frobenius

end FurtherTheorems.PuncturedSurface

end
