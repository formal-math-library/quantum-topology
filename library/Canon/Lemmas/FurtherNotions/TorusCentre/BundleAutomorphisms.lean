/-
The action of the automorphisms of two vector bundles on a projective scheme on the homomorphisms.
-/
import Canon.Lemmas.FurtherNotions.TorusCentre.LinearAutomorphisms
import Canon.Lemmas.FurtherNotions.TorusCentre.TwistedHoms
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Automorphisms of two bundles

Let `C` and `C'` be vector bundles on a projective scheme with the homogeneous coordinates `x i`
over a ring `R`, and let `S` be a flat `R`-algebra.  Semilinear automorphisms of the two bundles
over `S` act on the homomorphisms from `C` to the twists of `C'`.

## Main results

* `FurtherNotions.TorusCentre.exists_twistedHoms_aut`
-/

universe u

open MulOpposite StatementNotions.GenusOne TensorProduct

namespace FurtherNotions.TorusCentre

section Flat

variable {R S W : Type*} [CommRing R] [AddCommGroup W] [Module R W] [CommRing S] [Algebra R S]

/-- The flat extension of the vectors that satisfy finitely many conditions. -/
theorem exists_baseMap_eq [Module.Flat R S] {κ Y H : Type*} [Finite κ] [AddCommGroup Y] [Module R Y]
    [AddCommGroup H] [Module R H] (f : Y →ₗ[R] H) (g : κ → H →ₗ[R] W) (P : κ → Submodule R W)
    (hf : ∀ h, (∀ k, g k h ∈ P k) ↔ h ∈ LinearMap.range f) {z : Extend R S H}
    (hz : ∀ k, Extend.baseMap S (g k) z ∈ LinearMap.range (Extend.baseMap S (P k).subtype)) :
    ∃ y, Extend.baseMap S f y = z := by
  classical
  cases nonempty_fintype κ
  let D : H →ₗ[R] ∀ k, W ⧸ P k := LinearMap.pi fun k => (P k).mkQ ∘ₗ g k
  have hD : Function.Exact f D := fun h => by
    rw [← LinearMap.coe_range, SetLike.mem_coe, ← hf, funext_iff]
    exact forall_congr' fun k => Submodule.Quotient.mk_eq_zero _
  refine (Module.Flat.lTensor_exact S hD z).1 ((TensorProduct.piRight R R S _).injective ?_)
  rw [map_zero]
  refine funext fun k => ?_
  have h1 : LinearMap.proj k ∘ₗ (TensorProduct.piRight R R S fun k => W ⧸ P k).toLinearMap ∘ₗ
      D.lTensor S = (P k).mkQ.lTensor S ∘ₗ (g k).lTensor S :=
    TensorProduct.ext' fun _ _ => by simp [D]
  have h2 : (P k).mkQ.lTensor S ∘ₗ (P k).subtype.lTensor S = 0 := by
    rw [← LinearMap.lTensor_comp, (LinearMap.exact_subtype_mkQ (P k)).linearMap_comp_eq_zero,
      LinearMap.lTensor_zero]
  obtain ⟨w, hw⟩ := hz k
  exact congr($h1 z).trans ((congrArg ((P k).mkQ.lTensor S) hw.symm).trans congr($h2 w))

end Flat

section Homs

variable (R K S F V W : Type*) [CommRing R] [Field K] [Algebra R K] [AddCommGroup V] [Module R V]
  [Module K V] [IsScalarTower R K V] [AddCommGroup W] [Module R W] [Module K W]
  [IsScalarTower R K W] [CommRing S] [Algebra R S] [CommRing F] [Algebra R F] [Algebra S F]
  [IsScalarTower R S F] [Algebra K F] [IsScalarTower R K F]

/-- The extension of linear maps. -/
def homExtension : Extend R S (V →ₗ[K] W) →+ F ⊗[K] V →ₗ[F] F ⊗[K] W :=
  ((LinearMap.baseChangeHom K F V W).liftBaseChange F).toAddMonoidHom.comp
    (vectorMap R K S F (V →ₗ[K] W))

variable {R K S F V W}

omit [Module R V] [IsScalarTower R K V] in
theorem homExtension_tmul (s : S) (h : V →ₗ[K] W) (c : F) (v : V) :
    homExtension R K S F V W (Extend.tmul R S s h) (c ⊗ₜ v) = (algebraMap S F s * c) ⊗ₜ h v := rfl

omit [Module R V] [IsScalarTower R K V] in
/-- The values of the extension of linear maps. -/
theorem homExtension_one_tmul (Z : Extend R S (V →ₗ[K] W)) (v : V) :
    homExtension R K S F V W Z (1 ⊗ₜ v) =
      vectorMap R K S F W (Extend.baseMap S ((LinearMap.applyₗ v).restrictScalars R) Z) := by
  induction Z using Extend.induction_on with
  | zero => simp
  | add y z hy hz => rw [map_add, LinearMap.add_apply, hy, hz, map_add, map_add]
  | tmul s h =>
    rw [homExtension_tmul, mul_one]
    rfl

variable (R W) in
omit [Module R V] [IsScalarTower R K V] in
/-- A basis splits the evaluation of linear maps. -/
theorem exists_sum_apply_eq {ι : Type*} [Fintype ι] (b : Module.Basis ι K V) :
    ∃ g : ι → W →ₗ[R] V →ₗ[K] W, (∀ j w, g j w (b j) = w) ∧
      (∀ i j w, i ≠ j → g j w (b i) = 0) ∧ ∀ h, ∑ j, g j (h (b j)) = h :=
  ⟨fun j =>
    { toFun := fun w => (b.coord j).smulRight w
      map_add' := fun w w' => LinearMap.ext fun v => smul_add _ w w'
      map_smul' := fun r w => LinearMap.ext fun v => smul_comm _ r w },
    fun j w => by simp, fun i j w h => by simp [h.symm], fun h => b.ext fun i => by
      classical simp [Finsupp.single_apply]⟩

omit [Module R V] [IsScalarTower R K V] in
theorem homExtension_injective [FiniteDimensional K V]
    (hF : Function.Injective (functionMap R K S F)) :
    Function.Injective (homExtension R K S F V W) := by
  refine (injective_iff_map_eq_zero _).2 fun Z hZ => ?_
  let b := Module.finBasis K V
  obtain ⟨g, -, -, hg⟩ := exists_sum_apply_eq R W b
  have h (Z : Extend R S (V →ₗ[K] W)) : Z = ∑ j, Extend.baseMap S (g j)
      (Extend.baseMap S ((LinearMap.applyₗ (b j)).restrictScalars R) Z) := by
    induction Z using Extend.induction_on with
    | zero => simp
    | add y z hy hz => simp only [map_add, Finset.sum_add_distrib, ← hy, ← hz]
    | tmul s h =>
      refine (congrArg (Extend.tmul R S s) (hg h)).symm.trans ?_
      exact Extend.tmul_sum _ s _
  rw [h Z]
  refine Finset.sum_eq_zero fun j _ => ?_
  have h1 := homExtension_one_tmul (F := F) Z (b j)
  rw [hZ, LinearMap.zero_apply, eq_comm] at h1
  rw [(map_eq_zero_iff _ (vectorMap_injective R K S F W hF)).1 h1, map_zero]

omit [Module R V] [IsScalarTower R K V] in
/-- Linear maps over `F` that take a spanning set to vectors over `S` are extensions. -/
theorem exists_homExtension_eq [FiniteDimensional K V] {T : Set V} (hT : Submodule.span K T = ⊤)
    {f : F ⊗[K] V →ₗ[F] F ⊗[K] W} (hf : ∀ v ∈ T, ∃ w, vectorMap R K S F W w = f (1 ⊗ₜ v)) :
    ∃ Z, homExtension R K S F V W Z = f := by
  classical
  let b := Module.Basis.ofSpan hT.ge
  have := FiniteDimensional.fintypeBasisIndex b
  choose w hw using fun j => hf (b j) (Module.Basis.ofSpan_subset hT.ge ⟨j, rfl⟩)
  obtain ⟨g, hg, hg', -⟩ := exists_sum_apply_eq R W b
  refine ⟨∑ j, Extend.baseMap S (g j) (w j), (b.baseChange F).ext fun i => ?_⟩
  have h (j) (w : Extend R S W) : homExtension R K S F V W (Extend.baseMap S (g j) w) (1 ⊗ₜ b i) =
      if i = j then vectorMap R K S F W w else 0 := by
    induction w using Extend.induction_on with
    | zero => simp
    | add y z hy hz =>
      rw [map_add, map_add, LinearMap.add_apply, hy, hz]
      split_ifs <;> simp
    | tmul s w =>
      rw [Extend.baseMap_tmul, homExtension_tmul, mul_one]
      split_ifs with h
      · rw [h, hg]
        rfl
      · rw [hg' i j w h, tmul_zero]
  rw [Module.Basis.baseChange_apply, map_sum, LinearMap.sum_apply, ← hw]
  simp [h]

/-- The conjugate of a linear map by semilinear automorphisms, up to a factor. -/
def conjugateHom {κ : F ≃+* F} {σ : F ⊗[K] V ≃+ F ⊗[K] V} (hσ : ∀ (c : F) v, σ (c • v) = κ c • σ v)
    {σ' : F ⊗[K] W ≃+ F ⊗[K] W} (hσ' : ∀ (c : F) w, σ' (c • w) = κ c • σ' w) (a : F)
    (f : F ⊗[K] V →ₗ[F] F ⊗[K] W) : F ⊗[K] V →ₗ[F] F ⊗[K] W where
  toFun v := a • σ' (f (σ.symm v))
  map_add' v w := by simp
  map_smul' c v := by
    have h : σ.symm (c • v) = κ.symm c • σ.symm v := σ.symm_apply_eq.2 (by simp [hσ])
    rw [h, map_smul, hσ', κ.apply_symm_apply, smul_comm]
    rfl

omit [Module R V] [IsScalarTower R K V] [Module R W] [IsScalarTower R K W] in
theorem conjugateHom_apply {κ : F ≃+* F} {σ : F ⊗[K] V ≃+ F ⊗[K] V}
    (hσ : ∀ (c : F) v, σ (c • v) = κ c • σ v) {σ' : F ⊗[K] W ≃+ F ⊗[K] W}
    (hσ' : ∀ (c : F) w, σ' (c • w) = κ c • σ' w) (a : F) (f : F ⊗[K] V →ₗ[F] F ⊗[K] W)
    (v : F ⊗[K] V) : conjugateHom hσ hσ' a f v = a • σ' (f (σ.symm v)) := rfl

end Homs

/-- **The automorphism of the homomorphisms** into a twist. -/
theorem exists_twistedHoms_aut {R K : Type u} [CommRing R] [Field K] [Algebra R K] {ι : Type}
    [Fintype ι] [Nonempty ι] {x : ι → K} {V W A B Y : Type u} [AddCommGroup V] [Module R V]
    [Module K V] [IsScalarTower R K V] [FiniteDimensional K V] [AddCommGroup W] [Module R W]
    [Module K W] [IsScalarTower R K W] [Ring A] [Algebra R A] [Module A V] [IsScalarTower R A V]
    [SMulCommClass K A V] [Ring B] [Algebra R B] [Module B W] [IsScalarTower R B W]
    [SMulCommClass K B W] [AddCommGroup Y] [Module R Y] [Module B Y]
    [IsScalarTower R B Y] [Module Aᵐᵒᵖ Y] [IsScalarTower R Aᵐᵒᵖ Y] {S F : Type*} [CommRing S]
    [Algebra R S] [Module.Flat R S] [CommRing F] [Algebra R F] [Algebra S F] [IsScalarTower R S F]
    [Algebra K F] [IsScalarTower R K F] (hF : Function.Injective (functionMap R K S F))
    {κ : F ≃+* F} {u : Fˣ} {C : ∀ i, Submodule (chartRing R x i) V} (hC : IsVectorBundle x C)
    {σ : F ⊗[K] V ≃+ F ⊗[K] V} (hσ : IsBundleAut S C κ u σ)
    {C' : ∀ i, Submodule (chartRing R x i) W} {σ' : F ⊗[K] W ≃+ F ⊗[K] W}
    (hσ' : IsBundleAut S C' κ u σ') {θ : S ⊗[R] A ≃+* S ⊗[R] A} (hσA : ∀ a v,
      σ (vectorAction R K S F V A a v) = vectorAction R K S F V A (θ a) (σ v))
    {η : S ⊗[R] B ≃+* S ⊗[R] B} (hσB : ∀ b w,
      σ' (vectorAction R K S F W B b w) = vectorAction R K S F W B (η b) (σ' w)) (n : ℕ)
    (f : Y →ₗ[B] V →ₗ[K] W) (hf : Function.Injective f)
    (hfY : ∀ g, g ∈ LinearMap.range f ↔ IsTwistedHom x C C' n g)
    (hfA : ∀ (a : A) y v, f (op a • y) v = f y (a • v)) {m : ℕ} {w : Fin m → Y →ₗ[B] Y}
    {c : Fin m → K} (hw : ∀ j y, f (w j y) = c j • f y) {M : Fin m → Fin m → S}
    (hM : ∀ j, κ (algebraMap K F (c j)) = ∑ k, algebraMap S F (M j k) * algebraMap K F (c k)) :
    ∃ φ : Extend R S Y ≃+ Extend R S Y, (∀ (b : S ⊗[R] B) y, φ (b • y) = η b • φ y) ∧
      (∀ (a : S ⊗[R] A) y, φ (op a • y) = op (θ a) • φ y) ∧
      ∀ j y, φ (Extend.map R S (w j) y) = ∑ k, M j k • Extend.map R S (w k) (φ y) := by
  let f' : Y →ₗ[R] V →ₗ[K] W := f.restrictScalars R
  let E : Extend R S Y →+ F ⊗[K] V →ₗ[F] F ⊗[K] W :=
    (homExtension R K S F V W).comp (Extend.baseMap S f').toAddMonoidHom
  have hE : Function.Injective E := (homExtension_injective hF).comp
    (Module.Flat.lTensor_preserves_injective_linearMap (M := S) f' hf)
  have hEt (s : S) (y : Y) (c : F) (v : V) :
      E (Extend.tmul R S s y) (c ⊗ₜ v) = (algebraMap S F s * c) ⊗ₜ f y v := rfl
  have hEB (b : S ⊗[R] B) (y) (v : F ⊗[K] V) :
      E (b • y) v = vectorAction R K S F W B b (E y v) := by
    induction b with
    | zero => simp
    | add b c hb hc => rw [add_smul, map_add, LinearMap.add_apply, hb, hc, map_add,
        LinearMap.add_apply]
    | tmul s b =>
      induction y using Extend.induction_on with
      | zero => simp
      | add y z hy hz => rw [smul_add, map_add, LinearMap.add_apply, hy, hz, map_add,
          LinearMap.add_apply, map_add]
      | tmul t y =>
        induction v with
        | zero => simp
        | add v w hv hw => rw [map_add, hv, hw, map_add, map_add]
        | tmul r v =>
          rw [Extend.tmul_smul_tmul, hEt, hEt, vectorAction_tmul, map_smul, map_mul, mul_assoc]
          rfl
  have hEA (a : S ⊗[R] A) (y) (v : F ⊗[K] V) :
      E (op a • y) v = E y (vectorAction R K S F V A a v) := by
    induction a with
    | zero => simp
    | add a b ha hb => rw [op_add, add_smul, map_add, LinearMap.add_apply, ha, hb, map_add,
        LinearMap.add_apply, map_add]
    | tmul s a =>
      induction y using Extend.induction_on with
      | zero => simp
      | add y z hy hz => rw [smul_add, map_add, LinearMap.add_apply, hy, hz, map_add,
          LinearMap.add_apply]
      | tmul t y =>
        induction v with
        | zero => simp
        | add v w hv hw => rw [map_add, hv, hw, map_add, map_add]
        | tmul r v =>
          rw [Extend.op_tmul_smul_tmul, hEt, vectorAction_tmul, hEt, hfA, map_mul, mul_left_comm,
            mul_assoc]
  have hEw (j) (y) (v : F ⊗[K] V) :
      E (Extend.map R S (w j) y) v = algebraMap K F (c j) • E y v := by
    induction y using Extend.induction_on with
    | zero => simp
    | add y z hy hz => rw [map_add, map_add, LinearMap.add_apply, hy, hz, map_add,
        LinearMap.add_apply, smul_add]
    | tmul t y =>
      induction v with
      | zero => simp
      | add v w hv hw => rw [map_add, hv, hw, map_add, smul_add]
      | tmul r v =>
        rw [Extend.map_tmul, hEt, hEt, hw, smul_tmul', smul_eq_mul, ← Algebra.smul_def (c j),
          smul_tmul (c j), LinearMap.smul_apply]
  -- the homomorphisms that belong to the extension
  obtain ⟨k, T, hT⟩ := exists_forall_eq_span hC.isChartFamily hC.fg
  have hEmem (y) {v : F ⊗[K] V} (hv : v ∈ twistedSections S F C k) :
      E y v ∈ twistedSections S F C' (n + k) := by
    intro i
    have h1 : algebraMap K F (x i ^ (n + k))⁻¹ • E y v =
        algebraMap K F (x i ^ n)⁻¹ • E y (algebraMap K F (x i ^ k)⁻¹ • v) := by
      rw [map_smul, smul_smul, ← map_mul, pow_add, mul_inv]
    obtain ⟨z, hz⟩ := hv i
    rw [h1, ← hz]
    clear h1 hz
    induction y using Extend.induction_on with
    | zero => simp
    | add y y' h h' =>
      rw [map_add, LinearMap.add_apply, smul_add]
      exact add_mem h h'
    | tmul s y =>
      induction z using Extend.induction_on with
      | zero => simp
      | add z z' h h' =>
        rw [map_add, map_add, smul_add]
        exact add_mem h h'
      | tmul t v =>
        change algebraMap K F (x i ^ n)⁻¹ •
          E (Extend.tmul R S s y) (algebraMap S F t ⊗ₜ[K] (v : V)) ∈ _
        rw [hEt, ← map_mul, smul_tmul', smul_eq_mul, ← Algebra.smul_def (x i ^ n)⁻¹,
          smul_tmul (x i ^ n)⁻¹]
        exact tmul_mem_extendLattice K F _ ((hfY _).1 ⟨y, rfl⟩ i v v.2)
  have hmem {f : F ⊗[K] V →ₗ[F] F ⊗[K] W}
      (hf : ∀ v ∈ T, f (1 ⊗ₜ v) ∈ twistedSections S F C' (n + k)) : ∃ y, E y = f := by
    have hTV : Submodule.span K (T : Set V) = ⊤ := by
      let i := Classical.arbitrary ι
      rw [eq_top_iff, ← hC.span_eq_top i, Submodule.span_le, hT i]
      refine (Submodule.span_le (p := (Submodule.span K (T : Set V)).restrictScalars
        (chartRing R x i))).2 ?_
      rintro _ ⟨v, hv, rfl⟩
      exact Submodule.smul_mem _ _ (Submodule.subset_span hv)
    have hfT (v) (hv : v ∈ T) : ∃ w, vectorMap R K S F W w = f (1 ⊗ₜ v) := by
      let i := Classical.arbitrary ι
      obtain ⟨z, hz⟩ := hf v hv i
      refine ⟨((1 : S) ⊗ₜ[R] (x i ^ (n + k))) • Extend.baseMap S (Submodule.subtype _) z, ?_⟩
      have h1 : functionMap R K S F (1 ⊗ₜ (x i ^ (n + k))) = algebraMap K F (x i ^ (n + k)) := by
        rw [functionMap_tmul, map_one, one_mul]
      have h2 : vectorMap R K S F W (Extend.baseMap S (Submodule.subtype _) z) = _ := hz
      rw [vectorMap_smul, h1, h2, smul_smul, ← map_mul,
        mul_inv_cancel₀ (pow_ne_zero _ (hC.isChartFamily.ne_zero i)), map_one, one_smul]
    obtain ⟨Z, hZ⟩ := exists_homExtension_eq hTV hfT
    let g (j : ι × T) : (V →ₗ[K] W) →ₗ[R] W :=
      (x j.1 ^ (n + k))⁻¹ • (LinearMap.applyₗ (j.2 : V)).restrictScalars R
    have hg (h : V →ₗ[K] W) :
        (∀ j, g j h ∈ (C' j.1).restrictScalars R) ↔ h ∈ LinearMap.range f' := by
      have h1 (i : ι) (v : V) : (x i ^ n)⁻¹ • h ((x i ^ k)⁻¹ • v) = (x i ^ (n + k))⁻¹ • h v := by
        rw [map_smul, smul_smul, pow_add, mul_inv]
      refine Iff.trans ⟨fun hh i v hv => ?_, fun hh j => ?_⟩ (hfY h).symm
      · let l : V →ₗ[chartRing R x i] W := (x i ^ n)⁻¹ • h.restrictScalars _
        rw [hT] at hv
        refine (Submodule.span_le (p := (C' i).comap l)).2 ?_ hv
        rintro _ ⟨t, ht, rfl⟩
        change (x i ^ n)⁻¹ • h ((x i ^ k)⁻¹ • t) ∈ C' i
        rw [h1]
        exact hh (i, ⟨t, ht⟩)
      · change (x j.1 ^ (n + k))⁻¹ • h j.2 ∈ C' j.1
        rw [← h1]
        refine hh j.1 _ ?_
        rw [hT]
        exact Submodule.subset_span ⟨_, j.2.2, rfl⟩
    have hgZ (j : ι × T) (Z) : vectorMap R K S F W (Extend.baseMap S (g j) Z) =
        algebraMap K F (x j.1 ^ (n + k))⁻¹ • homExtension R K S F V W Z (1 ⊗ₜ (j.2 : V)) := by
      induction Z using Extend.induction_on with
      | zero => simp
      | add y z hy hz => rw [map_add, map_add, map_add, LinearMap.add_apply, hy, hz, smul_add]
      | tmul s h =>
        rw [homExtension_tmul, mul_one, smul_tmul', smul_eq_mul, ← Algebra.smul_def (_)⁻¹,
          smul_tmul (_)⁻¹]
        rfl
    obtain ⟨y, hy⟩ := exists_baseMap_eq f' g (fun j => (C' j.1).restrictScalars R) hg (z := Z)
      fun j => by
        obtain ⟨z, hz⟩ := hf _ j.2.2 j.1
        exact ⟨z, vectorMap_injective R K S F W hF (hz.trans (by rw [hgZ, hZ]))⟩
    exact ⟨y, (congrArg (homExtension R K S F V W) hy).trans hZ⟩
  have h₁ {κ : F ≃+* F} {u : Fˣ} {σ : F ⊗[K] V ≃+ F ⊗[K] V} (hσ : IsBundleAut S C κ u σ)
      {σ' : F ⊗[K] W ≃+ F ⊗[K] W} (hσ' : IsBundleAut S C' κ u σ') (y) :
      ∃ z, E z = conjugateHom hσ.map_smul hσ'.map_smul ((↑u⁻¹ : F) ^ n) (E y) := by
    refine hmem fun v hv => ?_
    have h1 : (1 : F) ⊗ₜ[K] v ∈ twistedSections S F C k := fun i => by
      rw [smul_tmul', smul_eq_mul, ← Algebra.smul_def (_)⁻¹, smul_tmul (_)⁻¹,
        ← map_one (algebraMap S F)]
      refine tmul_mem_extendLattice K F _ (?_ : _ ∈ C i)
      rw [hT]
      exact Submodule.subset_span ⟨v, hv, rfl⟩
    have h2 := (hσ'.mem_iff _ _).1 (hEmem y ((hσ.mem_iff k (σ.symm ((↑u : F) ^ k • 1 ⊗ₜ v))).2 (by
      rwa [σ.apply_symm_apply, smul_smul, ← mul_pow, u.inv_mul, one_pow, one_smul])))
    rw [hσ.symm.map_smul, map_smul, hσ'.map_smul, smul_smul] at h2
    convert h2 using 1
    refine congrArg (fun c : F => c • σ' (E y (σ.symm (1 ⊗ₜ v)))) ?_
    rw [map_pow, map_pow, κ.apply_symm_apply, pow_add, mul_assoc, ← mul_pow, u.inv_mul, one_pow,
      mul_one]
  have h₂ (z) : ∃ y, conjugateHom hσ.map_smul hσ'.map_smul ((↑u⁻¹ : F) ^ n) (E y) = E z := by
    obtain ⟨y, hy⟩ := h₁ hσ.symm hσ'.symm z
    refine ⟨y, LinearMap.ext fun v => ?_⟩
    have h3 : κ ↑(Units.map (κ.symm : F →* F) u⁻¹)⁻¹ = u := by simp
    rw [hy, conjugateHom_apply, conjugateHom_apply, hσ'.map_smul, map_pow, h3, smul_smul, ← mul_pow,
      u.inv_mul, one_pow, one_smul, σ'.apply_symm_apply, σ.symm.symm_apply_apply]
  choose φ hφ using h₁ hσ hσ'
  have hφ' (y v) : E (φ y) v = (↑u⁻¹ : F) ^ n • σ' (E y (σ.symm v)) := congr($(hφ y) v)
  let φ' : Extend R S Y →+ Extend R S Y :=
    .mk' φ fun y z => hE (LinearMap.ext fun v => by
      rw [map_add, LinearMap.add_apply, hφ', hφ', hφ', map_add, LinearMap.add_apply, map_add,
        smul_add])
  have hφb : Function.Bijective φ' := by
    refine ⟨fun y z h => hE (LinearMap.ext fun v => ?_), fun z => ?_⟩
    · have h1 : E (φ y) (σ v) = E (φ z) (σ v) := congr(E $h (σ v))
      rw [hφ', hφ', σ.symm_apply_apply] at h1
      exact σ'.injective ((u⁻¹.isUnit.pow n).smul_left_cancel.1 h1)
    · obtain ⟨y, hy⟩ := h₂ z
      exact ⟨y, hE ((hφ y).trans hy)⟩
  refine ⟨.ofBijective φ' hφb, fun b y => hE (LinearMap.ext fun v => ?_),
    fun a y => hE (LinearMap.ext fun v => ?_), fun j y => hE (LinearMap.ext fun v => ?_)⟩
  · change E (φ (b • y)) v = E (η b • φ y) v
    rw [hφ', hEB, hEB, hσB, hφ', map_smul]
  · change E (φ (op a • y)) v = E (op (θ a) • φ y) v
    have h : σ.symm (vectorAction R K S F V A (θ a) v) = vectorAction R K S F V A a (σ.symm v) :=
      σ.symm_apply_eq.2 (by simp [hσA])
    rw [hφ', hEA, hEA, hφ', h]
  · change E (φ (Extend.map R S (w j) y)) v = E (∑ k, M j k • Extend.map R S (w k) (φ y)) v
    have h (s : S) (z) : E (s • z) v = algebraMap S F s • E z v := by
      induction z using Extend.induction_on with
      | zero => simp
      | add y z hy hz => rw [smul_add, map_add, LinearMap.add_apply, hy, hz, map_add,
          LinearMap.add_apply, smul_add]
      | tmul t y =>
        induction v with
        | zero => simp
        | add v w hv hw => rw [map_add, hv, hw, map_add, smul_add]
        | tmul r v => rw [Extend.smul_tmul, hEt, hEt, smul_tmul', smul_eq_mul, map_mul, mul_assoc]
    rw [hφ', hEw, hσ'.map_smul, hM, map_sum, LinearMap.sum_apply, Finset.sum_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [h, hEw, hφ', smul_smul, smul_smul, smul_smul, mul_comm]

end FurtherNotions.TorusCentre
