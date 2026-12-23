/-
Contractions of forms whose weights belong to several weight systems.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Forms.Closure
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-!
# Several weight systems

The characters of `O` are distributed over several weight systems `S c`, each with a self-dual
family.  If the forms on a module are split by endomorphisms into forms with weights in one system,
the results on contractions hold for all systems together.

## Main definitions

* `IsSplit`: the modules whose forms are split.

## Main results

* `exists_eq_sum_of_isSplit`: every form is a sum of contractions.
* `eq_zero_of_contraction_eq_zero`: the relations between contractions.
-/

noncomputable section

open TensorProduct

namespace FurtherTheory.GinzburgKazhdan

variable {R H O W C : Type*} {L : C → Type*} [CommRing R] [CommRing H] [Algebra R H] [CommRing O]
  [Algebra R O] [Group W] [MulSemiringAction W H] [SMulCommClass W R H] [Fintype W]
  [∀ c, LinearOrder (L c)] [∀ c, LocallyFiniteOrderBot (L c)] [IsDomain H]
  (S : ∀ c, WeightSystem R H O W (L c))
  {A B : Type*} [AddCommGroup A] [Module R A] [Module O A] [IsScalarTower R O A] [AddCommGroup B]
  [Module O B]

variable (A) in
/-- The identity of `A` is a finite sum of endomorphisms along which every form pulls back to one
with weights in finitely many orbits of one weight system. -/
def IsSplit : Prop :=
  ∃ (n : ℕ) (c : Fin n → Σ c, L c) (e : Fin n → A →ₗ[O] A),
    (∀ l (z : A →ₗ[R] R), extendForm H (pullForm (e l) z) ∈
      weightForms A ((S (c l).1).weights (Finset.Iic (c l).2))) ∧ ∑ l, e l = LinearMap.id

namespace IsSplit

variable {S}

/-- Splitting passes to direct summands. -/
theorem of_comp_eq_id [Module R B] [IsScalarTower R O B] (hB : IsSplit S B) (f : A →ₗ[O] B)
    (g : B →ₗ[O] A) (h : g ∘ₗ f = LinearMap.id) : IsSplit S A := by
  obtain ⟨n, c, e, he, hsum⟩ := hB
  refine ⟨n, c, fun l ↦ g ∘ₗ e l ∘ₗ f, fun l z ↦ ?_, ?_⟩
  · exact pullForm_mem_weightForms f (he l (pullForm g z))
  · refine LinearMap.ext fun a ↦ ?_
    have h₁ := LinearMap.congr_fun hsum (f a)
    rw [LinearMap.sum_apply] at h₁ ⊢
    simp only [LinearMap.comp_apply]
    rw [← map_sum, h₁]
    exact LinearMap.congr_fun h a

/-- A tensor product is split if its first factor is. -/
theorem tensor_left (hA : IsSplit S A) : IsSplit S (A ⊗[O] B) := by
  obtain ⟨n, c, e, he, hsum⟩ := hA
  refine ⟨n, c, fun l ↦ (e l).rTensor B, fun l z ↦ ?_, ?_⟩
  · obtain ⟨ξ, -, -, -, hξ, -⟩ := (S (c l).1).exists_wall (c l).2
    exact mem_weightForms_of_forall_slice (hξ 0) fun b ↦
      he l (pullForm ((TensorProduct.mk O A B).flip b) z)
  · refine TensorProduct.ext' fun a b ↦ ?_
    rw [LinearMap.sum_apply]
    simp only [LinearMap.rTensor_tmul]
    rw [← sum_tmul, ← LinearMap.sum_apply, hsum]
    rfl

/-- A tensor product is split if its second factor is. -/
theorem tensor_right [Module R B] [IsScalarTower R O B] (hB : IsSplit S B) :
    IsSplit S (A ⊗[O] B) :=
  (hB.tensor_left (B := A)).of_comp_eq_id (TensorProduct.comm O A B).toLinearMap
    (TensorProduct.comm O B A).toLinearMap (LinearMap.ext fun t ↦ by simp)

/-- A tensor product of a family is split if one member is. -/
theorem piTensor {γ : Type*} {N : γ → Type*} [∀ a, AddCommGroup (N a)] [∀ a, Module R (N a)]
    [∀ a, Module O (N a)] [∀ a, IsScalarTower R O (N a)] (a₀ : γ) (h : IsSplit S (N a₀)) :
    IsSplit S (⨂[O] a, N a) := by
  classical
  obtain ⟨n, c, e, he, hsum⟩ := h
  have hmap (f : N a₀ →ₗ[O] N a₀) (m : ∀ a, N a) (x : N a₀) :
      PiTensorProduct.map (Function.update (fun _ ↦ LinearMap.id) a₀ f)
        (PiTensorProduct.tprod O (Function.update m a₀ x)) =
          PiTensorProduct.tprod O (Function.update m a₀ (f x)) := by
    rw [PiTensorProduct.map_tprod]
    refine congrArg _ (funext fun a ↦ ?_)
    rcases eq_or_ne a a₀ with rfl | ha
    · simp
    · simp [ha]
  refine ⟨n, c, fun l ↦ PiTensorProduct.map (Function.update (fun _ ↦ LinearMap.id) a₀ (e l)),
    fun l z ↦ ?_, ?_⟩
  · obtain ⟨ξ, -, -, -, hξ, -⟩ := (S (c l).1).exists_wall (c l).2
    refine mem_weightForms_of_forall_pull
      (g := fun m : ∀ a, N a ↦ (PiTensorProduct.tprod O).toLinearMap m a₀) (fun f f' h ↦ ?_) (hξ 0)
      fun m ↦ ?_
    · refine LinearMap.ext fun t ↦ ?_
      induction t using PiTensorProduct.induction_on with
      | smul_tprod r m =>
        have := h m (r • m a₀)
        simp only [MultilinearMap.toLinearMap_apply, MultilinearMap.map_update_smul,
          Function.update_eq_self] at this
        exact this
      | add t t' ht ht' => rw [map_add, map_add, ht, ht']
    · have := he l (pullForm ((PiTensorProduct.tprod O).toLinearMap m a₀) z)
      refine (congrArg (· ∈ weightForms (N a₀) _) (LinearMap.ext fun x ↦ ?_)).mp this
      exact congrArg (fun t ↦ algebraMap R H (z t)) (hmap (e l) m x).symm
  · refine PiTensorProduct.ext (MultilinearMap.ext fun m ↦ ?_)
    have h₁ (l : Fin n) := hmap (e l) m (m a₀)
    rw [Function.update_eq_self] at h₁
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.sum_apply, h₁, LinearMap.id_apply]
    rw [← MultilinearMap.map_update_sum, ← LinearMap.sum_apply, hsum, LinearMap.id_apply,
      Function.update_eq_self]

end IsSplit

omit [∀ c, LinearOrder (L c)] [∀ c, LocallyFiniteOrderBot (L c)] [IsScalarTower R O A] in
/-- A finite free module whose forms have no weight of a weight system is full for it. -/
theorem isFull_of_notMem [Module.Free R A] [Module.Finite R A] {Λ : Type*} [LinearOrder Λ]
    [LocallyFiniteOrderBot Λ] {T : WeightSystem R H O W Λ} {F : Finset (O →ₐ[R] H)}
    (hF : ∀ z : A →ₗ[R] R, extendForm H z ∈ weightForms A F) (hT : ∀ i, T.char i ∉ F) :
    T.IsFull A := by
  have h {i : Λ} {α : A →ₗ[R] H} (hα : T.IsTopForm i α) : α = 0 := by
    refine eq_zero_of_mem_eigenforms_of_mem_weightForms hα.1 ?_ (hT i)
    let b := Module.Free.chooseBasis R A
    have hb : α = ∑ j, α (b j) • extendForm H (b.coord j) := b.ext fun j ↦ by
      simp [LinearMap.sum_apply, Finsupp.single_apply, apply_ite (algebraMap R H)]
    exact hb ▸ sum_mem fun j _ ↦ Submodule.smul_mem _ _ (hF _)
  refine ⟨fun i ↦ ⟨0, Fin.elim0, Fin.elim0, (·.elim0), (·.elim0), fun α hα ↦ by simp [h hα]⟩,
    fun i α hα ↦ ⟨0, ?_⟩⟩
  rw [h hα, map_zero]
  exact WeightSystem.hasTop_zero (zero_mem _)

variable {S} {𝒰 : Type*} {M : 𝒰 → Type*} [∀ U, AddCommGroup (M U)] [∀ U, Module R (M U)]
  [∀ U, Module O (M U)] [∀ U, IsScalarTower R O (M U)] {V : ∀ c, L c → 𝒰}
  (D : ∀ c, SelfDualFamily (S c) fun i ↦ M (V c i)) [Module R B] [IsScalarTower R O B]
  [FaithfulSMul R H] [Algebra.IsInvariant R H W]

include D in
/-- Every form on a split tensor product is a sum of contractions. -/
theorem exists_eq_sum_of_isSplit (hA : ∀ c, (S c).IsFull A) (hB : ∀ c, (S c).IsFull B)
    (h : IsSplit S (A ⊗[O] B)) (z : A ⊗[O] B →ₗ[R] R) :
    ∃ (n : ℕ) (U : Fin n → 𝒰) (Y : ∀ l, A →ₗ[O] M (U l)) (y : ∀ l, M (U l) ⊗[O] B →ₗ[R] R),
      ∀ u v, z (u ⊗ₜ v) = ∑ l, y l (Y l u ⊗ₜ v) := by
  obtain ⟨n, c, e, he, hsum⟩ := h
  choose m k Y y hy using fun l ↦ (D (c l).1).exists_eq_sum (hA _) (hB _) (he l z)
  let σ := finSigmaFinEquiv (n := m)
  refine ⟨_, fun j ↦ V _ (k _ (σ.symm j).2), fun j ↦ Y _ (σ.symm j).2, fun j ↦ y _ (σ.symm j).2,
    fun u v ↦ ?_⟩
  rw [σ.symm.sum_comp fun j : Σ l, Fin (m l) ↦ y j.1 j.2 (Y j.1 j.2 u ⊗ₜ v), Fintype.sum_sigma]
  have h₁ := congrArg z (LinearMap.congr_fun hsum (u ⊗ₜ v))
  rw [LinearMap.sum_apply, map_sum] at h₁
  exact h₁.symm.trans (Finset.sum_congr rfl fun l _ ↦ hy l u v)

omit [Group W] [MulSemiringAction W H] [SMulCommClass W R H] [Fintype W] [Algebra.IsInvariant R H W]
  [∀ c, LinearOrder (L c)] [∀ c, LocallyFiniteOrderBot (L c)] [IsScalarTower R O A] in
/-- If forms whose weights lie in sets that are disjoint for different classes add up to zero, those
of each class do. -/
theorem sum_filter_eq_zero {κ : Type*} [Fintype κ] [DecidableEq C] {c : κ → C}
    {F : κ → Finset (O →ₐ[R] H)} (hF : ∀ l l', c l ≠ c l' → Disjoint (F l) (F l'))
    {z : κ → A →ₗ[R] R} (hz : ∀ l, extendForm H (z l) ∈ weightForms A (F l)) (h : ∑ l, z l = 0)
    (c₀ : C) : ∑ l with c l = c₀, z l = 0 := by
  classical
  have hmem (s : Finset κ) : extendForm H (∑ l ∈ s, z l) ∈ weightForms A (s.biUnion F) := by
    rw [map_sum]
    exact sum_mem fun l hl ↦ weightForms_mono (Finset.subset_biUnion_of_mem F hl) (hz l)
  have h₀ := hmem {l | c l = c₀}
  have h₁ := hmem {l | ¬c l = c₀}
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun l ↦ c l = c₀)] at h
  rw [eq_neg_of_add_eq_zero_right h, map_neg, neg_mem_iff] at h₁
  have h₂ : extendForm H (∑ l with c l = c₀, z l) = 0 := by
    refine eq_zero_of_mem_weightForms_empty (O := O) (weightForms_mono (fun χ hχ ↦ ?_)
      (mem_weightForms_inter h₀ h₁))
    simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_filter_univ] at hχ
    obtain ⟨⟨l, hl, hχl⟩, l', hl', hχl'⟩ := hχ
    exact absurd hχl' (Finset.disjoint_left.1 (hF l l' fun h ↦ hl' (h ▸ hl)) hχl)
  exact LinearMap.ext fun a ↦ FaithfulSMul.algebraMap_injective R H
    ((LinearMap.congr_fun h₂ a).trans (map_zero (algebraMap R H)).symm)

include D in
/-- A family of biadditive maps that respects the linear maps between the modules `M U` vanishes on
the contractions that are zero. -/
theorem eq_zero_of_contraction_eq_zero (hA : ∀ c, (S c).IsFull A) (hB : ∀ c, (S c).IsFull B)
    (hS : ∀ c c' i i' (w : W), conjChar w ((S c).char i) = (S c').char i' → c = c')
    {Q : Type*} [AddCommGroup Q] (β : ∀ U, (A →ₗ[O] M U) →+ (M U ⊗[O] B →ₗ[R] R) →+ Q)
    (hβ : ∀ U U' (f : M U →ₗ[O] M U') Y y,
      β U' (f ∘ₗ Y) y = β U Y (pullForm (f.rTensor B) y))
    {U : 𝒰} {n : ℕ} {c : Fin n → Σ c, L c} {p : ∀ l, M U →ₗ[O] M (V _ (c l).2)}
    {i : ∀ l, M (V _ (c l).2) →ₗ[O] M U} (hU : ∑ l, i l ∘ₗ p l = LinearMap.id)
    (Y : A →ₗ[O] M U) (y : M U ⊗[O] B →ₗ[R] R) (h : ∀ u v, y (Y u ⊗ₜ v) = 0) : β U Y y = 0 := by
  classical
  let P (l : Fin n) : (A ⊗[O] B →ₗ[R] R) × Q :=
    SelfDualFamily.contractionPair (N := fun j ↦ M (V (c l).1 j))
    (fun j ↦ β (V (c l).1 j)) (c l).2 (p l ∘ₗ Y) (pullForm ((i l).rTensor B) y)
  have hU (x : M U) : ∑ l, i l (p l x) = x := by
    simpa [LinearMap.sum_apply] using LinearMap.congr_fun hU x
  have h₁ : ∑ l, (P l).1 = 0 := ext_balanced fun u v ↦ by
    rw [LinearMap.sum_apply]
    refine Eq.trans ?_ (h u v)
    conv_rhs => rw [← hU (Y u), sum_tmul, map_sum]
    rfl
  have h₂ : β U Y y = ∑ l, (P l).2 := by
    have hY : Y = ∑ l, i l ∘ₗ p l ∘ₗ Y := LinearMap.ext fun u ↦ by
      rw [LinearMap.sum_apply]
      exact (hU (Y u)).symm
    conv_lhs => rw [hY, map_sum, AddMonoidHom.finsetSum_apply]
    exact Finset.sum_congr rfl fun l _ ↦ hβ _ _ _ _ _
  have h₃ (c₀ : C) : ∑ l with (c l).1 = c₀, (P l).1 = 0 := by
    refine sum_filter_eq_zero (F := fun l ↦ (S (c l).1).weights (Finset.Iic (c l).2))
      (fun l l' hl ↦ Finset.disjoint_left.2 fun χ hχ hχ' ↦ hl ?_) (fun l ↦ ?_) h₁ c₀
    · obtain ⟨j, -, w, hw⟩ := mem_orbitChars.mp hχ
      obtain ⟨j', -, w', hw'⟩ := mem_orbitChars.mp hχ'
      refine hS _ _ j j' (w'⁻¹ * w) ?_
      rw [conjChar_mul, hw, ← hw', ← conjChar_mul, inv_mul_cancel, conjChar_one]
    · exact pullForm_mem_weightForms ((p l ∘ₗ Y).rTensor B)
        ((D (c l).1).mem_weightForms_tensor (pullForm ((i l).rTensor B) y))
  have h₄ (c₀ : C) : ∑ l with (c l).1 = c₀, (P l).2 = 0 := by
    rw [← Prod.snd_sum]
    refine (D c₀).snd_sum_eq_zero (b := fun j ↦ β (V c₀ j)) (fun _ _ ↦ hβ _ _) (hA _) (hB _) _
      (fun l hl ↦ ?_) (by rw [Prod.fst_sum, h₃])
    obtain rfl := (Finset.mem_filter_univ l).1 hl
    exact ⟨_, _, _, rfl⟩
  rw [h₂, ← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.image fun l ↦ (c l).1)
    fun l _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ l)]
  exact Finset.sum_eq_zero fun c₀ _ ↦ h₄ c₀

end FurtherTheory.GinzburgKazhdan
