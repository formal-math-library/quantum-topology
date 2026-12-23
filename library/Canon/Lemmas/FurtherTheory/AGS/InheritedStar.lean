import Canon.Lemmas.FurtherTheory.AGS.StarCharacter
import Canon.Lemmas.FurtherTheory.AGS.StarQuotient
import Canon.Lemmas.FurtherTheory.AGS.UnitaryAction

/-!
# The moduli algebra inherits the `*` of the graph algebra

Over every modular category the part of the invariant elements of the graph algebra that is cut out
by `χ⁰ ∏_ν χ^(K ν)` inherits the `*`.  The scalars of a modular category may be renamed, so it is
enough to treat the complex numbers.

## Main results

* `FurtherTheory.AGS.isModular_of_ringEquiv`, `FurtherTheory.AGS.markedProjection_ringEquiv`: other
  names of the scalars.
* `FurtherTheory.AGS.exists_isGraphStar_iff`: the graph algebra has exactly one `*`.
* `FurtherTheory.AGS.inheritsStar`: the `*` is inherited.
* `FurtherTheory.AGS.isModuliAlgebra_iff_isCornerAlgebra`: the moduli algebra as an algebra.
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat
open _root_.AGS

attribute [local instance 2000] IsMultitensor.toIsLocallyFinite IsMultifusion.toIsMultitensor

namespace FurtherTheory.AGS

section Scalars

variable {k K : Type*} [Field k] [Field K] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [Linear K C] {c : k ≃+* K} (hc : ∀ (a : k) (X Y : C) (f : X ⟶ Y), c a • f = a • f)

include hc in
/-- The scalar of an endomorphism, when the scalars are renamed. -/
theorem map_endScalar {X : C} (f : X ⟶ X) : c (endScalar k f) = endScalar K f := by
  have h : (∃! a : K, a • 𝟙 X = f) ↔ ∃! a : k, a • 𝟙 X = f := by
    refine ⟨fun ⟨a, ha, hu⟩ => ⟨c.symm a, ?_, fun b hb => ?_⟩, fun ⟨a, ha, hu⟩ =>
      ⟨c a, (hc _ _ _ _).trans ha, fun b hb => ?_⟩⟩
    · show c.symm a • 𝟙 X = f
      rw [← hc, c.apply_symm_apply, ha]
    · exact (RingEquiv.eq_symm_apply _).2 (hu _ ((hc _ _ _ _).trans hb))
    · rw [← c.apply_symm_apply b] at hb ⊢
      exact congrArg c (hu _ ((hc _ _ _ _).symm.trans hb))
  by_cases hk : ∃! a : k, a • 𝟙 X = f
  · have hK := h.2 hk
    rw [endScalar, endScalar, dif_pos hk, dif_pos hK]
    exact hK.unique ((hc _ _ _ _).trans hk.choose_spec.1) hK.choose_spec.1
  · rw [endScalar, endScalar, dif_neg hk, dif_neg (mt h.1 hk), map_zero]

variable [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [IsFusion K C]
  {θ : 𝟭 C ≅ 𝟭 C}

include hc in
/-- A modular category stays modular when its scalars are renamed. -/
theorem isModular_of_ringEquiv (h : IsModular k θ) : IsModular K θ := by
  classical
  obtain ⟨⟨-, hr⟩, hf, hn⟩ := h
  refine ⟨⟨inferInstance, hr⟩, hf, ?_⟩
  have := Fintype.ofFinite (TensorCat.SimpleClass C)
  rw [Matrix.nondegenerate_iff_det_ne_zero] at hn ⊢
  have e : sMatrix K θ = (sMatrix k θ).map c :=
    Matrix.ext fun a b => (map_endScalar hc _).symm
  have hd : c (sMatrix k θ).det = ((sMatrix k θ).map c).det := RingHom.map_det c.toRingHom _
  rwa [e, ← hd, map_ne_zero_iff c c.injective]

include hc in
/-- The dimension of a pre-modular category, when its scalars are renamed. -/
theorem map_premodularDim (h : IsPremodular k θ) : c (premodularDim k θ) = premodularDim K θ := by
  rw [premodularDim, premodularDim, if_pos h, if_pos ⟨inferInstance, h.2⟩, premodularDimAux,
    premodularDimAux]
  exact (c.toAddEquiv.map_finsum _).trans (finsum_congr fun _ =>
    (map_pow c _ 2).trans (congrArg (· ^ 2) (map_endScalar hc _)))

include hc in
/-- The element that cuts out the moduli algebra does not depend on the names of the scalars. -/
theorem markedProjection_ringEquiv {κ : 𝟭 C ≅ 𝟭 C} (h : IsPremodular k (κ ≪≫ κ).symm)
    (F : BraidedCategory.CoendAlgebra C) [∀ X : C, (tensorLeft X).IsLeftAdjoint] (g : ℕ) {m : ℕ}
    (L : Fin m → TensorCat.SimpleClass C) (M : Monodromy (graphAlgebra F g m).X) :
    markedProjection k κ F g L M = markedProjection K κ F g L M := by
  have hχ : ∀ (N : Monodromy (graphAlgebra F g m).X) a,
      DefectTQFT.characterProjection k (κ ≪≫ κ).symm N a =
        DefectTQFT.characterProjection K (κ ≪≫ κ).symm N a := fun N a => by
    rw [DefectTQFT.characterProjection, DefectTQFT.characterProjection, ← map_premodularDim hc h,
      ← map_inv₀, hc, ribbonScalarDim, ribbonScalarDim, ← map_endScalar hc, hc]
    simp only [← map_endScalar hc, hc]
  have h0 : flatnessProjection k κ M = flatnessProjection K κ M := by
    rw [flatnessProjection, flatnessProjection, traceProjection, traceProjection,
      ← map_premodularDim hc h, ← map_inv₀, hc]
    simp only [ribbonScalarDim, ← map_endScalar hc, hc]
  rw [markedProjection, markedProjection, h0]
  simp only [hχ]

end Scalars

/-- **The graph algebra of a unitary modular category has exactly one `*`.** -/
theorem exists_isGraphStar_iff {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [DaggerCategory C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    [IsFusion ℂ C] [IsUnitaryBraidedFusion C] [∀ X : C, (tensorLeft X).IsLeftAdjoint]
    {κ : 𝟭 C ≅ 𝟭 C} (h : IsModular ℂ (κ ≪≫ κ).symm) (F : BraidedCategory.CoendAlgebra C)
    (g m : ℕ) : ∃ s, ∀ s', IsGraphStar κ F g m s' ↔ s' = s := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  have := IsLocallyFinite.hasFiniteBiproducts ℂ C
  have : Finite (TensorCat.SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian ℂ C
  have := Fintype.ofFinite (TensorCat.SimpleClass C)
  obtain ⟨s, hs⟩ := exists_isGraphStar h F g m
  exact ⟨s, fun s' => ⟨fun hs' => isGraphStar_ext hs' hs, fun e => e ▸ hs⟩⟩

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] {κ : 𝟭 C ≅ 𝟭 C}
  {F : BraidedCategory.CoendAlgebra C} [∀ X : C, (tensorLeft X).IsLeftAdjoint] {g m : ℕ}
  {K : Fin m → TensorCat.SimpleClass C} {𝔸 : Type*} [Semiring 𝔸] [Algebra k 𝔸]

/-- **The moduli algebra inherits the `*` of the graph algebra.** -/
theorem inheritsStar (h : IsModular k (κ ≪≫ κ).symm) {M : Monodromy (graphAlgebra F g m).X}
    (hM : IsBoundaryMonodromy κ F g m M) {e : (𝟙_ C ⟶ (graphAlgebra F g m).X) →ₗ[k] 𝔸}
    (he : IsCornerMap k (markedProjection k κ F g K M) e) : InheritsStar k κ F g m e := by
  intro _ _ c hc ⟨_, _⟩
  have h' : IsModular ℂ (κ ≪≫ κ).symm := isModular_of_ringEquiv hc h
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  have := IsLocallyFinite.hasFiniteBiproducts ℂ C
  have : Finite (TensorCat.SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian ℂ C
  have := Fintype.ofFinite (TensorCat.SimpleClass C)
  obtain ⟨s, hs⟩ := exists_isGraphStar_iff h' F g m
  refine ⟨⟨s, (hs s).2 rfl⟩, ?_⟩
  let _ : StarRing k :=
    { star a := c.symm (star (c a))
      star_involutive a := by simp
      star_mul a b := by simp [mul_comm]
      star_add a b := by simp }
  have hop := isStarOperation_of_isGraphStar ((hs s).2 rfl)
  have hp := star_markedProjection_of_isGraphStar h' ((hs s).2 rfl) hM K
  rw [← markedProjection_ringEquiv hc h.1] at hp
  obtain ⟨t, ht, hu⟩ := existsUnique_starRing_of_quotient (k := k)
    (s := fun x => s _ _ (x ≫ (λ_ _).inv) ≫ (λ_ _).hom) he.1 he.2.1 he.2.2.1 he.2.2.2 hop.1
    (fun a x => by
      rw [← hc]
      refine (hop.2.1 (c a) x).trans ?_
      show _ = c.symm (star (c a)) • _
      rw [← hc, c.apply_symm_apply]) hop.2.2.1 hop.2.2.2 hp
  exact ⟨t, ⟨ht.1.star_smul, fun s' hs' => (hs s').1 hs' ▸ ht.2⟩, fun t' ht' =>
    hu t' ⟨⟨ht'.1⟩, ht'.2 s ((hs s).2 rfl)⟩⟩

/-- The zero algebra inherits the `*`. -/
theorem inheritsStar_of_subsingleton [Subsingleton 𝔸] (h : IsModular k (κ ≪≫ κ).symm)
    (e : (𝟙_ C ⟶ (graphAlgebra F g m).X) →ₗ[k] 𝔸) : InheritsStar k κ F g m e := by
  intro _ _ c hc ⟨_, _⟩
  obtain ⟨s, hs⟩ := exists_isGraphStar_iff (isModular_of_ringEquiv hc h) F g m
  let I : StarRing 𝔸 :=
    { star := id
      star_involutive _ := rfl
      star_mul _ _ := Subsingleton.elim _ _
      star_add _ _ := rfl }
  refine ⟨⟨s, (hs s).2 rfl⟩, I,
    ⟨fun _ _ => Subsingleton.elim _ _, fun _ _ _ => Subsingleton.elim _ _⟩, fun J _ => ?_⟩
  obtain @⟨@⟨@⟨⟨σ⟩, _⟩, _⟩, _⟩ := J
  obtain rfl : σ = id := funext fun _ => Subsingleton.elim _ _
  rfl

/-- As an algebra the moduli algebra is the part of the invariant elements cut out by
`χ⁰ ∏_ν χ^(K ν)`. -/
theorem isModuliAlgebra_iff_isCornerAlgebra : IsModuliAlgebra k κ F g K 𝔸 ↔
    IsModular k (κ ≪≫ κ).symm ∧ ∃ M : Monodromy (graphAlgebra F g m).X,
      IsBoundaryMonodromy κ F g m M ∧
        IsCornerAlgebra k (markedProjection k κ F g K M) 𝔸 :=
  ⟨fun h => ⟨h.isModular, h.exists_monodromy.imp fun _ hM => ⟨hM.1, hM.2.1⟩⟩,
    fun ⟨h, M, hM, hA⟩ => ⟨h, M, hM, hA, fun _ he => inheritsStar h hM he⟩⟩

end FurtherTheory.AGS
