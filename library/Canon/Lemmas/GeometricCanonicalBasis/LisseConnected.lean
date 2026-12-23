import Canon.Lemmas.GeometricCanonicalBasis.Lisse
import Canon.Lemmas.GeometricCanonicalBasis.UnitEnd
import Mathlib.Topology.LocallyConstant.Algebra

/-!
# Lisse sheaves on irreducible schemes and connected schemes

On an irreducible scheme, a morphism to a lisse sheaf vanishes if the support of its source is
smaller than the scheme. A scheme is connected if the constant sheaf `ℚ̄_ℓ` has no idempotent
endomorphisms besides zero and the identity.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{u}}

/-- Lisse sheaves are constructible. -/
theorem isConstructible_of_isLisse {F : AdicSheaf ℓ X} (hF : F.IsLisse) : F.IsConstructible :=
  ⟨1, fun _ ↦ X, fun _ ↦ 𝟙 X, fun _ ↦ inferInstance, fun x ↦ ⟨0, x, rfl⟩, fun _ ↦ hF.pullback (𝟙 X)⟩

/-- On an irreducible scheme, a morphism to a lisse sheaf from a sheaf whose support is smaller than
the scheme is zero. -/
theorem eq_zero_of_isLisse [IrreducibleSpace X] {F G : AdicSheaf ℓ X} (hF : F.IsLisse)
    (hG : G.support ≠ Set.univ) (f : G ⟶ F) : f = 0 := by
  obtain ⟨x, hx⟩ := (Set.ne_univ_iff_exists_notMem _).1 hG
  obtain ⟨U, hxU, hU⟩ := exists_subsingleton_of_notMem_support hx
  ext ⟨V⟩ s
  refine F.isSheaf.isSeparated V _ (isLisse_iff_forall_mem.1 hF V) _ 0 fun W g ⟨n, e, he⟩ ↦ ?_
  let i := proEtOpenι W (W.hom ⁻¹ᵁ U)
  obtain ⟨c, hc⟩ := he.bijective.2 (f.val.app (op W) (G.val.map g.op s))
  have := hU _ (proEtOpenPreimageHom W U)
  have h₁ : F.val.map i.op (f.val.app (op W) (G.val.map g.op s)) = 0 :=
    (PresheafOfModules.naturality_apply f.val i.op _).symm.trans
      ((congrArg _ (this.elim _ 0)).trans (map_zero _))
  have h₂ : (fun k ↦ (coefficientSheaf ℓ X).obj.map i.op (c k)) = 0 := (he i).1 <| by
    refine (restrict_linearCombination i e c).symm.trans ?_
    rw [hc, map_zero]
    exact h₁
  have h₃ : c = 0 := funext fun k ↦ by
    refine ULift.down_injective (Subtype.ext (ContinuousMap.ext fun v ↦ ?_))
    obtain ⟨v', h, hv'⟩ : ∃ v' : W.left, v' ⤳ v ∧ W.hom v' = genericPoint X :=
      Flat.generalizingMap W.hom (genericPoint_specializes (α := X) _)
    have hW : v' ∈ W.hom ⁻¹ᵁ U := by
      change W.hom v' ∈ U
      rw [hv']
      exact ((genericPoint_spec X).mem_open_set_iff U.2).2 ⟨x, trivial, hxU⟩
    exact (h.map (c k : ULift.{u + 1} (adicFunctions ℓ W.left)).down.1.continuous).eq.symm.trans
      (congrArg (fun g : ULift.{u + 1} (adicFunctions ℓ (W.hom ⁻¹ᵁ U)) ↦ g.down.1 ⟨v', hW⟩)
        (congrFun h₂ k))
  rw [h₃, map_zero] at hc
  exact ((PresheafOfModules.naturality_apply f.val g.op s).symm.trans hc.symm).trans
    (map_zero _).symm

set_option backward.isDefEq.respectTransparency false in
/-- A scheme is connected if the constant sheaf has no nontrivial idempotent endomorphisms. -/
theorem preconnectedSpace_of_forall_idempotent {K : AdicComplex ℓ X}
    (a : K ≅ AdicComplex.constant ℓ X)
    (h : ∀ e : K ⟶ K, e ≫ e = e → e = 0 ∨ e = 𝟙 K) : PreconnectedSpace X := by
  refine preconnectedSpace_iff_clopen.2 fun s hs ↦ ?_
  let χ := LocallyConstant.charFn (PadicAlgCl ℓ) hs
  have h₀ (y : X) : χ y = 0 ∨ χ y = 1 := by
    by_cases hy : y ∈ s
    exacts [.inr ((LocallyConstant.charFn_eq_one _ y hs).2 hy),
      .inl ((LocallyConstant.charFn_eq_zero _ y hs).2 hy)]
  let f : ULift.{u + 1} (adicFunctions ℓ X) := ⟨⟨⟨χ, χ.continuous⟩, fun x ↦ ⟨⊥, inferInstance,
    .of_forall fun y ↦ (h₀ y).elim (fun h ↦ h ▸ zero_mem _) fun h ↦ h ▸ one_mem _⟩⟩⟩
  have hf : f * f = f := ULift.down_injective (Subtype.ext (ContinuousMap.ext fun y ↦
    show χ y * χ y = χ y by obtain h | h := h₀ y <;> simp [h]))
  let φ : End (AdicComplex.constant ℓ X) ≃+* ULift.{u + 1} (adicFunctions ℓ X) :=
    (endSingleEquiv _).symm.trans (endUnitEquiv (MorphismProperty.Over.mkIdTerminal _ X)
      fun a b ↦ mul_comm (G := (coefficientPresheaf ℓ X).obj _) a b)
  let e : AdicComplex.constant ℓ X ⟶ AdicComplex.constant ℓ X := φ.symm f
  have he : e ≫ e = e := (map_mul φ.symm f f).symm.trans (congrArg φ.symm hf)
  have hφ : φ e = f := φ.apply_symm_apply f
  have hg {g : ULift.{u + 1} (adicFunctions ℓ X)} (hg : φ e = g) (y : X) : χ y = g.down.1 y :=
    congrArg (fun g : ULift.{u + 1} (adicFunctions ℓ X) ↦ g.down.1 y) (hφ.symm.trans hg)
  have he' : e = a.inv ≫ (a.hom ≫ e ≫ a.inv) ≫ a.hom := by simp
  obtain h | h := h (a.hom ≫ e ≫ a.inv) (by simp [reassoc_of% he])
  · rw [h, zero_comp, comp_zero] at he'
    exact .inl (Set.eq_empty_of_forall_notMem fun y ↦ (LocallyConstant.charFn_eq_zero _ y hs).1
      (hg ((congrArg φ he').trans (map_zero φ)) y))
  · rw [h, Category.id_comp, a.inv_hom_id] at he'
    exact .inr (Set.eq_univ_of_forall fun y ↦ (LocallyConstant.charFn_eq_one _ y hs).1
      (hg ((congrArg φ he').trans (map_one φ)) y))

end ComparisonTheorems.GeometricCanonicalBasis
