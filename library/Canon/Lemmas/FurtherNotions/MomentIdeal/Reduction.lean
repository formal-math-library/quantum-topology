import Canon.CategoryTheory.Monoidal.AlgebraObject.HamiltonianReduction
import Canon.CategoryTheory.Monoidal.Module.CoendCounit
import Canon.Lemmas.CoendAlgebra.InvariantProduct
import Canon.Lemmas.FurtherNotions.ModuliAlgebra.RepPresentable
import Canon.Lemmas.FurtherNotions.MomentIdeal.MomentMap

/-!
# The quantised character variety is a Hamiltonian reduction

Let `F` be the coend algebra of `Rep_q(G)`, with its counit `ε`, and `μ` the quantum moment map from
`F` to the moduli algebra `A` that has the coefficients of the boundary matrices as values.  The
relative tensor product `A ⊗_F 𝟙` along `μ` and `ε` is the quotient of `A` by the ideal of the
moment map.  Its invariants are those of the quantum group, since an invariant vector with degrees
in the root lattice has degree zero, and they multiply as in the quantised character variety.

## Main results

* `FurtherNotions.MomentReduction.cls_eq_zero_iff`: the relative tensor product.
* `FurtherNotions.MomentReduction.isHamiltonianReduction`: the quantised character variety is the
  Hamiltonian reduction in the sense of algebras in a braided category.
-/

open CategoryTheory Limits MonoidalCategory TensorProduct QuantumGroup ChainFactorization
open FurtherNotions.ModuliAlgebra
open BraidedCategory.CoendAlgebra (relTensorCls relTensorCls_condition
  whiskerLeft_relTensorCls_actLeft existsUnique_isInvariantProduct existsUnique_relTensorOne_hom)

noncomputable section

namespace FurtherNotions.MomentReduction

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}

/-- A map to the unit object is central through the field goal. -/
theorem central_tensorUnit {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C] (V : C)
    [HasRightDual V] (f : (Vᘁ : C) ⊗ V ⟶ 𝟙_ C) :
    𝟙_ C ◁ f ≫ (λ_ (𝟙_ C)).hom =
      BraidedCategory.fieldGoal (𝟙_ C) V ≫ f ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom := by
  rw [BraidedCategory.fieldGoal_unit, leftUnitor_naturality, Category.assoc, unitors_equal,
    rightUnitor_naturality, Iso.inv_hom_id_assoc]

section Invariants

/-- An invariant vector has no component whose degree is in the root lattice and not zero. -/
theorem proj_eq_zero_of_invariant (X : LusztigRep G ℂ q) {v : X.V}
    (hv : ∀ h, X.ρ h v = Coalgebra.counit (R := ℂ) h • v) {x : Λ} (hx : x ≠ 0)
    (hr : x ∈ LinearMap.range (Finsupp.linearCombination ℤ G.root)) : X.proj x v = 0 := by
  obtain ⟨ν, rfl⟩ := hr
  obtain ⟨u, hu⟩ := exists_separator G q (ν := ν) (ν' := 0) fun h => hx (by rw [h, map_zero])
  have h0 : Coalgebra.counit (R := ℂ) u = 0 := by
    have h := (hu (LusztigRep.trivial G ℂ q)).2.1 (1 : ℂ) (by
      rw [map_zero]
      exact (singleDegree_self ℂ ℂ (0 : Λ)).ge Submodule.mem_top)
    exact (mul_one _).symm.trans ((trivial_rho_apply u (1 : ℂ)).symm.trans h)
  have h1 := LinearMap.congr_fun (X.comp_proj (hu X).2.2 (Finsupp.linearCombination ℤ G.root ν)) v
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hv, h0, zero_smul, map_zero] at h1
  rw [← h1]
  exact ((hu X).1 _ (X.proj_mem _ v)).symm

/-- An invariant vector of degree zero as a morphism out of the unit object. -/
def invariantHom (X : LocallyFiniteLusztigRep G ℂ q) (v : X.obj.V)
    (hv : ∀ h, X.obj.ρ h v = Coalgebra.counit (R := ℂ) h • v) (h0 : v ∈ X.obj.weight 0) :
    𝟙_ (LocallyFiniteLusztigRep G ℂ q) ⟶ X :=
  ObjectProperty.homMk ⟨LinearMap.toSpanSingleton ℂ X.obj.V v, fun h => by
      have key : ∀ c : ℂ, (Coalgebra.counit (R := ℂ) h * c) • v = X.obj.ρ h (c • v) := fun c => by
        rw [map_smul, hv, smul_smul, mul_comm]
      exact LinearMap.ext fun c =>
        (congrArg (fun c : ℂ => c • v) (trivial_rho_apply h c)).trans (key c),
    fun x c hc => by
      by_cases hx : x = 0
      · subst hx
        exact Submodule.smul_mem _ (show ℂ from c) h0
      · have h0 : c = (0 : ℂ) := eq_zero_of_mem_singleDegree ℂ ℂ hx hc
        exact (congrArg (fun c : ℂ => c • v ∈ X.obj.weight x) h0).mpr (by simp)⟩

/-- The value at `1` of a morphism out of the unit object is invariant. -/
theorem rho_apply_one {X : LocallyFiniteLusztigRep G ℂ q}
    (f : 𝟙_ (LocallyFiniteLusztigRep G ℂ q) ⟶ X) (h : RestrictedUq G.latticeDatum ℂ q) :
    X.obj.ρ h (lin f (1 : ℂ)) = Coalgebra.counit (R := ℂ) h • lin f (1 : ℂ) := by
  have e := LinearMap.congr_fun (f.hom.2.1 h) (1 : ℂ)
  exact e.symm.trans ((congrArg (lin f) (trivial_rho_apply h (1 : ℂ))).trans
    (map_smul (lin f) (Coalgebra.counit (R := ℂ) h) (1 : ℂ)))

end Invariants

variable {D : RibbonDatum G ℂ q} {g : ℕ}

instance : HasColimitsOfSize.{0, 0} (LocallyFiniteLusztigRep G ℂ q) := hasColimits G ℂ q

instance (X : LocallyFiniteLusztigRep G ℂ q) : PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
  preservesColimits_tensorLeft X

instance (X : LocallyFiniteLusztigRep G ℂ q) : PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
  preservesColimits_tensorRight X

variable [BraidedCategory (LocallyFiniteLusztigRep G ℂ q)]
  {F : BraidedCategory.CoendAlgebra (LocallyFiniteLusztigRep G ℂ q)}
  (φ : F.toMon ⟶ Mon.mk (moduliObject D g))
  (ε : F.toMon ⟶ Mon.trivial (LocallyFiniteLusztigRep G ℂ q))

/-- The class of an element of the moduli algebra in the relative tensor product, as a
morphism. -/
def classMap : moduliObject D g ⟶ (Bimod.relTensor φ ε).X :=
  (ρ_ (moduliObject D g)).inv ≫ relTensorCls F φ ε

/-- The class of an element of the moduli algebra in the relative tensor product. -/
def cls : moduliAlgebra D g →ₗ[ℂ] (Bimod.relTensor φ ε).X.obj.V :=
  lin (classMap φ ε) ∘ₗ (toRep D g).toLinearMap

/-- The quantum group acts on the classes. -/
theorem cls_act (h : RestrictedUq G.latticeDatum ℂ q) (a : moduliAlgebra D g) :
    cls φ ε ((moduliAlgebra.action D g).act h a) = (Bimod.relTensor φ ε).X.obj.ρ h (cls φ ε a) := by
  refine (congrArg (lin (classMap φ ε)) (rho_toRep D g h a).symm).trans ?_
  exact LinearMap.congr_fun ((classMap φ ε).hom.2.1 h) (toRep D g a)

/-- Every element of the relative tensor product is a class. -/
theorem cls_surjective : Function.Surjective (cls φ ε) := by
  have := preservesColimits_underlying G ℂ q
  have h0 : Epi (relTensorCls F φ ε) := inferInstance
  have h : Epi (classMap φ ε) := @epi_comp _ _ _ _ _ _ inferInstance _ h0
  have h2 : Epi ((underlying G ℂ q).map (classMap φ ε)) := inferInstance
  exact ((ModuleCat.epi_iff_surjective _).1 h2).comp (toRep D g).surjective

/-- The class in terms of the projection of the tensor product. -/
theorem cls_eq (a : moduliAlgebra D g) : cls φ ε a =
    lin (relTensorCls F φ ε) (toRep D g a ⊗ₜ[ℂ] (1 : ℂ)) :=
  rfl

/-- In the relative tensor product `a μ(x)` is the multiple `ε(x) a`. -/
theorem cls_mul_moment (a : moduliAlgebra D g) {b : moduliAlgebra D g} {x : F.toMon.X.obj.V}
    (hb : toRep D g b = lin φ.hom x) :
    cls φ ε (a * b) = (show ℂ from lin ε.hom x) • cls φ ε a := by
  have h := LinearMap.congr_fun (congrArg lin
    (relTensorCls_condition F φ ε))
      ((toRep D g a ⊗ₜ[ℂ] x) ⊗ₜ[ℂ] (1 : ℂ))
  rw [cls_eq, ← repMul_tmul, hb]
  refine h.trans ?_
  have h1 : toRep D g a ⊗ₜ[ℂ] (show ℂ from lin ε.hom x) =
      (show ℂ from lin ε.hom x) • (toRep D g a ⊗ₜ[ℂ] (1 : ℂ)) := by
    rw [← TensorProduct.tmul_smul, smul_eq_mul, mul_one]
  refine Eq.trans ?_ ((congrArg (lin (relTensorCls F φ ε)) h1).trans
    (map_smul _ _ _))
  exact congrArg (fun c : ℂ => lin (relTensorCls F φ ε)
    (toRep D g a ⊗ₜ[ℂ] c)) (mul_one (show ℂ from lin ε.hom x))

/-- The left action of the moduli algebra on the classes. -/
theorem cls_mul (a b : moduliAlgebra D g) : cls φ ε (a * b) =
    lin (Bimod.relTensor φ ε).actLeft (toRep D g a ⊗ₜ[ℂ] cls φ ε b) := by
  have h := LinearMap.congr_fun (congrArg lin
    (whiskerLeft_relTensorCls_actLeft F φ ε))
      (toRep D g a ⊗ₜ[ℂ] (toRep D g b ⊗ₜ[ℂ] (1 : ℂ)))
  rw [cls_eq, ← repMul_tmul]
  exact h.symm

variable {φ ε}

/-- An invariant class has degree zero, since the degrees of the moduli algebra are in the root
lattice. -/
theorem mem_weight_zero_of_invariant {v : (Bimod.relTensor φ ε).X.obj.V}
    (hv : ∀ h, (Bimod.relTensor φ ε).X.obj.ρ h v = Coalgebra.counit (R := ℂ) h • v) :
    v ∈ (Bimod.relTensor φ ε).X.obj.weight 0 := by
  obtain ⟨a, rfl⟩ := cls_surjective φ ε v
  rw [← LusztigRep.sum_proj_support _ (cls φ ε a)]
  refine Submodule.sum_mem _ fun x _ => ?_
  by_cases hx : x = 0
  · exact hx ▸ LusztigRep.proj_mem _ x _
  by_cases hr : x ∈ LinearMap.range (Finsupp.linearCombination ℤ G.root)
  · rw [proj_eq_zero_of_invariant _ hv hx hr]
    exact zero_mem _
  · have h0 : (moduliRep D g).proj x (toRep D g a) = 0 := by
      obtain ⟨b, hb⟩ := (toRep D g).surjective ((moduliRep D g).proj x (toRep D g a))
      have h := (toRep_mem_weight D g).1 (hb ▸ (moduliRep D g).proj_mem x (toRep D g a))
      have h' : FurtherTheory.CharacterVariety.weightSpan (moduliAlgebra.action D g) x = ⊥ :=
        Submodule.span_eq_bot.2 fun c hc => absurd hc.1 hr
      rw [h', Submodule.mem_bot] at h
      rw [← hb, h, map_zero]
    have h1 := LinearMap.congr_fun
      (LusztigRep.comp_proj _ (classMap φ ε).hom.2.2 x) (toRep D g a)
    refine (congrArg (· ∈ _) (h1.symm.trans ((congrArg (lin (classMap φ ε)) h0).trans
      (map_zero _)))).mpr (zero_mem _)

variable (hφ : F.IsQuantumMomentMap φ.hom)
  (hv : ∀ (V : LocallyFiniteLusztigRep G ℂ q) [HasRightDual V]
    (f : (Vᘁ : LocallyFiniteLusztigRep G ℂ q).obj.V) (v : V.obj.V),
    lin (F.ι V ≫ φ.hom) (f ⊗ₜ[ℂ] v) =
      toRep D g (coef (momentMatrix D g (freeObj V)) v (toForm V f)))
  (hε : F.IsCounit ε)

include hφ hv hε

/-- The relative tensor product is the quotient by the ideal of the moment map. -/
theorem cls_eq_zero_iff {a : moduliAlgebra D g} : cls φ ε a = 0 ↔ a ∈ momentIdeal D g := by
  have hI := momentIdeal_eq_span (D := D) (g := g) (m := φ.hom) hφ hv (ε := ε.hom) hε
  constructor
  · intro ha
    -- the values of `μ` are their counits modulo the ideal
    have hmem : ∀ (x : F.toMon.X.obj.V) (b : moduliAlgebra D g), toRep D g b = lin φ.hom x →
        b - (show ℂ from lin ε.hom x) • 1 ∈ momentIdeal D g := by
      intro x b hb
      let u : F.toMon.X.obj.V := lin F.one (1 : ℂ)
      have e1 : lin ε.hom u = (1 : ℂ) :=
        LinearMap.congr_fun (congrArg lin (IsMonHom.one_hom ε.hom)) (1 : ℂ)
      have e2 : lin φ.hom u = toRep D g 1 :=
        (LinearMap.congr_fun (congrArg lin hφ.1) (1 : ℂ)).trans (one_smul ℂ (toRep D g 1))
      rw [hI]
      refine Ideal.subset_span ⟨x - (show ℂ from lin ε.hom x) • u, ?_, ?_⟩
      · refine (map_sub (lin ε.hom) _ _).trans (sub_eq_zero.2 ?_)
        refine Eq.symm ((map_smul (lin ε.hom) _ _).trans ?_)
        exact (congrArg (fun c : ℂ => (show ℂ from lin ε.hom x) * c) e1).trans (mul_one _)
      · rw [map_sub, map_smul, hb]
        refine Eq.symm ((map_sub (lin φ.hom) _ _).trans (congrArg (lin φ.hom x - ·) ?_))
        exact (map_smul (lin φ.hom) _ _).trans (congrArg _ e2)
    let N : Submodule ℂ (moduliRep D g).V :=
      ((momentIdeal D g).restrictScalars ℂ).comap (toRep D g).symm.toLinearMap
    let k : (underlying G ℂ q).obj (moduliObject D g ⊗ 𝟙_ _) ⟶
        ModuleCat.of ℂ ((moduliRep D g).V ⧸ N) :=
      ModuleCat.ofHom (N.mkQ ∘ₗ (TensorProduct.rid ℂ (moduliRep D g).V).toLinearMap)
    have := preservesColimits_underlying G ℂ q
    obtain ⟨l, hl⟩ := Cofork.IsColimit.desc' (isColimitOfHasCoequalizerOfPreservesColimit
      (underlying G ℂ q) ((Bimod.restrictRight φ).actRight ▷ (Bimod.restrictLeft ε).X)
      ((α_ _ _ _).hom ≫ (Bimod.restrictRight φ).X ◁ (Bimod.restrictLeft ε).actLeft)) k (by
        refine ModuleCat.hom_ext (TensorProduct.ext_threefold fun b x (c : ℂ) => ?_)
        obtain ⟨b, rfl⟩ := (toRep D g).surjective b
        obtain ⟨y, hy⟩ := (toRep D g).surjective (lin φ.hom x)
        refine (Submodule.Quotient.eq N).2 ?_
        change (toRep D g).symm (c • repMul D g (toRep D g b ⊗ₜ[ℂ] lin φ.hom x) -
          ((show ℂ from lin ε.hom x) * c) • toRep D g b) ∈ momentIdeal D g
        have e : c • repMul D g (toRep D g b ⊗ₜ[ℂ] lin φ.hom x) -
            ((show ℂ from lin ε.hom x) * c) • toRep D g b =
              toRep D g (c • (b * (y - (show ℂ from lin ε.hom x) • 1))) := by
          rw [← hy, repMul_tmul, mul_sub, mul_smul_comm, mul_one, smul_sub, map_sub, map_smul,
            map_smul, map_smul, smul_smul, mul_comm c]
        rw [e, LinearEquiv.symm_apply_apply]
        exact Submodule.smul_of_tower_mem _ c (Ideal.mul_mem_left _ b (hmem x y hy)))
    have h1 : k.hom (toRep D g a ⊗ₜ[ℂ] (1 : ℂ)) = 0 := by
      rw [← hl]
      exact (congrArg l.hom ha).trans (map_zero _)
    have h2 : (toRep D g).symm ((1 : ℂ) • toRep D g a) ∈ momentIdeal D g :=
      (Submodule.Quotient.mk_eq_zero N).1 h1
    rwa [one_smul, LinearEquiv.symm_apply_apply] at h2
  · intro ha
    rw [hI] at ha
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨x, hx, hax⟩ := ha
      have h := cls_mul_moment φ ε 1 hax
      rw [one_mul] at h
      exact h.trans ((congrArg (fun c : ℂ => c • cls φ ε 1) hx).trans (zero_smul ℂ _))
    | zero => exact map_zero _
    | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
    | smul b a _ ha =>
      rw [smul_eq_mul, cls_mul]
      exact (congrArg (fun y => lin (Bimod.relTensor φ ε).actLeft (toRep D g b ⊗ₜ[ℂ] y)) ha).trans
        ((congrArg (lin (Bimod.relTensor φ ε).actLeft) (TensorProduct.tmul_zero _ _)).trans
          (map_zero _))

/-- The invariants of the relative tensor product are the quantised character variety. -/
theorem exists_invariantEquiv : ∃ e : quantumCharacterVariety D g ≃ₗ[ℂ]
    (𝟙_ (LocallyFiniteLusztigRep G ℂ q) ⟶ (Bimod.relTensor φ ε).X),
      ∀ x a, x.1 = Submodule.Quotient.mk a → lin (e x) (1 : ℂ) = cls φ ε a := by
  let E : (moduliAlgebra D g ⧸ momentIdeal D g) →ₗ[ℂ] (Bimod.relTensor φ ε).X.obj.V :=
    ((momentIdeal D g).restrictScalars ℂ).liftQ (cls φ ε)
      (fun a ha => (cls_eq_zero_iff hφ hv hε).2 ha) ∘ₗ
        (Submodule.Quotient.restrictScalarsEquiv ℂ (momentIdeal D g)).symm.toLinearMap
  have hE : ∀ a, E (Submodule.Quotient.mk a) = cls φ ε a := fun a => rfl
  have hinv : ∀ (x : quantumCharacterVariety D g) h,
      (Bimod.relTensor φ ε).X.obj.ρ h (E x.1) = Coalgebra.counit (R := ℂ) h • E x.1 := by
    rintro ⟨⟨a⟩, ha⟩ h
    have h0 := (cls_eq_zero_iff hφ hv hε).2 (mk_mem_invariantsModulo_iff.1 ha h)
    rw [map_sub, map_smul, cls_act] at h0
    exact sub_eq_zero.1 h0
  let L : quantumCharacterVariety D g →ₗ[ℂ]
      (𝟙_ (LocallyFiniteLusztigRep G ℂ q) ⟶ (Bimod.relTensor φ ε).X) :=
    { toFun := fun x => invariantHom _ (E x.1) (hinv x) (mem_weight_zero_of_invariant (hinv x))
      map_add' := fun x y => lin_ext (LinearMap.ext fun c : ℂ => by
        change c • E (x.1 + y.1) = c • E x.1 + c • E y.1
        rw [map_add, smul_add])
      map_smul' := fun r x => lin_ext (LinearMap.ext fun c : ℂ => by
        change c • E (r • x.1) = r • c • E x.1
        rw [map_smul, smul_comm]) }
  have hL : ∀ x, lin (L x) (1 : ℂ) = E x.1 := fun x => one_smul ℂ (E x.1)
  refine ⟨LinearEquiv.ofBijective L ⟨(injective_iff_map_eq_zero L).2 ?_, fun f => ?_⟩,
    fun x a h => (hL x).trans (congrArg E h)⟩
  · rintro ⟨⟨a⟩, ha⟩ h
    have h1 := (hL _).symm.trans (LinearMap.congr_fun (congrArg lin h) (1 : ℂ))
    exact Subtype.ext ((Submodule.Quotient.mk_eq_zero _).2 ((cls_eq_zero_iff hφ hv hε).1 h1))
  · obtain ⟨a, ha⟩ := cls_surjective φ ε (lin f (1 : ℂ))
    refine ⟨⟨Submodule.Quotient.mk a, mk_mem_invariantsModulo_iff.2 fun h =>
      (cls_eq_zero_iff hφ hv hε).1 ?_⟩, ?_⟩
    · rw [map_sub, map_smul, cls_act, ha]
      exact sub_eq_zero.2 (rho_apply_one f h)
    · exact lin_ext (LinearMap.ext_ring ((hL _).trans ha))

/-- **The quantised character variety is the Hamiltonian reduction** of the moduli algebra along
the quantum moment map of the boundary matrices, at the counit. -/
theorem isHamiltonianReduction :
    Bimod.IsHamiltonianReduction ℂ (quantumCharacterVariety D g) φ ε := by
  have hε' : F.IsQuantumMomentMap ε.hom :=
    ⟨IsMonHom.one_hom ε.hom, IsMonHom.mul_hom ε.hom, fun V _ => central_tensorUnit V _⟩
  obtain ⟨e, he⟩ := exists_invariantEquiv hφ hv hε
  refine ⟨hφ, hε', e, fun x y h => ?_⟩
  obtain ⟨r, -, hu⟩ := existsUnique_isInvariantProduct F φ ε hφ hε'
    (e x) (e y)
  suffices hxy : Bimod.IsInvariantProduct φ ε (e x) (e y) (e (x * y)) from
    ⟨fun h' => (hu _ h').trans (hu _ hxy).symm, fun h' => h' ▸ hxy⟩
  obtain ⟨f, hf, -⟩ := existsUnique_relTensorOne_hom F φ ε hφ hε' (e y)
  refine ⟨f, hf, lin_ext (LinearMap.ext_ring ?_)⟩
  obtain ⟨⟨a⟩, ha⟩ := x
  obtain ⟨⟨b⟩, hb⟩ := y
  have h1 : lin f.hom (cls φ ε 1) = cls φ ε b := by
    refine Eq.trans ?_ ((LinearMap.congr_fun (congrArg lin hf) (1 : ℂ)).trans (he _ b rfl))
    refine congrArg (lin f.hom) ?_
    refine congrArg (lin (relTensorCls F φ ε)) ?_
    exact congrArg (· ⊗ₜ[ℂ] (1 : ℂ)) (one_smul ℂ (toRep D g 1)).symm
  -- the endomorphism is linear over the moduli algebra
  have h2 : lin f.hom (cls φ ε a) = cls φ ε (a * b) := by
    have h := LinearMap.congr_fun (congrArg lin f.left_act_hom) (toRep D g a ⊗ₜ[ℂ] cls φ ε 1)
    have ha := cls_mul φ ε a 1
    rw [mul_one] at ha
    rw [cls_mul, ha]
    exact h.trans (congrArg (fun y => lin (Bimod.relTensor φ ε).actLeft (toRep D g a ⊗ₜ[ℂ] y)) h1)
  exact (congrArg (lin f.hom) (he _ a rfl)).trans (h2.trans (he _ (a * b) rfl).symm)

end FurtherNotions.MomentReduction

end
