/-
Tensor products of line bundles with structure sheaves of closed subschemes.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.CompositePairing
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.SubquotientIdeal
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.SubquotientSwap
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.SubquotientTensor

/-!
# Restrictions of line bundles as tensor products

The derived tensor product of a subquotient trivialised on every open with a cyclic one is the sheaf
of the products of sections.  If the second is the structure sheaf of a closed subscheme, this is
the restriction of the first to it.

## Main results

* `FurtherNotions.SplitSubquotient.nonempty_derivedTensor_tensorSpan_iso`
* `FurtherNotions.SplitSubquotient.nonempty_derivedTensor_restrictTo_iso`
-/

open CategoryTheory

noncomputable section

namespace FurtherNotions.SplitSubquotient

open AlgebraicGeometry AlgebraicGeometry.GradedRingDiagram Subquotient

variable {P : Type} [Preorder P] {X : GradedRingDiagram P} {ι κ : Type}

/-- **The product of a subquotient with the structure sheaf of a closed subscheme** is its
restriction. -/
theorem nonempty_tensorSpan_unit_iso (S : X.Subquotient ι) {I : ∀ U, Ideal (X.ring U)}
    (hI : ∀ {U V : P} (h : U ≤ V), ∀ x ∈ I U, X.res h x ∈ I V) :
    Nonempty ((S.tensorSpan ((Subquotient.unit X).restrictTo I hI)).toModule ≅
      (S.restrictTo I hI).toModule) := by
  let T := S.tensorSpan ((Subquotient.unit X).restrictTo I hI)
  let e : ι → ι × PUnit := fun i => (i, PUnit.unit)
  have h₁ {U : P} {M K : Submodule (X.ring U) (ι → X.ring U)}
      {N : Submodule (X.ring U) (PUnit → X.ring U)}
      (h : ∀ a ∈ M, ∀ b ∈ N, b PUnit.unit • a ∈ K) : ∀ v ∈ productSubmodule M N, v ∘ e ∈ K :=
    Submodule.span_le (p := K.comap (LinearMap.funLeft _ _ e)).2 <| by
      rintro _ ⟨a, ha, b, hb, rfl⟩
      show (fun i => a i * b PUnit.unit) ∈ K
      rw [show (fun i => a i * b PUnit.unit) = b PUnit.unit • a from funext fun i => mul_comm _ _]
      exact h a ha b hb
  have h₂ {U : P} {M : Submodule (X.ring U) (ι → X.ring U)}
      {N : Submodule (X.ring U) (PUnit → X.ring U)} {a : ι → X.ring U} (ha : a ∈ M) {r : X.ring U}
      (hr : (fun _ => r) ∈ N) : (r • a) ∘ Prod.fst ∈ productSubmodule M N :=
    Submodule.subset_span ⟨a, ha, _, hr, funext fun p => mul_comm r (a p.1)⟩
  have hnum (U : P) : ∀ v ∈ T.num U, v ∘ e ∈ S.num U :=
    h₁ fun a ha b _ => Submodule.smul_mem _ _ ha
  have hnum' (U : P) : ∀ v ∈ S.num U, v ∘ Prod.fst ∈ T.num U := fun v hv => by
    rw [← one_smul (X.ring U) v]
    exact h₂ hv Submodule.mem_top
  have hden (U : P) : ∀ v ∈ T.den U, v ∘ e ∈ (S.restrictTo I hI).den U := fun v hv => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
    refine add_mem (a := a ∘ e) (b := b ∘ e) (Submodule.mem_sup_left ?_)
      (Submodule.mem_sup_right ?_)
    · exact h₁ (fun c hc b _ => Submodule.smul_mem _ _ hc) a ha
    · refine h₁ (fun c hc b hb => Submodule.smul_mem_smul ?_ hc) b hb
      obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hb
      rw [(Submodule.mem_bot _).1 hx, zero_add]
      exact Submodule.smul_induction_on hy (fun r hr x _ => Ideal.mul_mem_right _ _ hr)
        fun x y hx hy => add_mem hx hy
  have hden' (U : P) : ∀ v ∈ (S.restrictTo I hI).den U, v ∘ Prod.fst ∈ T.den U := fun v hv => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
    refine add_mem (a := a ∘ Prod.fst) (b := b ∘ Prod.fst) (Submodule.mem_sup_left ?_)
      (Submodule.mem_sup_right ?_)
    · rw [← one_smul (X.ring U) a]
      exact h₂ ha Submodule.mem_top
    · refine Submodule.smul_induction_on hb (fun r hr x hx => ?_) fun x y hx hy => ?_
      · refine h₂ hx (Submodule.mem_sup_right ?_)
        rw [show (fun _ => r : PUnit → X.ring U) = r • 1 from funext fun _ => (mul_one r).symm]
        exact Submodule.smul_mem_smul hr Submodule.mem_top
      · exact add_mem hx hy
  exact ⟨{
    hom := (reindexHom T (S.restrictTo I hI) e (fun i => (add_zero _).symm) hnum hden).toHom
    inv := (reindexHom (S.restrictTo I hI) T Prod.fst (fun p => add_zero _) hnum' hden').toHom
    hom_inv_id := toHom_reindexHom_comp _ _ _ _ (fun _ => rfl) _ _ _ _ _ _
    inv_hom_id := toHom_reindexHom_comp _ _ _ _ (fun _ => rfl) _ _ _ _ _ _ }⟩

variable [Fintype ι] [Fintype κ] (S : X.Subquotient ι) (T : X.Subquotient κ)

/-- **The derived tensor product of a line bundle and a cyclic subquotient** is the sheaf of the
products of their sections. -/
theorem nonempty_derivedTensor_tensorSpan_iso
    (hS : ∀ U, ∃ g φ η, S.IsTrivialisedBy U g φ η)
    (hT : ∀ U, ∃ g φ η I, T.IsCyclicBy U g φ η I) :
    Nonempty (((derivedTensor X).obj
        ((DerivedCategory.singleFunctor X.Modules 0).obj S.toModule)).obj
          ((DerivedCategory.singleFunctor X.Modules 0).obj T.toModule) ≅
      (DerivedCategory.singleFunctor X.Modules 0).obj (S.tensorSpan T).toModule) := by
  refine nonempty_derivedTensor_iso S T fun U => ?_
  obtain ⟨g, φ, η, h⟩ := hS U
  obtain ⟨g', φ', η', J, h'⟩ := hT U
  let A := ModuleCat.of (X.ring U) (X.ring U ⧸ (⊥ : Ideal (X.ring U)))
  refine ⟨g, φ, η, ⊥, h.isCyclicBy, g', φ', η', J, h',
    (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj A, inferInstance, fun p => ?_, 𝟙 _,
    inferInstance, fun n hn => ?_⟩
  · by_cases hp : p = 0
    · subst hp
      have : Module.Flat (X.ring U) A :=
        Module.Flat.of_linearEquiv (Submodule.quotEquivOfEqBot ⊥ rfl)
      exact Module.Flat.of_linearEquiv
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 A).toLinearEquiv
    · have := ModuleCat.subsingleton_of_isZero
        (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 A p hp)
      infer_instance
  · exact (HomologicalComplex.exactAt_single_obj _ _ _ _ hn).of_iso
      ((HomologicalComplex.singleMapHomologicalComplex _ _ _).symm.app A)

/-- **The restriction of a line bundle to a closed subscheme** is its derived tensor product with
the structure sheaf of the subscheme. -/
theorem nonempty_derivedTensor_restrictTo_iso (hS : ∀ U, ∃ g φ η, S.IsTrivialisedBy U g φ η)
    {I : ∀ U, Ideal (X.ring U)} (hI : ∀ {U V : P} (h : U ≤ V), ∀ x ∈ I U, X.res h x ∈ I V)
    (hc : ∀ U, HasComponents (I U)) {O M : X.Modules}
    (hO : O = ((Subquotient.unit X).restrictTo I hI).toModule)
    (hM : M = (S.restrictTo I hI).toModule) :
    Nonempty (((derivedTensor X).obj
        ((DerivedCategory.singleFunctor X.Modules 0).obj S.toModule)).obj
          ((DerivedCategory.singleFunctor X.Modules 0).obj O) ≅
      (DerivedCategory.singleFunctor X.Modules 0).obj M) := by
  subst hO hM
  obtain ⟨e⟩ := nonempty_derivedTensor_tensorSpan_iso S ((Subquotient.unit X).restrictTo I hI) hS
    fun U => ⟨_, _, _, _, (isTrivialisedBy_unit U).isCyclicBy_restrictTo I hI (hc U)⟩
  obtain ⟨e'⟩ := nonempty_tensorSpan_unit_iso S hI
  exact ⟨e ≪≫ (DerivedCategory.singleFunctor X.Modules 0).mapIso e'⟩

end FurtherNotions.SplitSubquotient

end
