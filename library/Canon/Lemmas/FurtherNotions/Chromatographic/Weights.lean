import Canon.Lemmas.StatementNotions.WebsterWilliamson.EigenspaceHomology
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Weights
import Mathlib.Algebra.Polynomial.RingDivision

/-!
# The part of a weight is exact

A complex vector space whose operator is diagonalisable, with finitely many eigenvalues, is the sum
of its parts of the various weights. On complexes of such spaces, the part of a weight commutes with
cohomology.

## Main results

* `FurtherNotions.nonempty_weightPart_homology_iso`
-/

open CategoryTheory Limits Polynomial WebsterWilliamson

namespace FurtherNotions

attribute [local instance] StatementNotions.EndofunctorCoalgebra.abelian

/-- A vector that a product of differences of an operator and distinct scalars annihilates is a sum
of eigenvectors. -/
theorem ker_aeval_prod_le {k V : Type*} [Field k] [AddCommGroup V] [Module k V] (f : Module.End k V)
    (s : Finset k) : LinearMap.ker (aeval f (∏ α ∈ s, (X - C α))) ≤ ⨆ α ∈ s, f.eigenspace α := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Module.End.one_eq_id]
  | insert a s ha ih =>
    have h : IsCoprime (X - C a) (∏ α ∈ s, (X - C α)) := IsCoprime.prod_right fun b hb ↦
      isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 (ne_of_mem_of_not_mem hb ha).symm).isUnit
    rw [Finset.prod_insert ha, ← sup_ker_aeval_eq_ker_aeval_mul_of_coprime f h,
      Finset.iSup_insert]
    refine sup_le_sup (fun x hx ↦ ?_) ih
    rw [Module.End.mem_eigenspace_iff]
    simpa [sub_eq_zero] using hx

/-- The operator of a coalgebra of the identity is diagonalisable, with finitely many
eigenvalues. -/
def IsDiagonalisable (V : Endofunctor.Coalgebra (𝟭 (ModuleCat.{0} ℂ))) : Prop :=
  ∃ s : Finset ℂ, aeval (operator V) (∏ α ∈ s, (X - C α)) = 0

variable {V W : Endofunctor.Coalgebra (𝟭 (ModuleCat.{0} ℂ))} (i : ℤ)

/-- A morphism of coalgebras maps a vector to one of weight `i` only if it maps a vector of weight
`i` to the same vector. -/
theorem exists_mem_weightSpace (hV : IsDiagonalisable V) (f : V ⟶ W) {x : V.V}
    (hx : f.f x ∈ weightSpace i W) : ∃ y ∈ weightSpace i V, f.f y = f.f x := by
  obtain ⟨s, hs⟩ := hV
  let rest (U : Endofunctor.Coalgebra (𝟭 (ModuleCat.{0} ℂ))) : Submodule ℂ U.V :=
    ⨆ α ∈ {α : ℂ | ‖α‖ ^ 2 ≠ 2 ^ i}, (operator U).maxGenEigenspace α
  have h : weightSpace i V ⊔ rest V = ⊤ := by
    have hs' : LinearMap.ker (aeval (operator V) (∏ α ∈ s, (X - C α))) = ⊤ := by
      rw [hs, LinearMap.ker_zero]
    refine top_unique (hs' ▸ (ker_aeval_prod_le _ s).trans (iSup₂_le fun α _ ↦ ?_))
    refine Module.End.eigenspace_le_maxGenEigenspace.trans ?_
    by_cases hα : ‖α‖ ^ 2 = 2 ^ i
    · exact (le_iSup (fun β : {β : ℂ // ‖β‖ ^ 2 = 2 ^ i} ↦ (operator V).maxGenEigenspace β.1)
        ⟨α, hα⟩).trans le_sup_left
    · exact (le_biSup (operator V).maxGenEigenspace (i := α) hα).trans le_sup_right
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (h ▸ Submodule.mem_top : x ∈ _ ⊔ _)
  refine ⟨y, hy, ?_⟩
  have h₁ : f.f z ∈ weightSpace i W := by
    have := sub_mem hx (weightSpace_le_comap i f hy)
    simpa using this
  have h₂ : f.f z ∈ rest W := by
    refine (iSup₂_le fun α hα v hv ↦ ?_ : rest V ≤ (rest W).comap f.f.hom) hz
    exact Submodule.mem_iSup_of_mem α (Submodule.mem_iSup_of_mem hα
      (StatementNotions.WebsterWilliamson.map_mem_maxGenEigenspace f.f.hom
        (fun x ↦ (ConcreteCategory.congr_hom f.h x)) hv))
  have h₃ : Disjoint (weightSpace i W) (rest W) := by
    rw [weightSpace, iSup_subtype]
    exact (operator W).independent_maxGenEigenspace.disjoint_biSup_biSup
      (Set.disjoint_left.2 fun α h h' ↦ h' h)
  rw [map_add, Submodule.disjoint_def.1 h₃ _ h₁ h₂, add_zero]

/-- A polynomial that annihilates an operator annihilates its restriction to a subspace. -/
theorem aeval_eq_zero_of_injective {k V W : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] {a : Module.End k V} {b : Module.End k W} (f : V →ₗ[k] W)
    (hf : Function.Injective f) (h : b ∘ₗ f = f ∘ₗ a) {p : k[X]} (hp : aeval b p = 0) :
    aeval a p = 0 := by
  have h' (q : k[X]) (x : V) : aeval b q (f x) = f (aeval a q x) := by
    induction q using Polynomial.induction_on' with
    | add q r hq hr => simp [hq, hr]
    | monomial n c =>
      have := LinearMap.congr_fun (Module.End.commute_pow_left_of_commute h n) x
      simpa [aeval_monomial] using congrArg (c • ·) this
  refine LinearMap.ext fun x ↦ hf ?_
  rw [← h', hp]
  simp

/-- On an exact sequence that begins with a diagonalisable operator, the parts of a weight are
exact. -/
theorem exact_map_weightPart {S : ShortComplex (Endofunctor.Coalgebra (𝟭 (ModuleCat.{0} ℂ)))}
    (hS : S.Exact) (h : IsDiagonalisable S.X₁) : (S.map (weightPart i)).Exact := by
  have h₁ := (ShortComplex.moduleCat_exact_iff _).1 (hS.map (Endofunctor.Coalgebra.forget _))
  refine (ShortComplex.moduleCat_exact_iff _).2 fun ⟨x, hx⟩ h₀ ↦ ?_
  obtain ⟨y, rfl⟩ := h₁ x (congrArg Subtype.val h₀)
  obtain ⟨z, hz, hyz⟩ := exists_mem_weightSpace i h S.f hx
  exact ⟨⟨z, hz⟩, Subtype.ext hyz⟩

/-- **The part of a weight commutes with cohomology**, if the operators are diagonalisable. -/
theorem nonempty_weightPart_homology_iso
    {S : ShortComplex (Endofunctor.Coalgebra (𝟭 (ModuleCat.{0} ℂ)))} (h₁ : IsDiagonalisable S.X₁)
    (h₂ : IsDiagonalisable S.X₂) :
    Nonempty ((weightPart i).obj S.homology ≅ (S.map (weightPart i)).homology) := by
  let h := S.leftHomologyData
  have hi : Function.Injective h.i.f :=
    (ModuleCat.mono_iff_injective _).1 ((Endofunctor.Coalgebra.forget _).map_mono h.i)
  have hK : IsDiagonalisable h.K := h₂.imp fun _ ↦ aeval_eq_zero_of_injective h.i.f.hom hi
    (LinearMap.ext fun x ↦ (ConcreteCategory.congr_hom h.i.h x).symm)
  let T : ShortComplex (Endofunctor.Coalgebra (𝟭 (ModuleCat.{0} ℂ))) := .mk h.i S.g h.wi
  let U : ShortComplex (Endofunctor.Coalgebra (𝟭 (ModuleCat.{0} ℂ))) := .mk h.f' h.π h.wπ
  have hT := exact_map_weightPart i (T.exact_of_f_is_kernel h.hi) hK
  have hU := exact_map_weightPart i (U.exact_of_g_is_cokernel h.hπ) h₁
  have : Mono (T.map (weightPart i)).f := (ModuleCat.mono_iff_injective _).2 fun x y hxy ↦
    Subtype.ext (hi (congrArg Subtype.val hxy))
  have : Epi (U.map (weightPart i)).g := by
    refine (ModuleCat.epi_iff_surjective _).2 fun ⟨x, hx⟩ ↦ ?_
    obtain ⟨y, rfl⟩ := (ModuleCat.epi_iff_surjective _).1
      ((Endofunctor.Coalgebra.forget _).map_epi h.π) x
    obtain ⟨z, hz, hyz⟩ := exists_mem_weightSpace i hK h.π hx
    exact ⟨⟨z, hz⟩, Subtype.ext hyz⟩
  have : h.IsPreservedBy (weightPart i) :=
    { g := preservesLimit_of_preserves_limit_cone h.hi
        ((KernelFork.isLimitMapConeEquiv _ _).symm hT.fIsKernel)
      f' := preservesColimit_of_preserves_colimit_cocone h.hπ
        ((CokernelCofork.isColimitMapCoconeEquiv _ _).symm hU.gIsCokernel) }
  exact ⟨(weightPart i).mapIso h.homologyIso ≪≫ (h.map (weightPart i)).homologyIso.symm⟩

end FurtherNotions
