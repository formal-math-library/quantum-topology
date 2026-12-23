import Canon.Lemmas.Algebra.Homology.QuasiIsoElements
import Canon.Lemmas.FloerLinks.Webster.Moves.ResolutionFunctors
import Canon.Lemmas.FloerLinks.Webster.Moves.SingleRowTotal
import Canon.Lemmas.FoamCategories.Webster.ScalarTensor

/-!
# Maps out of a complex of bimodules and a tensor product

Let `A` be the ground field. An element `g` of a graded `A`-`B`-bimodule `P` and an element `h` of a
graded `B`-`A`-bimodule `H` give the map `F ↦ F(g) ⊗ h` from the maps `P → N` of right modules to
`N ⊗ H`, naturally in `N`. A complex of modules that is exact below its top degree is
quasi-isomorphic to the cokernel there.

## Main definitions

* `FurtherNotions.Webster.evalTmul`: the natural transformation.
* `FurtherNotions.Webster.toPlacedAt`: a map from a functor to complexes to one placed in one degree.

## Main results

* `FurtherNotions.Webster.quasiIso_of_topDegree`
-/

universe u v w

open CategoryTheory Limits MulOpposite ComplexShape
open RightGradedModuleCat RightGradedModuleCat.GradedBimodule

noncomputable section

namespace FurtherNotions.Webster

open FloerLinks.Webster FoamCat.Webster

section TopDegree

/-- A complex that is exact below its top degree `t` is quasi-isomorphic to its cokernel there. -/
theorem quasiIso_of_topDegree {R : Type v} [Ring R] {K L : CochainComplex (ModuleCat.{w} R) ℤ}
    (t : ℤ) (φ : K ⟶ L) (hL : ∀ i : ℤ, i ≠ t → Subsingleton (L.X i))
    (hK : ∀ i : ℤ, t < i → Subsingleton (K.X i)) (hsurj : Function.Surjective (φ.f t))
    (hex : ∀ i j l : ℤ, j ≤ t → i + 1 = j → j + 1 = l → ∀ x, K.d j l x = 0 → φ.f j x = 0 →
      ∃ y, K.d i j y = x) : QuasiIso φ := by
  rw [CochainComplex.quasiIso_iff_relativeBoundary]
  intro k n m o hk hn hm x y hx hxy
  have hdL : ∀ i j (z : L.X i), i + 1 = j → L.d i j z = 0 := fun i j z hij => by
    by_cases hj : j = t
    · have := hL i (by omega)
      rw [Subsingleton.elim z 0, map_zero]
    · have := hL j hj
      exact Subsingleton.elim _ _
  rw [hdL n m y hn, add_zero] at hxy
  by_cases hm' : t < m
  · have := hK m hm'
    by_cases hn' : n = t
    · subst hn'
      obtain ⟨x', hx'⟩ := hsurj y
      exact ⟨x', 0, Subsingleton.elim _ _, by rw [map_zero, add_zero, hx']⟩
    · have := hL n hn'
      exact ⟨0, 0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  · have := hL n (by omega)
    obtain ⟨x', hx'⟩ := hex n m o (by omega) hn hm (-x) (by rw [map_neg, hx, neg_zero])
      (by rw [map_neg, hxy, neg_zero])
    exact ⟨x', 0, hx', Subsingleton.elim _ _⟩

variable {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟] [Preadditive 𝒟] [HasZeroObject 𝒟]

/-- A commuting square gives one of maps to complexes with one term. -/
theorem comp_mkHomToSingle_of_comm {K K' : CochainComplex 𝒟 ℤ} {X X' : 𝒟} (a : K ⟶ K') (b : X ⟶ X')
    {j : ℤ} {φ : K.X j ⟶ X} {φ' : K'.X j ⟶ X'} {hφ : ∀ i, (up ℤ).Rel i j → K.d i j ≫ φ = 0}
    {hφ' : ∀ i, (up ℤ).Rel i j → K'.d i j ≫ φ' = 0} (h : a.f j ≫ φ' = φ ≫ b) :
    a ≫ HomologicalComplex.mkHomToSingle φ' hφ' =
      HomologicalComplex.mkHomToSingle φ hφ ≫ (HomologicalComplex.single 𝒟 (up ℤ) j).map b :=
  HomologicalComplex.to_single_hom_ext (by
    simp only [HomologicalComplex.comp_f, HomologicalComplex.mkHomToSingle_f,
      HomologicalComplex.single_map_f_self, Category.assoc, Iso.inv_hom_id_assoc]
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h)).trans (Category.assoc _ _ _))

variable {Φ : 𝒞 ⥤ CochainComplex 𝒟 ℤ} {S : 𝒞 ⥤ 𝒟} {q : ℤ}

/-- The map of a functor to complexes to one placed in one degree that is given by a map which
kills the boundaries. -/
def toPlacedAt (f : Φ ⋙ HomologicalComplex.eval 𝒟 (up ℤ) (-q) ⟶ S)
    (hf : ∀ N i, (up ℤ).Rel i (-q) → (Φ.obj N).d i (-q) ≫ f.app N = 0) : Φ ⟶ placedAt S q where
  app N := HomologicalComplex.mkHomToSingle (f.app N) (hf N)
  naturality _ _ g := comp_mkHomToSingle_of_comm _ _ (f.naturality g)

/-- Its value in that degree. -/
theorem toPlacedAt_f (f : Φ ⋙ HomologicalComplex.eval 𝒟 (up ℤ) (-q) ⟶ S)
    (hf : ∀ N i, (up ℤ).Rel i (-q) → (Φ.obj N).d i (-q) ≫ f.app N = 0) (N : 𝒞) :
    ((toPlacedAt f hf).app N).f (-q) =
      f.app N ≫ (HomologicalComplex.singleObjXSelf (up ℤ) (-q) (S.obj N)).inv :=
  HomologicalComplex.mkHomToSingle_f (f.app N) (hf N)

end TopDegree

section Trace

variable {k : Type v} [Field k] {A B : Type u} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] {ℬ : ℤ → Submodule k B} [GradedAlgebra ℬ]
  (φ : A →ₐ[k] Aᵐᵒᵖ) (hφ : ∀ n, ∀ a ∈ 𝒜 n, unop (φ a) ∈ 𝒜 n)
  (ψ : B →ₐ[k] Bᵐᵒᵖ) (hψ : ∀ n, ∀ b ∈ ℬ n, unop (ψ b) ∈ ℬ n)
  (hA : Function.Surjective (algebraMap k A)) (P : GradedBimodule 𝒜 ℬ ℤ)
  [Module.Finite k (RestrictScalars k A P.carrier)] (H : GradedBimodule ℬ 𝒜 ℤ)
  [Module.Finite k (RestrictScalars k B H.carrier)] {s : ℤ} {g : P.carrier} (hg : g ∈ P.deg s)
  {h : H.carrier} (hh : h ∈ H.deg 0)

include hA in
omit [Module.Finite k (RestrictScalars k B H.carrier)] in
/-- The map `F ↦ F(g) ⊗ h` commutes with the scalars. -/
theorem tmul_smul_asHomMap {N : (GradedModuleCatB.isFiniteDimensional k ℬ).FullSubcategory} (a : A)
    (F : ((bimoduleHomFunctor φ hφ ψ hψ P).obj N).obj) (g : P.carrier) (h : H.carrier) :
    bimoduleTmul ψ hψ φ hφ H N.obj (asHomMap (a • F) g) h =
      a • bimoduleTmul ψ hψ φ hφ H N.obj (asHomMap F g) h := by
  obtain ⟨r, rfl⟩ := hA a
  refine Eq.trans ?_ (tensorOf_scalar ψ hψ φ hφ H N.obj r (asHomMap F g) h).2.symm
  refine Eq.trans ?_ (tensorOf_scalar ψ hψ φ hφ H N.obj r (asHomMap F g) h).1
  refine congrArg (fun y => tensorOf ψ hψ φ hφ H N.obj y h) ?_
  show asHomMap F (unop (φ (algebraMap k A r)) • g) =
    algebraMap k B r • (show N.obj from asHomMap F g)
  rw [AlgHom.commutes, MulOpposite.algebraMap_apply, unop_op, P.central, map_smul]
  show AlgHom.opComm ψ (op (algebraMap k B r)) • (show N.obj from asHomMap F g) = _
  rw [← MulOpposite.algebraMap_apply, AlgHom.commutes]

/-- The natural map `F ↦ F(g) ⊗ h`. -/
def evalTmul : bimoduleHomFunctor φ hφ ψ hψ P ⟶
    finiteBimoduleFunctor ψ hψ φ hφ H ⋙ GradedModuleCatB.finiteShift (-s) where
  app N := ObjectProperty.homMk (GradedModuleCatB.ofLinearMap
    { toFun := fun F => bimoduleTmul ψ hψ φ hφ H N.obj (asHomMap F g) h
      map_add' := fun F F' => DFunLike.congr_fun
        (map_add (bimoduleTmul ψ hψ φ hφ H N.obj) (asHomMap F g) (asHomMap F' g)) h
      map_smul' := fun a F => tmul_smul_asHomMap φ hφ ψ hψ hA P H a F g h }
    fun n F hF => AddSubgroup.subset_closure ⟨s + n, 0, asHomMap F g, hF s g hg, h, hh, by
      rw [add_zero, sub_neg_eq_add, add_comm], rfl⟩)
  naturality N N' f := rfl

end Trace

end FurtherNotions.Webster
