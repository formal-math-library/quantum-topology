import Canon.AlgebraicTopology.LocalCoefficients.Cellular
import Canon.AlgebraicTopology.SingularHomology.Basic
import Canon.Lemmas.Links3.Algebra.HomologyBaseChange
import Canon.Lemmas.SingularHomology.CoefficientChain
import Canon.Lemmas.Topology.Sheaves.ConstantSheaf
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
import Mathlib.RingTheory.TensorProduct.IsBaseChangeRightExact
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Singular homology with coefficients in a constant sheaf

The library has singular homology with coefficients in a sheaf of vector spaces over a field `K`
(`TopCat.Sheaf.subsetChainComplex`, `TopCat.Sheaf.relChainComplex`), and singular homology with
coefficients in `ℤ` (`TopCat.singularChainComplex`, `TopPair.singularChainComplex`). For the
constant sheaf `K` this file compares the two: the chains with constant coefficients are the base
change to `K` of the integral chains, and the same holds in homology in every degree above a degree
with free integral homology.

## Main definitions

* `Published3.Links.ConstantCoefficients.absoluteMap`, `relativeMap`: the changes of coefficients
  `H_n(X; ℤ) → H_n(X; K)` and `H_n(X, A; ℤ) → H_n(X, A; K)`.

## Main results

* `Published3.Links.ConstantCoefficients.relHomologyπ_absoluteMap`: they commute with the maps from
  absolute to relative homology.
* `Published3.Links.ConstantCoefficients.isBaseChange_absoluteMap`, `isBaseChange_relativeMap`: they
  are base changes when the integral homology in the degree below is free.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite Simplicial AlgebraicTopology Topology

namespace Published3.Links.ConstantCoefficients

variable (K : Type) [Field K]

/-- The constant sheaf with value `K` on a space. -/
abbrev constant (Y : TopCat.{0}) : Y.Sheaf (ModuleCat.{0} K) :=
  (constantSheaf (Opens.grothendieckTopology Y) (ModuleCat.{0} K)).obj (ModuleCat.of K K)

/-- The global section `1` of the constant sheaf. -/
def one (Y : TopCat.{0}) : (constant K Y).presheaf.obj (op ⊤) :=
  ((toSheafify (Opens.grothendieckTopology Y)
    ((Functor.const _).obj (ModuleCat.of K K))).app (op ⊤)).hom (1 : K)

variable {K} {Y : TopCat.{0}}

/-- The germ at `y` of the section `1`. -/
def oneGerm (y : Y) : (constant K Y).presheaf.stalk y :=
  ((constant K Y).presheaf.germ ⊤ y trivial).hom (one K Y)

attribute [local instance] IsFiltered.isConnected in
/-- The germ of the section `1` corresponds to `1` in the stalk `K`. -/
theorem constantSheafStalkIso_oneGerm (y : Y) :
    (TopCat.constantSheafStalkIso Y (ModuleCat.of K K) y).hom.hom (oneGerm y) = (1 : K) := by
  let P : Y.Presheaf (ModuleCat.{0} K) := (Functor.const _).obj (ModuleCat.of K K)
  have := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso y (ModuleCat.{0} K) P
  have h1 : (TopCat.Presheaf.stalkFunctor (ModuleCat.{0} K) y).map
      (toSheafify (Opens.grothendieckTopology Y) P) ≫
        (TopCat.constantSheafStalkIso Y (ModuleCat.of K K) y).hom =
      (colimit.isoColimitCocone ⟨constCocone _ (ModuleCat.of K K),
        isColimitConstCocone _ (ModuleCat.of K K)⟩).hom := IsIso.hom_inv_id_assoc _ _
  have h2 : P.germ ⊤ y trivial ≫ (colimit.isoColimitCocone ⟨constCocone _ (ModuleCat.of K K),
      isColimitConstCocone _ (ModuleCat.of K K)⟩).hom = 𝟙 _ :=
    colimit.isoColimitCocone_ι_hom _ _
  have h3 : (oneGerm y : (constant K Y).presheaf.stalk y) =
      ((TopCat.Presheaf.stalkFunctor (ModuleCat.{0} K) y).map
        (toSheafify (Opens.grothendieckTopology Y) P)).hom ((P.germ ⊤ y trivial).hom (1 : K)) :=
    (TopCat.Presheaf.stalkFunctor_map_germ_apply ⊤ y trivial
      (toSheafify (Opens.grothendieckTopology Y) P) (1 : K)).symm
  rw [h3]
  exact (congrArg (fun f => f.hom ((P.germ ⊤ y trivial).hom (1 : K))) h1).trans
    (congrArg (fun f => f.hom (1 : K)) h2)

/-- The stalks of the constant sheaf are `K`. -/
def value (y : Y) : (constant K Y).presheaf.stalk y ≃ₗ[K] K :=
  (TopCat.constantSheafStalkIso Y (ModuleCat.of K K) y).toLinearEquiv

/-- The germ of the section `1` has the value `1`. -/
theorem value_oneGerm (y : Y) : value y (oneGerm y : (constant K Y).presheaf.stalk y) = 1 :=
  constantSheafStalkIso_oneGerm y

/-- The section `1` of the pull-back of the constant sheaf along a continuous map. -/
def oneSection {T : Type} [TopologicalSpace T] (σ : C(T, Y)) :
    (constant K Y).pullbackSections σ :=
  ⟨fun t => oneGerm (σ t), Submodule.subset_span fun _ =>
    ⟨⊤, one K Y, Set.univ, Filter.univ_mem, fun _ _ => ⟨trivial, rfl⟩⟩⟩

/-- A section of the constant sheaf which has the germ `c` at a point has the germ `c` near it. -/
theorem eventually_germ_eq {U : Opens Y} (v : (constant K Y).presheaf.obj (op U)) (y : Y)
    (hy : y ∈ U) : ∃ W : Opens Y, y ∈ W ∧ ∀ (y' : Y) (_ : y' ∈ W) (hy' : y' ∈ U),
      value y' (((constant K Y).presheaf.germ U y' hy').hom v) =
        value y (((constant K Y).presheaf.germ U y hy).hom v) := by
  set c := value y (((constant K Y).presheaf.germ U y hy).hom v) with hc
  have h1 : ((constant K Y).presheaf.germ U y hy).hom v =
      ((constant K Y).presheaf.germ ⊤ y trivial).hom (c • one K Y) := by
    refine (value y).injective ?_
    rw [map_smul, map_smul, ← hc]
    change c = c • value y (oneGerm y)
    rw [value_oneGerm, smul_eq_mul, mul_one]
  obtain ⟨W, hyW, iU, iT, h⟩ := TopCat.Presheaf.germ_eq _ y hy (V := ⊤) trivial _ _ h1
  refine ⟨W, hyW, fun y' hyW' hy' => ?_⟩
  have h2 : ((constant K Y).presheaf.germ U y' hy').hom v =
      ((constant K Y).presheaf.germ ⊤ y' trivial).hom (c • one K Y) :=
    TopCat.Presheaf.germ_ext _ W hyW' iU iT h
  rw [h2, map_smul, map_smul]
  change c • value y' (oneGerm y') = c
  rw [value_oneGerm, smul_eq_mul, mul_one]

/-- The sections of the pull-back of the constant sheaf are locally constant. -/
theorem isLocallyConstant_value {T : Type} [TopologicalSpace T] (σ : C(T, Y))
    (s : (constant K Y).pullbackSections σ) :
    IsLocallyConstant fun t => value (σ t) (s.1 t) := by
  obtain ⟨s, hs⟩ := s
  rw [IsLocallyConstant.iff_eventually_eq]
  induction hs using Submodule.span_induction with
  | mem s hs =>
    intro t
    obtain ⟨U, v, W, hW, h⟩ := hs t
    obtain ⟨hU, e⟩ := h t (mem_of_mem_nhds hW)
    obtain ⟨W', hW', h'⟩ := eventually_germ_eq v (σ t) hU
    filter_upwards [hW, σ.continuous.continuousAt.preimage_mem_nhds (W'.isOpen.mem_nhds hW')]
      with t' ht ht'
    obtain ⟨hU', e'⟩ := h t' ht
    rw [e, e']
    exact h' _ ht' hU'
  | zero =>
    refine fun t => Filter.Eventually.of_forall fun t' => ?_
    change value (σ t') 0 = value (σ t) 0
    rw [map_zero, map_zero]
  | add a b _ _ ha hb =>
    intro t
    filter_upwards [ha t, hb t] with t' h1 h2
    change value (σ t') (a t' + b t') = value (σ t) (a t + b t)
    rw [map_add, map_add]
    exact congrArg₂ _ h1 h2
  | smul c a _ ha =>
    intro t
    filter_upwards [ha t] with t' h1
    change value (σ t') (c • a t') = value (σ t) (c • a t)
    rw [map_smul, map_smul]
    exact congrArg _ h1

/-- On a connected space the sections of the pull-back of the constant sheaf are the multiples of
the section `1`. -/
def sectionsEquiv {T : Type} [TopologicalSpace T] [ConnectedSpace T] (σ : C(T, Y)) :
    K ≃ₗ[K] (constant K Y).pullbackSections σ :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton K _ (oneSection σ)) <| by
    have h0 (c : K) (t : T) : value (σ t) ((c • oneSection σ).1 t) = c := by
      change value (σ t) (c • oneGerm (σ t)) = c
      rw [map_smul, value_oneGerm, smul_eq_mul, mul_one]
    obtain ⟨t₀⟩ := (inferInstance : Nonempty T)
    refine ⟨fun a b h => ?_, fun s => ⟨value (σ t₀) (s.1 t₀), Subtype.ext (funext fun t => ?_)⟩⟩
    · rw [← h0 a t₀, ← h0 b t₀]
      exact congrArg (fun s : (constant K Y).pullbackSections σ => value (σ t₀) (s.1 t₀)) h
    · refine (value (σ t)).injective ((h0 _ t).trans ?_)
      exact (isLocallyConstant_value σ s).apply_eq_of_isPreconnected isPreconnected_univ
        trivial trivial

/-- The number `1` corresponds to the section `1`. -/
theorem sectionsEquiv_one {T : Type} [TopologicalSpace T] [ConnectedSpace T] (σ : C(T, Y)) :
    sectionsEquiv σ (1 : K) = oneSection σ :=
  one_smul K _

section Chains

variable {X Z : TopCat.{0}} (φ : Z ⟶ Y) (G : X ⟶ Z) (m : ℕ)

variable (K) in
open scoped Classical in
/-- The chain of a singular simplex `σ` of `Z` with the constant coefficient `1`. -/
def oneChain (σ : C(stdSimplex ℝ (Fin (m + 1)), Z)) :
    ((constant K Y).singularChainComplex φ).X m :=
  DFinsupp.single (β := fun p : TopCat.Sheaf.SingularSimplex φ ⦋m⦌ =>
    (constant K Y).pullbackSections p.1.2) ⟨(σ, φ.hom.comp σ), rfl⟩ (oneSection (φ.hom.comp σ))

variable (K) in
/-- The map from the integral singular chains of `X` to the chains of `Z` with constant
coefficients `K`, for a continuous map `G : X → Z`: a singular simplex `σ` goes to `G ∘ σ` with
the coefficient `1`. -/
def chainMap : ((TopCat.singularChainComplex ℤ).obj X).X m →ₗ[ℤ]
    ((constant K Y).singularChainComplex φ).X m :=
  Finsupp.linearCombination ℤ (fun s : (TopCat.toSSet.obj X) _⦋m⦌ =>
      oneChain K φ m (G.hom.comp (X.toSSetObjEquiv _ s))) ∘ₗ
    (singularCoeffChainEquivFinsupp ℤ X ℤ m).toLinearMap

/-- The value of the change of coefficients on a multiple of a singular simplex. -/
theorem chainMap_singularCoeffChain (s : (TopCat.toSSet.obj X) _⦋m⦌) (r : ℤ) :
    chainMap K φ G m (singularCoeffChain ℤ ℤ s r) =
      r • oneChain K φ m (G.hom.comp (X.toSSetObjEquiv _ s)) := by
  rw [chainMap, LinearMap.comp_apply]
  refine (congrArg _ (singularCoeffChainEquivFinsupp_singularCoeffChain ℤ ℤ s r)).trans ?_
  rw [Finsupp.linearCombination_single]

variable (K) in
open scoped Classical in
/-- The chains of `Z` with constant coefficients are the finitely supported functions on the
singular simplices. -/
def chainsEquiv : (C(stdSimplex ℝ (Fin (m + 1)), Z) →₀ K) ≃ₗ[K]
    ((constant K Y).singularChainComplex φ).X m :=
  (Finsupp.domLCongr (M := K) (R := K) (α₂ := TopCat.Sheaf.SingularSimplex φ ⦋m⦌)
    ⟨fun σ => ⟨(σ, φ.hom.comp σ), rfl⟩, fun p => p.1.1, fun _ => rfl,
      fun p => Subtype.ext (Prod.ext rfl p.2)⟩).trans
    ((finsuppLequivDFinsupp K).trans (DFinsupp.mapRange.linearEquiv fun p =>
      sectionsEquiv (T := SimplexCategory.toTop₀.obj ⦋m⦌) p.1.2))

/-- A singular simplex corresponds to its chain with the coefficient `1`. -/
theorem chainsEquiv_single (σ : C(stdSimplex ℝ (Fin (m + 1)), Z)) :
    chainsEquiv K φ m (Finsupp.single σ 1) = oneChain K φ m σ := by
  classical
  let p : TopCat.Sheaf.SingularSimplex φ ⦋m⦌ := ⟨(σ, φ.hom.comp σ), rfl⟩
  let e := fun p : TopCat.Sheaf.SingularSimplex φ ⦋m⦌ =>
    sectionsEquiv (K := K) (T := SimplexCategory.toTop₀.obj ⦋m⦌) p.1.2
  have h1 : chainsEquiv K φ m (Finsupp.single σ 1) =
      DFinsupp.mapRange.linearEquiv e (finsuppLequivDFinsupp K (Finsupp.single p (1 : K))) :=
    congrArg (fun x => DFinsupp.mapRange.linearEquiv e (finsuppLequivDFinsupp K x))
      (Finsupp.domLCongr_single _ σ (1 : K))
  have h2 : finsuppLequivDFinsupp K (Finsupp.single p (1 : K)) = DFinsupp.single p (1 : K) :=
    Finsupp.toDFinsupp_single p (1 : K)
  refine h1.trans ((congrArg _ h2).trans ?_)
  refine (DFinsupp.mapRange_single (f := fun p => e p) (hf := fun p => map_zero (e p))).trans ?_
  exact congrArg (DFinsupp.single p) (sectionsEquiv_one _)

/-- For a homeomorphism `G` the chains of `Z` with coefficients `K` are the base change of the
integral chains of `X`. -/
theorem isBaseChange_chainMap [IsIso G] : IsBaseChange K (chainMap K φ G m) := by
  let e : (TopCat.toSSet.obj X) _⦋m⦌ ≃ C(stdSimplex ℝ (Fin (m + 1)), Z) :=
    (X.toSSetObjEquiv _).trans ⟨fun σ => G.hom.comp σ, fun σ => (inv G).hom.comp σ,
      fun σ => congrArg (fun k : X ⟶ X => k.hom.comp σ) (IsIso.hom_inv_id G),
      fun σ => congrArg (fun k : Z ⟶ Z => k.hom.comp σ) (IsIso.inv_hom_id G)⟩
  let b : Module.Basis ((TopCat.toSSet.obj X) _⦋m⦌) K
      (((constant K Y).singularChainComplex φ).X m) :=
    (Module.Basis.ofRepr (chainsEquiv K φ m).symm).reindex e.symm
  have hb (s : (TopCat.toSSet.obj X) _⦋m⦌) :
      b s = oneChain K φ m (G.hom.comp (X.toSSetObjEquiv _ s)) := by
    rw [Module.Basis.reindex_apply]
    exact chainsEquiv_single φ m _
  have h := IsBaseChange.of_basis ℤ b
  rw [show (b : _ → _) = _ from funext hb] at h
  exact h.comp_equiv (singularCoeffChainEquivFinsupp ℤ X ℤ m)

open scoped Classical in
/-- The map of chains given by a map `F` of singular simplices and maps `g` of sections, on one
simplex. -/
theorem singularChainsMap_single (E : Y.Sheaf (ModuleCat.{0} K)) {n m : SimplexCategory}
    (F : TopCat.Sheaf.SingularSimplex φ n → TopCat.Sheaf.SingularSimplex φ m)
    (g : ∀ p : TopCat.Sheaf.SingularSimplex φ n,
      E.pullbackSections p.1.2 →ₗ[K] E.pullbackSections (F p).1.2)
    (p : TopCat.Sheaf.SingularSimplex φ n) (s : E.pullbackSections p.1.2) :
    TopCat.Sheaf.singularChainsMap F g (DFinsupp.single p s) = DFinsupp.single (F p) (g p s) := by
  simp only [TopCat.Sheaf.singularChainsMap, DFinsupp.lsum_single, LinearMap.comp_apply,
    DFinsupp.lsingle_apply]

/-- The boundary of the chain of a singular simplex is the alternating sum of the chains of its
faces. -/
theorem d_oneChain (σ : C(stdSimplex ℝ (Fin (m + 2)), Z)) :
    (((constant K Y).singularChainComplex φ).d (m + 1) m).hom (oneChain K φ (m + 1) σ) =
      ∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) •
        oneChain K φ m (σ.comp (SimplexCategory.toTop₀.map (SimplexCategory.δ i)).hom) := by
  classical
  let M := (constant K Y).singularSimplicialModule φ
  have h1 : ((constant K Y).singularChainComplex φ).d (m + 1) m =
      ∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) • M.δ i :=
    AlternatingFaceMapComplex.obj_d_eq _ m
  have h2 (x : M _⦋m + 1⦌) : (∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) • M.δ i).hom x =
      ∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) • (M.δ i).hom x := by
    rw [ModuleCat.hom_sum, LinearMap.sum_apply]
    rfl
  refine (congrArg (fun f => f.hom (oneChain K φ (m + 1) σ)) h1).trans ((h2 _).trans ?_)
  have h3 (i : Fin (m + 2)) : (M.δ i).hom (oneChain K φ (m + 1) σ) =
      oneChain K φ m (σ.comp (SimplexCategory.toTop₀.map (SimplexCategory.δ i)).hom) :=
    singularChainsMap_single φ _ _ _ _ _
  exact Finset.sum_congr rfl fun i _ => congrArg _ (h3 i)

/-- The chain map commutes with the boundary. -/
theorem chainMap_d (x : ((TopCat.singularChainComplex ℤ).obj X).X (m + 1)) :
    chainMap K φ G m ((((TopCat.singularChainComplex ℤ).obj X).d (m + 1) m).hom x) =
      (((constant K Y).singularChainComplex φ).d (m + 1) m).hom (chainMap K φ G (m + 1) x) := by
  have key : chainMap K φ G m ∘ₗ (((TopCat.singularChainComplex ℤ).obj X).d (m + 1) m).hom =
      ((((constant K Y).singularChainComplex φ).d (m + 1) m).hom.restrictScalars ℤ) ∘ₗ
        chainMap K φ G (m + 1) := by
    refine singularCoeffChain_linearMap_ext ℤ ℤ fun s r => ?_
    change chainMap K φ G m ((((TopCat.singularChainComplex ℤ).obj X).d (m + 1) m).hom
      (singularCoeffChain ℤ ℤ s r)) = (((constant K Y).singularChainComplex φ).d (m + 1) m).hom
        (chainMap K φ G (m + 1) (singularCoeffChain ℤ ℤ s r))
    rw [chainMap_singularCoeffChain, map_zsmul, d_oneChain]
    refine (congrArg (chainMap K φ G m) (d_singularCoeffChain ℤ ℤ s r)).trans ?_
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, chainMap_singularCoeffChain, smul_comm]
    rfl
  exact LinearMap.congr_fun key x

end Chains

section Pair

variable (K) {X : TopCat.{0}} (A : Set X) (m : ℕ)

/-- A space as the whole subset of itself. -/
def toUniv (X : TopCat.{0}) : X ⟶ TopCat.of (Set.univ : Set X) :=
  TopCat.ofHom ⟨fun x => ⟨x, trivial⟩, by fun_prop⟩

/-- A space is homeomorphic to its whole subset. -/
instance : IsIso (toUniv X) :=
  ⟨TopCat.Sheaf.subsetInclusion Set.univ, rfl, rfl⟩

/-- The map from the integral chains of a subspace to its chains with constant coefficients. -/
abbrev subspaceMap : ((TopCat.singularChainComplex ℤ).obj (TopCat.of A)).X m →ₗ[ℤ]
    ((constant K X).subsetChainComplex (𝟙 X) A).X m :=
  chainMap K (TopCat.Sheaf.subsetInclusion A ≫ 𝟙 X) (𝟙 (TopCat.of A)) m

/-- The map from the integral chains of a space to its chains with constant coefficients. -/
abbrev spaceMap (X : TopCat.{0}) : ((TopCat.singularChainComplex ℤ).obj X).X m →ₗ[ℤ]
    ((constant K X).subsetChainComplex (𝟙 X) Set.univ).X m :=
  chainMap K (TopCat.Sheaf.subsetInclusion Set.univ ≫ 𝟙 X) (toUniv X) m

/-- The changes of coefficients commute with the inclusion of the chains of a subspace. -/
theorem spaceMap_inclusion (x : ((TopCat.singularChainComplex ℤ).obj (TopCat.of A)).X m) :
    spaceMap K m X ((((TopCat.singularChainComplex ℤ).map (TopPair.ofSubset A).map).f m).hom x) =
      (((constant K X).subsetChainMap (𝟙 X) (Set.subset_univ A)).f m).hom
        (subspaceMap K A m x) := by
  have key : spaceMap K m X ∘ₗ
      (((TopCat.singularChainComplex ℤ).map (TopPair.ofSubset A).map).f m).hom =
      ((((constant K X).subsetChainMap (𝟙 X) (Set.subset_univ A)).f m).hom.restrictScalars ℤ) ∘ₗ
        subspaceMap K A m := by
    refine singularCoeffChain_linearMap_ext ℤ ℤ fun s r => ?_
    change spaceMap K m X ((((TopCat.singularChainComplex ℤ).map (TopPair.ofSubset A).map).f m).hom
      (singularCoeffChain ℤ ℤ s r)) =
        (((constant K X).subsetChainMap (𝟙 X) (Set.subset_univ A)).f m).hom
          (subspaceMap K A m (singularCoeffChain ℤ ℤ s r))
    refine (congrArg (spaceMap K m X) (map_singularCoeffChain ℤ ℤ _ s r)).trans ?_
    refine (chainMap_singularCoeffChain _ (toUniv X) m _ r).trans (Eq.symm ?_)
    let g := (((constant K X).subsetChainMap (𝟙 X) (Set.subset_univ A)).f m).hom
    refine (congrArg g (chainMap_singularCoeffChain _ (𝟙 (TopCat.of A)) m s r)).trans ?_
    exact (map_zsmul g r _).trans
      (congrArg (r • ·) (TopCat.Sheaf.mapChainMap_single _ _ _ _ _ _ _ _ _))
  exact LinearMap.congr_fun key x

section Cokernel

variable {R : Type} [Ring R] {C D : ChainComplex (ModuleCat.{0} R) ℕ} (f : C ⟶ D)

/-- The projection onto a cokernel of chain complexes is surjective in every degree. -/
theorem cokernel_π_f_surjective : Function.Surjective ((cokernel.π f).f m).hom :=
  (ModuleCat.epi_iff_surjective _).1 inferInstance

/-- The cokernel of a chain map is the cokernel in every degree. -/
theorem exact_cokernel_π_f : Function.Exact (f.f m).hom ((cokernel.π f).f m).hom := by
  have h := (ShortComplex.exact_of_g_is_cokernel (ShortComplex.mk f (cokernel.π f)
    (cokernel.condition f)) (cokernelIsCokernel f)).map_of_epi_of_preservesCokernel
      (HomologicalComplex.eval (ModuleCat.{0} R) (ComplexShape.down ℕ) m) inferInstance
      inferInstance
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 h

end Cokernel

/-- The projection of integral chains onto the relative chains. -/
abbrev relProj : ((TopCat.singularChainComplex ℤ).obj X).X m →ₗ[ℤ]
    ((TopPair.ofSubset A).singularChainComplex ℤ).X m :=
  ((cokernel.π ((TopCat.singularChainComplex ℤ).map (TopPair.ofSubset A).map)).f m).hom

/-- The projection of chains with constant coefficients onto the relative chains. -/
abbrev relProjConstant : ((constant K X).subsetChainComplex (𝟙 X) Set.univ).X m →ₗ[K]
    ((constant K X).relChainComplex (𝟙 X) (Set.subset_univ A)).X m :=
  ((cokernel.π ((constant K X).subsetChainMap (𝟙 X) (Set.subset_univ A))).f m).hom

/-- The map from the integral relative chains of a pair to its relative chains with constant
coefficients, as an additive map. -/
def pairAddMap : ((TopPair.ofSubset A).singularChainComplex ℤ).X m →+
    ((constant K X).relChainComplex (𝟙 X) (Set.subset_univ A)).X m :=
  AddMonoidHom.liftOfSurjective (relProj A m).toAddMonoidHom (cokernel_π_f_surjective m _)
    ⟨(relProjConstant K A m).toAddMonoidHom.comp (spaceMap K m X).toAddMonoidHom, fun x hx => by
      obtain ⟨y, rfl⟩ := (exact_cokernel_π_f m _ x).1 hx
      exact (congrArg (relProjConstant K A m) (spaceMap_inclusion K A m y)).trans
        ((exact_cokernel_π_f m _ _).2 ⟨_, rfl⟩)⟩

/-- The change of coefficients of relative chains is induced by that of chains. -/
theorem pairAddMap_relProj (x : ((TopCat.singularChainComplex ℤ).obj X).X m) :
    pairAddMap K A m (relProj A m x) = relProjConstant K A m (spaceMap K m X x) :=
  AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ x

/-- The map from the integral relative chains of a pair to its relative chains with constant
coefficients. -/
def pairMap : ((TopPair.ofSubset A).singularChainComplex ℤ).X m →ₗ[ℤ]
    ((constant K X).relChainComplex (𝟙 X) (Set.subset_univ A)).X m :=
  { pairAddMap K A m with map_smul' := fun c x => map_intCast_smul (pairAddMap K A m) ℤ ℤ c x }

/-- The change of coefficients of relative chains is induced by that of chains. -/
theorem pairMap_relProj (x : ((TopCat.singularChainComplex ℤ).obj X).X m) :
    pairMap K A m (relProj A m x) = relProjConstant K A m (spaceMap K m X x) :=
  pairAddMap_relProj K A m x

/-- The relative chains with constant coefficients `K` are the base change of the integral ones. -/
theorem isBaseChange_pairMap : IsBaseChange K (pairMap K A m) :=
  IsBaseChange.of_right_exact K (subspaceMap K A m) (spaceMap K m X) (pairMap K A m)
    (LinearMap.ext (spaceMap_inclusion K A m)) (LinearMap.ext (pairMap_relProj K A m))
    (isBaseChange_chainMap _ _ m) (isBaseChange_chainMap _ _ m) (exact_cokernel_π_f m _)
    (cokernel_π_f_surjective m _) (exact_cokernel_π_f m _) (cokernel_π_f_surjective m _)

/-- The change of coefficients of relative chains commutes with the boundary. -/
theorem pairMap_d (x : ((TopPair.ofSubset A).singularChainComplex ℤ).X (m + 1)) :
    pairMap K A m ((((TopPair.ofSubset A).singularChainComplex ℤ).d (m + 1) m).hom x) =
      (((constant K X).relChainComplex (𝟙 X) (Set.subset_univ A)).d (m + 1) m).hom
        (pairMap K A (m + 1) x) := by
  obtain ⟨y, rfl⟩ := cokernel_π_f_surjective (m + 1) _ x
  have h1 := congrArg (fun f => f.hom y)
    ((cokernel.π ((TopCat.singularChainComplex ℤ).map (TopPair.ofSubset A).map)).comm (m + 1) m)
  have h2 := congrArg (fun f => f.hom (spaceMap K (m + 1) X y))
    ((cokernel.π ((constant K X).subsetChainMap (𝟙 X) (Set.subset_univ A))).comm (m + 1) m)
  refine (congrArg (pairMap K A m) h1).trans ?_
  refine (pairMap_relProj K A m _).trans ?_
  refine (congrArg (relProjConstant K A m) (chainMap_d _ (toUniv X) m y)).trans ?_
  refine h2.symm.trans ?_
  exact congrArg (((constant K X).relChainComplex (𝟙 X) (Set.subset_univ A)).d (m + 1) m).hom
    (pairMap_relProj K A (m + 1) y).symm

/-- **Change of coefficients in homology**, from `ℤ` to the constant sheaf `K`: the class of a
cycle `∑ nᵢ σᵢ` goes to the class of the same cycle with constant coefficients. -/
def absoluteMap (X : TopCat.{0}) (n : ℕ) : (TopCat.singularHomology ℤ n).obj X →ₗ[ℤ]
    ((constant K X).subsetChainComplex (𝟙 X) Set.univ).homology n :=
  homologyIntMap (fun m => spaceMap K m X) (fun m => chainMap_d _ _ m) n

/-- **Change of coefficients in relative homology**, from `ℤ` to the constant sheaf `K`. -/
def relativeMap (n : ℕ) : (TopPair.ofSubset A).singularHomology ℤ n →ₗ[ℤ]
    (constant K X).relHomology (𝟙 X) Set.univ A (Set.subset_univ A) n :=
  homologyIntMap (pairMap K A) (pairMap_d K A) n

/-- The changes of coefficients commute with the maps from absolute to relative homology. -/
theorem relHomologyπ_absoluteMap (n : ℕ) (z : (TopCat.singularHomology ℤ n).obj X) :
    ((constant K X).relHomologyπ (𝟙 X) (Set.subset_univ A) n).hom (absoluteMap K X n z) =
      relativeMap K A n ((HomologicalComplex.homologyMap (cokernel.π
        ((TopCat.singularChainComplex ℤ).map (TopPair.ofSubset A).map)) n).hom z) := by
  obtain ⟨x, hx, rfl⟩ := exists_cycleClass ℤ n z
  have hx' := hx.map_addMonoidHom (fun m => (spaceMap K m X).toAddMonoidHom)
    (fun m => chainMap_d _ _ m)
  refine (congrArg _ (homologyIntMap_cycleClass _ _ n x hx)).trans ?_
  refine (homologyMap_cycleClass K _ n _ hx').trans (Eq.symm ?_)
  refine (congrArg (relativeMap K A n) (homologyMap_cycleClass ℤ _ n x hx)).trans ?_
  refine (homologyIntMap_cycleClass _ _ n _ (isCycle_map ℤ _ n x hx)).trans ?_
  exact congrArg _ (pairMap_relProj K A n x)

/-- The integral chains of a space are free. -/
theorem free_chains (X : TopCat.{0}) (i : ℕ) :
    Module.Free ℤ (((TopCat.singularChainComplex ℤ).obj X).X i) :=
  Module.Free.of_equiv (singularCoeffChainEquivFinsupp ℤ X ℤ i).symm

/-- The integral relative chains of a pair are free. -/
theorem free_relativeChains (i : ℕ) :
    Module.Free ℤ (((TopPair.ofSubset A).singularChainComplex ℤ).X i) := by
  have : Module.Free ℤ (((TopCat.singularChainComplex ℤ).obj (TopPair.ofSubset A).fst).X i) :=
    free_chains X i
  let j : (TopCat.toSSet.obj (TopCat.of A)) _⦋i⦌ → (TopCat.toSSet.obj X) _⦋i⦌ :=
    (TopCat.toSSet.map (TopPair.ofSubset A).map).app (op ⦋i⦌)
  have hj : Function.Injective j := fun s t h => by
    refine ((TopCat.of A).toSSetObjEquiv (op ⦋i⦌)).injective (ContinuousMap.ext fun x => ?_)
    refine Subtype.ext ?_
    exact congrArg (fun s => X.toSSetObjEquiv (op ⦋i⦌) s x) h
  let r : ((TopCat.singularChainComplex ℤ).obj X).X i →ₗ[ℤ]
      ((TopCat.singularChainComplex ℤ).obj (TopCat.of A)).X i :=
    (singularCoeffChainEquivFinsupp ℤ A ℤ i).symm.toLinearMap ∘ₗ Finsupp.lcomapDomain j hj ∘ₗ
      (singularCoeffChainEquivFinsupp ℤ X ℤ i).toLinearMap
  have hr : r ∘ₗ (((TopCat.singularChainComplex ℤ).map (TopPair.ofSubset A).map).f i).hom =
      LinearMap.id := by
    refine singularCoeffChain_linearMap_ext ℤ ℤ fun s c => ?_
    refine (congrArg r (map_singularCoeffChain ℤ ℤ _ s c)).trans ?_
    refine (congrArg (fun x => (singularCoeffChainEquivFinsupp ℤ A ℤ i).symm
      (Finsupp.lcomapDomain (R := ℤ) j hj x))
        (singularCoeffChainEquivFinsupp_singularCoeffChain ℤ ℤ (j s) c)).trans ?_
    refine (congrArg (singularCoeffChainEquivFinsupp ℤ A ℤ i).symm
      (Finsupp.comapDomain_single j s c hj.injOn)).trans ?_
    exact (LinearEquiv.symm_apply_eq _).2
      (singularCoeffChainEquivFinsupp_singularCoeffChain ℤ ℤ s c).symm
  exact free_of_exact_of_retraction (exact_cokernel_π_f i _) (cokernel_π_f_surjective i _) r
    (LinearMap.congr_fun hr)

/-- The homology of a space with constant coefficients `K` is the base change of the integral
homology when the integral homology in the degree below is free. -/
theorem isBaseChange_absoluteMap (X : TopCat.{0}) (n : ℕ)
    (h : ∀ m, m + 1 = n → Module.Free ℤ ((TopCat.singularHomology ℤ m).obj X)) :
    IsBaseChange K (absoluteMap K X n) := by
  obtain ⟨m, hm, s, hs⟩ := exists_splitting_d_next (free_chains X) n h
  exact isBaseChange_homologyIntMap _ _ (fun m => isBaseChange_chainMap _ _ m) n m hm s hs

/-- The relative homology of a pair with constant coefficients `K` is the base change of the
integral relative homology when that in the degree below is free. -/
theorem isBaseChange_relativeMap (n : ℕ)
    (h : ∀ m, m + 1 = n → Module.Free ℤ ((TopPair.ofSubset A).singularHomology ℤ m)) :
    IsBaseChange K (relativeMap K A n) := by
  obtain ⟨m, hm, s, hs⟩ := exists_splitting_d_next (free_relativeChains A) n h
  exact isBaseChange_homologyIntMap _ _ (isBaseChange_pairMap K A) n m hm s hs

end Pair

end Published3.Links.ConstantCoefficients
