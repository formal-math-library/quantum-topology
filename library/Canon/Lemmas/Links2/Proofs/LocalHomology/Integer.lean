/-
Local homology over a ring and with coefficients in its additive group.
-/
import Canon.AlgebraicTopology.LocalHomology
import Canon.Lemmas.SingularHomology.MapCoefficients
import Canon.Models.LocalHomologyTransport
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Local homology over a ring and with coefficients in its additive group

`LocalHomologyPairs.LH R M K k` is the `R`-module `H_k(M, M ∖ K; R)`, made of chains over the ring
`R`.  The official `AlgebraicTopology.localHomology G M K k` has coefficients in an abelian group
`G` and is made of chains over `ℤ`.

## Main results

* `Published2.Links.IntegerLocalHomology.lhAddEquiv`: for coefficients in a ring `R` the two groups
  are isomorphic, for every subset `K` of a space `M` and every degree `k`.
* `Published2.Links.IntegerLocalHomology.lhAddEquiv_lhMap`: the isomorphism is natural in the pair
  `(M, M ∖ K)`.
* `Published2.Links.IntegerLocalHomology.lhAddEquiv_restrict`: it carries the restriction from `L`
  to `K ⊆ L` to the one of the official groups.
-/

universe u v

open CategoryTheory Limits AlgebraicTopology LocalHomologyPairs LocalHomologyTransport

noncomputable section

namespace Published2.Links.IntegerLocalHomology

section General

variable {T C D : Type*} [Category* T] [Category* C] [Category* D] [HasZeroMorphisms C]
  [HasZeroMorphisms D] [HasCokernels C] [HasCokernels D] {S : T ⥤ C} {S' : T ⥤ D} (G : C ⥤ D)
  [G.PreservesZeroMorphisms] [PreservesFiniteColimits G] (e : S ⋙ G ≅ S')

/-- If `G` preserves cokernels and carries the functor `S` to `S'`, it carries the cokernel of
`S i` to that of `S' i`. -/
def cokernelMapIso {Y X : T} (i : Y ⟶ X) : G.obj (cokernel (S.map i)) ≅ cokernel (S'.map i) :=
  PreservesCokernel.iso G (S.map i) ≪≫
    cokernel.mapIso _ _ (e.app Y) (e.app X) (e.hom.naturality i)

/-- The comparison of cokernels lies under that of the functors. -/
theorem map_π_cokernelMapIso {Y X : T} (i : Y ⟶ X) :
    G.map (cokernel.π (S.map i)) ≫ (cokernelMapIso G e i).hom =
      e.hom.app X ≫ cokernel.π (S'.map i) := by
  simp [cokernelMapIso]

/-- The comparison of cokernels is natural. -/
theorem cokernelMapIso_naturality {Y X Y' X' : T} {i : Y ⟶ X} {i' : Y' ⟶ X'} (a : Y ⟶ Y')
    (b : X ⟶ X') (h : S.map i ≫ S.map b = S.map a ≫ S.map i')
    (h' : S'.map i ≫ S'.map b = S'.map a ≫ S'.map i') :
    G.map (cokernel.map _ _ (S.map a) (S.map b) h) ≫ (cokernelMapIso G e i').hom =
      (cokernelMapIso G e i).hom ≫ cokernel.map _ _ (S'.map a) (S'.map b) h' := by
  rw [← cancel_epi (G.map (cokernel.π (S.map i))), ← Category.assoc, ← Category.assoc,
    ← G.map_comp, map_π_cokernelMapIso, cokernel.π_desc, G.map_comp, Category.assoc,
    map_π_cokernelMapIso, Category.assoc, cokernel.π_desc]
  exact e.hom.naturality_assoc b _

end General

variable (R : Type u) [CommRing R]

/-- The functor from `R`-modules to abelian groups. -/
abbrev additiveGroup : ModuleCat.{u} R ⥤ ModuleCat.{u} ℤ :=
  ModuleCat.restrictScalars (Int.castRingHom R)

/-- The additive group of `R`, in the universe of the official definition. -/
def additiveGroupSelf :
    (additiveGroup R).obj (ModuleCat.of R R) ≅ ModuleCat.of ℤ (ULift.{u} R) :=
  LinearEquiv.toModuleIso (AddEquiv.toIntLinearEquiv AddEquiv.ulift.symm)

/-- Singular chains over `R`, as abelian groups, are the singular chains with coefficients in the
additive group of `R`. -/
def singularChainsIso :
    TopCat.singularChainComplex R ⋙ (additiveGroup R).mapHomologicalComplex _ ≅
      (singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj (ModuleCat.of ℤ (ULift.{u} R)) :=
  singularChainComplexMapIso (additiveGroup R) (ModuleCat.of R R) ≪≫
    (singularChainComplexFunctor (ModuleCat.{u} ℤ)).mapIso (additiveGroupSelf R)

variable {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]

/-- The inclusion of the complement of `K` in `M`. -/
abbrev complInclusion (K : Set M) : TopCat.of ↥Kᶜ ⟶ TopCat.of M :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- The restriction `M ∖ K → N ∖ L` of a continuous `f : M → N` with `f ⁻¹' L ⊆ K`. -/
def complMap (f : C(M, N)) {K : Set M} {L : Set N} (h : f ⁻¹' L ⊆ K) :
    TopCat.of ↥Kᶜ ⟶ TopCat.of ↥Lᶜ :=
  TopCat.ofHom ⟨fun x => ⟨f x.1, fun hx => x.2 (h hx)⟩,
    (f.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- The chain map of relative singular chains, with coefficients in an abelian group `G`, that is
induced by a continuous `f : M → N` with `f ⁻¹' L ⊆ K`. -/
def relativeChainMap (G : Type v) [AddCommGroup G] {M N : Type u} [TopologicalSpace M]
    [TopologicalSpace N] (f : C(M, N)) {K : Set M} {L : Set N} (h : f ⁻¹' L ⊆ K) :
    cokernel (((singularChainComplexFunctor (ModuleCat.{max u v} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} G))).map (complInclusion K)) ⟶
      cokernel (((singularChainComplexFunctor (ModuleCat.{max u v} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} G))).map (complInclusion L)) :=
  cokernel.map _ _
    (((singularChainComplexFunctor (ModuleCat.{max u v} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} G))).map (complMap f h))
    (((singularChainComplexFunctor (ModuleCat.{max u v} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} G))).map (TopCat.ofHom f))
    (by rw [← Functor.map_comp, ← Functor.map_comp]; rfl)

/-- The map `H_k(M ‖ K; G) → H_k(N ‖ L; G)` of official local homology groups that is induced by a
continuous `f : M → N` with `f ⁻¹' L ⊆ K`: the one of the quotients of singular chains. -/
def localHomologyMap (G : Type v) [AddCommGroup G] {M N : Type u} [TopologicalSpace M]
    [TopologicalSpace N] (f : C(M, N)) {K : Set M} {L : Set N} (h : f ⁻¹' L ⊆ K) (k : ℕ) :
    localHomology G M K k ⟶ localHomology G N L k :=
  HomologicalComplex.homologyMap (relativeChainMap G f h) k

/-- The local homology module over `R`, as an abelian group, is the official local homology with
coefficients in the additive group of `R`. -/
def lhModuleIso (K : Set M) (k : ℕ) :
    (additiveGroup R).obj (LH R M K k) ≅ localHomology R M K k :=
  (((cokernel ((TopCat.singularChainComplex R).map (complInclusion K))).sc k).mapHomologyIso
      (additiveGroup R)).symm ≪≫
    (HomologicalComplex.homologyFunctor _ _ k).mapIso
      (cokernelMapIso _ (singularChainsIso R) (complInclusion K))

/-- **Local homology agrees**: for every ring `R`, every subset `K` of a space `M` and every degree
`k`, the local homology `LH R M K k` of the proofs is, as a group, the official local homology
`H_k(M ‖ K; R)` with coefficients in the additive group of `R`. -/
def lhAddEquiv (K : Set M) (k : ℕ) : LH R M K k ≃+ localHomology R M K k :=
  (lhModuleIso R K k).toLinearEquiv.toAddEquiv

/-- The isomorphism of local homology groups is natural in the pair `(M, M ∖ K)`. -/
theorem lhModuleIso_naturality (f : C(M, N)) {K : Set M} {L : Set N} (h : f ⁻¹' L ⊆ K) (k : ℕ) :
    (additiveGroup R).map (TopPair.singularHomologyMap R (pairMap f h) k) ≫
        (lhModuleIso R L k).hom =
      (lhModuleIso R K k).hom ≫ localHomologyMap R f h k := by
  refine (ShortComplex.mapHomologyIso_inv_naturality_assoc
    ((HomologicalComplex.shortComplexFunctor _ _ k).map _) (additiveGroup R) _).trans ?_
  refine Eq.trans (congrArg (_ ≫ ·) ?_) (Category.assoc _ _ _).symm
  refine (HomologicalComplex.homologyMap_comp
    (((additiveGroup R).mapHomologicalComplex _).map _) _ k).symm.trans ?_
  refine Eq.trans ?_ (HomologicalComplex.homologyMap_comp _ _ k)
  exact congrArg (HomologicalComplex.homologyMap · k)
    (cokernelMapIso_naturality _ (singularChainsIso R) (i := complInclusion K)
      (i' := complInclusion L) (complMap f h) (TopCat.ofHom f)
      (by rw [← Functor.map_comp, ← Functor.map_comp]; rfl)
      (by rw [← Functor.map_comp, ← Functor.map_comp]; rfl))

/-- The isomorphism of local homology groups commutes with the maps that a continuous `f : M → N`
with `f ⁻¹' L ⊆ K` induces. -/
theorem lhAddEquiv_lhMap (f : C(M, N)) {K : Set M} {L : Set N} (h : f ⁻¹' L ⊆ K) (k : ℕ)
    (a : LH R M K k) :
    lhAddEquiv R L k (lhMap R f h k a) = localHomologyMap R f h k (lhAddEquiv R K k a) :=
  ConcreteCategory.congr_hom (lhModuleIso_naturality R f h k) a

/-- The isomorphism of local homology groups carries the restriction `H_k(M, M ∖ L; R) →
H_k(M, M ∖ K; R)` for `K ⊆ L` to the map of the official groups that the identity induces. -/
theorem lhAddEquiv_restrict {K L : Set M} (h : K ⊆ L) (k : ℕ) (a : LH R M L k) :
    lhAddEquiv R K k (restrict R h k a) =
      localHomologyMap R (ContinuousMap.id M) h k (lhAddEquiv R L k a) :=
  lhAddEquiv_lhMap R (ContinuousMap.id M) h k a

end Published2.Links.IntegerLocalHomology

end
