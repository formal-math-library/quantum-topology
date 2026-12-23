import Canon.Bordism.Higher.BoundaryTheory
import Canon.Bordism.Higher.Postcompose
import Canon.Bordism.Higher.StructurePresheaf
import Canon.Bordism.Higher.TangentialType
import Canon.Lemmas.HigherCat.EquivariantPairing
import Canon.Lemmas.Topology.BundleMapInducing

/-!
# Maps of types of tangential structure

A map of vector bundles that is an isomorphism on every fibre turns bordisms with a structure in
the one bundle into bordisms with a structure in the other, and it turns structures on trivial
families into structures.

## Main definitions

* the category of types of tangential structure `HigherBord.TangentialType n`, with these maps;
* `HigherBord.TangentialType.bordisms n`: the bordisms with a tangential structure, as a functor
  of its type;
* `HigherBord.TangentialType.structures n`: the presheaf of structures on trivial families over
  cartesian spaces, as a functor of their type.

## Main results

* `HigherCat.symmMonoidalFun.pair_precomp`: restriction along pairings is compatible with a map of
  the functors that they land in and a map of their parameter spaces.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Bundle HigherCat

namespace HigherBord.TangentialType

variable {n : ℕ}

/-- A map from `(X, E)` to `(Y, E')` is a continuous map `f : X → Y` with linear isomorphisms
`E x → E' (f x)` that form a continuous map of total spaces. -/
def Map (ξ η : TangentialType n) : Type :=
  {q : Σ f : C(ξ.space, η.space), ∀ x, ξ.bundle.E x ≃ₗ[ℝ] η.bundle.E (f x) //
    Continuous fun z : TotalSpace (EuclideanSpace ℝ (Fin n)) ξ.bundle.E =>
      TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (q.1 z.proj) (q.2 z.proj z.snd)}

instance : Category (TangentialType n) where
  Hom := Map
  id ξ := ⟨⟨.id _, fun _ => .refl ℝ _⟩, continuous_id⟩
  comp φ ψ := ⟨⟨ψ.1.1.comp φ.1.1, fun x => (φ.1.2 x).trans (ψ.1.2 (φ.1.1 x))⟩, ψ.2.comp φ.2⟩

variable {ξ η : TangentialType n} (φ : ξ ⟶ η)

/-- A map of types of structure is a family of fibrewise isomorphisms, constant in the
parameter. -/
theorem isFibrewiseIso (S : Type) [TopologicalSpace S] :
    IsFibrewiseIso fun p : S × TotalSpace (EuclideanSpace ℝ (Fin n)) ξ.bundle.E =>
      TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (φ.1.1 p.2.proj) (φ.1.2 p.2.proj p.2.snd) :=
  ⟨φ.2.comp continuous_snd, fun _ => φ.1.1, fun _ => φ.1.2, φ.1.1.continuous.comp continuous_snd,
    fun _ => rfl⟩

/-- The bordisms with a tangential structure, as a functor of its type: the structure of a bordism
is followed by the map of bundles. -/
noncomputable def bordisms (n : ℕ) :
    TangentialType n ⥤ SegalGamma ⥤ NUpleSimplicialSpace.{0} n where
  obj ξ := PBordStrGamma (EuclideanSpace ℝ (Fin n)) ξ.bundle.E n n
  map φ :=
    { app m :=
        { app K :=
            { app L := ↾(StableStrTuple.postcomp _ (isFibrewiseIso φ _))
              naturality _ _ _ := by
                ext p : 3; exact (p.postcomp_spatial (isFibrewiseIso φ _) _).symm }
          naturality _ _ _ := by
            ext L p : 4; exact (p.postcomp_reindex (isFibrewiseIso φ _) _).symm }
      naturality _ _ _ := by
        ext K L p : 6; exact (p.postcomp_gamma (isFibrewiseIso φ _) _).symm }
  map_id _ := by ext m K L p : 8; exact p.postcomp_snd
  map_comp φ ψ := by
    ext m K L p : 8; exact (p.postcomp_postcomp (isFibrewiseIso φ _) (isFibrewiseIso ψ _)).symm

/-- A structure on a trivial family, followed by a map of bundles, is a structure. -/
theorem isInducing_postcomp {U : Type} [TopologicalSpace U] (Φ : FamilyStructure n ξ.bundle.E U) :
    Topology.IsInducing fun z : (EuclideanSpace ℝ (Fin n) × U) × EuclideanSpace ℝ (Fin n) =>
      (z.1, TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (φ.1.1 (Φ.base z.1))
        (φ.1.2 (Φ.base z.1) (Φ.triv z.1 z.2))) :=
  isInducing_prodMk_totalSpaceMk (φ.1.1.comp Φ.base).continuous
    (fun p => (Φ.triv p).trans (φ.1.2 (Φ.base p))) (φ.2.comp Φ.continuous_total)

/-- A structure on a trivial family, followed by a map of bundles, depends continuously on the
structure. -/
theorem continuous_postcomp (U : Type) [TopologicalSpace U] :
    @Continuous (FamilyStructure n ξ.bundle.E U) (FamilyStructure n η.bundle.E U) _ _ fun Φ =>
      ⟨⟨φ.1.1.comp Φ.base, fun p => (Φ.triv p).trans (φ.1.2 (Φ.base p))⟩,
        isInducing_postcomp φ Φ⟩ :=
  continuous_induced_rng.2 ((ContinuousMap.continuous_postcomp ⟨_, φ.2⟩).comp
    (continuous_induced_dom (f := FamilyStructure.toContinuousMap)))

/-- The presheaf of structures on trivial families over cartesian spaces, as a functor of the type
of structure: a structure is followed by the map of bundles. -/
noncomputable def structures (n : ℕ) :
    TangentialType n ⥤ CartesianSpaceᵒᵖ ⥤ Mod SSet.{0}
      (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ)) where
  obj ξ := structurePresheaf n ξ.bundle.E
  map φ :=
    { app U := Mod.Hom.mk' (extSing.map ⟨_, continuous_postcomp φ U.unop.carrier⟩)
        (extSing.isModHom_map _ fun _ _ => rfl).smul_hom
      naturality _ _ _ := Mod.hom_ext _ _ rfl }
  map_id _ := by ext : 3; rfl
  map_comp _ _ := by ext : 3; rfl

end HigherBord.TangentialType

namespace HigherCat

universe u

variable {n : ℕ} {A A' A'' : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} {S S' : SSet.{u}}

/-- Let a map `q` of parameter spaces and a map `ι` of functors carry a pairing to another one.
Then a simplex of symmetric monoidal functors, restricted along `ι` and then along the first
pairing, is its restriction along the second pairing at the image under `q`. -/
theorem symmMonoidalFun.pair_precomp
    (j : ∀ (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ),
      (A.obj m).obj K ⊗ S ⟶ (A'.obj m).obj K)
    (hmap : ∀ (m : SegalGamma) (K K' : (Fin n → SimplexCategory)ᵒᵖ) (g : K ⟶ K'),
      (A.obj m).map g ▷ S ≫ j m K' = j m K ≫ (A'.obj m).map g)
    (happ : ∀ (m m' : SegalGamma) (f : m ⟶ m') (K : (Fin n → SimplexCategory)ᵒᵖ),
      (A.map f).app K ▷ S ≫ j m' K = j m K ≫ (A'.map f).app K)
    (j' : ∀ (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ),
      (A.obj m).obj K ⊗ S' ⟶ (A''.obj m).obj K)
    (hmap' : ∀ (m : SegalGamma) (K K' : (Fin n → SimplexCategory)ᵒᵖ) (g : K ⟶ K'),
      (A.obj m).map g ▷ S' ≫ j' m K' = j' m K ≫ (A''.obj m).map g)
    (happ' : ∀ (m m' : SegalGamma) (f : m ⟶ m') (K : (Fin n → SimplexCategory)ᵒᵖ),
      (A.map f).app K ▷ S' ≫ j' m' K = j' m K ≫ (A''.map f).app K)
    (ι : A' ⟶ A'') (q : S ⟶ S')
    (h : ∀ (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ) (c : SimplexCategoryᵒᵖ)
      (x : ((A.obj m).obj K).obj c) (r : S.obj c),
      ((ι.app m).app K).app c ((j m K).app c (x, r)) = (j' m K).app c (x, q.app c r))
    (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) {c : SimplexCategoryᵒᵖ}
    (w : (symmMonoidalFun A'' B).core.obj c) (r : S.obj c) :
    (symmMonoidalFun.pair j hmap happ B).app c
        (((symmMonoidalFun.precomp ι B).app _).app c w, r) =
      (symmMonoidalFun.pair j' hmap' happ' B).app c (w, q.app c r) := by
  refine Subtype.ext (funext fun l => funext fun σ => ?_)
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ w.1 l σ) ?_)
  refine NatTrans.ext (funext fun d => ?_)
  ext x
  refine Prod.ext (Prod.ext ?_ rfl) rfl
  have e : (SSet.yonedaEquiv.symm (q.app c r) : _ ⟶ S') = SSet.yonedaEquiv.symm r ≫ q :=
    (SSet.yonedaEquiv_symm_comp r q).symm
  exact (h _ _ d x.1.1 ((SSet.yonedaEquiv.symm r).app d x.2.2)).trans
    (congrArg (fun β : _ ⟶ S' => (j' _ _).app d (x.1.1, β.app d x.2.2)) e).symm

end HigherCat
