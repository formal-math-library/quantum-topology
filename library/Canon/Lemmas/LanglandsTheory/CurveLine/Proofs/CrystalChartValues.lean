import Canon.Lemmas.DerivedGeometry.DG.ModuleDegrees
import Canon.Lemmas.DerivedGeometry.DGModule.DegreeCochain
import Canon.Lemmas.DerivedGeometry.DGModule.QuasiIsoHomology
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Forgetful.FamilyIso
import Canon.Lemmas.SatakeTheory.SmoothCrystalsLight.Descent.AffineTupleComparison
import Canon.Lemmas.SatakeTheory.SmoothCrystalsLight.Descent.OpenSectionsKFlat

/-!
# The modules of complexes at flat points of an affine open

At a point of the functions on an affine open of a smooth separated scheme that is flat over them,
the module of a K-flat complex of D-modules has no homology in a degree in which the sections of
the complex over the open have no cohomology.

## Main results

* `DerivedGeometry.DGModule.homologyVanishes_ofComplex_of_exactAt`: exactness in one degree;
* `DerivedGeometry.SmoothCrystals.homologyVanishes_crystalFamily_landsInPairs`: the vanishing.
* `DerivedGeometry.SmoothCrystals.exists_toLandsIn_eq_of_chart`: charts as such points.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite Simplicial InfinityCat SSet
open SatakeTheory.SmoothCrystalsLight

namespace DerivedGeometry.DGModule

variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]

/-- The dg module of a complex has no homology where the complex is exact. -/
theorem homologyVanishes_ofComplex_of_exactAt (L : CochainComplex (ModuleCat.{u} A) ℤ) {m : ℤ}
    (hL : L.ExactAt m) : (ofComplex k L).HomologyVanishes (-m) := by
  intro x hx
  have hex : (degreeCochain (ofComplex k L)).ExactAt m := hL.of_iso (cochainOfComplexIso L)
  rw [HomologicalComplex.exactAt_iff' _ (m - 1) m (m + 1) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff] at hex
  obtain ⟨y, hy⟩ := hex (cochainMk _ m x hx.1)
    (cochainVal_injective _ _ ((cochainVal_d _ m _ rfl _).trans hx.2))
  refine ⟨cochainVal (m := m - 1) _ y, ?_,
    (cochainVal_d _ (m - 1) m (by ring) y).symm.trans (congrArg (cochainVal _) hy)⟩
  rw [SetLike.mem_coe, show -m + 1 = -(m - 1) by ring]
  exact cochainVal_mem _ y

end DerivedGeometry.DGModule

namespace DerivedGeometry

/-- The semifree tuples give back their tuples as vertices. -/
theorem tupleOf_toFamily_app {k : Type u} [CommRing k] (M : SemifreeTuples k) :
    tupleOf ((SemifreeTuples.toFamily k).app (op ⦋0⦌) (nerveEquiv.symm M)) = M :=
  rfl

/-- A vertex of a semifree tuple has homology where the modules of the tuple have. -/
theorem homologyVanishes_of_eq_toFamily {k : Type u} [CommRing k] {v : (moduleFamily k) _⦋0⦌}
    {M : SemifreeTuples k}
    (hv : v = (SemifreeTuples.toFamily k).app (op ⦋0⦌) (nerveEquiv.symm M)) {n : ℤ}
    (h : ∀ a, (M.obj a).toDGModule.HomologyVanishes n) :
    ∀ a, ((tupleOf v).obj a).toDGModule.HomologyVanishes n := by
  subst hv
  rw [tupleOf_toFamily_app]
  exact h

/-- An equation of composites, at a vertex. -/
theorem app_zero_of_comp_eq {A B C D : SSet.{u}} {f : A ⟶ B} {g : B ⟶ C} {f' : A ⟶ D}
    {g' : D ⟶ C} (h : f ≫ g = f' ≫ g') {x : A _⦋0⦌} {y : B _⦋0⦌} {y' : D _⦋0⦌}
    (hy : f.app _ x = y) (hy' : f'.app _ x = y') : g.app _ y = g'.app _ y' := by
  subst hy hy'
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) x

/-- The vertex of a family of complexes on spectra is that of its semifree tuple. -/
theorem affineFamily_app_vertex {k : Type u} [Field k] [CharZero k] {C D : Type (u + 1)}
    [Category.{u} C] [Category.{u} D] (φ : D ⥤ C) (G : C ⥤ Scheme.KFlatTuple (qcsSchemes k))
    (b : C ⥤ CommAlgCat.{u} k × FinPtd.{u + 1})
    (h : G ⋙ Scheme.KFlatTuple.proj = b ⋙ (affineSchemes k).prod (𝟭 FinPtd.{u + 1}))
    (h' : (φ ⋙ G) ⋙ Scheme.KFlatTuple.proj =
      (φ ⋙ b) ⋙ (affineSchemes k).prod (𝟭 FinPtd.{u + 1})) (d : D) :
    (affineFamily G b h).app (op ⦋0⦌) (nerveEquiv.symm (φ.obj d)) =
      (SemifreeTuples.toFamily k).app (op ⦋0⦌) (nerveEquiv.symm
        ((ModuleTuple.toSemifreeTuples k).obj ((affineTuples (φ ⋙ G) (φ ⋙ b) h').obj d))) := by
  exact app_zero_of_comp_eq
    (g' := SemifreeTuples.toFamily k) (f' := nerveMap (affineModel (φ ⋙ G) (φ ⋙ b) h'))
    (affineFamily_comp φ G b h h') (x := nerveEquiv.symm d) (ComposableArrows.ext₀ rfl)
    (ComposableArrows.ext₀ rfl)

end DerivedGeometry

namespace DerivedGeometry.SmoothCrystals

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] sectionsAlgebra functionsModule Scheme.functionsAlgebraStructure

section Fibres

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]

/-- The fibre at a flat point of a complex is exact where the complex is. -/
theorem exactAt_fibreComplex_of_flat (z : ClassicalPoint k R) (hz : z.pt.toRingHom.Flat)
    (L : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ) {m : ℤ}
    (hL : L.ExactAt m) : (fibreComplex z L).ExactAt m := by
  let G := ModuleCat.restrictScalars.{u} (R := R) (S := differentialOperators k R)
    (functionsHom k R) ⋙ ModuleCat.extendScalars.{u, u, u} z.pt.toRingHom
  have hG : G.PreservesHomology := by
    have : PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} z.pt.toRingHom) :=
      ModuleCat.preservesFiniteLimits_extendScalars_of_flat hz
    have : PreservesColimitsOfSize.{u, u} (ModuleCat.extendScalars.{u, u, u} z.pt.toRingHom) :=
      (ModuleCat.extendRestrictScalarsAdj.{u, u, u} z.pt.toRingHom).leftAdjoint_preservesColimits
    have : PreservesFiniteColimits (ModuleCat.extendScalars.{u, u, u} z.pt.toRingHom) :=
      PreservesColimitsOfSize.preservesFiniteColimits _
    refine Functor.preservesHomology_of_map_exact _ fun S hS => ?_
    refine ShortComplex.Exact.map (F := ModuleCat.extendScalars.{u, u, u} z.pt.toRingHom)
      (S := S.map (ModuleCat.restrictScalars (functionsHom k R))) ?_
    rw [ShortComplex.moduleCat_exact_iff] at hS ⊢
    exact hS
  exact (show ((G.mapHomologicalComplex _).obj L).ExactAt m from
    ShortComplex.Exact.map hL G).of_iso (fibreComplexIso z L)

end Fibres

section Tuples

variable {k : Type u} [Field k] [CharZero k]

/-- The semifree replacement of a tuple isomorphic to that of a fibre has no homology where the
fibre is exact. -/
theorem homologyVanishes_toSemifreeTuples_of_iso {A : CommAlgCat.{u} k}
    {L : CochainComplex (ModuleCat.{u} A) ℤ} {T : ModuleTuple.{u} k}
    (e : (⟨(degreeZeroAlgebras k).obj A, FinPtd.of 1, fun _ => DGModule.ofComplex k L⟩ :
      ModuleTuple.{u} k) ≅ T)
    (he : ∀ a, ∃ j : Fin 1, Koszul.fibre e.hom.indexHom a = {j} ∧
      Koszul.fibre e.inv.indexHom j = {a})
    {n : ℤ} (h : L.ExactAt (-n)) :
    ∀ a, (((ModuleTuple.toSemifreeTuples k).obj T).obj a).toDGModule.HomologyVanishes n := by
  intro a
  let F := (ModuleTuple.toSemifreeTuplesMap k).app T
  have hi : F.indexHom = 𝟙 T.index :=
    (congrArg ModuleTuple.Hom.indexHom (ModuleTuple.replacementAlongMap_app
      (resolutionProjNat k) T)).trans (Category.id_comp _)
  obtain ⟨j, hj, hj'⟩ := he a
  have hl : Koszul.fibre (F ≫ e.symm.hom).indexHom j = {a} :=
    (congrArg (Koszul.fibre · j)
      ((congrArg (· ≫ e.symm.hom.indexHom) hi).trans (Category.id_comp _))).trans hj'
  have hq := ModuleTuple.quasiIsomorphisms_unaryPart_comp_iso F
    ((ModuleTuple.isQuasiIso_toSemifreeTuplesMap k T).2 a a (congrFun hi a))
    (by rw [hi]; exact ModuleTuple.fibre_id a) e.symm (l := j) hj' hj rfl hl
  refine DGModule.HomologyVanishes.of_injOn _ (hq n).2 ?_
  have hfib := DGModule.homologyVanishes_ofComplex_of_exactAt (k := k) L h
  rw [neg_neg] at hfib
  exact hfib

end Tuples

variable {k : Type u} [Field k] [CharZero k] {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}
  [∀ X : P.FullSubcategory, Smooth X.obj.hom] [∀ X : P.FullSubcategory, IsSeparated X.obj.hom]
  {X : P.FullSubcategory} {W : X.obj.left.Opens} (hW : IsAffineOpen W)
  [Algebra.Smooth k Γ(X.obj.left, W)]

/-- **At a flat point of an affine open a complex has no homology where its sections have no
cohomology.** -/
theorem homologyVanishes_crystalFamily_landsInPairs
    (x : (finiteTypePoints k Γ(X.obj.left, W)).FullSubcategory ×
      (isKFlatDModuleComplex X.obj).FullSubcategory)
    (hx : x.1.obj.pt.toRingHom.Flat) {n : ℤ}
    (h : ((openSectionsComplex hW).obj x.2).ExactAt (-n)) :
    ∀ a, ((tupleOf ((ReductionPoint.crystalFamily X).app (op ⦋0⦌)
      (nerveEquiv.symm ((landsInPairs hW).obj x)))).obj a).toDGModule.HomologyVanishes n := by
  obtain ⟨e, he⟩ := exists_fibreTupleIso hW
  have key := homologyVanishes_toSemifreeTuples_of_iso (e.app x) (fun a => ⟨a, ?_, ?_⟩)
    (exactAt_fibreComplex_of_flat x.1.obj hx _ h)
  · have hfam : (ReductionPoint.crystalFamily X).app (op ⦋0⦌)
        (nerveEquiv.symm ((landsInPairs hW).obj x)) = _ :=
      affineFamily_app_vertex (landsInPairs hW) (ReductionPoint.crystalTuple X)
        (ReductionPoint.crystalBase X) (ReductionPoint.crystalTuple_proj X)
        (landsInPairs_crystalTuple_proj hW) x
    have hF : affineTuples (landsInPairs hW ⋙ ReductionPoint.crystalTuple X)
        (landsInPairs hW ⋙ ReductionPoint.crystalBase X) (landsInPairs_crystalTuple_proj hW) =
          affineCrystalTuples hW := rfl
    rw [hF] at hfam
    exact homologyVanishes_of_eq_toFamily hfam key
  · exact (congrArg (Koszul.fibre · _) (he x).2).trans (ModuleTuple.fibre_id _)
  · have he' : (e.app x).inv.indexHom = 𝟙 (FinPtd.of.{u} 1) := by
      refine Eq.trans ?_ (congrArg ModuleTuple.Hom.indexHom (e.inv_hom_id_app x))
      exact ((congrArg (_ ≫ ·) (he x).2).trans (Category.comp_id _)).symm
    rw [he']
    exact ModuleTuple.fibre_id _

end DerivedGeometry.SmoothCrystals

namespace DerivedGeometry.SmoothCrystals

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- **A reduced chart is the point of the functions on its image.** -/
theorem exists_toLandsIn_eq_of_chart (c : ReductionPoint X) [IsReduced c.1.obj]
    (hc : IsOpenImmersion c.2.left) :
    ∃ (W : X.left.Opens) (hW : IsAffineOpen W)
      (z : (finiteTypePoints k Γ(X.left, W)).FullSubcategory),
      Function.Bijective z.obj.pt ∧ ((toLandsIn hW).obj z).obj = c := by
  let B : CommAlgCat.{u} k := (CommAlgCat.nilradicalReduction k).obj c.1.obj
  let j : Spec (CommRingCat.of B) ⟶ X.left := c.2.left
  have : IsOpenImmersion j := hc
  have hW : IsAffineOpen j.opensRange := isAffineOpen_opensRange j
  let i : Spec (CommRingCat.of B) ≅ Spec Γ(X.left, j.opensRange) :=
    IsOpenImmersion.isoOfRangeEq j hW.fromSpec hW.range_fromSpec.symm
  have hi : i.hom ≫ hW.fromSpec = j := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  let u' : (algSpec (CommRingCat.of k)).obj (op B) ≅
      (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k Γ(X.left, j.opensRange))) :=
    Over.isoMk i (((congrArg (i.hom ≫ ·) (Over.w (openPoint hW)).symm).trans
      (Category.assoc _ _ _).symm).trans ((congrArg (· ≫ X.hom) hi).trans (Over.w c.2)))
  let ψ : CommAlgCat.of k Γ(X.left, j.opensRange) ≅ B :=
    ((algSpec.fullyFaithful (R := CommRingCat.of k)).preimageIso u').unop
  let q : c.1.obj ≃ₐ[k] B := AlgEquiv.ofBijective (Ideal.Quotient.mkₐ k (nilradical c.1.obj))
    ⟨(injective_iff_map_eq_zero _).2 fun x hx =>
      (mem_nilradical.1 (Ideal.Quotient.eq_zero_iff_mem.1 hx)).eq_zero,
      Ideal.Quotient.mk_surjective⟩
  let pt : Γ(X.left, j.opensRange) →ₐ[k] c.1.obj := q.symm.toAlgHom.comp ψ.hom.hom
  refine ⟨j.opensRange, hW, ⟨⟨c.1.obj, pt⟩, c.1.property⟩,
    q.symm.bijective.comp (ConcreteCategory.bijective_of_isIso ψ.hom),
    Sigma.ext rfl (heq_of_eq ?_)⟩
  have hr : ClassicalPoint.reduced (⟨c.1.obj, pt⟩ : ClassicalPoint k Γ(X.left, j.opensRange)) =
      ψ.hom := CommAlgCat.hom_ext (AlgHom.ext fun r => q.apply_symm_apply (ψ.hom.hom r))
  refine (congrArg (fun φ => (algSpec (CommRingCat.of k)).map (Quiver.Hom.op φ) ≫ openPoint hW)
    hr).trans (Over.OverMorphism.ext ?_)
  have hu : (algSpec (CommRingCat.of k)).map ψ.hom.op = u'.hom :=
    (algSpec.fullyFaithful (R := CommRingCat.of k)).map_preimage u'.hom
  rw [hu]
  exact hi

end DerivedGeometry.SmoothCrystals

end
