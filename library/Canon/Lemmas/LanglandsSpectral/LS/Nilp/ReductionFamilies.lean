import Canon.Lemmas.LanglandsSpectral.LS.Nilp.AlongRestriction
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.InducedTorsors
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.ReductionTransport

/-!
# The torsors of reductions at the classical points

A bundle with connection under `Spec H` with a compatible reduction along `π : H ⟶ H'` has, at
every classical point of the de Rham space, the torsor induced from that of the reduction,
naturally in maps of reductions and in the point.

## Main definitions

* `LanglandsSpectral.Reduction`: bundles with connection with compatible reductions.
* `LanglandsSpectral.Reduction.toInduced`: the natural transformation to the induced torsors.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands DerivedGeometry DeRhamCrystal LanglandsStatement HopfAlgebra RightComodule

namespace LanglandsSpectral

variable {k H H' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] (π : H →ₐc[k] H') (X : Over (Spec (CommRingCat.of k))) [IsSeparated X.hom]
  [SmoothOfRelativeDimension 1 X.hom]

/-- A bundle with connection with a compatible reduction along a map of groups. -/
structure Reduction where
  /-- The bundle with connection. -/
  bundle : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))
  /-- The torsor of the reduction. -/
  torsor : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k)))
    (X ⊗ parameters bundle.toBunPoint.algebra)
  /-- Its connection. -/
  connection : torsor.ConnectionAlongFst
  /-- The reduction. -/
  map : TorsorMapAlong π torsor bundle.toBunPoint.torsor
  isCompatible : map.IsCompatible connection bundle.connection

namespace Reduction

variable {π X} (a b : Reduction π X)


/-- The bundle with connection of the smaller group. -/
abbrev small : LocalSystemPoint X ((Spec (.of H')).asOver (Spec (.of k))) :=
  ⟨⟨a.bundle.toBunPoint.algebra, a.torsor⟩, a.connection⟩

/-- Maps of reductions: maps of both bundles over one map of algebras, commuting with the
reductions. -/
@[ext]
structure Hom where
  /-- The map of bundles. -/
  bundle : a.bundle ⟶ b.bundle
  /-- The map of the smaller bundles. -/
  small : a.small ⟶ b.small
  map_eq : small.toBunHom.map = bundle.toBunHom.map
  comm : small.toBunHom.torsor.hom ≫ a.map.hom = b.map.hom ≫ bundle.toBunHom.torsor.hom

instance categoryStruct : CategoryStruct.{u} (Reduction π X) where
  Hom := Hom
  id _ := ⟨𝟙 _, 𝟙 _, rfl, (Category.id_comp _).trans (Category.comp_id _).symm⟩
  comp m n := ⟨m.bundle ≫ n.bundle, m.small ≫ n.small,
    congrArg₂ (· ≫ ·) m.map_eq n.map_eq,
    ((Category.assoc n.small.toBunHom.torsor.hom _ _).trans
      ((congrArg (n.small.toBunHom.torsor.hom ≫ ·) m.comm).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ m.bundle.toBunHom.torsor.hom) n.comm).trans
            (Category.assoc _ _ _)))) :)⟩

instance category : Category.{u} (Reduction π X) where
  id_comp _ := Hom.ext (Category.id_comp _) (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _) (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _)

variable (π X)

/-- The bundle of a reduction. -/
def toBundle : Reduction π X ⥤ LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))) where
  obj a := a.bundle
  map m := m.bundle

/-- The smaller bundle of a reduction. -/
def toSmall : Reduction π X ⥤ LocalSystemPoint X ((Spec (.of H')).asOver (Spec (.of k))) where
  obj a := a.small
  map m := m.small

/-- The two bundles lie over one algebra. -/
theorem toSmall_toAlgebra :
    toSmall π X ⋙ LocalSystemPoint.toAlgebra X _ = toBundle π X ⋙ LocalSystemPoint.toAlgebra X _ :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ m =>
    m.map_eq.trans ((Category.id_comp _).trans (Category.comp_id _)).symm

variable {π X} [CharZero k] {a b}

/-- The restriction of the reduction at a classical point. -/
def along (a : Reduction π X) (x : ReductionPoint X) :
    HomAlong π (AlgHom.id k (pointValues x a.bundle.toBunPoint.algebra))
      (pointRestriction a.bundle x).torsor (pointRestriction a.small x).torsor :=
  (exists_homAlong_point a.map (pointRestriction a.bundle x) (pointRestriction a.small x)).choose

omit [CharZero k] in
/-- Its points are those of the reduction. -/
theorem spec_along_point (a : Reduction π X) (x : ReductionPoint X) :
    algHomEquivSpec (a.along x).toAlgHom ≫ (pointRestriction a.bundle x).point =
      (pointRestriction a.small x).point ≫ a.map.hom :=
  (exists_homAlong_point a.map (pointRestriction a.bundle x)
    (pointRestriction a.small x)).choose_spec

/-- **The restrictions of reductions commute with the transported maps.** -/
theorem along_comp_transportedMap (m : a ⟶ b) {x y : ReductionPoint X} (f : x ⟶ y) :
    (b.along y).toAlgHom.comp (transportedMap m.bundle f).toAlgHom =
      (transportedMap m.small f).toAlgHom.comp (a.along x).toAlgHom := by
  have hm : Algebra.TensorProduct.map m.small.toBunHom.map.hom f.1.hom.hom =
      Algebra.TensorProduct.map m.bundle.toBunHom.map.hom f.1.hom.hom :=
    congrArg (fun g : a.bundle.toBunPoint.algebra ⟶ b.bundle.toBunPoint.algebra =>
      Algebra.TensorProduct.map g.hom f.1.hom.hom) m.map_eq
  refine (pointRestriction a.bundle x).point_ext ?_ (AlgHom.ext fun s => ?_)
  · let τ := connectionTransport a.bundle
    let r := pointRestriction b.bundle y
    let r' := pointRestriction b.small y
    have h₀ := isParameterClose_point (m := m.bundle.toBunHom.torsor)
      (isParameterClose_parameterLift a.bundle.toBunPoint.algebra m.bundle.toBunHom.map f) r
    have h₁ := isParameterClose_point (m := m.small.toBunHom.torsor)
      (isParameterClose_parameterLift a.small.toBunPoint.algebra m.small.toBunHom.map f) r'
    have e₁ : algHomEquivSpec (b.along y).toAlgHom ≫ r.point ≫ m.bundle.toBunHom.torsor.hom =
        (r'.point ≫ m.small.toBunHom.torsor.hom) ≫ a.map.hom := by
      rw [reassoc_of% spec_along_point b y, Category.assoc, m.comm]
    have e₂ : algHomEquivSpec (b.along y).toAlgHom ≫
        algHomEquivSpec (IsScalarTower.toAlgHom k (pointValues y b.bundle.toBunPoint.algebra)
            r.torsor.A) ≫
          algHomEquivSpec (Algebra.TensorProduct.map m.bundle.toBunHom.map.hom f.1.hom.hom) ≫
            parameterLift x a.bundle.toBunPoint.algebra =
        algHomEquivSpec (IsScalarTower.toAlgHom k (pointValues y b.bundle.toBunPoint.algebra)
            r'.torsor.A) ≫
          algHomEquivSpec (Algebra.TensorProduct.map m.small.toBunHom.map.hom f.1.hom.hom) ≫
            parameterLift x a.bundle.toBunPoint.algebra := by
      rw [hm, ← algHomEquivSpec_comp_assoc]
      exact congrArg (algHomEquivSpec · ≫ _) (AlgHom.ext fun s => (b.along y).map_algebraMap s)
    have h₀' := Eq.subst (motive := fun z => IsParameterClose _ z _) (Category.assoc _ _ _).symm
      (h₀.comp (b.along y).toAlgHom)
    have h₂ := Eq.subst (motive := fun z => IsParameterClose _ (z ≫ _) _) e₁
      (Eq.subst (motive := fun z => IsParameterClose _ _ z) e₂ h₀')
    refine (algHomEquivSpec_comp_assoc _ _ _).trans ?_
    refine (congrArg (algHomEquivSpec _ ≫ ·) (isTransported_transportedMap m.bundle f h₀)).trans
      ((τ.comp_map _ _ _ h₀ h₀').trans ?_)
    refine (τ.map_congr e₁ e₂ (h' := h₂)).trans
      ((a.map.map_comp_transport a.isCompatible _ _ h₁ h₂).trans ?_)
    refine (congrArg (· ≫ a.map.hom) (isTransported_transportedMap m.small f h₁).symm).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (algHomEquivSpec _ ≫ ·) (spec_along_point a x).symm).trans ?_
    exact (algHomEquivSpec_comp_assoc _ _ _).symm
  · show (b.along y).toAlgHom ((transportedMap m.bundle f).toAlgHom
        (algebraMap _ (pointRestriction a.bundle x).torsor.A s)) =
      (transportedMap m.small f).toAlgHom ((a.along x).toAlgHom
        (algebraMap _ (pointRestriction a.bundle x).torsor.A s))
    rw [(transportedMap m.bundle f).map_algebraMap, (b.along y).map_algebraMap,
      (a.along x).map_algebraMap]
    exact ((transportedMap m.small f).map_algebraMap s |>.trans (by rw [hm]; rfl)).symm

variable [IsAlgClosed k] [Algebra.FiniteType k H] [Algebra.FiniteType k H'] {μ : H →ₗ[k] k}
  (hμ : IsNormalizedIntegral μ)

variable (π X) in
/-- The torsors of the bundles of reductions. -/
abbrev bundleTorsors : Reduction π X × ReductionPoint X ⥤ LocallyTrivialTorsor k H :=
  (toBundle π X).prod (𝟭 (ReductionPoint X)) ⋙ connectionTorsors k H X

variable (π X) in
/-- The torsors of the smaller bundles of reductions. -/
abbrev smallTorsors : Reduction π X × ReductionPoint X ⥤ LocallyTrivialTorsor k H' :=
  (toSmall π X).prod (𝟭 (ReductionPoint X)) ⋙ connectionTorsors k H' X

/-- **The torsors of a bundle with a reduction are induced from those of the reduction.** -/
def toInduced [Algebra.Smooth k H] :
    bundleTorsors π X ⟶ smallTorsors π X ⋙ inducedFunctor π hμ where
  app z := ⟨𝟙 _, ((inducedAlong π hμ ((smallTorsors π X).obj z)).existsUnique_lift hμ
    (z.1.along z.2)).exists.choose⟩
  naturality {z z'} f := by
    have key : ∀ z : Reduction π X × ReductionPoint X,
        (inducedAlong π hμ ((smallTorsors π X).obj z)).toAlgHom.comp
            ((inducedAlong π hμ ((smallTorsors π X).obj z)).existsUnique_lift hμ
              (z.1.along z.2)).exists.choose.toAlgHom = (z.1.along z.2).toAlgHom := fun z =>
      ((inducedAlong π hμ ((smallTorsors π X).obj z)).existsUnique_lift hμ
        (z.1.along z.2)).exists.choose_spec
    refine hom_inducedTorsor_ext π hμ ?_ ?_
    · refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      exact congrArg (fun g : z.1.bundle.toBunPoint.algebra ⟶ z'.1.bundle.toBunPoint.algebra =>
        CommAlgCat.ofHom (Algebra.TensorProduct.map g.hom f.2.1.hom.hom)) f.1.map_eq.symm
    · refine (AlgHom.comp_assoc _ _ _).symm.trans ((congrArg (fun u => AlgHom.comp u _)
        (key z')).trans ((along_comp_transportedMap f.1 f.2).trans ?_))
      refine Eq.trans ?_ ((AlgHom.comp_assoc _ _ _).symm.trans ((congrArg (fun u => AlgHom.comp u _)
        (inducedAlong_inducedHom π hμ ((smallTorsors π X).map f))).trans
            ((AlgHom.comp_assoc _ _ _).trans
          (congrArg _ (key z))))).symm
      rfl

/-- It lies over the identities of the algebras. -/
theorem forget_map_toInduced_app [Algebra.Smooth k H] (z) :
    (LocallyTrivialTorsor.forget k H).map ((toInduced (π := π) (X := X) hμ).app z) =
      𝟙 (pointValues z.2 z.1.bundle.toBunPoint.algebra) :=
  rfl

end Reduction

end LanglandsSpectral

end
