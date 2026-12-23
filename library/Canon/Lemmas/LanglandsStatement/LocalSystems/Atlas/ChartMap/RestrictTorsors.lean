import Canon.Lemmas.LanglandsStatement.LocalSystems.Atlas.ChartMap.RestrictPoint
import Canon.Lemmas.LanglandsStatement.LocalSystems.Atlas.ChartMap.RestrictTransport
import Canon.Lemmas.LanglandsStatement.LocalSystems.Atlas.ChartMap.TorsorPoints
import Canon.Lemmas.LanglandsStatement.LocalSystems.FieldPoints.ConnectionTorsors

/-!
# The torsors of a restricted bundle with connection

For a map `j : U ⟶ X` of smooth curves the torsor of a bundle on `X_R` with connection at the image
of a classical point of `U` is that of its inverse image at the point, by the transport of the
bundle.  This is natural, lies over the tensor products and is compatible with composites.

## Main definitions

* `LanglandsStatement.restrictTorsors`: the isomorphism of functors.

## Main results

* `DeRhamCrystal.IsTransported.map_point`: transports along maps of the curve compose.
* `LanglandsStatement.restrictTorsors_comp_eq`: two factorisations of a map of curves.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry Opposite
open ClassicalLanglands DerivedGeometry DeRhamCrystal
open AlgebraicGeometry.SchemeTorsor (AffineRestriction)
open AlgebraicGeometry.Scheme.diagonalNeighbourhood (firstOver firstFst firstSnd firstMap)
open scoped TensorProduct

namespace DeRhamCrystal

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {R : CommAlgCat.{u} k}
  {U X : Over (Spec (CommRingCat.of k))} {j : U ⟶ X}
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ parameters R)}
  {Q : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (U ⊗ parameters R)}
  {S₀ S T : Type u} [CommRing S₀] [Algebra k S₀] [CommRing S] [Algebra k S] [CommRing T]
  [Algebra k T] {a₀ : (Spec (.of S₀)).asOver (Spec (.of k)) ⟶ X ⊗ parameters R}
  {a : (Spec (.of S)).asOver (Spec (.of k)) ⟶ U ⊗ parameters R}
  {τ : Transport P.proj fun T _ _ a b => IsParameterClose T a b}
  {σ : Transport Q.proj fun T _ _ a b => IsParameterClose T a b}

/-- **A transported map after a transport is a transport along the composite.** -/
theorem IsTransported.map_point {t : SchemeTorsor.MapOver (j ▷ parameters R) Q P}
    (hσ : ∀ {T : Type u} [CommRing T] [Algebra k T]
      (p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ Q.tot) b (h : IsParameterClose T (p ≫ Q.proj) b)
      (h'), τ.map (p ≫ t.hom) (b ≫ j ▷ parameters R) h' = σ.map p b h ≫ t.hom)
    {g : parameters R ⟶ parameters R} {m : SchemeTorsor.MapOver (X ◁ g) P P}
    (hm : m.hom = 𝟙 _) (hg : g = 𝟙 _) {r₀ : AffineRestriction P a₀} {r : AffineRestriction Q a}
    {ψ : S₀ →ₐ[k] S}
    (hc : IsParameterClose S (a ≫ j ▷ parameters R) (algHomEquivSpec ψ ≫ a₀))
    {φ₀ : HopfAlgebra.AffineTorsor.Hom ψ r₀.torsor r.torsor}
    (hφ₀ : IsTransported τ m r₀ (r.alongMap t) (ψ := ψ)
      ⟨φ₀.toAlgHom, φ₀.isEquivariant, φ₀.map_algebraMap⟩)
    {χ : S →ₐ[k] T} {φ : r.torsor.A →ₐ[k] T}
    (hχ : φ.comp (IsScalarTower.toAlgHom k S r.torsor.A) = χ)
    {p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ Q.tot}
    (h : IsParameterClose T (p ≫ Q.proj) (algHomEquivSpec χ ≫ a))
    (hφ : algHomEquivSpec φ ≫ r.point = σ.map p (algHomEquivSpec χ ≫ a) h) :
    ∃ h', algHomEquivSpec (φ.comp φ₀.toAlgHom) ≫ r₀.point =
      τ.map (p ≫ t.hom) (algHomEquivSpec (χ.comp ψ) ≫ a₀) h' := by
  have e₀ : algHomEquivSpec (χ.comp ψ) ≫ a₀ = algHomEquivSpec χ ≫ algHomEquivSpec ψ ≫ a₀ := by
    rw [algHomEquivSpec_comp, Category.assoc]
  have h' : IsParameterClose T ((p ≫ t.hom) ≫ P.proj) (algHomEquivSpec (χ.comp ψ) ≫ a₀) := by
    rw [e₀]
    refine (h.map_baseMap t).trans ?_
    rw [Category.assoc]
    exact hc.comp χ
  refine ⟨h', ?_⟩
  have hcm : IsParameterClose S ((a ≫ j ▷ parameters R) ≫ X ◁ g) (algHomEquivSpec ψ ≫ a₀) := by
    rw [hg, whiskerLeft_id, Category.comp_id]
    exact hc
  have h₁ := isParameterClose_point (m := m) hcm (r.alongMap t)
  rw [algHomEquivSpec_comp, Category.assoc]
  refine (congrArg (algHomEquivSpec φ ≫ ·) (hφ₀ h₁)).trans ?_
  have hφ₁ := (congrArg (IsParameterClose T · _) (Category.assoc _ _ _)).mpr (h₁.comp φ)
  refine ((τ.comp_map φ _ _ h₁ hφ₁)).trans ?_
  have e₁ : algHomEquivSpec φ ≫ (r.alongMap t).point ≫ m.hom =
      τ.map (p ≫ t.hom) ((algHomEquivSpec χ ≫ a) ≫ j ▷ parameters R) (h.map_baseMap t) := by
    refine Eq.trans ?_ ((congrArg (· ≫ t.hom) hφ).trans (hσ _ _ h (h.map_baseMap t)).symm)
    refine (congrArg (algHomEquivSpec φ ≫ ·) ?_).trans (Category.assoc _ _ _).symm
    exact (congrArg ((r.alongMap t).point ≫ ·) hm).trans
      ((Category.comp_id _).trans (r.alongMap_point t))
  have e₂ : algHomEquivSpec φ ≫ algHomEquivSpec (IsScalarTower.toAlgHom k S r.torsor.A) ≫
      algHomEquivSpec ψ ≫ a₀ = algHomEquivSpec (χ.comp ψ) ≫ a₀ := by
    rw [← algHomEquivSpec_comp_assoc, hχ, e₀]
  refine (τ.map_congr e₁ e₂ (h' := ?_)).trans (τ.map_map _ _ _ _ _ h')
  exact (congrArg₂ (IsParameterClose T) (congrArg (· ≫ P.proj) e₁) e₂).mp hφ₁

end DeRhamCrystal

namespace LanglandsStatement

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {U X : Over (Spec (CommRingCat.of k))} [IsSeparated U.hom]
  [IsSeparated X.hom] [SmoothOfRelativeDimension 1 U.hom] [SmoothOfRelativeDimension 1 X.hom]
  (j : U ⟶ X) (A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))))
  (x : ReductionPoint U)

omit [CharZero k] in
/-- The lift of a point and that of its image are close. -/
theorem isParameterClose_parameterLift_map (R : CommAlgCat.{u} k) :
    IsParameterClose (pointValues x R) (parameterLift x R ≫ j ▷ parameters R)
      (parameterLift ((ReductionPoint.map j).obj x) R) := by
  have hx : IsClose (pointLift x ≫ j) (pointLift ((ReductionPoint.map j).obj x)) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ j) (reductionInclusion_pointLift x)).trans
      (reductionInclusion_pointLift ((ReductionPoint.map j).obj x)).symm)
  refine ⟨?_, ?_⟩
  · have h' := hx.comp (Algebra.TensorProduct.includeRight : x.1.obj →ₐ[k] R ⊗[k] x.1.obj)
    refine (congrArg₂ IsClose ?_ (lift_fst _ _)).mpr h'
    simp [parameterLift]
  · refine Eq.trans ?_ (lift_snd _ _).symm
    simp [parameterLift]
    rfl

omit [CharZero k] in
/-- The same, along the identity of the algebra. -/
theorem isParameterClose_parameterLift_id (R : CommAlgCat.{u} k) :
    IsParameterClose (pointValues x R) (parameterLift x R ≫ j ▷ parameters R)
      (algHomEquivSpec (AlgHom.id k (pointValues x R)) ≫
        parameterLift ((ReductionPoint.map j).obj x) R) :=
  (congrArg (IsParameterClose (pointValues x R) _)
    ((congrArg (· ≫ parameterLift ((ReductionPoint.map j).obj x) R) algHomEquivSpec_id).trans
      (Category.id_comp _))).mpr (isParameterClose_parameterLift_map j x R)

omit [Algebra.FiniteType k H] in
/-- The transports commute with the map to the bundle. -/
theorem connectionTransport_map_baseMap {T : Type u} [CommRing T] [Algebra k T]
    (p : (Spec (.of T)).asOver (Spec (.of k)) ⟶
      (LocalSystemPoint.restrictObj j A).toBunPoint.torsor.tot)
    (b) (h : IsParameterClose T (p ≫ (LocalSystemPoint.restrictObj j A).toBunPoint.torsor.proj) b)
    (h') :
    (connectionTransport A).map (p ≫ (LocalSystemPoint.restrictMap j A).hom)
        (b ≫ j ▷ parameters A.toBunPoint.algebra) h' =
      (connectionTransport (LocalSystemPoint.restrictObj j A)).map p b h ≫
        (LocalSystemPoint.restrictMap j A).hom :=
  have := isAffineHom_group (k := k) (H := H)
  Transport.map_baseMap (LocalSystemPoint.restrictMap j A)
    (extendsConnection_connectionTransport A)
    (extendsConnection_connectionTransport (LocalSystemPoint.restrictObj j A))
    (LocalSystemPoint.restrictMap_commutes j A) p b h h'

omit [Algebra.FiniteType k H] in
/-- The transports commute with the identity. -/
theorem connectionTransport_map_id {T : Type u} [CommRing T] [Algebra k T]
    (p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ A.toBunPoint.torsor.tot)
    (b) (h : IsParameterClose T (p ≫ A.toBunPoint.torsor.proj) b) (h') :
    (connectionTransport A).map (p ≫ (𝟙 A : A ⟶ A).toBunHom.torsor.hom)
        (b ≫ X ◁ (algSpec (CommRingCat.of k)).map (𝟙 A : A ⟶ A).toBunHom.map.op) h' =
      (connectionTransport A).map p b h ≫ (𝟙 A : A ⟶ A).toBunHom.torsor.hom :=
  have := isAffineHom_group (k := k) (H := H)
  Transport.map_mapOver_parameter (m := (𝟙 A : A ⟶ A).toBunHom.torsor)
    (extendsConnection_connectionTransport A) (extendsConnection_connectionTransport A)
    (𝟙 A : A ⟶ A).comm p b h h'

omit [CharZero k] [Algebra.FiniteType k H] in
/-- The restriction at a point and the bundle at its image are close. -/
theorem isParameterClose_restrict :
    IsParameterClose (pointValues x A.toBunPoint.algebra)
      ((parameterLift x A.toBunPoint.algebra ≫ j ▷ parameters A.toBunPoint.algebra) ≫
        X ◁ (algSpec (CommRingCat.of k)).map (𝟙 A : A ⟶ A).toBunHom.map.op)
      (algHomEquivSpec (AlgHom.id k (pointValues x A.toBunPoint.algebra)) ≫
        parameterLift ((ReductionPoint.map j).obj x) A.toBunPoint.algebra) := by
  refine (congrArg (IsParameterClose (pointValues x A.toBunPoint.algebra) · _) ?_).mpr
    (isParameterClose_parameterLift_id j x A.toBunPoint.algebra)
  · refine (congrArg ((parameterLift x A.toBunPoint.algebra ≫
      j ▷ parameters A.toBunPoint.algebra) ≫ ·) ?_).trans (Category.comp_id _)
    exact (congrArg (fun z => X ◁ z) ((algSpec (CommRingCat.of k)).map_id _)).trans
      (whiskerLeft_id _ _)

omit [Algebra.FiniteType k H] in
/-- The transport exists. -/
theorem exists_restrictedHom :
    ∃ φ, IsTransported (connectionTransport A) (𝟙 A : A ⟶ A).toBunHom.torsor
      (pointRestriction A ((ReductionPoint.map j).obj x))
      ((pointRestriction (LocalSystemPoint.restrictObj j A) x).alongMap
        (LocalSystemPoint.restrictMap j A))
      (ψ := AlgHom.id k (pointValues x A.toBunPoint.algebra)) φ :=
  exists_isTransported
    (fun p a b h h' => have := isAffineHom_group (k := k) (H := H)
      Transport.map_act_parameter (extendsConnection_connectionTransport A) p a b h h')
    _ _ (isParameterClose_restrict j A x)

/-- The transported map to the restricted bundle. -/
def restrictedHom :
    HopfAlgebra.AffineTorsor.Hom (AlgHom.id k (pointValues x A.toBunPoint.algebra))
      (pointRestriction A ((ReductionPoint.map j).obj x)).torsor
      (pointRestriction (LocalSystemPoint.restrictObj j A) x).torsor :=
  (exists_restrictedHom j A x).choose

omit [Algebra.FiniteType k H] in
/-- It is transported. -/
theorem isTransported_restrictedHom :
    IsTransported (connectionTransport A) (𝟙 A : A ⟶ A).toBunHom.torsor
      (pointRestriction A ((ReductionPoint.map j).obj x))
      ((pointRestriction (LocalSystemPoint.restrictObj j A) x).alongMap
        (LocalSystemPoint.restrictMap j A))
      (ψ := AlgHom.id k (pointValues x A.toBunPoint.algebra))
      ⟨(restrictedHom j A x).toAlgHom, (restrictedHom j A x).isEquivariant,
        (restrictedHom j A x).map_algebraMap⟩ :=
  (exists_restrictedHom j A x).choose_spec

variable [IsAlgClosed k]

/-- The isomorphism of torsors at a point. -/
def restrictTorsorsApp :
    (connectionTorsors k H X).obj (A, (ReductionPoint.map j).obj x) ≅
      (connectionTorsors k H U).obj (LocalSystemPoint.restrictObj j A, x) where
  hom := ⟨CommAlgCat.ofHom (AlgHom.id k _), restrictedHom j A x⟩
  inv := ⟨CommAlgCat.ofHom (AlgHom.id k _), (restrictedHom j A x).inv fun _ => rfl⟩
  hom_inv_id := LocallyTrivialTorsor.Hom.ext rfl
    (AlgHom.ext fun a => (restrictedHom j A x).inv_apply_apply (fun _ => rfl) a)
  inv_hom_id := LocallyTrivialTorsor.Hom.ext rfl
    (AlgHom.ext fun a => (restrictedHom j A x).apply_inv_apply (fun _ => rfl) a)

variable {A x} in
/-- It is natural in the bundle and the point. -/
theorem restrictTorsorsApp_naturality
    {B : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))} {y : ReductionPoint U}
    (m : A ⟶ B) (f : x ⟶ y) :
    (connectionTorsors k H X).map ((m, (ReductionPoint.map j).map f) :
        (A, (ReductionPoint.map j).obj x) ⟶ (B, (ReductionPoint.map j).obj y)) ≫
        (restrictTorsorsApp j B y).hom =
      (restrictTorsorsApp j A x).hom ≫ (connectionTorsors k H U).map
        (((LocalSystemPoint.restrict U X j _).map m, f) :
          (LocalSystemPoint.restrictObj j A, x) ⟶ (LocalSystemPoint.restrictObj j B, y)) := by
  have := isAffineHom_group (k := k) (H := H)
  let n := (LocalSystemPoint.restrict U X j _).map m
  let ψ := Algebra.TensorProduct.map m.toBunHom.map.hom f.1.hom.hom
  have hU := isTransported_connectionTorsors_map
    ((n, f) : (LocalSystemPoint.restrictObj j A, x) ⟶ (LocalSystemPoint.restrictObj j B, y))
  have hcX := isParameterClose_parameterLift A.toBunPoint.algebra m.toBunHom.map
    ((ReductionPoint.map j).map f)
  have hcU : IsParameterClose (pointValues y B.toBunPoint.algebra)
      (parameterLift y B.toBunPoint.algebra ≫
        U ◁ (algSpec (CommRingCat.of k)).map m.toBunHom.map.op)
      (algHomEquivSpec ψ ≫ parameterLift x A.toBunPoint.algebra) :=
    isParameterClose_parameterLift A.toBunPoint.algebra m.toBunHom.map f
  have hcU' : IsParameterClose (pointValues y B.toBunPoint.algebra)
      ((parameterLift y B.toBunPoint.algebra ≫ j ▷ parameters B.toBunPoint.algebra) ≫
        X ◁ (algSpec (CommRingCat.of k)).map m.toBunHom.map.op)
      (algHomEquivSpec ψ ≫ parameterLift x A.toBunPoint.algebra ≫
        j ▷ parameters A.toBunPoint.algebra) := by
    refine (congrArg₂ (IsParameterClose (pointValues y B.toBunPoint.algebra)) ?_
      (Category.assoc _ _ _).symm).mpr (hcU.comp_whiskerRight j)
    exact (Category.assoc _ _ _).trans ((congrArg (parameterLift y B.toBunPoint.algebra ≫ ·)
      (whisker_exchange j _).symm).trans (Category.assoc _ _ _).symm)
  have h₁ := (isTransported_connectionTorsors_map ((m, (ReductionPoint.map j).map f) :
      (A, (ReductionPoint.map j).obj x) ⟶ (B, (ReductionPoint.map j).obj y))).comp
    (fun p c h h' => Transport.map_mapOver_parameter (m := m.toBunHom.torsor)
      (extendsConnection_connectionTransport A) (extendsConnection_connectionTransport B) m.comm
      p c h h')
    (Category.id_comp _).symm (ψ'' := ψ) (fun _ => rfl) hcX (isParameterClose_restrict j B y)
    (isTransported_restrictedHom j B y)
  have h₂ := (isTransported_restrictedHom j A x).comp
    (fun p c h h' => connectionTransport_map_id A p c h h') (Category.comp_id _).symm
    (ψ'' := ψ) (fun _ => rfl) (isParameterClose_restrict j A x) hcU'
    (hU.alongMap (n₁ := m.toBunHom.torsor) (t := LocalSystemPoint.restrictMap j A)
      (t' := LocalSystemPoint.restrictMap j B)
      (fun p c h h' => connectionTransport_map_baseMap j A p c h h')
      (LocalSystemPoint.restrictBunHom_hom j m) hcU)
  refine LocallyTrivialTorsor.Hom.ext
    ((Category.comp_id _).trans (Category.id_comp _).symm) ?_
  have hc₁ : IsParameterClose (pointValues y B.toBunPoint.algebra)
      ((parameterLift y B.toBunPoint.algebra ≫ j ▷ parameters B.toBunPoint.algebra) ≫
        X ◁ (algSpec (CommRingCat.of k)).map m.toBunHom.map.op)
      (algHomEquivSpec ψ ≫ parameterLift ((ReductionPoint.map j).obj x) A.toBunPoint.algebra) :=
    hcU'.trans ((isParameterClose_parameterLift_map j x _).comp ψ)
  exact congrArg HopfAlgebra.AffineTorsor.Hom.toAlgHom (h₁.unique hc₁ h₂)

variable (H) in
/-- **The torsors of the restricted bundles.** -/
def restrictTorsors :
    (𝟭 (LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))))).prod (ReductionPoint.map j) ⋙
        connectionTorsors k H X ≅
      (LocalSystemPoint.restrict U X j ((Spec (.of H)).asOver (Spec (.of k)))).prod
        (𝟭 (ReductionPoint U)) ⋙ connectionTorsors k H U :=
  NatIso.ofComponents (fun a => restrictTorsorsApp j a.1 a.2)
    fun f => restrictTorsorsApp_naturality j f.1 f.2

/-- The algebras under the two families. -/
abbrev restrictValues (U : Over (Spec (CommRingCat.of k))) :
    LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))) × ReductionPoint U ⥤
      CommAlgCat.{u} k :=
  (LocalSystemPoint.toAlgebra X _).prod (ReductionPoint.forget U) ⋙
    MonoidalCategory.tensor (CommAlgCat.{u} k)

/-- It lies over the identity. -/
theorem isOverId_restrictTorsors :
    TorsorValues.IsOverId (D := restrictValues (X := X) (H := H) U) rfl rfl
      (restrictTorsors H j).hom :=
  fun _ => rfl

section Factorisations

variable {j A x} {V U₁ U₂ : Over (Spec (CommRingCat.of k))} [IsSeparated V.hom]
  [IsSeparated U₁.hom] [IsSeparated U₂.hom] [SmoothOfRelativeDimension 1 V.hom]
  [SmoothOfRelativeDimension 1 U₁.hom] [SmoothOfRelativeDimension 1 U₂.hom]
  (a : V ⟶ U₁) (c : U₁ ⟶ X) (b : V ⟶ U₂) (d : U₂ ⟶ X)
  {B : LocalSystemPoint V ((Spec (.of H)).asOver (Spec (.of k)))} {v : ReductionPoint V}

/-- The composite of the maps of torsors along two maps of curves and a map of bundles. -/
abbrev restrictTorsorsPath
    (n : LocalSystemPoint.restrictObj a (LocalSystemPoint.restrictObj c A) ⟶ B) :
    (connectionTorsors k H X).obj (A, (ReductionPoint.map c).obj ((ReductionPoint.map a).obj v)) ⟶
      (connectionTorsors k H V).obj (B, v) :=
  (restrictTorsorsApp c A ((ReductionPoint.map a).obj v)).hom ≫
    (restrictTorsorsApp a (LocalSystemPoint.restrictObj c A) v).hom ≫
      (connectionTorsors k H V).map ((n, 𝟙 v) :
        (LocalSystemPoint.restrictObj a (LocalSystemPoint.restrictObj c A), v) ⟶ (B, v))

/-- The value of the composite on the universal point is a transport of the bundle. -/
theorem exists_restrictTorsorsPath_point
    (n : LocalSystemPoint.restrictObj a (LocalSystemPoint.restrictObj c A) ⟶ B) :
    ∃ h, algHomEquivSpec (restrictTorsorsPath a c n (v := v)).map.toAlgHom ≫
        (pointRestriction A ((ReductionPoint.map c).obj ((ReductionPoint.map a).obj v))).point =
      (connectionTransport A).map
        ((((pointRestriction B v).point ≫ n.toBunHom.torsor.hom) ≫
          (LocalSystemPoint.restrictMap a (LocalSystemPoint.restrictObj c A)).hom) ≫
            (LocalSystemPoint.restrictMap c A).hom)
        (algHomEquivSpec ((IsScalarTower.toAlgHom k (pointValues v B.toBunPoint.algebra)
            (pointRestriction B v).torsor.A).comp
            (Algebra.TensorProduct.map n.toBunHom.map.hom (AlgHom.id k v.1.obj))) ≫
          parameterLift ((ReductionPoint.map c).obj ((ReductionPoint.map a).obj v))
            A.toBunPoint.algebra) h := by
  let φn := transportedMap n (𝟙 v)
  let χ := (IsScalarTower.toAlgHom k (pointValues v B.toBunPoint.algebra)
    (pointRestriction B v).torsor.A).comp
      (Algebra.TensorProduct.map n.toBunHom.map.hom (AlgHom.id k v.1.obj))
  let A₁ := LocalSystemPoint.restrictObj c A
  have hc := isParameterClose_point (m := n.toBunHom.torsor)
    (isParameterClose_parameterLift (LocalSystemPoint.restrictObj a A₁).toBunPoint.algebra
      n.toBunHom.map (𝟙 v)) (pointRestriction B v)
  have hn := isTransported_transportedMap n (𝟙 v) hc
  have e : algHomEquivSpec χ ≫ parameterLift v A.toBunPoint.algebra =
      algHomEquivSpec (IsScalarTower.toAlgHom k (pointValues v B.toBunPoint.algebra)
        (pointRestriction B v).torsor.A) ≫
        algHomEquivSpec (Algebra.TensorProduct.map n.toBunHom.map.hom (AlgHom.id k v.1.obj)) ≫
          parameterLift v A.toBunPoint.algebra :=
    (congrArg (· ≫ parameterLift v A.toBunPoint.algebra) (algHomEquivSpec_comp _ _)).trans
      (Category.assoc _ _ _)
  have hc' := (congrArg (IsParameterClose _ _) e).mpr hc
  obtain ⟨h₁, e₁⟩ := (isTransported_restrictedHom a A₁ v).map_point
    (r := pointRestriction (LocalSystemPoint.restrictObj a A₁) v) (φ := φn.toAlgHom) (χ := χ)
    (fun p b h h' => connectionTransport_map_baseMap a A₁ p b h h') rfl
    ((algSpec (CommRingCat.of k)).map_id _) (isParameterClose_parameterLift_id a v _)
    (AlgHom.ext fun s => φn.map_algebraMap s) hc'
    (hn.trans (Transport.map_congr _ rfl e.symm))
  obtain ⟨h₂, e₂⟩ := (isTransported_restrictedHom c A ((ReductionPoint.map a).obj v)).map_point
    (r := pointRestriction A₁ ((ReductionPoint.map a).obj v))
    (φ := φn.toAlgHom.comp (restrictedHom a A₁ v).toAlgHom)
    (χ := χ.comp (AlgHom.id k _))
    (fun p b h h' => connectionTransport_map_baseMap c A p b h h') rfl
    ((algSpec (CommRingCat.of k)).map_id _) (isParameterClose_parameterLift_id c _ _)
    (AlgHom.ext fun s => (congrArg φn.toAlgHom ((restrictedHom a A₁ v).map_algebraMap s)).trans
      (φn.map_algebraMap s)) h₁ e₁
  exact ⟨h₂, e₂⟩

omit [IsAlgClosed k] [CharZero k] in
/-- Lifts of equal points with equal algebras are equal. -/
theorem parameterLift_heq {y₁ y₂ : ReductionPoint X} (e : y₁ = y₂) {R : CommAlgCat.{u} k} :
    HEq (parameterLift y₁ R) (parameterLift y₂ R) := by
  subst e
  rfl

/-- Maps of torsors from equal points with the same values on the universal point are equal. -/
theorem eq_map_eqToHom_comp {y₁ y₂ : ReductionPoint X} (e : y₁ = y₂)
    (Φ₁ : (connectionTorsors k H X).obj (A, y₁) ⟶ (connectionTorsors k H V).obj (B, v))
    (Φ₂ : (connectionTorsors k H X).obj (A, y₂) ⟶ (connectionTorsors k H V).obj (B, v))
    (hb : Φ₁.base = eqToHom (congrArg (pointValues · A.toBunPoint.algebra) e) ≫ Φ₂.base)
    (h : algHomEquivSpec Φ₁.map.toAlgHom ≫ (pointRestriction A y₁).point =
      algHomEquivSpec Φ₂.map.toAlgHom ≫ (pointRestriction A y₂).point) :
    Φ₁ = (connectionTorsors k H X).map ((𝟙 A, eqToHom e) : (A, _) ⟶ (A, _)) ≫ Φ₂ := by
  subst e
  refine Eq.trans ?_ ((congrArg (· ≫ Φ₂) ((connectionTorsors k H X).map_id _)).trans
    (Category.id_comp _)).symm
  obtain ⟨β₁, φ₁⟩ := Φ₁
  obtain ⟨β₂, φ₂⟩ := Φ₂
  obtain rfl : β₁ = β₂ := hb.trans (Category.id_comp _)
  exact LocallyTrivialTorsor.Hom.ext rfl (congrArg HopfAlgebra.AffineTorsor.Hom.toAlgHom
    ((pointRestriction A y₁).hom_ext (pointRestriction B v) h))

/-- **Two factorisations of a map of curves give the same maps of torsors.** -/
theorem restrictTorsors_comp_eq
    (e : (ReductionPoint.map c).obj ((ReductionPoint.map a).obj v) =
      (ReductionPoint.map d).obj ((ReductionPoint.map b).obj v))
    (n₁ : LocalSystemPoint.restrictObj a (LocalSystemPoint.restrictObj c A) ⟶ B)
    (n₂ : LocalSystemPoint.restrictObj b (LocalSystemPoint.restrictObj d A) ⟶ B)
    (hmap : n₁.toBunHom.map = n₂.toBunHom.map)
    (hhom : n₁.toBunHom.torsor.hom ≫
        (LocalSystemPoint.restrictMap a (LocalSystemPoint.restrictObj c A)).hom ≫
          (LocalSystemPoint.restrictMap c A).hom =
      n₂.toBunHom.torsor.hom ≫
        (LocalSystemPoint.restrictMap b (LocalSystemPoint.restrictObj d A)).hom ≫
          (LocalSystemPoint.restrictMap d A).hom) :
    restrictTorsorsPath a c n₁ =
      (connectionTorsors k H X).map ((𝟙 A, eqToHom e) : (A, _) ⟶ (A, _)) ≫
        restrictTorsorsPath b d n₂ := by
  obtain ⟨h₁, e₁⟩ := exists_restrictTorsorsPath_point a c n₁ (v := v)
  obtain ⟨h₂, e₂⟩ := exists_restrictTorsorsPath_point b d n₂ (v := v)
  have hp : ((((pointRestriction B v).point ≫ n₁.toBunHom.torsor.hom) ≫
      (LocalSystemPoint.restrictMap a (LocalSystemPoint.restrictObj c A)).hom) ≫
        (LocalSystemPoint.restrictMap c A).hom) =
      ((((pointRestriction B v).point ≫ n₂.toBunHom.torsor.hom) ≫
      (LocalSystemPoint.restrictMap b (LocalSystemPoint.restrictObj d A)).hom) ≫
        (LocalSystemPoint.restrictMap d A).hom) :=
    ((Category.assoc _ _ _).trans (Category.assoc _ _ _)).trans
      ((congrArg ((pointRestriction B v).point ≫ ·) hhom).trans
        ((Category.assoc _ _ _).trans (Category.assoc _ _ _)).symm)
  have hχ := congrArg (fun φ : A.toBunPoint.algebra ⟶ B.toBunPoint.algebra =>
    (IsScalarTower.toAlgHom k (pointValues v B.toBunPoint.algebra)
      (pointRestriction B v).torsor.A).comp
        (Algebra.TensorProduct.map φ.hom (AlgHom.id k v.1.obj))) hmap
  have hb : (restrictTorsorsPath a c n₁ (v := v)).base =
      (restrictTorsorsPath b d n₂ (v := v)).base :=
    congrArg (fun φ : A.toBunPoint.algebra ⟶ B.toBunPoint.algebra =>
      CommAlgCat.ofHom (Algebra.TensorProduct.map φ.hom (AlgHom.id k v.1.obj))) hmap
  exact eq_map_eqToHom_comp e _ _ (hb.trans (Category.id_comp _).symm)
    (e₁.trans ((Transport.map_congr _ hp (congrArg₂ (fun φ z => algHomEquivSpec φ ≫ z) hχ
      (eq_of_heq (parameterLift_heq e)))).trans e₂.symm))

end Factorisations

end LanglandsStatement

end
