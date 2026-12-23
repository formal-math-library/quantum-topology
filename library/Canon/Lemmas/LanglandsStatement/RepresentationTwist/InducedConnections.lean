import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.InducedTorsors
import Canon.Lemmas.LanglandsTheory.Tori.BunPicard.InducedSystems
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.AlongRestriction
import Canon.Lemmas.StatementNotions.InducedBundle.AffineGroup

/-!
# The torsors of induced bundles with connection

A homomorphism of groups takes a bundle with connection on a smooth curve to the induced bundle
with the induced connection.  The transports of the two are compatible, so the torsors of the
induced bundle at the classical points of the curve are those induced by the torsors of the bundle,
naturally in the bundle and in the point.

## Main definitions

* `LanglandsStatement.inducedSystems`: the induced bundles with connection.
* `LanglandsStatement.inducedConnectionTorsors`: the comparison of the torsors.

## Main results

* `DeRhamCrystal.Transport.map_toInducedAlong`: the transports are compatible.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open LanglandsTheory.BunPicard LanglandsSpectral

namespace AlgebraicGeometry.SchemeTorsor

variable {B : Scheme.{u}} {G G' : Over B} [GrpObj G] [GrpObj G'] {π : G ⟶ G'} {Y N T : Over B}
  {P : SchemeTorsor G Y} {P' : SchemeTorsor G' Y} {t : P.tot ⟶ P'.tot}

/-- Points of an induced torsor that come from the torsor are carried as there. -/
theorem IsInducing.pointAlong_comp (ht : IsInducing π t) {q₂ q₁ : N ⟶ Y}
    (e : P.pullback q₂ ≅ P.pullback q₁) (c : T ⟶ N) (p : T ⟶ P.tot)
    (hp : p ≫ P.proj = c ≫ q₂) :
    pointAlong e c p hp ≫ t =
      pointAlong ((ht.isInducing_pull q₂).iso (ht.isInducing_pull q₁) e) c (p ≫ t)
        (by rw [Category.assoc, ht.proj, hp]) := by
  have hl : (P.isPullback_pullbackFst q₂).lift p c hp ≫ ht.pull q₂ =
      (P'.isPullback_pullbackFst q₂).lift (p ≫ t) c (by rw [Category.assoc, ht.proj, hp]) := by
    apply (P'.isPullback_pullbackFst q₂).hom_ext <;> simp
  simp only [pointAlong, Category.assoc, ← hl]
  rw [(ht.isInducing_pull q₂).comp_iso_hom_assoc, ht.pull_fst]

end AlgebraicGeometry.SchemeTorsor

namespace DeRhamCrystal

section Induced

variable {k : Type u} [CommRing k] [Algebra ℚ k] {R : CommAlgCat.{u} k}
  {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
  {G G' : Over (Spec (CommRingCat.of k))} [GrpObj G] [GrpObj G'] [IsAffineHom G.hom]
  (π : G ⟶ G') [IsMonHom π] [IsAffineHom G'.hom] [Flat G'.hom] [LocallyOfFinitePresentation G'.hom]
  {P : SchemeTorsor G (X ⊗ parameters R)} {C : P.ConnectionAlongFst}
  {τ : Transport P.proj fun T _ _ a b => IsParameterClose T a b}
  {σ : Transport (inducedAlong π P).proj fun T _ _ a b => IsParameterClose T a b}

/-- **The transport of the induced connection extends that of the connection.** -/
theorem Transport.map_toInducedAlong (hτ : τ.ExtendsConnection C)
    (hσ : σ.ExtendsConnection (C.induced π)) {T : Type u} [CommRing T] [Algebra k T]
    (p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ P.tot) (b) (h : IsParameterClose T (p ≫ P.proj) b)
    (h') : σ.map (p ≫ toInducedAlong π P) b h' = τ.map p b h ≫ toInducedAlong π P := by
  have := P.isAffineHom_proj
  have := (inducedAlong π P).isAffineHom_proj
  refine τ.map_comp_of_firstOrder_parameter σ (toInducedAlong π P) (toInducedAlong_proj π P)
    (fun c q hq k₁ k₂ => ?_) p b h h'
  exact (hσ c _ (by rw [Category.assoc, toInducedAlong_proj, hq]) k₂).trans
    (((isInducing_toInducedAlong π P).pointAlong_comp C.iso c q hq).symm.trans
      (congrArg (· ≫ _) (hτ c q hq k₁).symm))

end Induced

open AlgebraicGeometry.SchemeTorsor (AffineRestriction)

variable {k H H' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] {π : H →ₐc[k] H'} {R R' : CommAlgCat.{u} k}
  {X : Over (Spec (CommRingCat.of k))}
  {P : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k))) (X ⊗ parameters R)}
  {Q : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k))) (X ⊗ parameters R')}
  {P₁ : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ parameters R)}
  {Q₁ : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ parameters R')}
  {S S' : Type u} [CommRing S] [Algebra k S] [CommRing S'] [Algebra k S']
  {j : (Spec (.of S)).asOver (Spec (.of k)) ⟶ X ⊗ parameters R}
  {j' : (Spec (.of S')).asOver (Spec (.of k)) ⟶ X ⊗ parameters R'}
  {g : parameters R' ⟶ parameters R} {t : P.tot ⟶ P₁.tot} {t' : Q.tot ⟶ Q₁.tot}
  {τ : Transport P.proj fun T _ _ a b => IsParameterClose T a b}
  {σ : Transport P₁.proj fun T _ _ a b => IsParameterClose T a b}
  {m : SchemeTorsor.MapOver (X ◁ g) Q P} {m₁ : SchemeTorsor.MapOver (X ◁ g) Q₁ P₁}

/-- Maps along a homomorphism of groups that are compatible with transports restrict to maps that
commute with the transported maps. -/
theorem IsTransported.homAlong_comp
    (hσ : ∀ {T : Type u} [CommRing T] [Algebra k T]
      (p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ P.tot) b (h : IsParameterClose T (p ≫ P.proj) b)
      (h'), σ.map (p ≫ t) b h' = τ.map p b h ≫ t)
    (hm : t' ≫ m₁.hom = m.hom ≫ t) {r : AffineRestriction P j} {r' : AffineRestriction Q j'}
    {r₁ : AffineRestriction P₁ j} {r₁' : AffineRestriction Q₁ j'} {ψ : S →ₐ[k] S'}
    (hc : IsParameterClose S' (j' ≫ X ◁ g) (algHomEquivSpec ψ ≫ j))
    {φ : HopfAlgebra.AffineTorsor.Hom ψ r.torsor r'.torsor}
    {φ₁ : HopfAlgebra.AffineTorsor.Hom ψ r₁.torsor r₁'.torsor}
    (hφ : IsTransported τ m r r' φ) (hφ₁ : IsTransported σ m₁ r₁ r₁' φ₁)
    {κ : HomAlong π (AlgHom.id k S) r₁.torsor r.torsor}
    {κ' : HomAlong π (AlgHom.id k S') r₁'.torsor r'.torsor}
    (hκ : algHomEquivSpec κ.toAlgHom ≫ r₁.point = r.point ≫ t)
    (hκ' : algHomEquivSpec κ'.toAlgHom ≫ r₁'.point = r'.point ≫ t') :
    κ'.toAlgHom.comp φ₁.toAlgHom = φ.toAlgHom.comp κ.toAlgHom := by
  have h := isParameterClose_point (m := m) hc r'
  have h₁ := isParameterClose_point (m := m₁) hc r₁'
  have hb : κ'.toAlgHom.comp (IsScalarTower.toAlgHom k S' r₁'.torsor.A) =
      IsScalarTower.toAlgHom k S' r'.torsor.A := AlgHom.ext κ'.map_algebraMap
  refine r₁.point_ext ?_ (AlgHom.ext fun s => ?_)
  · have h₂ := h₁.comp κ'.toAlgHom
    rw [← Category.assoc] at h₂
    rw [algHomEquivSpec_comp_assoc, algHomEquivSpec_comp_assoc, hκ, hφ₁ h₁, reassoc_of% hφ h,
      σ.comp_map _ _ _ h₁ h₂]
    have e₁ : algHomEquivSpec κ'.toAlgHom ≫ r₁'.point ≫ m₁.hom = (r'.point ≫ m.hom) ≫ t := by
      rw [reassoc_of% hκ', hm, Category.assoc]
    have e₂ : algHomEquivSpec κ'.toAlgHom ≫
        algHomEquivSpec (IsScalarTower.toAlgHom k S' r₁'.torsor.A) ≫ algHomEquivSpec ψ ≫ j =
          algHomEquivSpec (IsScalarTower.toAlgHom k S' r'.torsor.A) ≫ algHomEquivSpec ψ ≫ j := by
      rw [← algHomEquivSpec_comp_assoc, hb]
    exact (σ.map_congr e₁ e₂ (h' := e₁ ▸ e₂ ▸ h₂)).trans (hσ _ _ h _)
  · simp [φ₁.map_algebraMap, κ'.map_algebraMap, φ.map_algebraMap, κ.map_algebraMap]

end DeRhamCrystal

namespace LanglandsStatement

open ClassicalLanglands DerivedGeometry DeRhamCrystal

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.BorelTorus.isMonHom_algHomEquivSpec

variable {k H H' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
  [CommRing H'] [HopfAlgebra k H'] (π : H →ₐc[k] H') (X : Over (Spec (CommRingCat.of k)))
  [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]

/-- The bundles with connection induced along a homomorphism of groups. -/
abbrev inducedSystems : LocalSystemPoint X ((Spec (.of H')).asOver (Spec (.of k))) ⥤
    LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))) :=
  LocalSystemPoint.induced X (algHomEquivSpec (π : H →ₐ[k] H'))

variable {X} (A : LocalSystemPoint X ((Spec (.of H')).asOver (Spec (.of k))))
  (x : ReductionPoint X)

/-- The map to the induced bundle restricts to the torsors at a classical point. -/
theorem exists_toInducedRestriction :
    ∃ φ : HomAlong π (AlgHom.id k (pointValues x A.toBunPoint.algebra))
        (pointRestriction ((inducedSystems π X).obj A) x).torsor (pointRestriction A x).torsor,
      algHomEquivSpec φ.toAlgHom ≫ (pointRestriction ((inducedSystems π X).obj A) x).point =
        (pointRestriction A x).point ≫
          toInducedAlong (algHomEquivSpec (π : H →ₐ[k] H')) A.toBunPoint.torsor :=
  exists_homAlong_point ⟨_, toInducedAlong_proj _ _, act_toInducedAlong _ _⟩ _ _

/-- The map from the torsor of a bundle at a classical point to that of the induced bundle. -/
def toInducedRestriction : HomAlong π (AlgHom.id k (pointValues x A.toBunPoint.algebra))
    (pointRestriction ((inducedSystems π X).obj A) x).torsor (pointRestriction A x).torsor :=
  (exists_toInducedRestriction π A x).choose

variable [CharZero k] {A x} {A' : LocalSystemPoint X ((Spec (.of H')).asOver (Spec (.of k)))}
  {x' : ReductionPoint X}

/-- **The maps to the induced torsors commute with the transports.** -/
theorem toInducedRestriction_comp (m : A ⟶ A') (f : x ⟶ x') :
    (toInducedRestriction π A' x').toAlgHom.comp
        (transportedMap ((inducedSystems π X).map m) f).toAlgHom =
      (transportedMap m f).toAlgHom.comp (toInducedRestriction π A x).toAlgHom :=
  IsTransported.homAlong_comp (fun p b h h' => Transport.map_toInducedAlong _
      (extendsConnection_connectionTransport A)
      (extendsConnection_connectionTransport ((inducedSystems π X).obj A)) p b h h')
    (toInducedAlong_inducedMapOver m.toBunHom.torsor)
    (isParameterClose_parameterLift A.toBunPoint.algebra m.toBunHom.map f)
    (isTransported_transportedMap m f)
    (isTransported_transportedMap ((inducedSystems π X).map m) f)
    (exists_toInducedRestriction π A x).choose_spec
    (exists_toInducedRestriction π A' x').choose_spec

variable (X) [IsAlgClosed k] [Algebra.FinitePresentation k H']

/-- The torsors of an induced bundle with connection map to the induced torsors. -/
def toInducedConnectionTorsors :
    (inducedSystems π X).prod (𝟭 (ReductionPoint X)) ⋙ connectionTorsors k H X ⟶
      connectionTorsors k H' X ⋙ inducedTorsorFunctor π :=
  toInducedTorsors (fun _ => 𝟙 _) (fun a => toInducedRestriction π a.1 a.2)
    (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)
    fun m => toInducedRestriction_comp π m.1 m.2

instance : IsIso (toInducedConnectionTorsors π X) := by
  have h : ∀ a, IsIso ((toInducedConnectionTorsors π X).app a) := fun a => by
    let p := (ClassicalPrestack.torsors k H).p
    have := (ClassicalPrestack.torsors k H).isStronglyCocartesian
      ((toInducedConnectionTorsors π X).app a)
    have : IsIso (p.map ((toInducedConnectionTorsors π X).app a)) := inferInstanceAs (IsIso (𝟙 _))
    exact Functor.IsStronglyCocartesian.isIso_of_base_isIso p
      (p.map ((toInducedConnectionTorsors π X).app a)) _
  exact NatIso.isIso_of_isIso_app _

/-- **The torsors of an induced bundle with connection are the induced torsors.** -/
def inducedConnectionTorsors :
    (inducedSystems π X).prod (𝟭 (ReductionPoint X)) ⋙ connectionTorsors k H X ≅
      connectionTorsors k H' X ⋙ inducedTorsorFunctor π :=
  asIso (toInducedConnectionTorsors π X)

/-- It is the identity on the algebras. -/
theorem inducedConnectionTorsors_base
    (a : LocalSystemPoint X ((Spec (.of H')).asOver (Spec (.of k))) × ReductionPoint X) :
    ((inducedConnectionTorsors π X).hom.app a).base = 𝟙 _ :=
  rfl

end LanglandsStatement

end
