/-
The torsor with connection of a local system on a curve.
-/
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.ProductPoints
import Canon.Lemmas.InfinityCat.LeftFibrationVertices
import Canon.Lemmas.LanglandsSpectral.RK1.ClassifyingRestriction
import Canon.Lemmas.LanglandsStatement.RepresentationTwist.Proofs.ConstantSystems
import Canon.Lemmas.LanglandsStatement.RepresentationTwist.SystemTwist
import Canon.Lemmas.MainEquivalence.LocalSystems.Proofs.FiniteTypeDictionary
import Canon.Lemmas.MainEquivalence.Separated.Proofs.FamilyGraph

/-!
# The torsor with connection of a local system on a curve

Let `G` be an affine algebraic group.  Every map from the de Rham prestack of a curve to the
classifying stack of `G` is the local system of a torsor of `G` with connection on the curve, which
is unique up to isomorphism.

## Main results

* `LanglandsStatement.exists_isSystemFamily_constantFamily`
* `LanglandsStatement.nonempty_hom_of_isSystemFamily`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite SSet
open AlgebraicGeometry ClassicalLanglands
open DerivedGeometry InfinityCat InfinityCat.mappingFibration LanglandsSpectral
open AlgebraicGeometry.SchemeTorsor (MapOver pullbackMap)
open AlgebraicGeometry.Scheme.diagonalNeighbourhood (firstOver firstFst firstSnd firstDiag)

section Constant

variable {k : CommRingCat.{u}} {X G : Over (Spec k)} [GrpObj G]

/-- A product with the spectrum of the ground ring is the other factor. -/
theorem AlgebraicGeometry.exists_inverse_fst {R : CommAlgCat.{u} k} (hR : IsInitial R) :
    ∃ σ : ∀ Y : Over (Spec k), Y ⟶ Y ⊗ (algSpec k).obj (op R), (∀ Y, σ Y ≫ fst Y _ = 𝟙 Y) ∧
      (∀ Y, fst Y _ ≫ σ Y = 𝟙 _) ∧ ∀ {Y Z : Over (Spec k)} (f : Y ⟶ Z), σ Y ≫ f ▷ _ = f ≫ σ Z := by
  have : IsIso (toUnit ((algSpec k).obj (op R))) :=
    isIso_of_isTerminal (hR.op.isTerminalObj (algSpec k)) isTerminalTensorUnit _
  exact ⟨fun Y => lift (𝟙 Y) (toUnit Y ≫ inv (toUnit _)), by simp, fun Y => by ext : 1 <;> simp,
    by simp⟩

variable [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]

/-- A torsor with connection over the ground ring is a torsor with connection on the curve. -/
theorem ClassicalLanglands.LocalSystemPoint.exists_hom_constantFamily (A : LocalSystemPoint X G)
    (hA : IsInitial A.toBunPoint.algebra) :
    ∃ (E : TorsorWithConnection G X) (m : A ⟶ E.constantFamily.obj A.toBunPoint.algebra),
      (toAlgebra X G).map m = 𝟙 _ := by
  obtain ⟨σ, -, hσ', hσ⟩ := exists_inverse_fst hA
  have h (Y : Over (Spec k)) :
      fst Y _ ≫ σ Y = Y ◁ (algSpec k).map (𝟙 A.toBunPoint.algebra).op := by
    rw [hσ', op_id, CategoryTheory.Functor.map_id, MonoidalCategory.whiskerLeft_id]
  let t : MapOver (σ X) (A.toBunPoint.torsor.pullback (σ X)) A.toBunPoint.torsor := .ofPullback _ _
  obtain ⟨e, he⟩ := t.exists_commutes (σ (firstOver X)) (hσ (firstSnd X)) (hσ (firstFst X))
    A.connection.iso
  let E : TorsorWithConnection G X := ⟨_, ⟨e, he.isIdOnSection (hσ (firstDiag X)).symm
    _ _ _ _ A.connection.iso_diag⟩⟩
  exact ⟨E, ⟨⟨𝟙 _, (MapOver.ofPullback E.torsor (fst X _)).compOver t (h X)⟩,
    (E.exists_commutes_ofPullback _).choose_spec.compOver he (h X) (h _).symm _ _⟩, rfl⟩

/-- Torsors with connection on the curve are isomorphic if they are so over the ground ring. -/
theorem AlgebraicGeometry.TorsorWithConnection.nonempty_hom_of_constantFamily
    {E E' : TorsorWithConnection G X} {R : CommAlgCat.{u} k} (hR : IsInitial R)
    (m : E.constantFamily.obj R ⟶ E'.constantFamily.obj R) : Nonempty (E' ⟶ E) := by
  obtain ⟨σ, hσ', -, hσ⟩ := exists_inverse_fst hR
  let S := (algSpec k).obj (op R)
  let g : S ⟶ S := (algSpec k).map m.toBunHom.map.op
  have hm (Y : Over (Spec k)) : (σ Y ≫ Y ◁ g) ≫ fst Y S = 𝟙 Y := by
    rw [Category.assoc, whiskerLeft_fst, hσ']
  have hg {Y Z : Over (Spec k)} (f : Y ⟶ Z) : (σ Y ≫ Y ◁ g) ≫ f ▷ S = f ≫ σ Z ≫ Z ◁ g := by
    rw [Category.assoc, whisker_exchange, reassoc_of% hσ]
  have hi {Y Z : Over (Spec k)} (f : Y ⟶ Z) : 𝟙 Y ≫ f = f ≫ 𝟙 Z := by simp
  let b := (MapOver.ofPullback E'.torsor (fst X S)).lift (MapOver.idMap E'.torsor rfl) (σ X) (hσ' X)
  have hb : b.Commutes (σ (firstOver X)) (hσ (firstSnd X)) (hσ (firstFst X)) E'.connection.iso
      (E'.connectionAlongFst S).iso :=
    .of_comp (hσ' X) (MapOver.lift_hom_fst _ _ _ (hσ' X)).symm (hσ' _).symm
      (E'.exists_commutes_ofPullback S).choose_spec
      (MapOver.commutes_idMap E'.torsor rfl rfl (hi _) (hi _) _)
  let q := (b.compOver m.toBunHom.torsor rfl).compOver (.ofPullback E.torsor (fst X S)) (hm X)
  have hq : q.Commutes (𝟙 (firstOver X)) (hi _) (hi _) E'.connection.iso E.connection.iso :=
    (hb.compOver m.comm rfl rfl (hg (firstSnd X)) (hg (firstFst X))).compOver
      (E.exists_commutes_ofPullback S).choose_spec (hm X) (hm _).symm _ _
  have e (p : firstOver X ⟶ X) :
      (pullbackMap p (q.toIso rfl).hom).hom = (q.pulledBack p p (𝟙 _) (hi p)).hom := by
    refine (E.torsor.isPullback_pullbackFst p).hom_ext ?_ (by simp)
    rw [MapOver.pulledBack_fst]
    exact SchemeTorsor.pullbackMap_fst _
  refine ⟨⟨(q.toIso rfl).hom, SchemeTorsor.Hom.ext ?_⟩⟩
  rw [SchemeTorsor.comp_hom, SchemeTorsor.comp_hom, e, e]
  exact hq.symm

end Constant

namespace LanglandsStatement

/-- The value of a family at a map lies over its map of algebras. -/
theorem hom_app_edgeMk {k : Type u} [Field k] {C : Type (u + 1)} [Category.{u} C]
    {r : C ⥤ CommAlgCat.{u} k} {W : Over (animatedAlgebras k : SSet.{u + 1})}
    (f : Over.mk (nerveMap r ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶ W) {a b : C} (m : a ⟶ b) :
    W.hom.app (op ⦋1⦌) (f.left.app (op ⦋1⦌) (nerve.edgeMk m).edge) =
      (discreteEdge (r.map m)).edge :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w f) (op ⦋1⦌)) _).trans
    (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋1⦌))
      (ComposableArrows.ext₁ rfl rfl (by simp; rfl)))

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {BG : Prestack k} {η : classifyingPoints k H ⟶ BG.obj}
  {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
  {C : Type (u + 1)} [Category.{u} C]

/-- Families with equivalent values have the same torsors with connection. -/
theorem IsSystemFamily.of_equivalent {r : C ⥤ CommAlgCat.{u} k}
    {Φ : C ⥤ LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
    {f f' : Over.mk (nerveMap r ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶ (localSystems X BG).obj}
    (hf : IsSystemFamily η Φ f)
    (h : AreNaturallyEquivalentOver (localSystems X BG).proj f.left f'.left) :
    IsSystemFamily η Φ f' := by
  obtain ⟨hΦ, ψ, ρ, hρ, hψ, hρc, hf⟩ := hf
  exact ⟨hΦ, ψ, ρ, hρ, hψ, hρc, hf.of_equivalent (systemTorsors_forget hΦ) h⟩

variable {f : Over.mk (nerveMap (localSystemAlgebras X H) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
  (localSystems X BG).obj} (hf : IsLocalSystemDictionary η f)

include hf

/-- A dictionary has the local systems of all families. -/
theorem IsLocalSystemDictionary.isSystemFamily
    (Φ : C ⥤ LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))) :
    IsSystemFamily (r := Φ ⋙ LocalSystemPoint.toAlgebra X _) η Φ (restrictionMap
      (localSystemAlgebras X H) (ObjectProperty.lift ⊤ Φ fun _ => trivial) ≫ f) := by
  obtain ⟨⟨ψ, ρ, hρ, hψ, hρc, h⟩, -⟩ := hf
  exact ⟨rfl, ψ, ρ, hρ, hψ, hρc,
    isClassifyingFamily_comp h (ObjectProperty.lift ⊤ Φ fun _ => trivial)⟩

/-- Every family of local systems over all algebras is that of a torsor with connection. -/
theorem IsLocalSystemDictionary.exists_constantFamily {R : CommAlgCat.{u} k} (hR : IsInitial R)
    (c : Over.mk (nerveMap (𝟭 (CommAlgCat.{u} k)) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
      (localSystems X BG).obj) :
    ∃ E : TorsorWithConnection ((Spec (.of H)).asOver (Spec (.of k))) X,
      AreNaturallyEquivalentOver (localSystems X BG).proj
        (nerveMap (ObjectProperty.lift ⊤ E.constantFamily fun _ => trivial) ≫ f.left) c.left := by
  have := animatedAlgebras.quasicategory k
  have hp : leftFibrations (mappingFibration (schemeDeRham X).obj BG.obj).hom :=
    (localSystems X BG).property
  have := InfinityCat.kanComplex_fibre_of_leftFibration hp
    ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm R))
  let v : nerve (CommAlgCat.{u} k) _⦋0⦌ := nerveEquiv.symm R
  have hv : (localSystems X BG).obj.hom.app _ (c.left.app (op ⦋0⦌) v) =
      (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) v :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w c) (op ⦋0⦌)) v
  obtain ⟨z, hz⟩ := InfinityCat.exists_fibre_point (W := (localSystems X BG).obj) _ hv
  obtain ⟨q, hq⟩ := (hf.2 R).bijective_mapπ₀.2 (SSet.π₀.mk z)
  obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective q
  rw [SSet.mapπ₀_mk] at hq
  obtain ⟨w⟩ := nonempty_edge_of_π₀_eq hq
  obtain ⟨⟨A, rfl⟩, rfl⟩ := nerveEquiv.symm.surjective a
  obtain ⟨E, m, hm⟩ := A.obj.exists_hom_constantFamily hR
  let F := ObjectProperty.lift ⊤ E.constantFamily fun _ => trivial
  let m' : A ⟶ F.obj A.obj.toBunPoint.algebra := ObjectProperty.homMk m
  let g := nerveMap F ≫ f.left
  have hg : g ≫ (mappingFibration (schemeDeRham X).obj BG.obj).hom =
      nerveMap F ≫ nerveMap (localSystemAlgebras X H) ≫ animatedAlgebras.ofAlgebraFunctor k :=
    (Category.assoc _ _ _).trans (congrArg (nerveMap F ≫ ·) (Over.w f))
  have hw : DerivedGeometry.familyAt (localSystemAlgebras X H) ((localSystemAlgebras X H).obj A)
      Functor.Fiber.fiberInclusion Functor.Fiber.fiberInclusion_comp_eq_const f ≫
        pullback.fst _ _ = nerveMap Functor.Fiber.fiberInclusion ≫ f.left :=
    pullback.lift_fst _ _ _
  let e₁ : Edge (f.left.app (op ⦋0⦌) (nerveEquiv.symm A)) (g.app _ v) :=
    ((nerve.edgeMk m').map f.left).ofEq rfl
      (congrArg (f.left.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))
  let e₂ : Edge (f.left.app (op ⦋0⦌) (nerveEquiv.symm A)) (c.left.app _ v) :=
    (w.map (pullback.fst _ _)).ofEq
      ((ConcreteCategory.congr_hom (NatTrans.congr_app hw (op ⦋0⦌)) _).trans
        (congrArg (f.left.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))) hz
  have he₁ : (mappingFibration (schemeDeRham X).obj BG.obj).hom.app (op ⦋1⦌) e₁.edge =
      (animatedAlgebras k).σ 0 (discreteVertex A.obj.toBunPoint.algebra) :=
    (hom_app_edgeMk f m').trans ((congrArg (fun φ => (discreteEdge φ).edge) hm).trans
      (discreteEdge_id_edge _))
  have he₂ : (mappingFibration (schemeDeRham X).obj BG.obj).hom.app (op ⦋1⦌) e₂.edge =
      (animatedAlgebras k).σ 0 (discreteVertex A.obj.toBunPoint.algebra) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
      (f := (mappingFibration (schemeDeRham X).obj BG.obj).hom)) (op ⦋1⦌)) w.edge).trans
        (InfinityCat.const_app_edge _ _)
  exact ⟨E, areNaturallyEquivalentOver_of_initial hp hR ((Over.w c).trans hg.symm)
    ((congrArg₂ (AreNaturallyEquivalentOver _) (SSet.const_comp _ _) (SSet.const_comp _ _)).mpr
      (hp.areNaturallyEquivalentOver_of_edges e₁ e₂ (he₁.trans he₂.symm)))⟩

omit hf

variable (hη : IsClassifyingStack k H η)

include hη

/-- **Every map from the de Rham prestack of a curve to the classifying stack is the local system of
a torsor with connection** on the curve. -/
theorem exists_isSystemFamily_constantFamily (τ : schemeDeRham X ⟶ BG) :
    ∃ E : TorsorWithConnection ((Spec (.of H)).asOver (Spec (.of k))) X,
      IsSystemFamily η E.constantFamily (constantSystem (𝟭 _) τ) := by
  obtain ⟨f, hf⟩ := exists_isLocalSystemDictionary_of_finiteType (X := X) hη
  obtain ⟨E, hE⟩ := hf.exists_constantFamily CommAlgCat.isInitialSelf (constantSystem (𝟭 _) τ)
  exact ⟨E, (hf.isSystemFamily E.constantFamily).of_equivalent hE⟩

/-- **Torsors with connection with the same local system are isomorphic.** -/
theorem nonempty_hom_of_isSystemFamily
    {E E' : TorsorWithConnection ((Spec (.of H)).asOver (Spec (.of k))) X}
    {g : Over.mk (nerveMap (𝟭 (CommAlgCat.{u} k)) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
      (localSystems X BG).obj}
    (h : IsSystemFamily η E.constantFamily g) (h' : IsSystemFamily η E'.constantFamily g) :
    Nonempty (E ⟶ E') := by
  have := animatedAlgebras.quasicategory k
  have hp : leftFibrations (localSystems X BG).proj := (localSystems X BG).property
  have := hp.innerFibration
  have : Quasicategory (localSystems X BG).points := quasicategory_points _
  have : Quasicategory (localSystems X BG).obj.left := this
  obtain ⟨f, hf⟩ := exists_isLocalSystemDictionary_of_finiteType (X := X) hη
  obtain ⟨-, K, h₀, h₁, -, -⟩ := areNaturallyEquivalentOver_trans
    (IsSystemFamily.areNaturallyEquivalentOver (hf.isSystemFamily E'.constantFamily) h' hη)
    (h.areNaturallyEquivalentOver (hf.isSystemFamily E.constantFamily) hη)
  have hff := isFullyFaithful_of_isWeakEquivalence_fibres (P := classicalLocalSystems X H)
    (localSystems X BG).property f fun R =>
      isWeakEquivalence_fibre_of_fibreFamily (P := classicalLocalSystems X H) f R (hf.2 R)
  obtain ⟨m, -⟩ := exists_homotopyHom_imageEdge_eq (P := classicalLocalSystems X H) hff
    (b := ⟨E'.constantFamily.obj (.of k k), trivial⟩)
    (b' := ⟨E.constantFamily.obj (.of k k), trivial⟩)
    ((MapEdge.component K h₀ h₁ (nerveEquiv.symm (CommAlgCat.of k k))).ofEq
      (congrArg (f.left.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))
      (congrArg (f.left.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)))
  exact TorsorWithConnection.nonempty_hom_of_constantFamily CommAlgCat.isInitialSelf m.hom

end LanglandsStatement

end
