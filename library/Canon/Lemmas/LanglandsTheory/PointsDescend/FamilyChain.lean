import Canon.Lemmas.AffineGroup.Torsor.Pushout
import Canon.Lemmas.LanglandsTheory.PointsDescend.FullNodes
import Canon.Lemmas.LanglandsTheory.PointsDescend.NodeHoms
import Canon.Lemmas.LanglandsTheory.PointsDescend.PartialFunctions

/-!
# The chain of a descended family of torsors on a disc

Let the bundles of a chain around all labels without punctures come from a subalgebra, with their
maps to the one with all labels punctured.  Then those at all nodes around all labels come from it
with their restrictions, and so does the chain.

## Main results

* `LanglandsTheory.PointsDescend.mem_range_toAll`
* `LanglandsTheory.PointsDescend.exists_chainPoint_frames_of_family`,
  `LanglandsTheory.PointsDescend.exists_chainPoint_of_family`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry HopfAlgebra ClassicalLanglands LanglandsStatement
open AlgebraicGeometry.SchemeTorsor
open FactorisationOperation (Label colour)

namespace LanglandsTheory.PointsDescend

variable {ρ : FactorisationOperation.{w}}

/-- No modification made. -/
def noInputs (ρ : FactorisationOperation.{w}) : InputSet ρ :=
  ⟨∅, Set.empty_subset _, fun _ _ _ h => h.elim⟩

variable (hH : (colour ρ).isHecke = true)

/-- A node around all labels restricts to those punctured at more labels. -/
theorem fullNode_le_of_subset (U : InputSet ρ) {P P' : Set (Label ρ)} (h : P ⊆ P') :
    fullNode hH U P ≤ fullNode hH U P' :=
  ⟨subset_rfl, fun _ hj _ => h hj, fun _ ha => absurd Iff.rfl ha⟩

/-- Every node around all labels restricts to the one with all punctured. -/
theorem fullNode_le_univ (U : InputSet ρ) (P : Set (Label ρ)) :
    fullNode hH U P ≤ fullNode hH (noInputs ρ) Set.univ :=
  ⟨subset_rfl, fun j _ _ => Set.mem_univ j, fun _ _ j _ _ => Set.mem_univ j⟩

section Discs

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {R : CommAlgCat.{u} k}
  {x : Label ρ → (testScheme R ⟶ X)} (hx : IsClusterDisjoint X (colour ρ) x)

/-- With nothing punctured no point is. -/
theorem pointsAt_empty {R : CommAlgCat.{u} k} (x : Label ρ → (testScheme R ⟶ X)) :
    ChainNode.pointsAt x (∅ : Set (Label ρ)) = ∅ :=
  Finset.eq_empty_of_forall_notMem fun _ hq => by
    obtain ⟨j, hj, -⟩ := (ChainNode.mem_pointsAt _).1 hq
    exact hj

/-- The map to the disc punctured at all labels. -/
abbrev toAll (U : InputSet ρ) (P : Set (Label ρ)) :
    (fullNode hH U P).disc x ⟶ (fullNode hH (noInputs ρ) Set.univ).disc x :=
  ChainNode.discHom hx (fullNode_le_univ hH U P)

/-- The map from the disc punctured nowhere. -/
abbrev ofNone (U : InputSet ρ) (P : Set (Label ρ)) :
    (fullNode hH U ∅).disc x ⟶ (fullNode hH U P).disc x :=
  ChainNode.discHom hx (fullNode_le_of_subset hH U (P := ∅) (Set.empty_subset P))

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]

/-- Functions on the discs of nodes around all labels are functions on the punctured one. -/
theorem injective_toAll (U : InputSet ρ) (P : Set (Label ρ)) :
    Function.Injective (discFunctionsMap (toAll hH hx U P)) :=
  injective_discFunctionsMap_punctured (D := (fullNode hH U ∅).disc x) (pointsAt_empty x)
    (ofNone hH hx U P) rfl (toAll hH hx U P) rfl

/-- **A function on the punctured disc comes from a node around all labels when it does so over
larger parameters.** -/
theorem mem_range_toAll {R' : CommAlgCat.{u} k} {y : Label ρ → (testScheme R' ⟶ X)}
    (hy' : IsClusterDisjoint X (colour ρ) y) (φ : R ⟶ R') (hφ : Function.Injective φ.hom)
    (hy : ∀ l, y l = testHom φ ≫ x l) {I : Type u} [Fintype I] {xI : I → (testScheme R ⟶ X)}
    (hxI : Function.Injective xI) (hmem : ∀ i, xI i ∈ ChainNode.pointsAt x Set.univ)
    (hall : ∀ q ∈ ChainNode.pointsAt x Set.univ, ∃ i, xI i = q)
    {yI : I → (testScheme R' ⟶ X)} (hyI : Function.Injective yI)
    (hmem' : ∀ i, yI i ∈ ChainNode.pointsAt y Set.univ)
    (hall' : ∀ q ∈ ChainNode.pointsAt y Set.univ, ∃ i, yI i = q)
    (hxy : ∀ i, yI i = testHom φ ≫ xI i) (U : InputSet ρ) (P : Set (Label ρ))
    (κ : discFunctions ((fullNode hH (noInputs ρ) Set.univ).disc x))
    (h : discFunctionsMap (changeDisc φ hy (fullNode hH (noInputs ρ) Set.univ)) κ ∈
      (discFunctionsMap (toAll hH hy' U P)).range) :
    κ ∈ (discFunctionsMap (toAll hH hx U P)).range :=
  mem_range_discFunctionsMap_of_injective (D := (fullNode hH U ∅).disc x)
    (D' := (fullNode hH U ∅).disc y) (pointsAt_empty x) (pointsAt_empty y)
    (changeDisc φ hy (fullNode hH U ∅)) hφ (x := xI) hxI hmem hall (y := yI) hyI hmem' hall' hxy
    (fun q hq => by
      obtain ⟨j, hj, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
      exact ⟨x j, (ChainNode.mem_pointsAt _).2 ⟨j, hj, rfl⟩, (hy j).symm⟩)
    (ofNone hH hx U P) rfl (toAll hH hx U P) rfl (ofNone hH hy' U P) rfl (toAll hH hy' U P) rfl
    _ rfl h

end Discs

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H]

/-- The bundle at one node around all labels, over a subalgebra and over the algebra. -/
theorem exists_fullNode_torsor {D D' D₁ D₁' E E' : PuncturedDiscData X} (φ₀ : D ⟶ D')
    (φ : D₁ ⟶ D₁') (φK : E ⟶ E') (c : D ⟶ D₁) (c' : D' ⟶ D₁') (w : D₁ ⟶ E) (w' : D₁' ⟶ E')
    (v : D ⟶ E) (v' : D' ⟶ E') (hv : c.map ≫ w.map = v.map)
    (hc : φ₀.map ≫ c'.map = c.map ≫ φ.map) (hw : w.map ≫ φK.map = φ.map ≫ w'.map)
    {T : AffineTorsor k H (discFunctions D)} {T' : AffineTorsor k H (discFunctions D')}
    {T₁' : AffineTorsor k H (discFunctions D₁')} {TK : AffineTorsor k H (discFunctions E)}
    {TK' : AffineTorsor k H (discFunctions E')}
    (g : AffineTorsor.Hom (discFunctionsMap φ₀) T T')
    (ρc : AffineTorsor.Hom (discFunctionsMap c') T' T₁')
    (f₁' : AffineTorsor.Hom (discFunctionsMap w') T₁' TK')
    (f : AffineTorsor.Hom (discFunctionsMap v) T TK)
    (f' : AffineTorsor.Hom (discFunctionsMap v') T' TK')
    (gK : AffineTorsor.Hom (discFunctionsMap φK) TK TK')
    (hf' : ∀ a, f₁'.toAlgHom (ρc.toAlgHom a) = f'.toAlgHom a)
    (hg : ∀ a, gK.toAlgHom (f.toAlgHom a) = f'.toAlgHom (g.toAlgHom a)) :
    ∃ (Q : SchemeTorsor (hopfGroup k H) (testScheme (PuncturedDiscData.functionsFunctor.obj D₁)))
      (r : AffineRestriction Q (discPoint D₁))
      (f₁ : AffineTorsor.Hom (discFunctionsMap w) r.torsor TK)
      (m : AffineTorsor.Hom (discFunctionsMap φ) r.torsor T₁'),
      (∀ a, gK.toAlgHom (f₁.toAlgHom a) = f₁'.toAlgHom (m.toAlgHom a)) ∧
      ∃ b : AffineTorsor.Hom (discFunctionsMap c) T r.torsor,
        ∀ a, m.toAlgHom (b.toAlgHom a) = ρc.toAlgHom (g.toAlgHom a) := by
  obtain ⟨Q, r, hr⟩ := exists_torsor_eq (T.baseChange (discFunctionsMap c))
  refine ⟨Q, r, ?_⟩
  rw [hr]
  obtain ⟨f₁, hf₁, -⟩ := (T.baseChangeHom (discFunctionsMap c)).existsUnique_extend
    (χ := discFunctionsMap w) (χ' := discFunctionsMap v)
    (fun b => (discFunctionsMap_comp c w v hv b).symm) f
  obtain ⟨m, hm, -⟩ := (T.baseChangeHom (discFunctionsMap c)).existsUnique_extend
    (χ := discFunctionsMap φ) (χ' := (discFunctionsMap c').comp (discFunctionsMap φ₀))
    (fun b => (discFunctionsMap_comp φ₀ c' (φ₀ ≫ c') rfl b).trans
      (discFunctionsMap_comp c φ (φ₀ ≫ c') hc.symm b).symm) (ρc.comp g fun _ => rfl)
  refine ⟨f₁, m, fun a => ?_, T.baseChangeHom _, fun a => DFunLike.congr_fun hm a⟩
  have hχ : ∀ b, ((discFunctionsMap φK).comp (discFunctionsMap w)) b =
      discFunctionsMap w' (discFunctionsMap φ b) := fun b =>
    (discFunctionsMap_comp w φK (w ≫ φK) rfl b).trans
      (discFunctionsMap_comp φ w' (w ≫ φK) hw.symm b).symm
  have := AffineTorsor.Hom.extend_unique (T.baseChangeHom (discFunctionsMap c))
    (e := gK.comp f₁ (χ := (discFunctionsMap φK).comp (discFunctionsMap w)) fun _ => rfl)
    (e' := f₁'.comp m hχ)
    (AlgHom.ext fun t =>
      ((congrArg gK.toAlgHom (DFunLike.congr_fun hf₁ t)).trans ((hg t).trans (hf' _).symm)).trans
        (congrArg f₁'.toAlgHom (DFunLike.congr_fun hm t)).symm)
  exact DFunLike.congr_fun (congrArg AffineTorsor.Hom.toAlgHom this) a

section Family

variable (A : ChainPoint.{u, w} X (hopfGroup k H)) (hH : (colour A.operation).isHecke = true)
  {R : CommAlgCat.{u} k} (φ : R ⟶ A.algebra) (x : Label A.operation → (testScheme R ⟶ X))
  (hx : IsClusterDisjoint X (colour A.operation) x) (hy : ∀ l, A.points l = testHom φ ≫ x l)
  (RA : ∀ (U : InputSet A.operation) (P : Set (Label A.operation)),
    AffineRestriction (A.torsor (fullNode hH U P)) (discPoint ((fullNode hH U P).disc A.points)))
  (f' : ∀ U P, AffineTorsor.Hom (discFunctionsMap (toAll hH A.disjoint U P))
    (RA U P).torsor (RA (noInputs _) Set.univ).torsor)
  (hf' : ∀ U P, Describes (f' U P) (A.restrict (fullNode_le_univ hH U P)).hom)

omit [Algebra.FinitePresentation k H] in
include hf' in
/-- The restrictions of a chain between nodes around all labels. -/
theorem exists_restrict_homs (U U' : InputSet A.operation) (P P' : Set (Label A.operation))
    (h : fullNode hH U P ≤ fullNode hH U' P') :
    ∃ ρh : AffineTorsor.Hom (discFunctionsMap (ChainNode.discHom A.disjoint h)) (RA U P).torsor
        (RA U' P').torsor,
      Describes ρh (A.restrict h).hom ∧
        ∀ a, (f' U' P').toAlgHom (ρh.toAlgHom a) = (f' U P).toAlgHom a := by
  obtain ⟨ρh, hρ⟩ := exists_describes (RA U P) (RA U' P') (A.restrict h)
  have h₁ := hρ.comp (hf' U' P') (h₀ := toAll hH A.disjoint U P)
    fun b => (discFunctionsMap_comp (ChainNode.discHom A.disjoint h) (toAll hH A.disjoint U' P')
      (toAll hH A.disjoint U P) (Category.id_comp _) b).symm
  rw [A.restrict_trans] at h₁
  exact ⟨ρh, hρ, fun a =>
    DFunLike.congr_fun (congrArg AffineTorsor.Hom.toAlgHom (h₁.unique (hf' U P))) a⟩

variable {T : ∀ U : InputSet A.operation, AffineTorsor k H (discFunctions ((fullNode hH U ∅).disc x))}
  {TK : AffineTorsor k H (discFunctions ((fullNode hH (noInputs _) Set.univ).disc x))}
  (f : ∀ U, AffineTorsor.Hom (discFunctionsMap (toAll hH hx U ∅)) (T U) TK)
  (g : ∀ U, AffineTorsor.Hom (discFunctionsMap (changeDisc φ hy (fullNode hH U ∅))) (T U)
    (RA U ∅).torsor)
  (gK : AffineTorsor.Hom
    (discFunctionsMap (changeDisc φ hy (fullNode hH (noInputs _) Set.univ))) TK
    (RA (noInputs _) Set.univ).torsor)
  (hg : ∀ U a, gK.toAlgHom ((f U).toAlgHom a) = (f' U ∅).toAlgHom ((g U).toAlgHom a))

include hf' hg in
/-- The bundle at a node around all labels over the subalgebra. -/
theorem exists_node_bundle (U : InputSet A.operation) (P : Set (Label A.operation)) :
    ∃ (Q : SchemeTorsor (hopfGroup k H)
        (testScheme (PuncturedDiscData.functionsFunctor.obj ((fullNode hH U P).disc x))))
      (r : AffineRestriction Q (discPoint ((fullNode hH U P).disc x)))
      (f₁ : AffineTorsor.Hom (discFunctionsMap (toAll hH hx U P)) r.torsor TK)
      (m : AffineTorsor.Hom (discFunctionsMap (changeDisc φ hy (fullNode hH U P))) r.torsor
        (RA U P).torsor)
      (ρc : AffineTorsor.Hom (discFunctionsMap (ofNone hH A.disjoint U P)) (RA U ∅).torsor
        (RA U P).torsor)
      (b : AffineTorsor.Hom (discFunctionsMap (ofNone hH hx U P)) (T U) r.torsor),
      (∀ a, gK.toAlgHom (f₁.toAlgHom a) = (f' U P).toAlgHom (m.toAlgHom a)) ∧
        (∀ a, (f' U P).toAlgHom (ρc.toAlgHom a) = (f' U ∅).toAlgHom a) ∧
        ∀ a, m.toAlgHom (b.toAlgHom a) = ρc.toAlgHom ((g U).toAlgHom a) := by
  obtain ⟨ρh, -, hρh⟩ := exists_restrict_homs A hH RA f' hf' U U ∅ P
    (fullNode_le_of_subset hH U (Set.empty_subset P))
  obtain ⟨Q, r, f₁, m, hm, b, hb⟩ := exists_fullNode_torsor (changeDisc φ hy (fullNode hH U ∅))
    (changeDisc φ hy (fullNode hH U P))
    (changeDisc φ hy (fullNode hH (noInputs _) Set.univ))
    (ofNone hH hx U P) (ofNone hH A.disjoint U P) (toAll hH hx U P) (toAll hH A.disjoint U P)
    (toAll hH hx U ∅) (toAll hH A.disjoint U ∅) (Category.id_comp _)
    ((Category.comp_id φ).trans (Category.id_comp φ).symm)
    ((Category.id_comp φ).trans (Category.comp_id φ).symm)
    (g U) ρh (f' U P) (f U) (f' U ∅) gK hρh (hg U)
  exact ⟨Q, r, f₁, m, ρh, b, hm, hρh, hb⟩

end Family

omit [Algebra.FinitePresentation k H] in
/-- A section of the affine torsor gives one of the torsor on the disc. -/
theorem point_proj_of_section {D : PuncturedDiscData X}
    {Q : SchemeTorsor (hopfGroup k H) (testScheme (PuncturedDiscData.functionsFunctor.obj D))}
    {q : AffineRestriction Q (discPoint D)} (τ : q.torsor.A →ₐ[k] discFunctions D)
    (hτ : ∀ c, τ (algebraMap (discFunctions D) q.torsor.A c) = c) :
    (algHomEquivSpec τ ≫ q.point) ≫ Q.proj = 𝟙 _ := by
  have h : algHomEquivSpec τ ≫
      algHomEquivSpec (IsScalarTower.toAlgHom k (discFunctions D) q.torsor.A) = 𝟙 _ :=
    (algHomEquivSpec_comp τ _).symm.trans ((congrArg algHomEquivSpec (AlgHom.ext hτ :
      τ.comp (IsScalarTower.toAlgHom k (discFunctions D) q.torsor.A) = AlgHom.id k _)).trans
        algHomEquivSpec_id)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) q.point_proj).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ discPoint D) h).trans ?_)
  exact Category.id_comp _

variable [IsAlgClosed k]

/-- **A chain comes from a subalgebra to which its bundles around all labels without punctures
descend**, with the trivialisations of these that descend. -/
theorem exists_chainPoint_frames_of_family (A : ChainPoint.{u, w} X (hopfGroup k H))
    (hH : (colour A.operation).isHecke = true) {R : CommAlgCat.{u} k} (φ : R ⟶ A.algebra)
    (x : Label A.operation → (testScheme R ⟶ X))
    (hx : IsClusterDisjoint X (colour A.operation) x) (hy : ∀ l, A.points l = testHom φ ≫ x l)
    (hpull : ∀ (U : InputSet A.operation) (P : Set (Label A.operation)) κ,
      discFunctionsMap (changeDisc φ hy (fullNode hH (noInputs _) Set.univ)) κ ∈
          (discFunctionsMap (toAll hH A.disjoint U P)).range →
        κ ∈ (discFunctionsMap (toAll hH hx U P)).range)
    (RA : ∀ (U : InputSet A.operation) (P : Set (Label A.operation)),
      AffineRestriction (A.torsor (fullNode hH U P)) (discPoint ((fullNode hH U P).disc A.points)))
    (f' : ∀ U P, AffineTorsor.Hom (discFunctionsMap (toAll hH A.disjoint U P))
      (RA U P).torsor (RA (noInputs _) Set.univ).torsor)
    (hf' : ∀ U P, Describes (f' U P) (A.restrict (fullNode_le_univ hH U P)).hom)
    {T : ∀ U : InputSet A.operation,
      AffineTorsor k H (discFunctions ((fullNode hH U ∅).disc x))}
    {TK : AffineTorsor k H (discFunctions ((fullNode hH (noInputs _) Set.univ).disc x))}
    (f : ∀ U, AffineTorsor.Hom (discFunctionsMap (toAll hH hx U ∅)) (T U) TK)
    (g : ∀ U, AffineTorsor.Hom (discFunctionsMap (changeDisc φ hy (fullNode hH U ∅))) (T U)
      (RA U ∅).torsor)
    (gK : AffineTorsor.Hom
      (discFunctionsMap (changeDisc φ hy (fullNode hH (noInputs _) Set.univ))) TK
      (RA (noInputs _) Set.univ).torsor)
    (hg : ∀ U a, gK.toAlgHom ((f U).toAlgHom a) = (f' U ∅).toAlgHom ((g U).toAlgHom a)) :
    ∃ (C : ChainPoint.{u, w} X (hopfGroup k H)) (F : ChainPoint.Hom C A)
      (hop : C.operation = A.operation) (hal : C.algebra = R),
      F.operation = eqToHom hop ∧ F.map = eqToHom hal ≫ φ ∧
      ∀ (U : InputSet A.operation)
        (σ' : (RA U ∅).torsor.A →ₐ[k] discFunctions ((fullNode hH U ∅).disc A.points))
        (σ : (T U).A →ₐ[k] discFunctions ((fullNode hH U ∅).disc x)),
        (∀ c, σ' (algebraMap (discFunctions ((fullNode hH U ∅).disc A.points))
          (RA U ∅).torsor.A c) = c) →
        (∀ c, σ (algebraMap (discFunctions ((fullNode hH U ∅).disc x)) (T U).A c) = c) →
        (∀ a, σ' ((g U).toAlgHom a) =
          discFunctionsMap (changeDisc φ hy (fullNode hH U ∅)) (σ a)) →
        FrameDescends F (fullNode hH U ∅) (algHomEquivSpec σ' ≫ (RA U ∅).point) := by
  choose t r fS m ρc b hm hρc hb using exists_node_bundle A hH φ x hx hy RA f' hf' f g gK hg
  choose ρh hρ hρf using exists_restrict_homs A hH RA f' hf'
  choose u huf hum using fun (U U' : InputSet A.operation) (P P' : Set (Label A.operation))
      (h : fullNode hH U P ≤ fullNode hH U' P') =>
    exists_hom_of_changes (ψ := discFunctionsMap (ChainNode.discHom hx h))
      (φ₁ := discFunctionsMap (changeDisc φ hy (fullNode hH U P)))
      (φ₂ := discFunctionsMap (changeDisc φ hy (fullNode hH U' P')))
      (φK := discFunctionsMap (changeDisc φ hy (fullNode hH (noInputs _) Set.univ)))
      (ψ' := discFunctionsMap (ChainNode.discHom A.disjoint h))
      (w₁ := discFunctionsMap (toAll hH hx U P)) (w₂ := discFunctionsMap (toAll hH hx U' P'))
      (w₁' := discFunctionsMap (toAll hH A.disjoint U P))
      (w₂' := discFunctionsMap (toAll hH A.disjoint U' P'))
      (injective_toAll hH hx U' P') (injective_toAll hH A.disjoint U' P')
      (fun b => (discFunctionsMap_comp (ChainNode.discHom hx h) (toAll hH hx U' P')
        (toAll hH hx U P) (Category.id_comp _) b).symm)
      (fun b => (discFunctionsMap_comp (toAll hH hx U' P')
          (changeDisc φ hy (fullNode hH (noInputs _) Set.univ))
          (toAll hH hx U' P' ≫ changeDisc φ hy (fullNode hH (noInputs _) Set.univ)) rfl b).trans
        (discFunctionsMap_comp (changeDisc φ hy (fullNode hH U' P')) (toAll hH A.disjoint U' P')
          _ ((Category.comp_id φ).trans (Category.id_comp φ).symm) b).symm)
      (hpull U' P') (fS U P) (fS U' P') (f' U P) (f' U' P') (m U P) (m U' P') gK
      (ρh U U' P P' h) (hm U P) (hm U' P') (hρf U U' P P' h)
  choose e he using fun (U : InputSet A.operation) (P : Set (Label A.operation)) =>
    exists_described (m U P)
  choose rS hrS using fun (U U' : InputSet A.operation) (P P' : Set (Label A.operation))
      (h : fullNode hH U P ≤ fullNode hH U' P') =>
    exists_described (u U U' P P' h)
  refine (exists_chainPoint_of_fullNodes A hH φ x hx hy t rS (fun U P => ?_) ?_ e ?_).elim
    fun C ⟨F, hop, hal, h₁, h₂, hF⟩ => ⟨C, F, hop, hal, h₁, h₂, fun U σ' σ hσ' hσ hσσ => ?_⟩
  · refine (hrS U U P P le_rfl).eq_id (AlgHom.ext fun a => ?_)
    exact (fS U P).injective_of_injective (injective_toAll hH hx U P) (huf U U P P le_rfl a)
  · intro U U' U'' P P' P'' h h'
    refine ((hrS U U' P P' h).comp (hrS U' U'' P' P'' h')
      (h₀ := ChainNode.discHom hx (h.trans h'))
      fun b => (discFunctionsMap_comp (ChainNode.discHom hx h) (ChainNode.discHom hx h')
        _ (Category.id_comp _) b).symm).hom_eq
        (hrS U U'' P P'' (h.trans h')) (AlgHom.ext fun a => ?_)
    refine (fS U'' P'').injective_of_injective (injective_toAll hH hx U'' P'') ?_
    show (fS U'' P'').toAlgHom ((u U' U'' P' P'' h').toAlgHom ((u U U' P P' h).toAlgHom a)) = _
    rw [huf, huf, huf]
  · intro U U' P P' h
    have hχ : ∀ b, discFunctionsMap (changeDisc φ hy (fullNode hH U P) ≫
        ChainNode.discHom A.disjoint h) b = discFunctionsMap (changeDisc φ hy (fullNode hH U' P'))
          (discFunctionsMap (ChainNode.discHom hx h) b) := fun b =>
      (discFunctionsMap_comp (ChainNode.discHom hx h) (changeDisc φ hy (fullNode hH U' P'))
        _ ((Category.id_comp φ).trans (Category.comp_id φ).symm) b).symm
    refine ((he U P).comp (hρ U U' P P' h) fun b =>
      (discFunctionsMap_comp (changeDisc φ hy (fullNode hH U P)) (ChainNode.discHom A.disjoint h)
        _ rfl b).symm).hom_eq ((hrS U U' P P' h).comp (he U' P') hχ) (AlgHom.ext fun a => ?_)
    exact (hum U U' P P' h a).symm
  have hρ₀ : ∀ a, (ρc U ∅).toAlgHom a = a := fun a =>
    (f' U ∅).injective_of_injective (injective_toAll hH A.disjoint U ∅) (hρc U ∅ a)
  obtain ⟨σ₁, ⟨hσ₁, hσb⟩, -⟩ := (b U ∅).existsUnique_algHom
    ((discFunctionsMap (ofNone hH hx U ∅)).comp σ)
    (AlgHom.id k _) fun c => congrArg (discFunctionsMap (ofNone hH hx U ∅)) (hσ c)
  have key : σ'.comp (m U ∅).toAlgHom =
      (discFunctionsMap (changeDisc φ hy (fullNode hH U ∅))).comp σ₁ := by
    refine (b U ∅).algHom_ext (fun z => ?_) fun c => ?_
    · show σ' ((m U ∅).toAlgHom ((b U ∅).toAlgHom z)) =
        discFunctionsMap (changeDisc φ hy (fullNode hH U ∅)) (σ₁ ((b U ∅).toAlgHom z))
      rw [hb, hρ₀, hσσ, show σ₁ ((b U ∅).toAlgHom z) = _ from DFunLike.congr_fun hσ₁ z]
      exact discFunctionsMap_comp (ofNone hH hx U ∅) (changeDisc φ hy (fullNode hH U ∅)) _
        (Category.id_comp _) (σ z) |>.symm
    · exact ((congrArg σ' ((m U ∅).map_algebraMap c)).trans (hσ' _)).trans
        (congrArg (discFunctionsMap (changeDisc φ hy (fullNode hH U ∅)))
          (DFunLike.congr_fun hσb c)).symm
  refine hF (fullNode hH U ∅) _ (algHomEquivSpec σ₁ ≫ (r U ∅).point) (point_proj_of_section _ hσ')
    (point_proj_of_section _ (DFunLike.congr_fun hσb)) ?_
  refine ((congrArg (_ ≫ ·) ((congrArg (· ≫ (e U ∅).hom)
      (A.restrict_refl (fullNode hH U ∅))).trans (Category.id_comp _))).trans ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (he U ∅).symm).trans ?_)
  refine (Category.assoc _ _ _).symm.trans (Eq.trans (congrArg (· ≫ (r U ∅).point) ?_)
      (Category.assoc _ _ _))
  refine (algHomEquivSpec_comp σ' (m U ∅).toAlgHom).symm.trans
    ((congrArg algHomEquivSpec key).trans ((algHomEquivSpec_comp _ σ₁).trans ?_))
  exact congrArg (fun q => functionsTestHom X q ≫ algHomEquivSpec σ₁)
    (PuncturedDiscData.Hom.ext (Category.comp_id φ).symm)

/-- **A chain comes from a subalgebra to which its bundles around all labels without punctures
descend.** -/
theorem exists_chainPoint_of_family (A : ChainPoint.{u, w} X (hopfGroup k H))
    (hH : (colour A.operation).isHecke = true) {R : CommAlgCat.{u} k} (φ : R ⟶ A.algebra)
    (x : Label A.operation → (testScheme R ⟶ X))
    (hx : IsClusterDisjoint X (colour A.operation) x) (hy : ∀ l, A.points l = testHom φ ≫ x l)
    (hpull : ∀ (U : InputSet A.operation) (P : Set (Label A.operation)) κ,
      discFunctionsMap (changeDisc φ hy (fullNode hH (noInputs _) Set.univ)) κ ∈
          (discFunctionsMap (toAll hH A.disjoint U P)).range →
        κ ∈ (discFunctionsMap (toAll hH hx U P)).range)
    (RA : ∀ (U : InputSet A.operation) (P : Set (Label A.operation)),
      AffineRestriction (A.torsor (fullNode hH U P)) (discPoint ((fullNode hH U P).disc A.points)))
    (f' : ∀ U P, AffineTorsor.Hom (discFunctionsMap (toAll hH A.disjoint U P))
      (RA U P).torsor (RA (noInputs _) Set.univ).torsor)
    (hf' : ∀ U P, Describes (f' U P) (A.restrict (fullNode_le_univ hH U P)).hom)
    {T : ∀ U : InputSet A.operation,
      AffineTorsor k H (discFunctions ((fullNode hH U ∅).disc x))}
    {TK : AffineTorsor k H (discFunctions ((fullNode hH (noInputs _) Set.univ).disc x))}
    (f : ∀ U, AffineTorsor.Hom (discFunctionsMap (toAll hH hx U ∅)) (T U) TK)
    (g : ∀ U, AffineTorsor.Hom (discFunctionsMap (changeDisc φ hy (fullNode hH U ∅))) (T U)
      (RA U ∅).torsor)
    (gK : AffineTorsor.Hom
      (discFunctionsMap (changeDisc φ hy (fullNode hH (noInputs _) Set.univ))) TK
      (RA (noInputs _) Set.univ).torsor)
    (hg : ∀ U a, gK.toAlgHom ((f U).toAlgHom a) = (f' U ∅).toAlgHom ((g U).toAlgHom a)) :
    ∃ (C : ChainPoint.{u, w} X (hopfGroup k H)) (F : ChainPoint.Hom C A)
      (hop : C.operation = A.operation) (hal : C.algebra = R),
      F.operation = eqToHom hop ∧ F.map = eqToHom hal ≫ φ := by
  obtain ⟨C, F, hop, hal, h₁, h₂, -⟩ :=
    exists_chainPoint_frames_of_family A hH φ x hx hy hpull RA f' hf' f g gK hg
  exact ⟨C, F, hop, hal, h₁, h₂⟩

end LanglandsTheory.PointsDescend
