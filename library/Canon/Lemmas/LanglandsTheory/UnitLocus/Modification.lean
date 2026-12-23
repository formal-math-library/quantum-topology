import Canon.LanglandsStatement.SatakeFunctor.ChainSections
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Algebra
import Canon.Lemmas.LanglandsTheory.UnitLocus.Extension
import Canon.Lemmas.LanglandsTheory.UnitLocus.PolarPart
import Canon.Lemmas.LanglandsSpectral.HK.RunPush.DiscQuotientChange

/-!
# Extending a section across the points is a closed condition

A section of the bundle of a chain at a node around some points is, off the points, a section of
that at any node agreeing there.  Whether this extends to the points is decided, for every
morphism of chains, by finitely many parameters: the polar parts of generators of the functions
on the second bundle.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Proposition 1.2.6 and Theorem 3.1.3.

## Main definitions

* `LanglandsTheory.UnitLocus.SectionExtends`: the section extends.

## Main results

* `LanglandsTheory.UnitLocus.exists_finset_sectionExtends`: the parameters that decide it.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
  FactorisationOperation
open BeilinsonDrinfeldGrassmannian (IsBandIdeal)
open scoped TensorProduct

namespace LanglandsTheory.UnitLocus

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))}

section Proper

variable [IsProper X.hom] {A B : ChainPoint.{u, w} X (hopfGroup k H)}

/-- The map of discs of a morphism of chains at nodes one over the other. -/
def nodeDiscHom (f : ChainPoint.Hom A B) {n : ChainNode A.operation} {n' : ChainNode B.operation}
    (h : n ≤ n'.lift f.operation) : n.disc A.points ⟶ n'.disc B.points where
  map := f.map
  exists_eq q hq := by
    have := (ChainNode.discHom A.disjoint h ≫
      ChainPoint.liftDiscHom f.operation f.map f.points_eq n').exists_eq q hq
    rwa [show (ChainNode.discHom A.disjoint h ≫
      ChainPoint.liftDiscHom f.operation f.map f.points_eq n').map = f.map from
        Category.id_comp _] at this
  mem_punctured p hp := by
    have := (ChainNode.discHom A.disjoint h ≫
      ChainPoint.liftDiscHom f.operation f.map f.points_eq n').mem_punctured p hp
    rwa [show (ChainNode.discHom A.disjoint h ≫
      ChainPoint.liftDiscHom f.operation f.map f.points_eq n').map = f.map from
        Category.id_comp _] at this

/-- The map of bundles of a morphism of chains at nodes one over the other. -/
def nodePush (f : ChainPoint.Hom A B) {n : ChainNode A.operation} {n' : ChainNode B.operation}
    (h : n ≤ n'.lift f.operation) :
    SchemeTorsor.MapOver (functionsTestHom X (nodeDiscHom f h)) (B.torsor n') (A.torsor n) :=
  (f.torsor n').compOver (A.restrict h)
    (ChainPoint.functionsTestHom_comp (ChainNode.discHom A.disjoint h)
      (ChainPoint.liftDiscHom f.operation f.map f.points_eq n') (nodeDiscHom f h)
      (Category.id_comp _))

omit [Algebra.FiniteType k H] in
/-- The maps of bundles commute with restriction. -/
theorem restrict_nodePush (f : ChainPoint.Hom A B) {n m : ChainNode A.operation}
    {n' m' : ChainNode B.operation} (h : n ≤ m) (h' : n' ≤ m') (hn : n ≤ n'.lift f.operation)
    (hm : m ≤ m'.lift f.operation) :
    (B.restrict h').hom ≫ (nodePush f hn).hom = (nodePush f hm).hom ≫ (A.restrict h).hom := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (f.naturality h')).trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  exact congrArg (_ ≫ ·) ((A.restrict_trans hn (ChainNode.lift_monotone f.operation h')).trans
    (A.restrict_trans h hm).symm)

/-- The section `σ` at the node `n₀`, restricted to the node `m`, is the restriction of a section
at the node `n₁`. -/
def SectionExtends (A : ChainPoint.{u, w} X (hopfGroup k H)) {n₀ n₁ m : ChainNode A.operation}
    (h₀ : n₀ ≤ m) (h₁ : n₁ ≤ m)
    (σ : testScheme (PuncturedDiscData.functionsFunctor.obj (n₀.disc A.points)) ⟶
      (A.torsor n₀).tot) : Prop :=
  ∃ (s : testScheme (PuncturedDiscData.functionsFunctor.obj (n₁.disc A.points)) ⟶
      (A.torsor n₁).tot)
    (F : testScheme (PuncturedDiscData.functionsFunctor.obj (m.disc A.points)) ⟶ (A.torsor m).tot),
    s ≫ (A.torsor n₁).proj = 𝟙 _ ∧
      (F ≫ (A.torsor m).proj = 𝟙 _ ∧ F ≫ (A.restrict h₀).hom =
        functionsTestHom X (ChainNode.discHom A.disjoint h₀) ≫ σ) ∧
      F ≫ (A.restrict h₁).hom = functionsTestHom X (ChainNode.discHom A.disjoint h₁) ≫ s

omit [Algebra.FiniteType k H] in
/-- Around unpunctured labels nothing is punctured. -/
theorem punctured_disc_eq_empty {n : ChainNode A.operation} (h : n.punctured = ∅) :
    (n.disc A.points).punctured = ∅ :=
  Finset.eq_empty_of_forall_notMem fun q hq => by
    obtain ⟨i, hi, -⟩ := (ChainNode.mem_pointsAt _).1 hq
    rw [h] at hi
    exact hi

end Proper

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]
  {A B : ChainPoint.{u, w} X (hopfGroup k H)}

omit [Algebra.FiniteType k H] in
/-- The ideal of the graphs is a band ideal for any disc with the same points, all punctured. -/
theorem isBandIdeal_of_punctured (D : PuncturedDiscData X) (hD : D.punctured = ∅)
    (pts pct : Finset (testScheme D.algebra ⟶ X)) (hsub : pct ⊆ pts) (hp : pts = D.points)
    (hq : pct = D.points) (f : D ⟶ ⟨D.algebra, pts, pct, hsub⟩) (hf : f.map = 𝟙 D.algebra) :
    letI := (PuncturedDiscData.functionsFunctor.map f).hom.toRingHom.toAlgebra
    IsBandIdeal D.algebra
      (PuncturedDiscData.functionsFunctor.obj ⟨D.algebra, pts, pct, hsub⟩ : Type u)
      (LanglandsSpectral.graphsFunctionsIdeal D) := by
  subst hp hq
  exact LanglandsSpectral.isBandIdeal_graphs hD f hf

omit [Algebra.FiniteType k H] in
variable (A) in
/-- The band ideal of the points of two nodes around the same labels, unpunctured and all
punctured. -/
theorem isBandIdeal_node {n m : ChainNode A.operation} (h : n ≤ m) (hn : n.punctured = ∅)
    (hs : m.support = n.support) (hp : m.punctured = n.support) :
    letI : Algebra A.algebra (PuncturedDiscData.functionsFunctor.obj (n.disc A.points)) :=
      DiscSections.baseAlgebra (n.disc A.points)
    letI := (PuncturedDiscData.functionsFunctor.map
      (ChainNode.discHom A.disjoint h)).hom.toRingHom.toAlgebra
    IsBandIdeal A.algebra (PuncturedDiscData.functionsFunctor.obj (m.disc A.points) : Type u)
      (LanglandsSpectral.graphsFunctionsIdeal (n.disc A.points)) :=
  isBandIdeal_of_punctured (n.disc A.points) (punctured_disc_eq_empty hn) _ _ _
    (congrArg (ChainNode.pointsAt A.points) hs) (congrArg (ChainNode.pointsAt A.points) hp)
    (ChainNode.discHom A.disjoint h) rfl

omit [Algebra.FiniteType k H] in
/-- **Extending a section across the points is cut out by finitely many parameters**: they vanish
after a morphism of chains exactly when the image of the section extends. -/
theorem exists_finset_sectionExtends (A : ChainPoint.{u, w} X (hopfGroup k H))
    {n₀ n₁ m : ChainNode A.operation} (h₀ : n₀ ≤ m) (h₁ : n₁ ≤ m)
    (hn₁ : n₁.punctured = ∅) (hs : m.support = n₁.support) (hp : m.punctured = n₁.support)
    (σ : testScheme (PuncturedDiscData.functionsFunctor.obj (n₀.disc A.points)) ⟶
      (A.torsor n₀).tot) (hσ : σ ≫ (A.torsor n₀).proj = 𝟙 _) :
    ∃ T : Finset A.algebra, ∀ (B : ChainPoint.{u, w} X (hopfGroup k H)) (f : ChainPoint.Hom A B)
      {n₀' n₁' m' : ChainNode B.operation} (h₀' : n₀' ≤ m') (h₁' : n₁' ≤ m')
      (hl₀ : n₀ ≤ n₀'.lift f.operation) (_ : n₁ ≤ n₁'.lift f.operation)
      (_ : m ≤ m'.lift f.operation) (_ : n₁'.punctured = ∅) (_ : m'.support = n₁'.support)
      (_ : m'.punctured = n₁'.support)
      (_ : n₁.support ⊆ labelMap f.operation '' n₁'.support)
      (σ' : testScheme (PuncturedDiscData.functionsFunctor.obj (n₀'.disc B.points)) ⟶
        (B.torsor n₀').tot),
      σ' ≫ (B.torsor n₀').proj = 𝟙 _ →
      σ' ≫ (nodePush f hl₀).hom = functionsTestHom X (nodeDiscHom f hl₀) ≫ σ →
        (SectionExtends B h₀' h₁' σ' ↔ ∀ r ∈ T, f.map.hom r = 0) := by
  let Φ := PuncturedDiscData.functionsFunctor (X := X)
  let j₀ := ChainNode.discHom A.disjoint h₀
  let j₁ := ChainNode.discHom A.disjoint h₁
  let F := (A.restrict h₀).isPullback.lift (functionsTestHom X j₀ ≫ σ) (𝟙 _)
    (by rw [Category.assoc, hσ, Category.comp_id, Category.id_comp])
  have hF₁ : F ≫ (A.torsor m).proj = 𝟙 _ := IsPullback.lift_snd _ _ _ _
  have hF₀ : F ≫ (A.restrict h₀).hom = functionsTestHom X j₀ ≫ σ := IsPullback.lift_fst _ _ _ _
  have hg : (F ≫ (A.restrict h₁).hom) ≫ (A.torsor n₁).proj = testHom (Φ.map j₁) := by
    rw [Category.assoc, (A.restrict h₁).isPullback.w, ← Category.assoc, hF₁, Category.id_comp]
  have : IsAffineHom (hopfGroup k H).hom := inferInstanceAs (IsAffineHom (Spec.map _))
  have := SchemeTorsor.isAffineHom_proj (A.torsor n₁)
  have := (A.torsor n₁).locallyOfFinitePresentation
  obtain ⟨t, ht⟩ := exists_extension_coordinates (A.torsor n₁).proj (Φ.map j₁)
    (F ≫ (A.restrict h₁).hom) hg
  let _ : Algebra A.algebra (Φ.obj (n₁.disc A.points)) :=
    DiscSections.baseAlgebra (n₁.disc A.points)
  let _ := (Φ.map j₁).hom.toRingHom.toAlgebra
  obtain ⟨T, hT⟩ := exists_finset_mem_range_iff (isBandIdeal_node A h₁ hn₁ hs hp) t
  refine ⟨T, fun B f {n₀' n₁' m'} h₀' h₁' hl₀ hl₁ hlm hn₁' hs' hp' hsub σ' hσ' hcompat => ?_⟩
  let φ := nodeDiscHom f hl₁
  let ψ := nodeDiscHom f hlm
  let j' := ChainNode.discHom B.disjoint h₁'
  have hsq₁ : j₁ ≫ ψ = φ ≫ j' :=
    PuncturedDiscData.Hom.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
  have hsq₀ : j₀ ≫ ψ = nodeDiscHom f hl₀ ≫ ChainNode.discHom B.disjoint h₀' :=
    PuncturedDiscData.Hom.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
  have hsq : Φ.map j₁ ≫ Φ.map ψ = Φ.map φ ≫ Φ.map j' := by
    rw [← Φ.map_comp, ← Φ.map_comp, hsq₁]
  let _ := (Φ.map j').hom.toRingHom.toAlgebra
  let _ : Algebra B.algebra (Φ.obj (n₁'.disc B.points)) :=
    DiscSections.baseAlgebra (n₁'.disc B.points)
  have hinj : Function.Injective (Φ.map j').hom :=
    (isBandIdeal_node B h₁' hn₁' hs' hp').injective
  let _ := f.map.hom.toRingHom.toAlgebra
  let _ := (Φ.map φ).hom.toRingHom.toAlgebra
  have hcov : ∀ p ∈ (n₁.disc A.points).points,
      testHom φ.map ≫ p ∈ (n₁'.disc B.points).points := fun p hp₀ => by
    obtain ⟨i, hi, rfl⟩ := (ChainNode.mem_pointsAt _).1 hp₀
    obtain ⟨l, hl, rfl⟩ := hsub hi
    exact (ChainNode.mem_pointsAt _).2 ⟨l, hl, f.points_eq l⟩
  have hθ : ∀ e : ℕ, ∃ θ : B.algebra ⊗[A.algebra]
      ((Φ.obj (n₁.disc A.points) : Type u) ⧸
        LanglandsSpectral.graphsFunctionsIdeal (n₁.disc A.points) ^ e) →+
      (Φ.obj (n₁'.disc B.points) : Type u) ⧸
        (LanglandsSpectral.graphsFunctionsIdeal (n₁.disc A.points)).map
          (algebraMap (Φ.obj (n₁.disc A.points) : Type u) (Φ.obj (n₁'.disc B.points))) ^ e,
      Function.Injective θ ∧ ∀ s, θ (1 ⊗ₜ Ideal.Quotient.mk _ s) =
        Ideal.Quotient.mk _ (algebraMap _ _ s) := fun e => by
    obtain ⟨θ, hθ, hθmk⟩ := LanglandsSpectral.exists_quotient_change_functions φ
      (punctured_disc_eq_empty hn₁) (punctured_disc_eq_empty hn₁') hcov e
    refine ⟨θ, hθ.1, fun s => (hθmk 1 s).trans (congrArg _ ?_)⟩
    rw [map_one, one_mul]
    rfl
  refine Iff.trans ?_ ((ht _ _ (Φ.map φ) (Φ.map ψ) (Φ.map j') hsq hinj).trans
    (hT B.algebra (Φ.obj (n₁'.disc B.points)) (Φ.obj (m'.disc B.points)) (Φ.map ψ).hom.toRingHom
      hinj (fun s => DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom hsq) s) hθ))
  -- the section off the points of `B` is the image of that of `A`
  have key : ∀ F' : testScheme (Φ.obj (m'.disc B.points)) ⟶ (B.torsor m').tot,
      F' ≫ (B.torsor m').proj = 𝟙 _ →
      F' ≫ (B.restrict h₀').hom = functionsTestHom X (ChainNode.discHom B.disjoint h₀') ≫ σ' →
        F' ≫ (nodePush f hlm).hom = testHom (Φ.map ψ) ≫ F := fun F' e₁ e₀ => by
    apply (A.restrict h₀).isPullback.hom_ext
    · rw [Category.assoc, ← restrict_nodePush f h₀ h₀' hl₀ hlm, ← Category.assoc, e₀,
        Category.assoc, hcompat, Category.assoc, hF₀, ← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ σ) ?_
      rw [← PuncturedDiscData.testHom_comp, ← PuncturedDiscData.testHom_comp, ← Φ.map_comp,
        ← Φ.map_comp, hsq₀]
    · rw [Category.assoc, (nodePush f hlm).isPullback.w, ← Category.assoc, e₁, Category.id_comp,
        Category.assoc, hF₁, Category.comp_id]
  constructor
  · rintro ⟨s', F', hs₁, ⟨hF'₁, hF'₀⟩, hs'F⟩
    refine ⟨s' ≫ (nodePush f hl₁).hom, ?_, ?_⟩
    · rw [Category.assoc, (nodePush f hl₁).isPullback.w, ← Category.assoc, hs₁, Category.id_comp]
    · rw [← Category.assoc, show testHom (Φ.map j') ≫ s' = F' ≫ (B.restrict h₁').hom from
        hs'F.symm, Category.assoc, restrict_nodePush f h₁ h₁' hl₁ hlm, ← Category.assoc,
        key F' hF'₁ hF'₀, Category.assoc]
  · rintro ⟨s, hs₁, hsg⟩
    let F' := (B.restrict h₀').isPullback.lift
      (functionsTestHom X (ChainNode.discHom B.disjoint h₀') ≫ σ') (𝟙 _)
      (by rw [Category.assoc, hσ', Category.comp_id, Category.id_comp])
    have hF'₁ : F' ≫ (B.torsor m').proj = 𝟙 _ := IsPullback.lift_snd _ _ _ _
    have hF'₀ : F' ≫ (B.restrict h₀').hom =
        functionsTestHom X (ChainNode.discHom B.disjoint h₀') ≫ σ' := IsPullback.lift_fst _ _ _ _
    let s' := (nodePush f hl₁).isPullback.lift s (𝟙 _) (by rw [hs₁, Category.id_comp])
    have hs' : s' ≫ (nodePush f hl₁).hom = s := IsPullback.lift_fst _ _ _ _
    have hs'₁ : s' ≫ (B.torsor n₁').proj = 𝟙 _ := IsPullback.lift_snd _ _ _ _
    refine ⟨s', F', hs'₁, ⟨hF'₁, hF'₀⟩, ?_⟩
    apply (nodePush f hl₁).isPullback.hom_ext
    · rw [Category.assoc, restrict_nodePush f h₁ h₁' hl₁ hlm, ← Category.assoc,
        key F' hF'₁ hF'₀, Category.assoc, Category.assoc, hs']
      exact hsg.symm
    · rw [Category.assoc, (B.restrict h₁').isPullback.w, ← Category.assoc, hF'₁,
        Category.id_comp, Category.assoc, hs'₁, Category.comp_id]

end LanglandsTheory.UnitLocus
