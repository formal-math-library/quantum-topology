import Canon.Lemmas.LanglandsTheory.PointsDescend.NodeHoms
import Canon.Lemmas.LanglandsTheory.UnitLocus.IsomExtension
import Canon.Lemmas.LanglandsTheory.UnitLocus.Modification

/-!
# Agreeing across the points is a closed condition

The bundles of a chain on discs at two unpunctured nodes around the same labels are identified
where all these are punctured.  Whether this extends to the points is decided, for every morphism
of chains, by finitely many parameters, also without a section of either bundle: the polar parts
of the coordinates of one bundle in the other.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Proposition 1.2.6 and Theorem 3.1.3.

## Main definitions

* `LanglandsTheory.UnitLocus.NodesAgree`: the identification extends.

## Main results

* `LanglandsTheory.UnitLocus.exists_finset_nodesAgree`: the parameters that decide it.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
  FactorisationOperation HopfAlgebra
open AlgebraicGeometry.SchemeTorsor
open LanglandsTheory.PointsDescend (discPoint discFunctionsMap exists_describes exists_described)
open scoped TensorProduct

namespace LanglandsTheory.UnitLocus

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))}

/-- The bundles at two nodes agree: their identification at a node to which both restrict extends
to a map of the first to the second over their discs. -/
def NodesAgree [IsProper X.hom] (A : ChainPoint.{u, w} X (hopfGroup k H))
    {n₀ n₁ m : ChainNode A.operation} (h₀ : n₀ ≤ m) (h₁ : n₁ ≤ m)
    (d : n₁.disc A.points ⟶ n₀.disc A.points) : Prop :=
  ∃ t : MapOver (functionsTestHom X d) (A.torsor n₀) (A.torsor n₁),
    (A.restrict h₀).hom ≫ t.hom = (A.restrict h₁).hom

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] [Algebra.FiniteType k H]

/-- **Agreement is cut out by finitely many parameters**: they vanish after a morphism of chains
exactly when the bundles at the nodes under the given ones agree. -/
theorem exists_finset_nodesAgree (A : ChainPoint.{u, w} X (hopfGroup k H))
    {n₀ n₁ m : ChainNode A.operation} (h₀ : n₀ ≤ m) (h₁ : n₁ ≤ m) (hn₀ : n₀.punctured = ∅)
    (hs : m.support = n₀.support) (hp : m.punctured = n₀.support) :
    ∃ T : Finset A.algebra, ∀ (B : ChainPoint.{u, w} X (hopfGroup k H)) (f : ChainPoint.Hom A B)
      {n₀' n₁' m' : ChainNode B.operation} (h₀' : n₀' ≤ m') (h₁' : n₁' ≤ m')
      (d' : n₁'.disc B.points ⟶ n₀'.disc B.points) (_ : d'.map = 𝟙 _)
      (_ : n₀ ≤ n₀'.lift f.operation) (_ : n₁ ≤ n₁'.lift f.operation)
      (_ : m ≤ m'.lift f.operation) (_ : n₀'.punctured = ∅) (_ : m'.support = n₀'.support)
      (_ : m'.punctured = n₀'.support) (_ : n₀.support ⊆ labelMap f.operation '' n₀'.support),
      NodesAgree B h₀' h₁' d' ↔ ∀ r ∈ T, f.map.hom r = 0 := by
  let Φ := PuncturedDiscData.functionsFunctor (X := X)
  let j₀ := ChainNode.discHom A.disjoint h₀
  let j₁ := ChainNode.discHom A.disjoint h₁
  obtain ⟨r₀⟩ := exists_affineRestriction (A.torsor n₀) (discPoint (n₀.disc A.points))
  obtain ⟨r₁⟩ := exists_affineRestriction (A.torsor n₁) (discPoint (n₁.disc A.points))
  obtain ⟨rm⟩ := exists_affineRestriction (A.torsor m) (discPoint (m.disc A.points))
  obtain ⟨a₀, ha₀⟩ := exists_describes r₀ rm (f := j₀) (A.restrict h₀)
  obtain ⟨a₁, ha₁⟩ := exists_describes r₁ rm (f := j₁) (A.restrict h₁)
  obtain ⟨t, ht⟩ := a₀.exists_finset_range_subset_iff a₁
  let _ : Algebra A.algebra (Φ.obj (n₀.disc A.points)) :=
    DiscSections.baseAlgebra (n₀.disc A.points)
  let _ := (Φ.map j₀).hom.toRingHom.toAlgebra
  obtain ⟨T, hT⟩ := exists_finset_mem_range_iff (isBandIdeal_node A h₀ hn₀ hs hp) t
  refine ⟨T, fun B f {n₀' n₁' m'} h₀' h₁' d' hd' hl₀ hl₁ hlm hn₀' hs' hp' hsub => ?_⟩
  let φ₀ := nodeDiscHom f hl₀
  let φ₁ := nodeDiscHom f hl₁
  let ψ := nodeDiscHom f hlm
  let j₀' := ChainNode.discHom B.disjoint h₀'
  let j₁' := ChainNode.discHom B.disjoint h₁'
  have hsq₀ : j₀ ≫ ψ = φ₀ ≫ j₀' :=
    PuncturedDiscData.Hom.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
  have hsq₁ : j₁ ≫ ψ = φ₁ ≫ j₁' :=
    PuncturedDiscData.Hom.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
  have hd : d' ≫ j₀' = j₁' := by
    refine PuncturedDiscData.Hom.ext ?_
    show d'.map ≫ 𝟙 _ = 𝟙 _
    rw [hd', Category.comp_id]
  have hmap : ∀ {D D' D'' : PuncturedDiscData X} (p : D ⟶ D') (q : D' ⟶ D'') (b),
      discFunctionsMap (p ≫ q) b = discFunctionsMap q (discFunctionsMap p b) := fun p q b =>
    DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (Φ.map_comp p q)) b
  obtain ⟨r₀'⟩ := exists_affineRestriction (B.torsor n₀') (discPoint (n₀'.disc B.points))
  obtain ⟨r₁'⟩ := exists_affineRestriction (B.torsor n₁') (discPoint (n₁'.disc B.points))
  obtain ⟨rm'⟩ := exists_affineRestriction (B.torsor m') (discPoint (m'.disc B.points))
  obtain ⟨b₀, hb₀⟩ := exists_describes r₀' rm' (f := j₀') (B.restrict h₀')
  obtain ⟨b₁, hb₁⟩ := exists_describes r₁' rm' (f := j₁') (B.restrict h₁')
  obtain ⟨g₀, hg₀⟩ := exists_describes r₀ r₀' (f := φ₀) (nodePush f hl₀)
  obtain ⟨g₁, hg₁⟩ := exists_describes r₁ r₁' (f := φ₁) (nodePush f hl₁)
  obtain ⟨gK, hgK⟩ := exists_describes rm rm' (f := ψ) (nodePush f hlm)
  have hf₀ : ∀ a, gK.toAlgHom (a₀.toAlgHom a) = b₀.toAlgHom (g₀.toAlgHom a) := by
    have e₁ := ha₀.comp hgK (h₀ := j₀ ≫ ψ) (hmap _ _)
    have e₂ := hg₀.comp hb₀ (h₀ := j₀ ≫ ψ) (fun b => by rw [hsq₀, hmap])
    rw [restrict_nodePush f h₀ h₀' hl₀ hlm] at e₂
    exact DFunLike.congr_fun (congrArg AffineTorsor.Hom.toAlgHom (e₁.unique e₂))
  have hf₁ : ∀ a, gK.toAlgHom (a₁.toAlgHom a) = b₁.toAlgHom (g₁.toAlgHom a) := by
    have e₁ := ha₁.comp hgK (h₀ := j₁ ≫ ψ) (hmap _ _)
    have e₂ := hg₁.comp hb₁ (h₀ := j₁ ≫ ψ) (fun b => by rw [hsq₁, hmap])
    rw [restrict_nodePush f h₁ h₁' hl₁ hlm] at e₂
    exact DFunLike.congr_fun (congrArg AffineTorsor.Hom.toAlgHom (e₁.unique e₂))
  let _ := (Φ.map j₀').hom.toRingHom.toAlgebra
  let _ : Algebra B.algebra (Φ.obj (n₀'.disc B.points)) :=
    DiscSections.baseAlgebra (n₀'.disc B.points)
  have hinj : Function.Injective (discFunctionsMap j₀') :=
    (isBandIdeal_node B h₀' hn₀' hs' hp').injective
  have hχ : ∀ c, discFunctionsMap j₁' c ∈ (discFunctionsMap j₀').range := fun c =>
    ⟨discFunctionsMap d' c, (hmap d' j₀' c).symm.trans (by rw [hd])⟩
  refine Iff.trans ?_ ((ht hinj hχ g₀ g₁ gK b₀ b₁ hf₀ hf₁).trans ?_)
  · constructor
    · rintro ⟨e, he⟩ a
      obtain ⟨v, hv⟩ := exists_describes r₁' r₀' (f := d') e
      have e₁ := hv.comp hb₀ (h₀ := j₁') (fun b => (congrArg (discFunctionsMap · b) hd).symm.trans
        (hmap d' j₀' b))
      rw [he] at e₁
      exact ⟨v.toAlgHom a,
        DFunLike.congr_fun (congrArg AffineTorsor.Hom.toAlgHom (e₁.unique hb₁)) a⟩
    · intro h
      obtain ⟨v, hv⟩ := b₀.exists_hom_of_mem_range (ψ := discFunctionsMap d') hinj b₁
        (fun b => (congrArg (discFunctionsMap · b) hd).symm.trans (hmap d' j₀' b)) h
      obtain ⟨e, he⟩ := exists_described (r := r₁') (r' := r₀') (f := d') v
      refine ⟨e, PointsDescend.Describes.hom_eq (he.comp hb₀ (h₀ := j₁')
        (fun b => (congrArg (discFunctionsMap · b) hd).symm.trans (hmap d' j₀' b))) hb₁ ?_⟩
      exact AlgHom.ext hv
  · let _ := f.map.hom.toRingHom.toAlgebra
    let _ := (Φ.map φ₀).hom.toRingHom.toAlgebra
    have hcov : ∀ p ∈ (n₀.disc A.points).points,
        testHom φ₀.map ≫ p ∈ (n₀'.disc B.points).points := fun p hp₀ => by
      obtain ⟨i, hi, rfl⟩ := (ChainNode.mem_pointsAt _).1 hp₀
      obtain ⟨l, hl, rfl⟩ := hsub hi
      exact (ChainNode.mem_pointsAt _).2 ⟨l, hl, f.points_eq l⟩
    have hθ : ∀ e : ℕ, ∃ θ : B.algebra ⊗[A.algebra]
        ((Φ.obj (n₀.disc A.points) : Type u) ⧸
          LanglandsSpectral.graphsFunctionsIdeal (n₀.disc A.points) ^ e) →+
        (Φ.obj (n₀'.disc B.points) : Type u) ⧸
          (LanglandsSpectral.graphsFunctionsIdeal (n₀.disc A.points)).map
            (algebraMap (Φ.obj (n₀.disc A.points) : Type u) (Φ.obj (n₀'.disc B.points))) ^ e,
        Function.Injective θ ∧ ∀ s, θ (1 ⊗ₜ Ideal.Quotient.mk _ s) =
          Ideal.Quotient.mk _ (algebraMap _ _ s) := fun e => by
      obtain ⟨θ, hθ, hθmk⟩ := LanglandsSpectral.exists_quotient_change_functions φ₀
        (punctured_disc_eq_empty hn₀) (punctured_disc_eq_empty hn₀') hcov e
      refine ⟨θ, hθ.1, fun s => (hθmk 1 s).trans (congrArg _ ?_)⟩
      rw [map_one, one_mul]
      rfl
    exact hT B.algebra (Φ.obj (n₀'.disc B.points)) (Φ.obj (m'.disc B.points))
      (Φ.map ψ).hom.toRingHom hinj
      (fun s => DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom
        (show Φ.map j₀ ≫ Φ.map ψ = Φ.map φ₀ ≫ Φ.map j₀' by
          rw [← Φ.map_comp, ← Φ.map_comp, hsq₀])) s) hθ

end LanglandsTheory.UnitLocus

end
