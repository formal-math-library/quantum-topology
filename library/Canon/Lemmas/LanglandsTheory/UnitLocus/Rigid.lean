import Canon.Lemmas.LanglandsTheory.ChainMoves.Basic
import Canon.Lemmas.LanglandsTheory.UnitLocus.Connected

/-!
# Morphisms into a point with sections have one map of chains

A map of torsors is determined by its value on a section, and a value on the disc is fixed by its
restriction to the punctured disc.  So a morphism of points of the Grassmannian into one whose
second bundle has a section is determined on chains by its map of algebras.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 3.1.

## Main results

* `LanglandsTheory.UnitLocus.chainHom_eq_of_section`: two maps of chains agreeing on a section are
  equal.
* `LanglandsTheory.UnitLocus.chain_eq_of_section`: morphisms into a point with a section of its
  second bundle are rigid on chains.
* `LanglandsTheory.UnitLocus.chain_eq_of_map_eq`: so are those into the unit locus.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
  FactorisationOperation

namespace LanglandsTheory.UnitLocus

/-- Points of an affine scheme that agree after an injection of algebras are equal. -/
theorem eq_of_testHom_comp_eq_of_injective {k : Type u} [CommRing k]
    {T : Over (Spec (CommRingCat.of k))} [IsAffine T.left] {S K : CommAlgCat.{u} k} (j : S ⟶ K)
    (hj : Function.Injective j.hom) {s s' : testScheme S ⟶ T}
    (h : testHom j ≫ s = testHom j ≫ s') : s = s' := by
  obtain ⟨A, ⟨e⟩⟩ := exists_iso_testScheme T
  let F := algSpec.fullyFaithful (R := CommRingCat.of k)
  let a : A ⟶ S := (F.preimage (s ≫ e.hom)).unop
  let a' : A ⟶ S := (F.preimage (s' ≫ e.hom)).unop
  have ha : testHom a = s ≫ e.hom := F.map_preimage _
  have ha' : testHom a' = s' ≫ e.hom := F.map_preimage _
  have he : a ≫ j = a' ≫ j := congrArg Quiver.Hom.unop (F.map_injective (show testHom (a ≫ j) =
    testHom (a' ≫ j) by
      rw [PuncturedDiscData.testHom_comp, PuncturedDiscData.testHom_comp, ha, ha',
        ← Category.assoc, h, Category.assoc]) :)
  have : a = a' := CommAlgCat.hom_ext (AlgHom.ext fun x => hj
    (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom he) x))
  rw [← cancel_mono e.hom, ← ha, ← ha', this]

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

omit [Algebra.FiniteType k H] in
/-- **Maps of chains agreeing on a section are equal** when the bundle after the modification has a
section. -/
theorem chainHom_eq_of_section {A B : ChainPoint.{u, w} X (hopfGroup k H)}
    {N₀ N₁ N : ChainNode B.operation} (h₀ : N₀ ≤ N) (h₁ : N₁ ≤ N)
    (hcover : ∀ n, N₀ ≤ n ∨ N₁ ≤ n) (hn₁ : N₁.punctured = ∅) (hs : N.support = N₁.support)
    (hp : N.punctured = N₁.support)
    {σ : testScheme (PuncturedDiscData.functionsFunctor.obj (N₀.disc B.points)) ⟶
      (B.torsor N₀).tot}
    (hσ : σ ≫ (B.torsor N₀).proj = 𝟙 _)
    {s : testScheme (PuncturedDiscData.functionsFunctor.obj (N₁.disc B.points)) ⟶
      (B.torsor N₁).tot}
    (hs₁ : s ≫ (B.torsor N₁).proj = 𝟙 _)
    (f f' : ChainPoint.Hom A B) (hmap : f.map = f'.map) (hop : f.operation = f'.operation)
    (h : σ ≫ (f.torsor N₀).hom ≫
        (A.restrict (congrArg (ChainNode.lift · N₀) hop.symm).le).hom = σ ≫ (f'.torsor N₀).hom) :
    f = f' := by
  obtain ⟨o, g, hg, θ, hnat⟩ := f
  obtain ⟨o', g', hg', θ', hnat'⟩ := f'
  obtain rfl : g = g' := hmap
  obtain rfl : o = o' := hop
  refine ChainPoint.Hom.ext' rfl rfl fun n => ?_
  have e₀ : θ N₀ = θ' N₀ := mapOver_ext_of_section σ hσ (Eq.trans
    (congrArg (σ ≫ ·) ((Category.comp_id _).symm.trans (congrArg ((θ N₀).hom ≫ ·)
      (A.restrict_refl _).symm))) h)
  have eup : ∀ {m m' : ChainNode B.operation} (hm : m ≤ m'), θ m = θ' m → θ m' = θ' m' :=
    fun {m m'} hm e => (A.restrict (ChainNode.lift_monotone o hm)).hom_ext_of_comp
      (((hnat hm).symm).trans ((congrArg ((B.restrict hm).hom ≫ ·)
        (congrArg SchemeTorsor.MapOver.hom e)).trans (hnat' hm)))
  let _ : Algebra B.algebra (PuncturedDiscData.functionsFunctor.obj (N₁.disc B.points)) :=
    DiscSections.baseAlgebra (N₁.disc B.points)
  let _ := (PuncturedDiscData.functionsFunctor.map
    (ChainNode.discHom B.disjoint h₁)).hom.toRingHom.toAlgebra
  have eN : θ N = θ' N := eup h₀ e₀
  have : IsAffineHom (hopfGroup k H).hom := inferInstanceAs (IsAffineHom (Spec.map _))
  have := SchemeTorsor.isAffineHom_proj (A.torsor (N₁.lift o))
  have : IsAffine (A.torsor (N₁.lift o)).tot.left :=
    isAffine_of_isAffineHom (A.torsor (N₁.lift o)).proj.left
  have e₁ : θ N₁ = θ' N₁ := by
    refine mapOver_ext_of_section s hs₁ (eq_of_testHom_comp_eq_of_injective
      (PuncturedDiscData.functionsFunctor.map (ChainNode.discHom B.disjoint h₁))
      (isBandIdeal_node B h₁ hn₁ hs hp).injective ?_)
    have k : ∀ τ : (B.torsor N₁).tot ⟶ (A.torsor (N₁.lift o)).tot,
        testHom (PuncturedDiscData.functionsFunctor.map (ChainNode.discHom B.disjoint h₁)) ≫
          s ≫ τ = ChainMoves.sectionAt h₁ s hs₁ ≫ (B.restrict h₁).hom ≫ τ := fun τ => by
      rw [← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ τ) (ChainMoves.sectionAt_restrict h₁ s hs₁).symm
    rw [k, k, hnat h₁, hnat' h₁, eN]
  have en : θ n = θ' n := (hcover n).elim (fun hn => eup hn e₀) fun hn => eup hn e₁
  exact (congrArg ((θ n).hom ≫ ·) (A.restrict_refl _)).trans
    ((Category.comp_id _).trans (congrArg SchemeTorsor.MapOver.hom en))

/-- **Morphisms into a point with a section of its second bundle are rigid on chains**: two of them
with one map of algebras have one map of chains. -/
theorem chain_eq_of_section {n : ℕ} {A B : RootedGrassmannianPoint k H X n}
    {s : testScheme (PuncturedDiscData.functionsFunctor.obj (B.point.chain.discOn Set.univ)) ⟶
      (B.point.chain.torsor ((ChainPoint.endNode B.isHecke).around Set.univ)).tot}
    (hs : s ≫ (B.point.chain.torsor ((ChainPoint.endNode B.isHecke).around Set.univ)).proj = 𝟙 _)
    (φ φ' : A ⟶ B)
    (hmap : φ.hom.chain.map = φ'.hom.chain.map) : φ.hom.chain = φ'.hom.chain := by
  obtain ⟨⟨c, r, hr, hsq, hmul⟩, ho, hf⟩ := φ
  obtain ⟨⟨c', r', hr', hsq', hmul'⟩, ho', hf'⟩ := φ'
  obtain ⟨o, g, hg, θ, hnat⟩ := c
  obtain ⟨o', g', hg', θ', hnat'⟩ := c'
  obtain rfl : g = g' := hmap
  obtain rfl : o = o' := ho.trans ho'.symm
  refine chainHom_eq_of_section (startNode_le_offPoints B)
    ((ChainPoint.endNode B.isHecke).around_le_offPoints Set.univ) (startNode_or_endNode_le B)
    rfl rfl rfl B.frame_proj hs _ _ rfl rfl ?_
  obtain ⟨e₀, -, -⟩ :=
    lift_nodes_of_eqToHom (f := o) (A.operation_eq.trans B.operation_eq.symm) ho A.isHecke B.isHecke
  simp only [show (A.point.chain.restrict (congrArg
    (ChainNode.lift · ((ChainPoint.startNode B.isHecke).around Set.univ)) (Eq.refl o)).le).hom = 𝟙 _
      from A.point.chain.restrict_refl _, Category.comp_id]
  have h := congrArg (· ≫ (A.point.chain.restrict e₀.le).hom) (hf.trans hf'.symm)
  dsimp only [RootedGrassmannianPoint.startMap, ChainPoint.pushTorsor,
    SchemeTorsor.MapOver.compOver] at h
  simp only [Category.assoc, A.point.chain.restrict_trans] at h
  rwa [show (A.point.chain.restrict _).hom = 𝟙 _ from A.point.chain.restrict_refl _,
    Category.comp_id, Category.comp_id] at h

/-- **Morphisms of points into the unit locus are rigid on chains.** -/
theorem chain_eq_of_map_eq {n : ℕ} {A B : RootedGrassmannianPoint k H X n}
    (hB : IsTrivialModification B) (φ φ' : A ⟶ B)
    (hmap : φ.hom.chain.map = φ'.hom.chain.map) : φ.hom.chain = φ'.hom.chain :=
  have ⟨_, _, hs, _⟩ := hB
  chain_eq_of_section hs φ φ' hmap

end LanglandsTheory.UnitLocus

end
