import Canon.LanglandsStatement.SatakeFunctor.RootedChainPoint

/-!
# Morphisms of chains carry agreeing pairs to agreeing pairs

Over a run of a part lies a run of the whole whose labels are exactly the images of those of the
part's.  So the sections off the points of the whole map to those of the part, and a pair of
sections of the whole with one restriction off the points maps to such a pair.

## Main results

* `LanglandsSpectral.labels_eq_image`, `LanglandsSpectral.testHom_comp_mem_points`
* `LanglandsSpectral.push_mem_agreeing`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement
open LanglandsStatement.FactorisationOperation LanglandsStatement.ChainPoint

namespace LanglandsSpectral

variable {ρ ρ' : FactorisationOperation.{w}} {f : ρ ⟶ ρ'} {D : RootSet ρ} {D' : RootSet ρ'}

/-- The labels of a run of the whole over one of a part are the images of those of the part's. -/
theorem labels_eq_image (h : RootSet.IsComap f D D') : D.labels = labelMap f '' D'.labels := by
  refine Set.Subset.antisymm ?_ h.image_labels_subset
  rintro j ⟨a, ha, hj⟩
  rw [h] at ha
  obtain ⟨-, a', ha', haf, hag⟩ := ha
  obtain ⟨i, hi, rfl⟩ := exists_reaches haf hag hj
  exact ⟨i, ⟨a', ha', hi⟩, rfl⟩

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {A B : ChainPoint.{u, w} X (hopfGroup k H)} (g : ChainPoint.Hom A B)
  {L : Set (Label A.operation)} {L' : Set (Label B.operation)}

omit [Algebra.FiniteType k H] in
/-- Each point around the labels over some labels of the part goes to one around these. -/
theorem testHom_comp_mem_points (hL : L = labelMap g.operation '' L')
    (p : testScheme A.algebra ⟶ X) (hp : p ∈ (A.discOn L).points) :
    testHom g.map ≫ p ∈ (B.discOn L').points := by
  obtain ⟨_, hj, rfl⟩ := (ChainNode.mem_pointsAt _).1 hp
  obtain ⟨i, hi, rfl⟩ := hL ▸ hj
  exact (ChainNode.mem_pointsAt _).2 ⟨i, hi, g.points_eq i⟩

variable {m m' : ChainNode A.operation} {n n' : ChainNode B.operation}

omit [Algebra.FiniteType k H] in
/-- A node off the points goes to the lifted node off the points. -/
theorem offPoints_le_lift (hL : L = labelMap g.operation '' L')
    (ha : m'.around L ≤ (n'.around L').lift g.operation) :
    m'.offPoints L ≤ (n'.offPoints L').lift g.operation :=
  ⟨ha.1, fun j hj _ => show j ∈ labelMap g.operation '' L' from hL ▸ hj,
    fun a h j hr hn => (ha.2.2 a h j hr hn).elim fun _ hi => hi.1.elim⟩

/-- **Agreeing pairs go to agreeing pairs.** -/
theorem push_mem_agreeing (hL : L = labelMap g.operation '' L') {h : ChainNode.AgreesOff m m' L}
    {h' : ChainNode.AgreesOff n n' L'} (hb : m.around L ≤ (n.around L').lift g.operation)
    (ha : m'.around L ≤ (n'.around L').lift g.operation)
    {p : A.SectionsOn L m × A.SectionsOn L m'} (hp : p ∈ A.agreeing h) :
    (pushSections g hb p.1, pushSections g ha p.2) ∈ B.agreeing h' := by
  have h'' := offPoints_le_lift g hL ha
  let fA := ChainNode.discHom A.disjoint (m'.around_le_offPoints L)
  let fB := ChainNode.discHom B.disjoint (n'.around_le_offPoints L')
  let q : (m'.offPoints L).disc A.points ⟶ (n'.offPoints L').disc B.points :=
    ChainNode.discHom A.disjoint h'' ≫ liftDiscHom g.operation g.map g.points_eq (n'.offPoints L')
  let d : A.discOn L ⟶ (n'.offPoints L').disc B.points := fA ≫ q
  let eq' : SchemeTorsor.MapOver (functionsTestHom X q) (B.torsor (n'.offPoints L'))
      (A.torsor (m'.offPoints L)) :=
    (g.torsor (n'.offPoints L')).compOver (A.restrict h'') (functionsTestHom_comp _ _ _ rfl)
  let eA : SchemeTorsor.MapOver (functionsTestHom X fA) (A.torsor (m'.offPoints L))
      (A.torsor (m.around L)) := A.restrict h.around_le
  let eA' : SchemeTorsor.MapOver (functionsTestHom X fA) (A.torsor (m'.offPoints L))
      (A.torsor (m'.around L)) := A.restrict (m'.around_le_offPoints L)
  let e₁ : SchemeTorsor.MapOver (functionsTestHom X d) (B.torsor (n'.offPoints L'))
      (A.torsor (m.around L)) := eq'.compOver eA (functionsTestHom_comp _ _ _ rfl)
  let e₂ : SchemeTorsor.MapOver (functionsTestHom X d) (B.torsor (n'.offPoints L'))
      (A.torsor (m'.around L)) := eq'.compOver eA' (functionsTestHom_comp _ _ _ rfl)
  show DiscSections.pullback fB (B.restrict h'.around_le)
      (DiscSections.pullback (pushDiscHom g hb.1) (pushTorsor g hb) p.1) =
    DiscSections.pullback fB (B.restrict (n'.around_le_offPoints L'))
      (DiscSections.pullback (pushDiscHom g ha.1) (pushTorsor g ha) p.2)
  refine ((DiscSections.pullback_pullback (h := d) (pushTorsor g hb) (B.restrict h'.around_le)
    e₁ ?_ p.1).trans ?_).trans (DiscSections.pullback_pullback (h := d) (pushTorsor g ha)
      (B.restrict (n'.around_le_offPoints L')) e₂ ?_ p.2).symm
  rotate_left
  · exact (DiscSections.pullback_pullback eA eq' e₁ rfl p.1).symm.trans
      ((congrArg (DiscSections.pullback q eq') hp).trans
        (DiscSections.pullback_pullback eA' eq' e₂ rfl p.2))
  · show (B.restrict _).hom ≫ (g.torsor _).hom ≫ (A.restrict ha).hom =
      ((g.torsor _).hom ≫ (A.restrict h'').hom) ≫ (A.restrict _).hom
    rw [← Category.assoc, g.naturality, Category.assoc, A.restrict_trans, Category.assoc,
      A.restrict_trans]
  · show (B.restrict _).hom ≫ (g.torsor _).hom ≫ (A.restrict hb).hom =
      ((g.torsor _).hom ≫ (A.restrict h'').hom) ≫ (A.restrict _).hom
    rw [← Category.assoc, g.naturality, Category.assoc, A.restrict_trans, Category.assoc,
      A.restrict_trans]

end LanglandsSpectral
