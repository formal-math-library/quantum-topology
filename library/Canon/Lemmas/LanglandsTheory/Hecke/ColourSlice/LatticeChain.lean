import Canon.Lemmas.LanglandsTheory.Hecke.ColourSlice.FrameLattice
import Canon.Lemmas.LanglandsStatement.ChainPointFixtures

/-!
# Chains on discs from families of lattices

A lattice at every cut in the torsor of the parameters, such that a power of the ideal of the labels
where two cuts differ moves the one into the other, is the family of lattices of a framed chain: the
lattices are those of torsors at the cuts, which agree off the labels where the cuts differ.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 3.1.

## Main definitions

* `LanglandsTheory.Hecke.IsCutFamily`: the lattices with the conditions.

## Main results

* `LanglandsTheory.Hecke.exists_cutBundles_of_lattices`
* `LanglandsTheory.Hecke.exists_frame_cutLattice_eq`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry HopfAlgebra ClassicalLanglands LanglandsStatement
  LanglandsSpectral
open AlgebraicGeometry.SchemeTorsor
open LanglandsTheory.PointsDescend
open FactorisationOperation (Label colour)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.Hecke

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {I : Type u} [Fintype I]

variable {b : FrameBase X H I} {ρ : FactorisationOperation.{w}} {R : CommAlgCat.{u} k}
  {y : Label ρ → (testScheme R ⟶ X)} (hH : (colour ρ).isHecke = true)
  (hx : IsClusterDisjoint X (colour ρ) y) {φ : b.disc.algebra ⟶ R} {σ : Label ρ → I}
  (hσ : Function.Surjective σ) (hy : ∀ j, y j = testHom φ ≫ b.tuple (σ j))
  {n : ℕ} {e : Fin n → Fin n → H}

/-- A lattice in the torsor of the parameters at every cut, moved into each other by powers of the
ideals of the labels where the cuts differ. -/
def IsCutFamily (L : InputSet ρ →
    Submodule (discRing (b.tupleAt φ)) (DiskRows n b.affine φ.hom))
    (σ : Label ρ → I) (hH : (colour ρ).isHecke = true) (e : Fin n → Fin n → H) : Prop :=
  (∀ U, IsDiskLattice b.affine e (L U)) ∧
    ∀ U U', ∃ N, (b.puncturesIdeal
      (σ '' changedLabels (fullNode hH U ∅) (fullNode hH U' ∅))).map
        (toDisc (x := b.tuple) φ.hom) ^ N • L U' ≤ L U

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- A composite of maps of torsors with given restrictions. -/
theorem exists_compOver_eq {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
    {Y Y' Y'' : Over (Spec (CommRingCat.of k))} {P : SchemeTorsor G Y} {Q : SchemeTorsor G Y'}
    {S : SchemeTorsor G Y''} {Z : Over (Spec (CommRingCat.of k))} (s : Z ⟶ S.tot) {g : Y'' ⟶ Y'}
    {f : Y' ⟶ Y} (a : MapOver g S Q) (r : MapOver f Q P) {f' : Y'' ⟶ Y} (w : g ≫ f = f')
    {t : Z ⟶ Q.tot} (h : s ≫ a.hom = t) {v : Z ⟶ P.tot} (hr : t ≫ r.hom = v) :
    ∃ m : MapOver f' S P, s ≫ m.hom = v :=
  ⟨a.compOver r w,
    (Category.assoc s a.hom r.hom).symm.trans ((congrArg (· ≫ r.hom) h).trans hr)⟩

omit [IsAlgClosed k] in
/-- Agreement off some labels is agreement off more. -/
theorem restricts_of_subset (T : CutBundles H ρ y) {c m : ChainNode ρ} {K J : Set (Label ρ)}
    (hK : K ⊆ J) {h' : aroundAll c ∅ ≤ aroundAll m K} (h : aroundAll c ∅ ≤ aroundAll m J)
    (hr : T.Restricts hx h') : T.Restricts hx h := by
  obtain ⟨r, hr⟩ := hr
  exact exists_compOver_eq (T.topMap hx m J).hom (T.morePunctured hx m hK) r
    (ChainPoint.functionsTestHom_comp (ChainNode.discHom hx h')
      (ChainNode.discHom hx (aroundAll_mono m hK)) (ChainNode.discHom hx h) (Category.id_comp _))
    (T.topMap_morePunctured hx m hK) hr

include hx hσ hy in
/-- **Bundles at the cuts with a family of lattices agree off the labels where cuts differ.** -/
theorem restricts_of_isTorsorLattice (hc : FDComod.IsComatrix (k := k) e)
    (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ e p.1 p.2) = ⊤)
    {L : InputSet ρ → Submodule (discRing (b.tupleAt φ)) (DiskRows n b.affine φ.hom)}
    (hL : IsCutFamily L σ hH e) (T : CutBundles H ρ y)
    (t : MapOver (functionsTestHom X (b.toDiscAt φ σ hy (topNode hH))) T.top b.bundle)
    (hT : ∀ c : ChainNode ρ, IsTorsorLattice b.restriction
      ((FrameBase.isCutDisc hH hσ hy (nodeInputs c)).frameBase_chart
        (b.toDiscAt φ σ hy (topNode hH)) rfl) t e (T.toBundle c)
      (FrameBase.isCutDisc hH hσ hy (nodeInputs c)).chart (L (nodeInputs c)))
    (c m : ChainNode ρ) (J : Set (Label ρ)) (h : aroundAll c ∅ ≤ aroundAll m J) :
    T.Restricts hx h := by
  let K := changedLabels (fullNode hH (nodeInputs m) ∅) (fullNode hH (nodeInputs c) ∅)
  have hK : K ⊆ J := fun j ⟨a, ha, hj⟩ =>
    h.2.2 a (fun h' => ha h'.symm) j hj ⟨j, Set.mem_univ j, (colour ρ).cluster.refl j⟩
  obtain ⟨N, hN⟩ := hL.2 (nodeInputs m) (nodeInputs c)
  obtain ⟨r, hr⟩ := FrameBase.exists_partial_map (FrameBase.isCutDisc hH hσ hy (nodeInputs m))
    (hfK := rfl) (p := ChainNode.pointsAt y K)
    (hp := ((aroundAll m K).disc y).punctured_subset)
    (v := ChainNode.discHom hx (aroundAll_mono m (Set.empty_subset K)))
    (w := toTopDisc y m K)
    (FrameBase.mem_pointsAt_iff hy K) (T.fromAround hx m K) (T.topMap hx m K)
    (T.topMap_fromAround hx m K) rfl rfl hc htop (hT m) (hT c) hN
  have h' : aroundAll c ∅ ≤ aroundAll m K :=
    aroundAll_empty_le c fun i ⟨a, ha, hi⟩ => ⟨a, fun e => ha e.symm, hi⟩
  exact restricts_of_subset hx T (h' := h') hK h ⟨r, hr⟩

include hx hσ in
/-- **Lattices at the cuts are those of bundles at the cuts.** -/
theorem exists_cutBundles_of_lattices [Algebra.FiniteType k H]
    (hc : FDComod.IsComatrix (k := k) e)
    (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ e p.1 p.2) = ⊤)
    {L : InputSet ρ → Submodule (discRing (b.tupleAt φ)) (DiskRows n b.affine φ.hom)}
    (hL : IsCutFamily L σ hH e) :
    ∃ T : CutBundles H ρ y, ∃ t : MapOver (functionsTestHom X (b.toDiscAt φ σ hy (topNode hH)))
        T.top b.bundle,
      (∀ U, IsTorsorLattice b.restriction
        ((FrameBase.isCutDisc hH hσ hy U).frameBase_chart (b.toDiscAt φ σ hy (topNode hH)) rfl) t e
        (T.toBundle (fullNode hH U ∅)) (FrameBase.isCutDisc hH hσ hy U).chart (L U)) ∧
      ∀ (c m : ChainNode ρ) (J : Set (Label ρ)) (h : aroundAll c ∅ ≤ aroundAll m J),
        T.Restricts hx h := by
  let t : MapOver (functionsTestHom X (b.toDiscAt φ σ hy (topNode hH)))
      (b.bundle.pullback (functionsTestHom X (b.toDiscAt φ σ hy (topNode hH)))) b.bundle :=
    MapOver.ofPullback _ _
  have hU := fun U => exists_torsor_of_isDiskLattice (r₀ := b.restriction)
    (hδ := (FrameBase.isCutDisc hH hσ hy U).frameBase_chart
      (b.toDiscAt φ σ hy (topNode hH)) rfl)
    (e := t) (c := e) (j := (FrameBase.isCutDisc hH hσ hy U).chart)
    (ι := functionsTestHom X (toTopDisc y (fullNode hH U ∅) ∅))
    (discChart_map (D := (fullNode hH U ∅).disc y) (FrameBase.isCutDisc hH hσ hy U).nonpunctured
      (FrameBase.isCutDisc hH hσ hy U).mem (FrameBase.isCutDisc hH hσ hy U).covers _ rfl)
    (hL.1 U)
  choose Q q hQ using hU
  let T : CutBundles H ρ y :=
    { top := b.bundle.pullback (functionsTestHom X (b.toDiscAt φ σ hy (topNode hH)))
      bundle := fun c => Q (nodeInputs c)
      bundle_congr := fun {c c'} h => congr_arg_heq Q (show nodeInputs c = nodeInputs c' from
        Subtype.ext h)
      toBundle := fun c => q (nodeInputs c)
      toBundle_congr := fun {c c'} h => congr_arg_heq (fun U => (q U).hom)
        (show nodeInputs c = nodeInputs c' from Subtype.ext h) }
  exact ⟨T, t, fun U => hQ U, restricts_of_isTorsorLattice hH hx hσ hy hc htop hL T t
    fun c => hQ (nodeInputs c)⟩

omit [IsSmoothProjectiveCurve X.hom] [IsAlgClosed k] in
/-- The disc of the node with all labels punctured is the disc with all of them punctured. -/
abbrev topToDisc : (topNode hH).disc y ⟶ topDisc y :=
  toTopDisc y (topNode hH) Set.univ

include hH in
omit [IsAlgClosed k] in
/-- The map from the bundle off all labels to the node there is over that of the cut. -/
theorem comp_toAround_topNode (T : CutBundles H ρ y)
    (s : MapOver (functionsTestHom X (topToDisc (y := y) hH)) T.top
      (T.nodeTorsor hx (topNode hH)))
    (hs : s.hom ≫ (T.fromNode hx (topNode hH)).hom = (T.toBundle (topNode hH)).hom)
    (hle : aroundAll (topNode hH) Set.univ ≤ topNode hH) :
    s.hom ≫ (T.toAround hx hle).hom = (T.topMap hx (topNode hH) Set.univ).hom :=
  hom_comp_eq_of_comp (T.fromAround hx (topNode hH) Set.univ) s (T.toAround hx hle)
    (T.topMap hx (topNode hH) Set.univ)
    (ChainPoint.functionsTestHom_comp (ChainNode.discHom hx hle)
      (toTopDisc y (topNode hH) Set.univ) (toTopDisc y (topNode hH) Set.univ) (Category.id_comp _))
    ((congrArg (s.hom ≫ ·) (T.toAround_fromAround hx hle)).trans
      (hs.trans (T.topMap_fromAround hx (topNode hH) Set.univ).symm))

/-- Restriction to a cut from the node off all labels is the given map. -/
theorem comp_restrictMap_fromNode (T : CutBundles H ρ y)
    (hres : ∀ (c m : ChainNode ρ) (J : Set (Label ρ)) (h : aroundAll c ∅ ≤ aroundAll m J),
      T.Restricts hx h)
    (s : MapOver (functionsTestHom X (topToDisc (y := y) hH)) T.top
      (T.nodeTorsor hx (topNode hH)))
    (hs : s.hom ≫ (T.fromNode hx (topNode hH)).hom = (T.toBundle (topNode hH)).hom)
    (c : ChainNode ρ) (hc : c ≤ topNode hH)
    (h : aroundAll c ∅ ≤ aroundAll (topNode hH) Set.univ)
    (hle : aroundAll (topNode hH) Set.univ ≤ topNode hH) :
    s.hom ≫ (T.restrictMap hx hres hc).hom ≫ (T.fromNode hx c).hom = (T.toBundle c).hom := by
  obtain ⟨r, hr⟩ := hres c (topNode hH) Set.univ h
  have e₁ : T.restrictCut hx hres ((cut_le c).trans hc) = T.restrictCut hx hres (h.trans hle) :=
    rfl
  have e₂ := ((T.restrictMap_fromNode hx hres hc).trans (congrArg MapOver.hom e₁)).trans
    (T.restrictCut_eq hx hres h hle hr)
  exact (congrArg (s.hom ≫ ·) e₂).trans ((Category.assoc s.hom (T.toAround hx hle).hom r.hom).symm.trans
    ((congrArg (· ≫ r.hom) (comp_toAround_topNode hH hx T s hs hle)).trans hr))

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- A composite of maps of torsors after the inverse of another. -/
theorem compOver_eq_inverse_compOver {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
    {Y Y' Y'' Z : Over (Spec (CommRingCat.of k))} {P : SchemeTorsor G Y} {Q : SchemeTorsor G Y'}
    {S : SchemeTorsor G Y''} {R' : SchemeTorsor G Z} {g : Y'' ⟶ Y'} [IsIso g] (s : MapOver g S Q)
    {f₁ : Y' ⟶ Z} {f₂ : Z ⟶ Y} (a : MapOver f₁ Q R') (c : MapOver f₂ R' P) {f₃ : Y'' ⟶ Y}
    (d : MapOver f₃ S P) (h : s.hom ≫ a.hom ≫ c.hom = d.hom) {f' : Y' ⟶ Y}
    (w₁ : f₁ ≫ f₂ = f') (w₂ : inv g ≫ f₃ = f') :
    a.compOver c w₁ = s.inverse.compOver d w₂ := by
  refine MapOver.ext ?_
  show a.hom ≫ c.hom = s.inverse.hom ≫ d.hom
  rw [← h, ← Category.assoc s.inverse.hom, s.inverse_hom_comp, Category.id_comp]

/-- The maps to the bundle of a cut from the node off all labels agree. -/
theorem restrictMap_compOver_fromNode (T : CutBundles H ρ y)
    (hres : ∀ (c m : ChainNode ρ) (J : Set (Label ρ)) (h : aroundAll c ∅ ≤ aroundAll m J),
      T.Restricts hx h)
    (s : MapOver (functionsTestHom X (topToDisc (y := y) hH)) T.top
      (T.nodeTorsor hx (topNode hH)))
    [IsIso (functionsTestHom X (topToDisc (y := y) hH))]
    (hs : s.hom ≫ (T.fromNode hx (topNode hH)).hom = (T.toBundle (topNode hH)).hom)
    (U : InputSet ρ) {f' : testScheme (PuncturedDiscData.functionsFunctor.obj
      ((topNode hH).disc y)) ⟶ testScheme (PuncturedDiscData.functionsFunctor.obj
        ((aroundAll (fullNode hH U ∅) ∅).disc y))}
    (w₁ : functionsTestHom X (ChainNode.discHom hx (le_topNode hH (fullNode hH U ∅) ∅)) ≫
      functionsTestHom X (ChainNode.discHom hx (cut_le (fullNode hH U ∅))) = f')
    (w₂ : inv (functionsTestHom X (topToDisc (y := y) hH)) ≫
      functionsTestHom X (toTopDisc y (fullNode hH U ∅) ∅) = f') :
    (T.restrictMap (n := fullNode hH U ∅) hx hres (le_topNode hH (fullNode hH U ∅) ∅)).compOver
        (T.fromNode hx (fullNode hH U ∅)) w₁ =
      s.inverse.compOver (T.toBundle (fullNode hH U ∅)) w₂ :=
  compOver_eq_inverse_compOver s
    (T.restrictMap (n := fullNode hH U ∅) hx hres (le_topNode hH (fullNode hH U ∅) ∅))
    (T.fromNode hx (fullNode hH U ∅)) (T.toBundle (fullNode hH U ∅))
    (comp_restrictMap_fromNode hH hx T hres s hs (fullNode hH U ∅)
      (le_topNode hH (fullNode hH U ∅) ∅) (le_topNode hH (fullNode hH U ∅) ∅) (le_refl _)) w₁ w₂

/-- **The lattice at a cut read in a bundle identified with that at it.** -/
theorem cutLattice_eq_of_bundle (hc : FDComod.IsComatrix (k := k) e)
    {A : ChainPoint.{u, w} X (hopfGroup k H)} (f : Frame b A) (U : InputSet A.operation)
    {Q : SchemeTorsor (hopfGroup k H)
      (testScheme (PuncturedDiscData.functionsFunctor.obj ((fullNode f.isHecke U ∅).disc A.points)))}
    {P : SchemeTorsor (hopfGroup k H)
      (testScheme (PuncturedDiscData.functionsFunctor.obj ((topNode f.isHecke).disc A.points)))}
    {q : MapOver (functionsTestHom X
      (ChainNode.discHom A.disjoint (le_topNode f.isHecke (fullNode f.isHecke U ∅) ∅))) P Q}
    {e₀ : MapOver (functionsTestHom X (b.toDiscAt f.map f.label f.points_eq (topNode f.isHecke)))
      P b.bundle}
    {L : Submodule (discRing (b.tupleAt f.map)) (DiskRows n b.affine f.map.hom)}
    (hL : IsTorsorLattice b.restriction (f.topChart_comp U) e₀ e q (f.isCutDisc U).chart L)
    {r : MapOver (functionsTestHom X
      (ChainNode.discHom A.disjoint (le_topNode f.isHecke (fullNode f.isHecke U ∅) ∅)))
      (A.torsor (topNode f.isHecke)) (A.torsor (fullNode f.isHecke U ∅))}
    (hr : A.restrict (le_topNode f.isHecke (fullNode f.isHecke U ∅) ∅) = r)
    {y₁ : testScheme (PuncturedDiscData.functionsFunctor.obj
      ((fullNode f.isHecke U ∅).disc A.points)) ⟶ testScheme
        (PuncturedDiscData.functionsFunctor.obj ((fullNode f.isHecke U ∅).disc A.points))}
    (hy₁ : y₁ = 𝟙 _) (a : MapOver y₁ (A.torsor (fullNode f.isHecke U ∅)) Q)
    {yK : testScheme (PuncturedDiscData.functionsFunctor.obj
      ((topNode f.isHecke).disc A.points)) ⟶ testScheme
        (PuncturedDiscData.functionsFunctor.obj ((topNode f.isHecke).disc A.points))}
    (hyK : yK = 𝟙 _) (aK : MapOver yK (A.torsor (topNode f.isHecke)) P)
    (hK : aK.hom ≫ e₀.hom = f.top.hom)
    (hq : r.compOver a (f' := functionsTestHom X (ChainNode.discHom A.disjoint
        (le_topNode f.isHecke (fullNode f.isHecke U ∅) ∅))) (by rw [hy₁, Category.comp_id]) =
      aK.compOver q (by rw [hyK, Category.id_comp])) :
    f.cutLattice e U = L := by
  subst hr
  have hq := congrArg MapOver.hom hq
  have key := hL.push (g := AlgHom.id k A.algebra) (AlgHom.id_comp f.map.hom) (y := y₁) (yK := yK)
    hc (by rw [discHom_id, algHomEquivSpec_id, hy₁]
           exact (Category.id_comp _).trans (Category.comp_id _).symm)
    (by rw [puncturedHom_id, algHomEquivSpec_id, hyK]
        exact (Category.id_comp _).trans (Category.comp_id _).symm)
    a aK hK hq (f.isTorsorLattice_cutLattice e U)
  exact key.symm.trans (pushLattice_id rfl _ _)

include hx hσ in
/-- **A family of lattices at the cuts is that of a framed chain.** -/
theorem exists_frame_cutLattice_eq [Algebra.FiniteType k H]
    (hc : FDComod.IsComatrix (k := k) e)
    (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ e p.1 p.2) = ⊤)
    {L : InputSet ρ → Submodule (discRing (b.tupleAt φ)) (DiskRows n b.affine φ.hom)}
    (hL : IsCutFamily L σ hH e) :
    ∃ (T : CutBundles H ρ y) (hres : ∀ (c m : ChainNode ρ) (J : Set (Label ρ))
        (h : aroundAll c ∅ ≤ aroundAll m J), T.Restricts hx h)
      (t : MapOver (functionsTestHom X (b.toDiscAt φ σ hy (topNode hH)))
        ((T.toChain hx hres).torsor (topNode hH)) b.bundle),
      ∀ U, (⟨hH, φ, σ, hσ, hy, t⟩ : Frame b (T.toChain hx hres)).cutLattice e U = L U := by
  obtain ⟨T, t₀, hT, hres⟩ := exists_cutBundles_of_lattices hH hx hσ hy hc htop hL
  let s : MapOver (functionsTestHom X (topToDisc (y := y) hH)) T.top
      (T.nodeTorsor hx (topNode hH)) :=
    (T.fromNode hx (topNode hH)).lift (T.toBundle (topNode hH)) _
      (ChainPoint.functionsTestHom_comp _ _ _ (Category.id_comp _))
  have hid : functionsTestHom X (topToDisc (y := y) hH) = 𝟙 _ :=
    ChainPoint.Sanity.functionsTestHom_eq_id _ rfl
  have : IsIso (functionsTestHom X (topToDisc (y := y) hH)) :=
    hid ▸ inferInstanceAs (IsIso (𝟙 _))
  have hs : s.hom ≫ (T.fromNode hx (topNode hH)).hom = (T.toBundle (topNode hH)).hom :=
    MapOver.lift_hom_fst _ _ _ _
  have hinv : inv (functionsTestHom X (topToDisc (y := y) hH)) = 𝟙 _ :=
    IsIso.inv_eq_of_hom_inv_id ((Category.comp_id _).trans hid)
  let t : MapOver (functionsTestHom X (b.toDiscAt φ σ hy (topNode hH)))
      (T.nodeTorsor hx (topNode hH)) b.bundle := s.inverse.compOver t₀ (by
    rw [hinv]
    exact Category.id_comp _)
  refine ⟨T, hres, t, fun U => ?_⟩
  exact cutLattice_eq_of_bundle hc (⟨hH, φ, σ, hσ, hy, t⟩ : Frame b (T.toChain hx hres)) U
    (hT U) (r := T.restrictMap (n := fullNode hH U ∅) hx hres
      (le_topNode hH (fullNode hH U ∅) ∅)) rfl
    (ChainPoint.Sanity.functionsTestHom_eq_id _ rfl) (T.fromNode hx (fullNode hH U ∅)) hinv s.inverse rfl
    (restrictMap_compOver_fromNode hH hx T hres s hs U _ _)

end LanglandsTheory.Hecke
