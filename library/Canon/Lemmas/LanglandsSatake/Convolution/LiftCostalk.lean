import Canon.Lemmas.LanglandsSatake.Convolution.LiftExact
import Canon.Lemmas.LanglandsSatake.Exact.ConvolutionSatake
import Canon.Lemmas.LanglandsSatake.Convolution.LocalHomology
import Canon.Lemmas.LanglandsSatake.Exact.CostalkLocal
import Canon.Lemmas.LanglandsSatake.Exact.CostalkSupport
import Canon.Lemmas.LanglandsSatake.Exact.JetOrbitCostalk
import Canon.Lemmas.LanglandsSatake.Exact.LiftLocalGraph

/-!
# The costalks of the lift to graphs

On a chart round the graph of a loop the lift of a module is the direct image of its inverse image
along a map smooth of the dimension `d` of the jets.  So at the graph of a loop over `Gr^ν` the
costalk of the lift of a module invariant under the jets is in degrees at least `⟨2ρ, ν⟩ + d`.

## Main results

* `LanglandsSatake.isGE_costalk_graphLift`
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry Topology TopologicalSpace DerivedGeometry
  ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement DerivedCategory

open AlgebraicGeometry (LoopGroup JetAlgebra)

namespace LanglandsSatake

attribute [local instance] zariskiTopologyPoints MatrixRealisation.smooth_latticeAmbient

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

omit [IsAlgClosed k] in
/-- A bound on a costalk of a module becomes, along a map smooth of relative dimension `d`, one
higher by `d` on the inverse image. -/
theorem isGE_costalk_transferPullback (P : HolonomicPreservation.{w} k) {Y X : SmoothVariety k}
    (p : Y ⟶ X) (d : ℕ) [SmoothOfRelativeDimension d (toSchemeHom p)]
    {M : SheafOfModules.{u} (differentialOperatorSheaf X.obj)}
    (hM : haveI := X.property.1; IsHolonomicDModule M)
    (hN : haveI := Y.property.1;
      IsHolonomicDModule ((transferBimodule p.hom).sheafTensorOnSheaves.obj M))
    (z : point (k := k) ⟶ Y) {a : ℤ}
    (h : ((shriekPullback (z ≫ p).hom).obj ((singleFunctor _ 0).obj M)).IsGE a) :
    ((shriekPullback z.hom).obj
      ((singleFunctor _ 0).obj ((transferBimodule p.hom).sheafTensorOnSheaves.obj M))).IsGE
        (a + d) := by
  have := X.property.1
  have := Y.property.1
  let M' : Hol.{w} X := ⟨_, holonomicComplexes_single X.obj hM⟩
  let N' : Hol.{w} Y := ⟨_, holonomicComplexes_single Y.obj hN⟩
  obtain ⟨e⟩ := nonempty_shriekPullback_single_shift_iso p d M
  let e' : (P.holPull p).obj M' ≅ N'⟦(d : ℤ)⟧ := (holonomicComplexes _).fullyFaithfulι.preimageIso
    (e ≪≫ ((holonomicComplexes Y.obj).ι.commShiftIso (d : ℤ)).symm.app N')
  obtain ⟨c⟩ := P.nonempty_holPullComp z p
  let f : (P.holPull (z ≫ p)).obj M' ≅ ((P.holPull z).obj N')⟦(d : ℤ)⟧ :=
    (c.app M').symm ≪≫ (P.holPull z).mapIso e' ≪≫ ((P.holPull z).commShiftIso (d : ℤ)).app N'
  have h₁ : (((P.holPull z).obj N')⟦(d : ℤ)⟧).obj.IsGE a := isGE_obj_of_iso f h
  have h₂ : (((P.holPull z).obj N').obj⟦(d : ℤ)⟧).IsGE a :=
    haveI : DerivedCategory.TStructure.t.IsGE ((shiftFunctor _ (d : ℤ) ⋙
      (holonomicComplexes (point (k := k)).obj).ι).obj ((P.holPull z).obj N')) a := h₁
    DerivedCategory.TStructure.t.isGE_of_iso
      (((holonomicComplexes (point (k := k)).obj).ι.commShiftIso (d : ℤ)).app
        ((P.holPull z).obj N')) a
  exact DerivedCategory.TStructure.t.isGE_of_shift ((P.holPull z).obj N').obj (a + d) (d : ℤ) a
    (by omega)

/-- A bound on the costalks of a module passes to a module equal to its direct image along a
closed immersion into an open. -/
theorem isGE_costalk_single_of_localIso {T T₀ : SmoothVariety k} (W : T.obj.left.Opens)
    (ι : T₀ ⟶ restrictOpen T W) [IsClosedImmersion (toSchemeHom ι)]
    {L : SheafOfModules.{u} (differentialOperatorSheaf T.obj)}
    {N : SheafOfModules.{u} (differentialOperatorSheaf T₀.obj)}
    (hL : haveI := T.property.1; IsHolonomicDModule L)
    (hN : haveI := T₀.property.1; IsHolonomicDModule N)
    (e : Nonempty ((shriekPullback (openInclusion T W).hom).obj ((singleFunctor _ 0).obj L) ≅
      (directImage ι.hom).obj ((singleFunctor _ 0).obj N)))
    (x : point (k := k) ⟶ restrictOpen T W) {a : ℤ}
    (h : ∀ z : point (k := k) ⟶ T₀, z ≫ ι = x →
      ((shriekPullback z.hom).obj ((singleFunctor _ 0).obj N)).IsGE a) :
    ((shriekPullback (x ≫ openInclusion T W).hom).obj ((singleFunctor _ 0).obj L)).IsGE a := by
  have := T.property.1
  have := T₀.property.1
  have hP : HolonomicPreservation.{w} k := holonomicPreservation
  obtain ⟨I⟩ := nonempty_holonomicInputs hP
  exact isGE_costalk_of_localForm I W ι ⟨_, holonomicComplexes_single T.obj hL⟩
    ⟨_, holonomicComplexes_single T₀.obj hN⟩
    ((holonomicComplexes _).fullyFaithfulι.preimageIso e.some) x h

/-- On a chart `i` smooth of relative dimension `d` over `B`, a bound on the costalks of a module
on `B` becomes one higher by `d` on a module with the local form of its inverse image.  The
equations between the varieties leave the spelling of their objects free. -/
private theorem isGE_costalk_of_chart {G B Y : SmoothVariety k}
    {Z B' P : Over (Spec (CommRingCat.of k))} [Smooth B'.hom] [Smooth P.hom] [QuasiCompact P.hom]
    {hZ : smoothSeparated k Z} (hG : G = ⟨Z, hZ⟩) (hB : B.obj = B') (hP : point.obj = P)
    (V : Z.left.Opens) (i : Y ⟶ restrictOpen ⟨Z, hZ⟩ V) [IsClosedImmersion (toSchemeHom i)]
    (q : Z ⟶ B') {d : ℕ}
    (hd : SmoothOfRelativeDimension d ((i ≫ openInclusion ⟨Z, hZ⟩ V).hom ≫ q).left)
    {A : SheafOfModules.{u} (differentialOperatorSheaf B')}
    {L : SheafOfModules.{u} (differentialOperatorSheaf Z)}
    {L' : SheafOfModules.{u} (differentialOperatorSheaf G.obj)} (hL' : HEq L' L)
    (hA : IsHolonomicDModule A) (hL : haveI := hZ.1; IsHolonomicDModule L)
    (e : haveI := hZ.1; Nonempty ((shriekPullback (openInclusion ⟨Z, hZ⟩ V).hom).obj
        ((singleFunctor _ 0).obj L) ≅
      (directImage i.hom).obj ((singleFunctor _ 0).obj
        ((transferBimodule ((i ≫ openInclusion ⟨Z, hZ⟩ V).hom ≫ q)).sheafTensorOnSheaves.obj A))))
    (x : point (k := k) ⟶ G) {t : Z.left} (ht : HEq (pointImage x) t) (htV : t ∈ V) {a : ℤ}
    (h : ∀ y : P ⟶ B', (∀ s, y.left s = q.left t) →
      ∃ δ : ℕ, (δ : ℤ) = a ∧ ((shriekPullback y).obj ((singleFunctor _ 0).obj A)).IsGE (δ : ℤ)) :
    ((shriekPullback x.hom).obj ((singleFunctor _ 0).obj L')).IsGE (a + d) := by
  subst hG hB hP
  obtain rfl := eq_of_heq hL'
  obtain rfl := eq_of_heq ht
  have := hZ.1
  obtain ⟨x', rfl⟩ := exists_lift_openInclusion (X := ⟨Z, hZ⟩) (U := V) x htV
  let p : Y ⟶ B := ObjectProperty.homMk ((i ≫ openInclusion ⟨Z, hZ⟩ V).hom ≫ q)
  have : SmoothOfRelativeDimension d (toSchemeHom p) := hd
  have : Smooth p.hom.left := SmoothOfRelativeDimension.smooth d _
  have hN := isHolonomicDModule_transferPullback p.hom hA
  refine isGE_costalk_single_of_localIso (T := ⟨Z, hZ⟩) V i hL hN e x' fun z hz => ?_
  refine isGE_costalk_transferPullback holonomicPreservation p d hA hN z ?_
  obtain ⟨δ, rfl, hδ⟩ := h (z ≫ p).hom fun s => by
    rw [← hz]
    exact congrArg (fun t => (z ≫ p).hom.left t)
      (Subsingleton.elim (α := (point (k := k)).obj.left) _ default)
  exact hδ

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (hG : HopfAlgebra.IsReductive k H) (P : HopfAlgebra.BorelTorus k H X)
  (ρ : MatrixRealisation k H) {M N : ℕ}

include hG in
/-- **The costalks of the lift.** At the graph of a loop over `Gr^ν` the costalk of the lift of a
holonomic module of level `N` invariant under the jets is in degrees at least `⟨2ρ, ν⟩ + d(M)`. -/
theorem isGE_costalk_graphLift
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (M + N) k))}
    (hA : IsHolonomicDModule A)
    (hinv : IsInvariantAlong (ρ.ambientAction (M + N))
      (ρ.ambientProjection (M + N) (JetAlgebra k H (2 * (M + N)))) A)
    (hAW : IsZeroOn A ⟨(closure (ρ.loopClosedPoint (M + N) '' {g | ρ.IsBounded N g}))ᶜ,
      isClosed_closure.isOpen_compl⟩)
    {g : LoopGroup k H k} (hg : ρ.IsBounded N g) {ν : X →+ ℤ} (hν : P.IsDominant ν)
    (hgν : loopQuotientPoint k H (CommAlgCat.of k k) g ∈ P.arcOrbit ν)
    (x : point (k := k) ⟶ graphVariety ρ M (M + N))
    (hx : pointImage x = (graphPoint ρ M N g hg).left.base (IsLocalRing.closedPoint k)) :
    ((shriekPullback x.hom).obj ((singleFunctor _ 0).obj ((graphLift ρ M (M + N)).obj A))).IsGE
      (ν P.twoRho + jetsDimension k H (2 * M)) := by
  obtain ⟨U, Y, i, hgU, hic, hid, hrange, hover⟩ := exists_graphChart hG P ρ M N hg
  have hZ : smoothSeparated k (graphAmbient ρ M (M + N)) := (graphVariety ρ M (M + N)).property
  have hB := smoothSeparated_latticeAmbient (k := k) ρ (M + N)
  have hq := graphLattice_graphPoint_closedPoint (M := M) ρ hg
  let V := (graphLattice ρ M (M + N)).left ⁻¹ᵁ U
  let i' : Y ⟶ restrictOpen ⟨graphAmbient ρ M (M + N), hZ⟩ V := i
  have : IsClosedImmersion (toSchemeHom i') := hic
  have hd : SmoothOfRelativeDimension (jetsDimension k H (2 * M))
      ((i' ≫ openInclusion ⟨graphAmbient ρ M (M + N), hZ⟩ V).hom ≫
        graphLattice ρ M (M + N)).left := by
    change SmoothOfRelativeDimension _ ((toSchemeHom i' ≫ V.ι) ≫ (graphLattice ρ M (M + N)).left)
    have hassoc := Category.assoc (toSchemeHom i') V.ι (graphLattice ρ M (M + N)).left
    exact hassoc ▸ hid
  have : Smooth (Over.mk (𝟙 (Spec (CommRingCat.of k)))).hom := (point (k := k)).property.1
  have : QuasiCompact (Over.mk (𝟙 (Spec (CommRingCat.of k)))).hom :=
    (point (k := k)).property.2.2
  refine isGE_costalk_of_chart (G := graphVariety ρ M (M + N)) (B := ⟨_, hB⟩) (hZ := hZ)
    (B' := ρ.latticeAmbient (M + N) k) (P := Over.mk (𝟙 (Spec (CommRingCat.of k)))) rfl rfl rfl V
    i' _ hd HEq.rfl hA (isHolonomicDModule_graphLift ρ hA)
    (nonempty_pull_graphLift_iso.{w} ρ M (M + N) hZ hB _ hA hAW V i'
      (fun p hp => hrange p ((coe_graphLocus ρ M N).subset hp))
      (fun y hy hy' => hy ((coe_graphLocus ρ M N).superset (hover y hy'))))
    x (heq_of_eq hx) (show (graphLattice ρ M (M + N)).left _ ∈ U from hq.symm ▸ hgU) fun y hy => ?_
  exact exists_isGE_costalk_schubertCell hG P ρ hinv hν y <|
    ((hy (IsLocalRing.closedPoint k)).trans hq).symm ▸
      ((ρ.schubertCell_inter_closedPoints hG P hν).superset
        ⟨g, ⟨isBounded_mono ρ (Nat.le_add_left N M) hg, hgν⟩, rfl⟩).1

end LanglandsSatake

end
