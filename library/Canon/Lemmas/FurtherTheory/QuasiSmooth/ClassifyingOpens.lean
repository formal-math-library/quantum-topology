import Canon.DerivedGeometry.AffineOpenCover
import Canon.Lemmas.DerivedGeometry.AffineOpenPoints
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.NotAmple
import Canon.Lemmas.DerivedGeometry.ZariskiOpenEdges

/-!
# The classifying stack has no affine open at the trivial torsor

The points of a prestack in an affine open have no automorphisms, while the trivial torsor under an
affine group scheme has the points of the group as automorphisms.  So the classifying stack of a
group with a point other than the unit, such as the multiplicative group, is no derived scheme.

## Main results

* `DerivedGeometry.Prestack.homEquiv_loop_of_isAffineOpenPoint`.
* `DerivedGeometry.not_hasAffineOpenCover_classifyingStack`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat HopfAlgebra SatakeTheory.DerivedFoundations

noncomputable section

namespace DerivedGeometry

/-- The points of a prestack in an affine open have no automorphisms. -/
theorem Prestack.homEquiv_loop_of_isAffineOpenPoint {k : Type u} [CommRing k] {Y : Prestack k}
    {T : ClassicalPrestack k} {Ψ : Y.points ⟶ nerve T.obj}
    (hΨ : Ψ ≫ nerveMap T.p = Y.proj ≫ animatedAlgebras.piZero k) {x y : Y.points _⦋0⦌}
    (hy : IsAffineOpenPoint Y y) (f : SSet.Edge y x) (e : SSet.Edge x x)
    (he : Y.proj.app _ e.edge = (animatedAlgebras k).σ 0 (Y.proj.app _ x)) :
    nerve.homEquiv (e.map Ψ) = 𝟙 _ := by
  obtain ⟨P, hP, hmem, hinit⟩ := hy
  have hx := hP.mem_of_edge f ((vertex_mem_fullSubcomplex_iff _).1 hmem)
  let w : (InfinityCat.fullSubcomplex Y.points P : SSet.{u + 1}) _⦋0⦌ :=
    ⟨x, (vertex_mem_fullSubcomplex_iff _).2 hx⟩
  obtain ⟨E, hE⟩ := exists_map_ι_eq (x := w) (y := w) e
  obtain ⟨g⟩ := hinit.nonempty_edge w
  let F := (InfinityCat.fullSubcomplex Y.points P).ι
  have key := homEquiv_map_comp_of_isStronglyInitial F Ψ hinit g E g (g.map F) e (g.map F) rfl
    (congrArg SSet.Edge.edge hE) rfl
  refine T.eq_id_of_comp_eq ?_ key
  refine (homEquiv_map_nerveMap T.p (e.map Ψ)).symm.trans ?_
  exact (congrArg nerve.homEquiv (e.map_map_eq_id_of_comp_eq hΨ he)).trans (nerve.homEquiv_id _)

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {BG : Prestack k}
  {η : classifyingPoints k H ⟶ BG.obj}

/-- **The classifying stack of a group with a nontrivial point is not covered by affine opens.** -/
theorem not_hasAffineOpenCover_classifyingStack (hη : IsClassifyingStack k H η)
    {g : HopfAlgebra.Points k H k} (hg : g ≠ 1) : ¬ BG.HasAffineOpenCover := by
  intro hcov
  obtain ⟨Ψ, hΨ, N, hN₀, hN₁, hN⟩ := hη.exists_torsorReading
  let a : ActedFunctor.QuotientPoint (ActedFunctor.point (affineGroupFunctor k H)) :=
    ⟨CommAlgCat.of k k, PUnit.unit⟩
  let l : a ⟶ a := ⟨𝟙 _, g, rfl⟩
  let e : SSet.Edge (trivialTorsor k H) (trivialTorsor k H) := nerve.edgeMk l
  have hx : BG.proj.app _ (η.left.app _ (trivialTorsor k H)) =
      AffineOpenPoints.discrete (CommAlgCat.of k k) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w η) (op ⦋0⦌)) (trivialTorsor k H)
  have he : BG.proj.app _ (e.map η.left).edge =
      (animatedAlgebras k).σ 0 (BG.proj.app _ (η.left.app _ (trivialTorsor k H))) := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w η) (op ⦋1⦌)) e.edge).trans ?_
    refine Eq.trans ?_ (congrArg ((animatedAlgebras k).σ 0) hx).symm
    refine Eq.trans ?_ (SSet.σ_naturality_apply (animatedAlgebras.ofAlgebraFunctor k) 0 _)
    refine congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋1⦌)) ?_
    exact ComposableArrows.ext₁ rfl rfl rfl
  obtain ⟨E⟩ := AffineOpenPoints.nonempty_algEquiv_of_proj_eq BG _ _ hx
  obtain ⟨y, hy, ⟨f⟩⟩ := hcov _ (MulEquiv.isField (Field.toIsField k) E.toRingEquiv.toMulEquiv)
  have key := Prestack.homEquiv_loop_of_isAffineOpenPoint hΨ hy f (e.map η.left) he
  have hc := (isInvertibleEdge_iff_isIso_homEquiv (componentEdge N hN₀ hN₁ (trivialTorsor k H))).1
    (isInvertibleEdge_of_edge_eq (f := SSet.Edge.mk' _)
      (component_eq_app_σ N (trivialTorsor k H)) (hN (trivialTorsor k H)))
  have hl : (componentTorsors k H ⋙ torsorClassifyingFunctor k H).map l =
      (componentTorsors k H ⋙ torsorClassifyingFunctor k H).map (𝟙 a) := by
    refine (nerve.homEquiv_edgeMk_map_nerveMap l _).symm.trans ?_
    refine Eq.trans ?_ ((componentTorsors k H ⋙ torsorClassifyingFunctor k H).map_id a).symm
    refine (cancel_epi (nerve.homEquiv (componentEdge N hN₀ hN₁ (trivialTorsor k H)))).1 ?_
    exact (homEquiv_map_comp_componentEdge N hN₀ hN₁ e).symm.trans ((congrArg (· ≫ _) key).trans
      ((Category.id_comp _).trans (Category.comp_id _).symm))
  have := (fullyFaithfulClassifyingFunctor k H).faithful
  exact hg (congrArg ActedFunctor.QuotientPoint.Hom.elem
    ((componentTorsors k H ⋙ torsorClassifyingFunctor k H).map_injective hl))

end DerivedGeometry

end
