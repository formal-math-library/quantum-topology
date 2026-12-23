import Canon.Lemmas.DerivedGeometry.UnderlyingScheme.ClassicalPointFunction
import Canon.Lemmas.DerivedGeometry.UnderlyingScheme.AffineOpenImmersion
import Canon.Lemmas.InfinityCat.LeftFibrationComposite
import Canon.Lemmas.InfinityCat.CoCartesian

/-!
# Pushing points over discrete algebras forward

The points of a prestack over discrete algebras are left fibred over algebras, and maps between
algebras are strict.  So a point moves along every map out of its ring, and two ways of moving it
along one map differ by an edge inducing the comparison of the rings.

## Main results

* `FurtherTheory.QuasiSmooth.exists_push`: a point moves along a map of algebras.
* `FurtherTheory.QuasiSmooth.exists_push_comparison`: two moves along one map are connected.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat MonoidalCategory CartesianMonoidalCategory

namespace FurtherTheory.QuasiSmooth

open DerivedGeometry DerivedGeometry.Prestack

noncomputable section

variable {k : Type u} [CommRing k] {Z : Prestack k}

/-- The algebra under a point over a discrete algebra. -/
abbrev underAlgebra (v : (classicalPoints Z.obj).left _⦋0⦌) : CommAlgCat.{u} k :=
  nerveEquiv ((classicalPointsAlgebra Z.obj).app _ v)

/-- The algebra under a point, applied to the points, gives `π₀` of the discrete algebra. -/
theorem classicalPointsAlgebra_discretePiZero :
    classicalPointsAlgebra Z.obj ≫ nerveMap (discretePiZero k) =
      (classicalPointsInclusion Z.obj).left ≫ Z.proj ≫ animatedAlgebras.piZero k := by
  rw [← ofAlgebraFunctor_piZero_eq k]
  ext d ⟨⟨x, A⟩, hx⟩
  exact congrArg ((animatedAlgebras.piZero k).app d) hx.symm

/-- The ring of a point over a discrete algebra is `π₀` of that algebra. -/
theorem discretePiZero_obj_underAlgebra (v : (classicalPoints Z.obj).left _⦋0⦌) :
    (discretePiZero k).obj (underAlgebra v) =
      pointRing (animatedAlgebras.piZero k) Z.proj (Z.classicalPointVertex v) :=
  congrArg (fun m : _ ⟶ nerve (CommAlgCat.{u} k) => nerveEquiv (m.app _ v))
    classicalPointsAlgebra_discretePiZero

/-- The algebra under a point is the ring of the point. -/
def underRingIso (v : (classicalPoints Z.obj).left _⦋0⦌) :
    underAlgebra v ≅ pointRing (animatedAlgebras.piZero k) Z.proj (Z.classicalPointVertex v) :=
  ((discretePiZeroIso k).app (underAlgebra v)).symm ≪≫ eqToIso (discretePiZero_obj_underAlgebra v)

/-- The map on rings of an edge of points over discrete algebras is the map of algebras. -/
theorem underRingIso_naturality {v w : (classicalPoints Z.obj).left _⦋0⦌} (a : SSet.Edge v w) :
    nerve.homEquiv (a.map (classicalPointsAlgebra Z.obj)) ≫ (underRingIso w).hom =
      (underRingIso v).hom ≫ pointMap (animatedAlgebras.piZero k) Z.proj
        (a.map (classicalPointsInclusion Z.obj).left) := by
  have h := ClosedSupport.homEquiv_map_congr
    (classicalPointsAlgebra_discretePiZero (Z := Z)) a
  rw [show nerve.homEquiv (a.map (classicalPointsAlgebra Z.obj ≫ nerveMap (discretePiZero k))) =
    (discretePiZero k).map (nerve.homEquiv (a.map (classicalPointsAlgebra Z.obj))) from
      ClosedSupport.homEquiv_map_nerveMap (discretePiZero k)
        (a.map (classicalPointsAlgebra Z.obj))] at h
  exact comp_inv_app_eqToHom (discretePiZeroIso k).inv _
    (discretePiZero_obj_underAlgebra v) (discretePiZero_obj_underAlgebra w) _
    (by with_unfolding_all rfl) (by with_unfolding_all rfl) h

/-- The points over discrete algebras are left fibred over algebras. -/
theorem leftFibrations_classicalPointsAlgebra :
    leftFibrations (classicalPointsAlgebra Z.obj) :=
  MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
    (isPullback_fibreProduct Z.proj (animatedAlgebras.ofAlgebraFunctor k)) Z.property

/-- **A point over a discrete algebra moves along every map out of its ring.** -/
theorem exists_push (v : (classicalPoints Z.obj).left _⦋0⦌) {S : CommAlgCat.{u} k}
    (a : pointRing (animatedAlgebras.piZero k) Z.proj (Z.classicalPointVertex v) ⟶ S) :
    ∃ (w : (classicalPoints Z.obj).left _⦋0⦌)
      (j : pointRing (animatedAlgebras.piZero k) Z.proj (Z.classicalPointVertex w) ≅ S)
      (c : SSet.Edge (Z.classicalPointVertex v) (Z.classicalPointVertex w)),
      pointMap (animatedAlgebras.piZero k) Z.proj c ≫ j.hom = a := by
  let π := classicalPointsAlgebra Z.obj
  let g : SSet.Edge (π.app _ v) (nerveEquiv.symm S) :=
    (nerve.homEquiv (x := π.app _ v) (y := nerveEquiv.symm S)).symm
      ((underRingIso v).hom ≫ a ≫ eqToHom (nerveEquiv.apply_symm_apply S).symm)
  obtain ⟨e, he, hep, -⟩ := (isCoCartesianFibration_of_leftFibrations
    (leftFibrations_classicalPointsAlgebra (Z := Z))).2 v g.edge g.src_eq
  let w := (classicalPoints Z.obj).left.δ 0 e
  have hw : π.app _ w = nerveEquiv.symm S :=
    (δ_naturality_apply π (0 : Fin 2) e).trans ((congrArg _ hep).trans g.tgt_eq)
  let c : SSet.Edge v w := SSet.Edge.mk e he rfl
  have hc : nerve.homEquiv (c.map π) ≫ eqToHom (congrArg nerveEquiv hw) =
      (underRingIso v).hom ≫ a ≫ eqToHom (nerveEquiv.apply_symm_apply S).symm := by
    rw [← nerve.homEquiv.apply_symm_apply
      ((underRingIso v).hom ≫ a ≫ eqToHom (nerveEquiv.apply_symm_apply S).symm)]
    obtain ⟨p, q, h⟩ := ClosedSupport.homEquiv_eq_of_edge_eq (c.map π)
      (g.edge : ComposableArrows (CommAlgCat.{u} k) 1) hep
    obtain ⟨p', q', h'⟩ := ClosedSupport.homEquiv_eq_of_edge_eq g
      (g.edge : ComposableArrows (CommAlgCat.{u} k) 1) rfl
    rw [h, h', Category.assoc, Category.assoc, eqToHom_trans]
  refine ⟨w, (underRingIso w).symm ≪≫ eqToIso (congrArg nerveEquiv hw) ≪≫
    eqToIso (nerveEquiv.apply_symm_apply S), c.map (classicalPointsInclusion Z.obj).left, ?_⟩
  rw [← cancel_epi (underRingIso v).hom, ← Category.assoc, ← underRingIso_naturality]
  simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, Category.assoc, Iso.hom_inv_id_assoc]
  exact (reassoc_of% hc) _ |>.trans (by simp)

/-- Composable edges of a nerve form a triangle with every edge whose map is the composite. -/
theorem nonempty_compStruct_of_comp {C : Type (u + 1)} [Category.{u} C]
    {x y z : (nerve C : SSet.{u + 1}) _⦋0⦌} {e : SSet.Edge x y} {e' : SSet.Edge y z}
    {e'' : SSet.Edge x z} (h : nerve.homEquiv e ≫ nerve.homEquiv e' = nerve.homEquiv e'') :
    Nonempty (SSet.Edge.CompStruct e e' e'') := by
  have key : ∀ {p q : (nerve C : SSet.{u + 1}) _⦋0⦌} (d : SSet.Edge p q),
      (nerve.edgeMk (nerve.homEquiv d)).edge = d.edge := fun d =>
    congrArg SSet.Edge.edge (nerve.homEquiv.symm_apply_apply d)
  obtain ⟨τ⟩ := (nerve.nonempty_compStruct_iff _ _ _).2 h
  exact ⟨SSet.Edge.CompStruct.mk τ.simplex (τ.d₂.trans (key e)) (τ.d₀.trans (key e'))
    (τ.d₁.trans (key e''))⟩

/-- **Two moves of a point along one map are connected.** -/
theorem exists_push_comparison {v w w' : (classicalPoints Z.obj).left _⦋0⦌}
    (c : SSet.Edge (Z.classicalPointVertex v) (Z.classicalPointVertex w))
    (c' : SSet.Edge (Z.classicalPointVertex v) (Z.classicalPointVertex w'))
    (m : pointRing (animatedAlgebras.piZero k) Z.proj (Z.classicalPointVertex w) ⟶
      pointRing (animatedAlgebras.piZero k) Z.proj (Z.classicalPointVertex w'))
    (hm : pointMap (animatedAlgebras.piZero k) Z.proj c ≫ m =
      pointMap (animatedAlgebras.piZero k) Z.proj c') :
    ∃ d : SSet.Edge (Z.classicalPointVertex w) (Z.classicalPointVertex w'),
      pointMap (animatedAlgebras.piZero k) Z.proj d = m := by
  obtain ⟨a, ha⟩ := Z.exists_classicalEdge c
  obtain ⟨a', ha'⟩ := Z.exists_classicalEdge c'
  let π := classicalPointsAlgebra Z.obj
  let g : SSet.Edge (π.app _ w) (π.app _ w') :=
    (nerve.homEquiv (x := π.app _ w) (y := π.app _ w')).symm
      ((underRingIso w).hom ≫ m ≫ (underRingIso w').inv)
  have hg : nerve.homEquiv (a.map π) ≫ nerve.homEquiv g = nerve.homEquiv (a'.map π) := by
    rw [← cancel_mono (underRingIso w').hom, Category.assoc, Equiv.apply_symm_apply,
      Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      reassoc_of% (underRingIso_naturality a), underRingIso_naturality a', ha, ha', hm]
  obtain ⟨τ⟩ := nonempty_compStruct_of_comp hg
  obtain ⟨d, hd, -⟩ := (leftFibrations_classicalPointsAlgebra (Z := Z)).exists_comparison a a' τ
  refine ⟨d.map (classicalPointsInclusion Z.obj).left, ?_⟩
  have hd' : d.map π = g := SSet.Edge.ext hd
  rw [← cancel_epi (underRingIso w).hom, ← underRingIso_naturality d, hd', Equiv.apply_symm_apply,
    Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end

end FurtherTheory.QuasiSmooth
