/-
The crossings of a pointed braided category after a change of the labels by a coboundary.
-/
import Canon.CraneYetter.StateSpace
import Canon.Lemmas.CraneYetter.CylinderScaling
import Canon.Lemmas.CraneYetter.SpherePrismLabels
import Canon.Lemmas.CraneYetter.StatePointed

/-!
# Crossings and coboundaries

For a bicharacter `b` on an abelian group, adding the coboundary of labels `m` of the edges to a
balanced labelling `l` of the triangles multiplies the crossings of a 4-simplex by the
alternating product of a factor of its five tetrahedra.  So on an oriented cylinder the product
of all crossings changes by factors of its two ends only.

## Main definitions

* `FurtherTheory.CraneYetter.gaugeTerm`: the factor of a tetrahedron.
* `FurtherTheory.CraneYetter.endFactor`: the product of the factors over an oriented end.
* `FurtherTheory.CraneYetter.addCoboundary`: a labelling with a coboundary added.
* `FurtherTheory.CraneYetter.crossingWeight`: the product of the crossings of a cylinder.

## Main results

* `FurtherTheory.CraneYetter.labelCrossing_addCoboundary`: the change at a 4-simplex.
* `FurtherTheory.CraneYetter.crossingWeight_addCoboundary`: the change on a cylinder.
-/

open PreAbstractSimplicialComplex TensorCat CraneYetter TriangulationB

namespace FurtherTheory.CraneYetter

section Local

variable {G : Type*} [AddCommGroup G] {k : Type*} [Field k] (b : Bicharacter G k)
  {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V}

/-- The labelling `l` with the coboundary of the labels `m` of the edges added. -/
def addCoboundary (l : K.OrdTriangle → G) (m : V → V → G) (t : K.OrdTriangle) : G :=
  l t + edgeSum m t.1.1 t.1.2.1 t.1.2.2

/-- Adding a coboundary keeps a labelling balanced. -/
theorem addCoboundary_balanced {l : K.OrdTriangle → G} (m : V → V → G) {τ : K.OrdTetrahedron}
    (h : l τ.face3 + l τ.face1 = l τ.face2 + l τ.face0) :
    addCoboundary l m τ.face3 + addCoboundary l m τ.face1 =
      addCoboundary l m τ.face2 + addCoboundary l m τ.face0 := by
  simp only [addCoboundary]
  rw [add_add_add_comm, h, add_add_add_comm (l τ.face2) _ (l τ.face0)]
  exact congrArg _ (edgeSum_balanced m τ.1.1 τ.1.2.1 τ.1.2.2.1 τ.1.2.2.2)

/-- The factor by which a change of the labels by the coboundary of `m` is felt at the
tetrahedron `abcd`: `b(l'(abc), m(ad) - m(ac)) b(m(ab), l(bcd)) b(δm(abc), l(acd))⁻¹`, where `l'`
is `l` with the coboundary added. -/
def gaugeTerm (l : K.OrdTriangle → G) (m : V → V → G) (τ : K.OrdTetrahedron) : kˣ :=
  b.toFun (l τ.face3 + edgeSum m τ.1.1 τ.1.2.1 τ.1.2.2.1)
      (m τ.1.1 τ.1.2.2.2 - m τ.1.1 τ.1.2.2.1) *
    b.toFun (m τ.1.1 τ.1.2.1) (l τ.face0) *
    (b.toFun (edgeSum m τ.1.1 τ.1.2.1 τ.1.2.2.1) (l τ.face1))⁻¹

/-- The change of the crossings of a 4-simplex by a coboundary is the alternating product of the
factors of its tetrahedra. -/
theorem labelCrossing_addCoboundary {l : K.OrdTriangle → G} (m : V → V → G)
    (hl : ∀ τ : K.OrdTetrahedron, l τ.face3 + l τ.face1 = l τ.face2 + l τ.face0)
    (ξ : K.OrdFourSimplex) :
    IsInvariantValue.labelCrossing b (addCoboundary l m) ξ =
      IsInvariantValue.labelCrossing b l ξ * faceRatio (gaugeTerm b l m) ξ := by
  have h₄ := hl ξ.face4
  have h₃ := hl ξ.face3
  have h₂ := hl ξ.face2
  have h₁ := hl ξ.face1
  obtain ⟨⟨x₀, x₁, x₂, x₃, x₄⟩, h⟩ := ξ
  rw [← sub_eq_iff_eq_add'] at h₄ h₃ h₂ h₁
  let β : G →+ G →+ Additive kˣ := AddMonoidHom.mk'
    (fun x => AddMonoidHom.mk' (fun y => Additive.ofMul (b.toFun x y))
      fun y y' => congrArg Additive.ofMul (b.map_add_right x y y'))
    fun x x' => AddMonoidHom.ext fun y => congrArg Additive.ofMul (b.map_add_left x x' y)
  have hβ : ∀ x y, Additive.ofMul (b.toFun x y) = β x y := fun _ _ => rfl
  apply Additive.ofMul.injective
  simp only [IsInvariantValue.labelCrossing, faceRatio, gaugeTerm, addCoboundary, ofMul_mul,
    ofMul_inv, hβ]
  simp only [OrdFourSimplex.face0, OrdFourSimplex.face1, OrdFourSimplex.face2,
    OrdFourSimplex.face3, OrdFourSimplex.face4, OrdTetrahedron.face0, OrdTetrahedron.face1,
    OrdTetrahedron.face2, OrdTetrahedron.face3, edgeSum] at h₄ h₃ h₂ h₁ ⊢
  simp only [← h₄, ← h₃, ← h₂, ← h₁, map_add, map_sub, AddMonoidHom.add_apply,
    AddMonoidHom.sub_apply]
  abel

end Local

section Cylinder

variable {G : Type*} [AddCommGroup G] {k : Type*} [Field k] (b : Bicharacter G k)
  {X : Type*} [TopologicalSpace X] {T : TriangulationB X}

/-- The product of the factors of the tetrahedra of an oriented end, each to its sign. -/
noncomputable def endFactor (o : T.Orientation 3)
    (l : T.complex.toPreAbstractSimplicialComplex.OrdTriangle → G)
    (m : Fin T.numVertices → Fin T.numVertices → G) : kˣ :=
  ∏ᶠ t : T.Simplex 3, gaugeTerm b l m (ordTetrahedronEquiv t) ^ ((o.sign t : ℤˣ) : ℤ)

/-- Labels of edges that vanish give no factor. -/
theorem endFactor_zero (o : T.Orientation 3)
    (l : T.complex.toPreAbstractSimplicialComplex.OrdTriangle → G) :
    endFactor b o l 0 = 1 := by
  have h0 : ∀ y, b.toFun 0 y = 1 := fun y => by simpa using b.map_add_left 0 0 y
  have h0' : ∀ x, b.toFun x 0 = 1 := fun x => by simpa using b.map_add_right x 0 0
  simp [endFactor, gaugeTerm, edgeSum, h0, h0']

variable (Z : T.Cylinder) {o : T.Orientation 3} (ε : Z.Orientation o)

open Classical in
/-- The product of the crossings of the 4-simplices of an oriented cylinder, inverted at the
negative ones. -/
noncomputable def crossingWeight
    (l : Z.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdTriangle → G) : kˣ :=
  ∏ᶠ ξ : Z.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdFourSimplex,
    if ∃ t : Z.toTriangulationB.Simplex 4, (∀ i, t.vertex i = ξ.toFun i) ∧ ε.sign t = 1
      then IsInvariantValue.labelCrossing b l ξ
      else (IsInvariantValue.labelCrossing b l ξ)⁻¹

/-- **Only the ends feel a coboundary.** Adding the coboundary of `m` multiplies the product of
the crossings of a cylinder by the factor of the top end over that of the bottom end. -/
theorem crossingWeight_addCoboundary
    {l : Z.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdTriangle → G}
    (hl : ∀ τ : Z.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdTetrahedron,
      l τ.face3 + l τ.face1 = l τ.face2 + l τ.face0)
    (m : Fin Z.toTriangulationB.numVertices → Fin Z.toTriangulationB.numVertices → G) :
    crossingWeight b Z ε (addCoboundary l m) = crossingWeight b Z ε l *
      (endFactor b o (fun t => l (mapTriangle Z.top Z.top_mem t))
          (fun x y => m (Z.top x) (Z.top y)) *
        (endFactor b o (fun t => l (mapTriangle Z.bottom Z.bottom_mem t))
          (fun x y => m (Z.bottom x) (Z.bottom y)))⁻¹) := by
  classical
  have : Finite Z.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdFourSimplex :=
    Finite.of_equiv _ ordFourSimplexEquiv
  have h := finprod_faceRatio_cylinder Z ε (gaugeTerm b l m)
  have hmap : ∀ (φ : Fin T.numVertices ↪o Fin Z.toTriangulationB.numVertices)
      (hφ : ∀ f ∈ T.faces, f.map φ.toEmbedding ∈ Z.toTriangulationB.faces) (t : T.Simplex 3),
      gaugeTerm b l m (ordTetrahedronEquiv (t.map φ hφ)) =
        gaugeTerm b (fun t => l (mapTriangle φ hφ t)) (fun x y => m (φ x) (φ y))
          (ordTetrahedronEquiv t) := fun φ hφ t => by
    rw [show ordTetrahedronEquiv (t.map φ hφ) = mapTetrahedron φ hφ (ordTetrahedronEquiv t) from
      Subtype.ext (Prod.ext (Simplex.map_vertex φ hφ t 0) (Prod.ext (Simplex.map_vertex φ hφ t 1)
        (Prod.ext (Simplex.map_vertex φ hφ t 2) (Simplex.map_vertex φ hφ t 3))))]
    rfl
  simp only [hmap, mul_zpow, inv_zpow] at h
  rw [finprod_mul_distrib (Set.toFinite _) (Set.toFinite _), finprod_inv_distrib] at h
  rw [endFactor, endFactor, ← h, crossingWeight, crossingWeight,
    ← finprod_mul_distrib (Set.toFinite _) (Set.toFinite _)]
  refine finprod_congr fun ξ => ?_
  rw [labelCrossing_addCoboundary b m hl]
  split_ifs
  · rfl
  · rw [mul_inv]

end Cylinder

end FurtherTheory.CraneYetter
