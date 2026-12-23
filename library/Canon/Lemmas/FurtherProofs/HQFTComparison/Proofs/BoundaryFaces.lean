/-
The boundary of a triangulated bordism as a set of faces below the apex.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.Relative.Uniqueness

/-!
# The boundary of a named triangulation below the apex

For a triangulation whose boundary is spanned by a set of vertices, a point is in the boundary
exactly when it is carried by the faces below the apex of the coned named complex.  A piecewise
linear homeomorphism which fixes the boundary keeps the named carriers there.

## Main results

* `FieldTheoryResults.HQFTComparison.mem_boundary_iff_inFaces`: the boundary read in the coned complex.
* `FieldTheoryResults.HQFTComparison.support_agree`: the carriers kept over the boundary.
-/

open Set Function Manifold AbstractSimplicialComplex TriangulationB DefectTQFT DefectTQFT.Away
open Canon.Stellar (baseFaces)
open scoped Manifold ContDiff

noncomputable section

namespace FieldTheoryResults.HQFTComparison

/-- The faces below the apex of a coned complex are the faces spanned by the coned set. -/
theorem mem_apexFaces_coned_iff {P : Finset ℕ} {K : Set (Finset ℕ)} {r : Finset ℕ} :
    r ∈ apexFaces (coned (P : Set ℕ) K) ↔ r ∈ K ∧ r ⊆ P := by
  classical
  have e : Finset.eraseNone (insert none (r.image some)) = r := by
    ext
    simp
  show _ ∈ coned _ _ ↔ _
  rw [mem_coned, e]
  exact ⟨fun h => ⟨h.1, Finset.coe_subset.1 (h.2 (Finset.mem_insert_self _ _))⟩,
    fun h => ⟨h.1, fun _ => Finset.coe_subset.2 h.2⟩⟩

variable {X Y : BordismB.ClosedOrientedManifold 2} {W : BordismB X Y}
  {S T : TriangulationB W.carrier} {B : Finset (Fin S.numVertices)}

open Classical in
/-- **The boundary below the apex.** -/
theorem mem_boundary_iff_inFaces (θ : Fin S.numVertices ↪ ℕ)
    (hB : IsBoundaryVertexSet (m := 2) S B) (y : S.complex.stdRealization) :
    S.toHomeomorph y ∈ (𝓡∂ (2 + 1)).boundary W.carrier ↔
      InFaces (apexFaces (coned (↑(B.image θ) : Set ℕ)
        (NamedTriangulation.mk S θ).faces)) ((NamedTriangulation.mk S θ).coord y) := by
  set p : NamedTriangulation W.carrier ℕ := ⟨S, θ⟩
  refine (hB y).trans ⟨fun h => ?_, fun h i hi => ?_⟩
  · obtain ⟨r, hr, hiff, h0, hsum⟩ :=
      (p.inFaces_coord y).exists_support p.isFiniteComplex_faces
    refine ⟨r, mem_apexFaces_coned_iff.2 ⟨hr, fun w hw => ?_⟩, h0,
      fun w hw => not_not.1 (mt (hiff w).2 hw), hsum⟩
    obtain ⟨i, hi⟩ : ∃ i, θ i = w := by
      by_contra hne
      exact (hiff w).1 hw (Function.extend_apply' (f := p.name) _ _ w hne)
    exact Finset.mem_image.2 ⟨i, h i ((p.coord_name y i) ▸ hi.symm ▸ (hiff w).1 hw), hi⟩
  · obtain ⟨r, hr, -, hsupp, -⟩ := h
    obtain ⟨j, hj, e⟩ := Finset.mem_image.1 ((mem_apexFaces_coned_iff.1 hr).2
      (show θ i ∈ r from by_contra fun hn => hi ((p.coord_name y i).symm.trans (hsupp _ hn))))
    exact θ.injective e ▸ hj

/-- A vertex of the boundary set is a boundary point. -/
theorem vertex_mem_boundary (hB : IsBoundaryVertexSet (m := 2) S B) {i : Fin S.numVertices}
    (hi : i ∈ B) : S.vertex i ∈ (𝓡∂ (2 + 1)).boundary W.carrier :=
  (hB (S.complex.vertex i)).2 fun j hj => by
    obtain rfl : j = i := by_contra fun hne => hj (by rw [coe_vertex, Pi.single_eq_of_ne hne])
    exact hi

variable {Q : TriangulationB (X.carrier ⊕ Y.carrier)}
  {ι : Fin Q.numVertices → Fin S.numVertices} {κ : Fin Q.numVertices → Fin T.numVertices}

open Classical in
/-- **Carriers over the boundary.**  A homeomorphism of the complexes over the identity of the
boundary keeps the named carriers of the points over the boundary. -/
theorem support_agree (hι : Injective ι) (hκ : Injective κ)
    (hfull : ∀ s, s.image ι ∈ S.faces ↔ s ∈ Q.faces)
    (hfull' : ∀ s, s.image κ ∈ T.faces ↔ s ∈ Q.faces)
    (happly : ∀ (y : Q.complex.stdRealization) (z : S.complex.stdRealization),
      (∀ v, (z : Fin S.numVertices → ℝ) (ι v) = (y : Fin Q.numVertices → ℝ) v) →
        S.toHomeomorph z =
          DefectTQFT.elimCollar W.inCollar W.outCollar (halfLineMk 0, Q.toHomeomorph y))
    (happly' : ∀ (y : Q.complex.stdRealization) (z : T.complex.stdRealization),
      (∀ v, (z : Fin T.numVertices → ℝ) (κ v) = (y : Fin Q.numVertices → ℝ) v) →
        T.toHomeomorph z =
          DefectTQFT.elimCollar W.inCollar W.outCollar (halfLineMk 0, Q.toHomeomorph y))
    {θ : Fin S.numVertices ↪ ℕ} {θ' : Fin T.numVertices ↪ ℕ} (hθ : ∀ u, θ' (κ u) = θ (ι u))
    (hθ' : ∀ a, θ' a ∈ (Finset.univ.image ι).image θ → a ∈ range κ)
    (g : Canon.PLHomeomorph S.complex T.complex)
    {cc : C(S.complex.stdRealization, T.complex.stdRealization)}
    (hcc : ∀ y, (cc y : Fin T.numVertices → ℝ) = g.toFun y.1)
    (hfix : ∀ y, S.toHomeomorph y ∈ (𝓡∂ (2 + 1)).boundary W.carrier →
      T.toHomeomorph (cc y) = S.toHomeomorph y)
    (x : Fin S.numVertices → ℝ) (hx : x ∈ Canon.geometricRealization S.complex)
    (hor : (Finset.univ.filter (x · ≠ 0)).image θ ⊆ (Finset.univ.image ι).image θ ∨
      (Finset.univ.filter (g.toFun x · ≠ 0)).image θ' ⊆ (Finset.univ.image ι).image θ) :
    (Finset.univ.filter (x · ≠ 0)).image θ =
      (Finset.univ.filter (g.toFun x · ≠ 0)).image θ' := by
  have hext : ∀ {R : TriangulationB W.carrier} {j : Fin Q.numVertices → Fin R.numVertices},
      Injective j → (∀ s, s.image j ∈ R.faces ↔ s ∈ Q.faces) → ∀ w ∈ Q.complex.stdRealization,
      Function.extend j w 0 ∈ R.complex.stdRealization := fun {R j} hj hf w hw => by
    obtain ⟨s, hs, hws⟩ := mem_iUnion₂.1 hw
    exact mem_iUnion₂.2 ⟨_, (hf s).2 hs, TriangulationB.extend_mem_closedFace hj hws⟩
  have hgid : ∀ w ∈ Q.complex.stdRealization,
      g.toFun (Function.extend ι w 0) = Function.extend κ w 0 := fun w hw => by
    let z : S.complex.stdRealization := ⟨_, hext hι hfull w hw⟩
    let z' : T.complex.stdRealization := ⟨_, hext hκ hfull' w hw⟩
    have hz := happly ⟨w, hw⟩ z fun u => hι.extend_apply _ _ u
    have hb : S.toHomeomorph z ∈ (𝓡∂ (2 + 1)).boundary W.carrier := by
      rw [hz, boundary_eq_endsCollar W]
      exact ⟨_, halfLineCoord_mk_of_nonneg le_rfl, rfl⟩
    have e : cc z = z' := T.toHomeomorph.injective ((hfix z hb).trans
      (hz.trans (happly' ⟨w, hw⟩ z' fun u => hκ.extend_apply _ _ u).symm))
    exact (hcc z).symm.trans (congrArg Subtype.val e)
  obtain ⟨w, hw, rfl⟩ : ∃ w ∈ Q.complex.stdRealization, Function.extend ι w 0 = x := by
    rcases hor with hs | hs
    · refine exists_eq_extend (S := Q.complex) (U := S.complex) hι hfull hx fun i hi => ?_
      obtain ⟨j, hj, e⟩ := Finset.mem_image.1
        (hs (Finset.mem_image_of_mem θ (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)))
      obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hj
      exact ⟨u, θ.injective e⟩
    · obtain ⟨w, hw, hwx⟩ := exists_eq_extend (S := Q.complex) (U := T.complex) hκ hfull'
        (g.mapsTo hx) fun i hi =>
        hθ' i (hs (Finset.mem_image_of_mem θ' (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)))
      exact ⟨w, hw, g.leftInvOn.injOn (hext hι hfull w hw) hx ((hgid w hw).trans hwx)⟩
  rw [hgid w hw, FieldTheoryResults.Orbifold.filter_extend_ne_zero hι,
    FieldTheoryResults.Orbifold.filter_extend_ne_zero hκ, Finset.image_image, Finset.image_image]
  exact Finset.image_congr fun u _ => (hθ u).symm

end FieldTheoryResults.HQFTComparison

end
