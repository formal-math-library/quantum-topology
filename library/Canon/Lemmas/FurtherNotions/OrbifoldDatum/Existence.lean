import Canon.DefectTQFT.TuraevViro.OrbifoldDatum
import Canon.Lemmas.DefectTQFT.TrivialRT.DatumLabels
import Canon.Lemmas.FurtherTheory.DefectTQFT.StateValues
import Canon.Lemmas.FurtherNotions.OrbifoldDatum.Numbering
import Canon.Lemmas.FurtherNotions.OrbifoldDatum.State

/-!
# Existence of the point labels of a spherical category

The sphere around a point dual to a tetrahedron has one and only one numbering by the edges and
faces of the tetrahedron, which shells preserve.  So the states of the orbifold datum of a spherical
category are those of a point defect.

## Main results

* `FurtherNotions.OrbifoldDatum.exists_isSphericalPointDefect`.
-/

open CategoryTheory MonoidalCategory Finset DefectTQFT DefectTQFT.StratifiedComplex
  DefectTQFT.Ribbonisation FurtherTheory FurtherTheory.EulerRT FurtherTheory.StateValues

noncomputable section

universe u v₁ u₁

namespace FurtherNotions.OrbifoldDatum

open DatumSphere Diagonal

variable {k : Type u} [Field k]

/-- A product over the points of a sphere and the arcs at them. -/
theorem finprod_faces_eq {K : StratifiedComplex (trivialRTLabels k PEmpty.{u + 2}) 1}
    (P : Fin 4 ≃ LineCell K) (hP : ∀ i, (P i).cell = {oppositeFace i})
    (hK : ∀ t : SurfaceCell K, ∃! i, (P i).cell ⊆ t.cell) (X : LineCell K → k)
    (Y : SurfaceCell K → k) :
    ∏ᶠ q : {q : Fin 4 × LineCell K // q.2.cell = {oppositeFace q.1}},
      X q.1.2 * ∏ᶠ t : {t : SurfaceCell K // q.1.2.cell ⊆ t.cell}, Y t.1 =
        (∏ᶠ t, Y t) * ∏ᶠ p, X p := by
  classical
  have := Fintype.ofFinite (LineCell K)
  have := Fintype.ofFinite (SurfaceCell K)
  have (q : LineCell K) : Fintype {t : SurfaceCell K // q.cell ⊆ t.cell} := Fintype.ofFinite _
  let G : Fin 4 ≃ {q : Fin 4 × LineCell K // q.2.cell = {oppositeFace q.1}} :=
    { toFun := fun i => ⟨(i, P i), hP i⟩
      invFun := fun q => q.1.1
      left_inv := fun i => rfl
      right_inv := fun ⟨⟨i, p⟩, hp⟩ =>
        Subtype.ext (Prod.ext rfl (LineCell.ext_cell ((hP i).trans hp.symm))) }
  let F : (Σ i, {t : SurfaceCell K // (P i).cell ⊆ t.cell}) ≃ SurfaceCell K :=
    Equiv.ofBijective (fun z => z.2.1)
      ⟨fun ⟨i, t, ht⟩ ⟨i', t', ht'⟩ h => by
        obtain rfl : t = t' := h
        obtain rfl := (hK t).unique ht ht'
        rfl, fun t => ⟨⟨(hK t).exists.choose, t, (hK t).exists.choose_spec⟩, rfl⟩⟩
  rw [← finprod_comp_equiv G, ← finprod_comp_equiv P, ← finprod_comp_equiv F]
  simp only [finprod_eq_prod_of_fintype, Fintype.prod_sigma]
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun i _ => mul_comm _ _

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] {N : ℕ} {S : Fin N → C} {hS : ∀ i, IsSimpleObject k (S i)}
  {ψ : Fin N → kˣ} {φ : kˣ} {ε : ℤˣ}

/-- The colours of the edges, by their letters. -/
def edgeColours (s : Fin 4 → TriangleColour k S) : Fin 6 → Fin N :=
  ![(s 3).edge S 1, (s 3).edge S 0, (s 3).edge S 2, (s 0).edge S 2, (s 0).edge S 0, (s 1).edge S 0]

theorem edge_eq_edgeColours {s : Fin 4 → TriangleColour k S}
    (h : sphericalPointWeight S hS ε s ≠ 0) (i j) :
    (s i).edge S j = edgeColours s (letters i j) := by
  obtain ⟨v, hv⟩ := exists_colour S hS h
  have hs : edgeColours s = v := by
    funext l
    fin_cases l
    exacts [hv 3 1, hv 3 0, hv 3 2, hv 0 2, hv 0 0, hv 1 0]
  rw [hs, hv]

variable (S hS ψ φ ε) in
/-- **The point labels of the orbifold datum exist.** -/
theorem exists_isSphericalPointDefect : ∃ x, IsSphericalPointDefect S hS ψ φ ε x := by
  classical
  have hT : IsDefectSphere (eulerRTData k).adjacency (i := 0) (signedSphere S ψ φ ε) := by
    rcases Int.units_eq_one_or ε with rfl | rfl
    exacts [isDefectSphere_datumSphere S ψ φ, (isDefectSphere_datumSphere S ψ φ).reverse]
  let T : DefectObj (eulerRTData k) := ⟨_, hT.1⟩
  obtain ⟨y, hy⟩ := exists_pointLabel ψ φ hS ε
  have hM : ((TrivialRT.toPointed k).obj T).complex = y.linkModel (-ε) := by
    rw [PointLabel.linkModel, hy.1]
    rcases Int.units_eq_one_or ε with rfl | rfl
    · rfl
    · exact mapLabel_reverse _ _
  have hl := label_linkModel hy hM
  have hμ := number_eq_edgeSlot hy hM
  obtain ⟨μ₀⟩ := nonempty_objectMarking ((TrivialRT.toPointed k).obj T)
  let c (s : Fin 4 → TriangleColour k S) : k :=
    φ ^ 4 * (sphericalPointWeight S hS ε s * ((∏ i, ψ ((s 3).edge S i)) * ψ ((s 0).edge S 0) *
      ψ ((s 0).edge S 2) * ψ ((s 1).edge S 0) : kˣ))
  obtain ⟨x, hx, h⟩ := exists_pointDefect (c := c) (v := edgeColours) (s := id)
    (fun s hs => edge_eq_edgeColours (hS := hS) (ε := ε) fun h0 =>
      hs (mul_eq_zero_of_right _ (mul_eq_zero_of_left h0 _))) hT
    (hasLabels_tetrahedron hl) (isSystem_number hl (hμ μ₀)) (hasUniqueSystem_number hl (hμ μ₀))
  refine ⟨x, T, hx, rfl, fun μ a => ?_⟩
  have hFG := isSystem_number hl (hμ (endFraming fixesStrata_higherLabel T.complex μ))
  obtain ⟨P, hP, hA, -⟩ := exists_points (S := S) (ψ := ψ) (φ := φ) ε
  rw [h μ _ _ hFG, sphericalPointState, mul_sum]
  refine (Finset.sum_apply _ _ _).trans (sum_congr rfl fun s _ => ?_)
  by_cases h0 : sphericalPointWeight S hS ε s = 0
  · simp [c, h0]
  refine (congrArg (c s * ·) (Eq.trans ?_ ((finprod_faces_eq P (fun i => (hP i).1)
    (fun t => (hA t).2) (fun p => if T.complex.orient p.cell = 1 then
      lineCoord ψ φ S (a.2 p) (s (faceNumber p.cell)) else
        lineVec ψ φ S (a.2 p) (s (faceNumber p.cell))) fun t => flagCoord N (a.1 t)
          (edgeColours s (edgeNumber t.cell))).symm.trans (finprod_congr fun q => ?_)))).trans
            (mul_assoc _ _ _)
  · exact congrArg₂ (· * ·)
      (finprod_comp_equiv (surfaceCell fixesStrata_higherLabel T.complex)).symm
      (finprod_comp_equiv (lineCell fixesStrata_higherLabel T.complex)).symm
  · have hq : faceNumber q.1.2.cell = q.1.1 :=
      (congrArg faceNumber q.2).trans (faceNumber_oppositeFace _)
    have ht (t : {t : SurfaceCell T.complex // q.1.2.cell ⊆ t.cell}) :
        edgeColours s (edgeNumber t.1.cell) =
          (s q.1.1).edge S (Fin.ofNat 3 ((μ q.1.2).number t)) := by
      rw [edge_eq_edgeColours h0, ← hq]
      exact congrArg _ (hFG.apply_eq (lineCell fixesStrata_higherLabel T.complex q.1.2)
        (sheets fixesStrata_higherLabel q.1.2 t))
    simp only [ht, hq]
    rfl

end FurtherNotions.OrbifoldDatum
