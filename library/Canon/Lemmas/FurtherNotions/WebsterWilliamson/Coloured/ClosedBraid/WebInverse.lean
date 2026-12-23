import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.ClosedBraid.WebMap

/-!
# From the web of a closed braid back to its diagram

The quotient stack of the web of a closed braid has a map to that of the diagram. It multiplies the
matrices of the two vertices of a level.

## Main definitions

* `WebsterWilliamson.webClosedBraidMap i k`: the map of the quotient stacks.

## Main results

* `WebsterWilliamson.isEquivalence_webClosedBraidMap`: it is an equivalence.
-/

open Matrix Soergel Braid.BraidGroup

noncomputable section

namespace WebsterWilliamson

namespace QuotientStack.Map

variable {k : Type} [CommRing k] {S T : QuotientStack k} {φ : Map S T} {ψ : Map T S}

/-- A left inverse of an equivalence of quotient stacks is an equivalence. -/
theorem IsEquivalence.of_leftInverse (hφ : φ.IsEquivalence)
    (h : ∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A), ψ.onPoints (φ.onPoints x) = x)
    (h' : ∀ (A : Type) [CommRing A] [Algebra k A] (g : S.Group A),
      ψ.onGroup A (φ.onGroup A g) = g) : ψ.IsEquivalence := fun A _ _ ↦ by
  refine ⟨fun a b g hab ↦ ?_, fun x ↦ ⟨φ.onPoints x, 1, by rw [one_smul, h]⟩⟩
  obtain ⟨x, s, rfl⟩ := (hφ A).2 a
  obtain ⟨y, t, rfl⟩ := (hφ A).2 b
  rw [ψ.onPoints_smul, ψ.onPoints_smul, h, h] at hab
  let g' := (ψ.onGroup A t)⁻¹ * g * ψ.onGroup A s
  have hg' : g' • x = y := by rw [mul_smul, mul_smul, hab, inv_smul_smul]
  refine ⟨t * φ.onGroup A g' * s⁻¹, ⟨?_, ?_⟩, fun u ⟨hu, hu'⟩ ↦ ?_⟩
  · rw [mul_smul, inv_smul_smul, mul_smul, ← φ.onPoints_smul, hg']
  · simp [h', g', mul_assoc]
  · obtain ⟨v, ⟨-, hv⟩, -⟩ := (hφ A).1 x y (t⁻¹ * u * s) (by
      rw [mul_smul, mul_smul, hu, inv_smul_smul])
    have : v = g' := by rw [← h' A v, hv, map_mul, map_mul, map_inv, hu']
    rw [← this, hv]
    group

end QuotientStack.Map

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)}
  (i : Quotient (Equiv.Perm.SameCycle.setoid (nextEdge w)) → ℕ) {A : Type} [CommRing A]

/-- The matrices of the edges of a closed braid are block diagonal matrices for the levels. -/
def edgeEquiv : (closedBraid w i).EdgeGroup A ≃* ∀ t,
    blockSubgroup (intervals (N := ∑ q, levelLabels i 0 q) (colourStarts (levelLabels i t))) A :=
  .ofBijective (MonoidHom.pi (edgeMatrix i)) <| Function.bijective_iff_existsUnique _ |>.2 fun M ↦
    let ⟨g, hg, hg'⟩ := existsUnique_edgeMatrix i M
    ⟨g, funext hg, fun g' h ↦ hg' g' (congrFun h)⟩

/-- The matrices of the vertices of a closed braid are block diagonal matrices for the levels. -/
def vertexEquiv : (closedBraid w i).VertexSpace A ≃*
    ∀ t, blockSubgroup ((colouredWeb (levelLabels i 0) w).vertex (levelVertex w t)) A :=
  .ofBijective (MonoidHom.pi (vertexMatrix i)) <| Function.bijective_iff_existsUnique _ |>.2 fun M ↦
    let ⟨x, hx, hx'⟩ := existsUnique_vertexMatrix i M
    ⟨x, funext hx, fun x' h ↦ hx' x' (congrFun h)⟩

/-- The matrices of the edges of the web at the levels of the diagram. -/
def levelEdges : (colouredWeb (levelLabels i 0) w).EdgeMatrices A →* ∀ t,
    blockSubgroup (intervals (N := ∑ q, levelLabels i 0 q) (colourStarts (levelLabels i t))) A :=
  MonoidHom.pi fun t ↦ (Subgroup.inclusion (blockSubgroup_intervals_le
    ((setOf_colourStarts_eq i (letterStart w t)).trans
      (congrArg (colourStarts <| levelLabels i ·) (webLevel_letterStart t))).superset)).comp
        (Pi.evalMonoidHom _ (letterStart w t))

/-- The product of the matrices of the vertices of the web at a level of the diagram. -/
def levelVertices (y : (colouredWeb (levelLabels i 0) w).VertexMatrices A)
    (t : Fin (w.length + 1)) :
    blockSubgroup ((colouredWeb (levelLabels i 0) w).vertex (levelVertex w t)) A :=
  Fin.lastCases (motive := fun t ↦
    blockSubgroup ((colouredWeb (levelLabels i 0) w).vertex (levelVertex w t)) A) 1 (fun c ↦
      ⟨(y (letterStart w c.castSucc)).1, blockSubgroup_intervals_le (by
        have h := congrArg colourStarts
          ((wordColours_letterStart (levelLabels i 0) w 0 _).trans (endColours_take i c.castSucc))
        exact (colourStarts_subset (levelBlockSizes_castSucc i c)).trans h.superset) (y _).2⟩) t *
      y (levelVertex w t)

theorem levelVertices_last (y : (colouredWeb (levelLabels i 0) w).VertexMatrices A) :
    (levelVertices i y (Fin.last _)).1 = (y (letterStart w (Fin.last _))).1 := by
  rw [levelVertices, Fin.lastCases_last, one_mul]
  exact congrArg (fun a ↦ (y a).1) levelVertex_last

theorem levelVertices_castSucc (y : (colouredWeb (levelLabels i 0) w).VertexMatrices A)
    (c : Fin w.length) : (levelVertices i y c.castSucc).1 =
      (y (letterStart w c.castSucc)).1 * (y (letterMiddle w c)).1 := by
  rw [levelVertices, Fin.lastCases_castSucc, Subgroup.coe_mul]
  exact congrArg (fun a ↦ _ * (y a).1) (levelVertex_castSucc c)

variable (k : Type) [CommRing k]

variable {k} in
theorem levelVertices_smul [Algebra k A]
    (u : ((colouredWeb (levelLabels i 0) w).stack k).Group A)
    (y : ((colouredWeb (levelLabels i 0) w).stack k).Points A) (t : Fin (w.length + 1)) :
    (levelVertices i (u • y) t).1 = (levelEdges i u t).1 * (levelVertices i y t).1 *
      (levelEdges i u (t + 1)).1⁻¹ := by
  let W := colouredWeb (levelLabels i 0) w
  let U (x : Fin (2 * w.length + 1)) : GL (Fin _) A := (W.group A u x).1
  let Y (a : Fin (2 * w.length + 1)) : GL (Fin _) A := (W.points A y a).1
  have h (a : Fin (2 * w.length + 1)) :
      (W.points A (u • y) a).1 = U a * Y a * (U (a + 1))⁻¹ := congr(($(W.points_smul u y a)).1)
  change _ = U (letterStart w t) * _ * (U (letterStart w (t + 1)))⁻¹
  induction t using Fin.lastCases with
  | last =>
    have h' : letterStart w (Fin.last _) + 1 = letterStart w 0 := Fin.last_add_one _
    refine (levelVertices_last i _).trans ((h _).trans ?_)
    rw [h', Fin.last_add_one]
    exact congrArg (_ * · * _) (levelVertices_last i y).symm
  | cast c =>
    refine (levelVertices_castSucc i _ c).trans ((congrArg₂ (· * ·) (h _) (h _)).trans ?_)
    rw [letterStart_add_one, letterMiddle_add_one, Fin.coeSucc_eq_succ]
    refine Eq.trans ?_ (congrArg (_ * · * _) (levelVertices_castSucc i y c).symm)
    change _ = _ * (Y _ * Y _) * _
    group

theorem edgeMatrix_edgeEquiv_symm (M) (t : Fin (w.length + 1)) :
    edgeMatrix (A := A) i t ((edgeEquiv i).symm M) = M t :=
  congrFun ((edgeEquiv i).apply_symm_apply M) t

theorem vertexMatrix_vertexEquiv_symm (M) (t : Fin (w.length + 1)) :
    vertexMatrix (A := A) i t ((vertexEquiv i).symm M) = M t :=
  congrFun ((vertexEquiv i).apply_symm_apply M) t

/-- The quotient stack of the web of a closed braid as that of the diagram. -/
def webClosedBraidMap : QuotientStack.Map ((colouredWeb (levelLabels i 0) w).stack k)
    (diagramStack (closedBraid w i) k) where
  onGroup A _ _ := (edgeEquiv i).symm.toMonoidHom.comp (levelEdges i)
  onPoints y := (vertexEquiv i).symm (levelVertices i y)
  onGroup_mapGroup f u := (edgeEquiv i).symm_apply_eq.2 <| funext fun t ↦ by
    have h := edgeMatrix_edgeEquiv_symm i (levelEdges i u) t
    exact (congrArg (blockSubgroup.map _ f.toRingHom) h.symm).trans
      (map_edgeMatrix i f.toRingHom t _)
  onPoints_mapPoint f y := (vertexEquiv i).symm_apply_eq.2 <| funext fun t ↦ by
    have h := vertexMatrix_vertexEquiv_symm i (levelVertices i y) t
    refine Eq.trans ?_ ((congrArg (blockSubgroup.map _ f.toRingHom) h.symm).trans
      (map_vertexMatrix i f.toRingHom t _))
    induction t using Fin.lastCases with
    | last =>
      refine Subtype.ext ((levelVertices_last i _).trans ?_)
      exact congrArg (GeneralLinearGroup.map f.toRingHom) (levelVertices_last i y).symm
    | cast c =>
      refine Subtype.ext ((levelVertices_castSucc i _ c).trans ?_)
      exact (map_mul (GeneralLinearGroup.map f.toRingHom) _ _).symm.trans
        (congrArg (GeneralLinearGroup.map f.toRingHom) (levelVertices_castSucc i y c).symm)
  onPoints_smul u y := (vertexEquiv i).symm_apply_eq.2 <| funext fun t ↦ Subtype.ext <| by
    have h (t) := edgeMatrix_edgeEquiv_symm i (levelEdges i u) t
    have h' := vertexMatrix_vertexEquiv_symm i (levelVertices i y) t
    refine (levelVertices_smul i u y t).trans (Eq.trans ?_ (vertexMatrix_smul i _ _ t).symm)
    exact congr(($(h t)).1 * ($h').1 * ($(h (t + 1))).1⁻¹).symm

variable {k} in
/-- The map back is a left inverse on the spaces. -/
theorem webClosedBraidMap_onPoints [Algebra k A]
    (x : (diagramStack (closedBraid w i) k).Points A) :
    (webClosedBraidMap i k).onPoints ((closedBraidWebMap i k).onPoints x) = x :=
  (vertexEquiv i).symm_apply_eq.2 <| funext fun t ↦ Subtype.ext <| by
    have h (a) (ha : levelVertex w t = a) :
        (webVertices i x a).1 = (vertexMatrix i t x).1 := ha ▸ webVertices_levelVertex i x t
    induction t using Fin.lastCases with
    | last => exact (levelVertices_last i _).trans (h _ levelVertex_last)
    | cast c =>
      have h' := congrArg Subtype.val (webVertices_letterStart i x c)
      refine (levelVertices_castSucc i _ c).trans ((congrArg₂ (· * ·) h'
        (h _ (levelVertex_castSucc c))).trans ?_)
      exact one_mul _

theorem levelEdges_apply (u : (colouredWeb (levelLabels i 0) w).EdgeMatrices A)
    (t : Fin (w.length + 1)) : (levelEdges i u t).1 = (u (letterStart w t)).1 := rfl

theorem webEdges_apply (g : (closedBraid w i).EdgeGroup A) (x : Fin (2 * w.length + 1)) :
    (webEdges i g x).1 = (edgeMatrix i (webLevel x) g).1 := rfl

theorem levelEdges_webEdges (g : (closedBraid w i).EdgeGroup A) :
    levelEdges i (webEdges i g) = edgeEquiv i g :=
  funext fun t ↦ Subtype.ext <| by
    rw [levelEdges_apply, webEdges_apply, webLevel_letterStart]
    rfl

variable {k} in
/-- The map back is a left inverse on the groups. -/
theorem webClosedBraidMap_onGroup [Algebra k A] (g : (diagramStack (closedBraid w i) k).Group A) :
    (webClosedBraidMap i k).onGroup A ((closedBraidWebMap i k).onGroup A g) = g :=
  (edgeEquiv i).symm_apply_eq.2 (levelEdges_webEdges i g)

/-- The map back is an equivalence. -/
theorem isEquivalence_webClosedBraidMap : (webClosedBraidMap i k).IsEquivalence :=
  (isEquivalence_closedBraidWebMap i k).of_leftInverse
    (fun _ _ _ ↦ webClosedBraidMap_onPoints i) fun _ _ _ ↦ webClosedBraidMap_onGroup i

variable {k} in
/-- The open cells of the letters correspond to the big Bruhat cells of the crossings. -/
theorem onPoints_mem_bigCell_iff [Algebra k A] {s : Set (Fin w.length)}
    {y : ((colouredWeb (levelLabels i 0) w).stack k).Points A} :
    (∀ c ∈ s, IsUnit (LabelledDiagram.minor c ((webClosedBraidMap i k).onPoints y))) ↔
      ∀ c ∈ s, y ∈ (letterCell (levelLabels i 0) w c k).1 A := by
  have h (c : Fin w.length) :
      (closedBraidWebMap i k).onPoints ((webClosedBraidMap i k).onPoints y) ∈
        (letterCell (levelLabels i 0) w c k).1 A ↔
      y ∈ (letterCell (levelLabels i 0) w c k).1 A := by
    obtain ⟨x, g, rfl⟩ := (isEquivalence_closedBraidWebMap i k A).2 y
    rw [QuotientStack.Map.onPoints_smul, webClosedBraidMap_onPoints,
      QuotientStack.Map.onPoints_smul,
      ((letterCell (levelLabels i 0) w c k).1 A).smul_mem_iff',
      ((letterCell (levelLabels i 0) w c k).1 A).smul_mem_iff']
  refine forall₂_congr fun c _ ↦ Iff.trans ?_ (h c)
  generalize (webClosedBraidMap i k).onPoints y = x
  have h' := forall_eq (a' := c) (p := fun c ↦ IsUnit (LabelledDiagram.minor c x))
  first
  | exact h'.symm.trans (onPoints_mem_letterCell_iff i c x).symm
  | exact (onPoints_mem_letterCell_iff i c x).symm

end WebsterWilliamson
