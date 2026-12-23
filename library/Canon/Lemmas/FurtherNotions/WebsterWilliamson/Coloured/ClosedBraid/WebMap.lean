import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.ClosedBraid.Levels
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.Equivalence
import Canon.StatementNotions.WebsterWilliamson.DiagramCell

/-!
# The diagram of a closed braid and its web

The quotient stack of the diagram of a closed braid is the quotient stack of the web of the coloured
braid, with the same open cells of the letters. Between two letters, the web has one more vertex and
one more edge.

## Main definitions

* `WebsterWilliamson.closedBraidWebMap i k`: the map of the quotient stacks.

## Main results

* `WebsterWilliamson.isEquivalence_closedBraidWebMap`: it is an equivalence.
* `WebsterWilliamson.determinant_letterCorner`: it respects the equations of the cells.
-/

open Matrix Soergel Braid.BraidGroup

noncomputable section

namespace WebsterWilliamson

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)}
  (i : Quotient (Equiv.Perm.SameCycle.setoid (nextEdge w)) → ℕ)

theorem exists_letter_eq (a : Fin (2 * w.length + 1)) :
    (∃ t, letterStart w t = a) ∨ ∃ c, letterMiddle w c = a := by
  obtain ⟨m, h | h⟩ := Nat.even_or_odd' a
  · exact .inl ⟨⟨m, by omega⟩, Fin.ext h.symm⟩
  · exact .inr ⟨⟨m, by omega⟩, Fin.ext h.symm⟩

/-- The level of the diagram of an edge of the web. -/
def webLevel (a : Fin (2 * w.length + 1)) : Fin (w.length + 1) := ⟨a / 2, by omega⟩

@[simp]
theorem webLevel_letterStart (t : Fin (w.length + 1)) : webLevel (letterStart w t) = t :=
  Fin.ext (Nat.mul_div_cancel_left _ two_pos)

@[simp]
theorem webLevel_letterMiddle (c : Fin w.length) : webLevel (letterMiddle w c) = c.castSucc :=
  Fin.ext (by simp [webLevel, letterMiddle]; omega)

theorem colourStarts_wordColours_subset (a x : Fin (2 * w.length + 1)) (h : a = x ∨ a + 1 = x) :
    colourStarts (wordColours (levelLabels i 0) w 0 a) ⊆
      colourStarts (levelLabels i (webLevel x)) := by
  obtain ⟨t, rfl⟩ | ⟨c, rfl⟩ := exists_letter_eq a
  · rw [wordColours_letterStart, endColours_take]
    obtain rfl | rfl := h
    · rw [webLevel_letterStart]
    · induction t using Fin.lastCases with
      | last =>
        have h : letterStart w (Fin.last _) + 1 = letterStart w 0 := Fin.last_add_one _
        rw [h, webLevel_letterStart, levelLabels_last]
      | cast c => rw [letterStart_add_one, webLevel_letterMiddle]
  · have h' := congrArg (levelColours · w[c].1 0) (endColours_take i c.castSucc)
    rw [wordColours_letterMiddle, Pi.zero_apply]
    obtain rfl | rfl := h
    · rw [webLevel_letterMiddle]
      exact colourStarts_subset h'
    · rw [letterMiddle_add_one, webLevel_letterStart]
      refine colourStarts_subset (j := w[c].1) (h'.trans ?_)
      rw [levelLabels_succ, levelColours_adjSwap]

/-- An edge of the web of a closed braid has the strands of its level as blocks. -/
theorem setOf_colourStarts_eq (x : Fin (2 * w.length + 1)) :
    {c | ∃ a, (a = x ∨ a + 1 = x) ∧ c ∈ colourStarts (wordColours (levelLabels i 0) w 0 a)} =
      colourStarts (levelLabels i (webLevel x)) := by
  refine subset_antisymm (fun c ⟨a, h, hc⟩ ↦ colourStarts_wordColours_subset i a x h hc)
    fun c hc ↦ ?_
  obtain ⟨t, rfl⟩ | ⟨d, rfl⟩ := exists_letter_eq x
  · refine ⟨_, .inl rfl, ?_⟩
    rwa [wordColours_letterStart, endColours_take, ← webLevel_letterStart t]
  · refine ⟨_, .inr (letterStart_add_one d), ?_⟩
    rwa [wordColours_letterStart, endColours_take, ← webLevel_letterMiddle d]

theorem webLevel_levelVertex (t : Fin (w.length + 1)) : webLevel (levelVertex w t) = t := by
  induction t using Fin.lastCases <;> simp

theorem levelVertex_injective : Function.Injective (levelVertex w) :=
  Function.LeftInverse.injective webLevel_levelVertex

variable {A : Type} [CommRing A]

/-- The matrices of the edges of the web of a closed braid. -/
def webEdges : (closedBraid w i).EdgeGroup A →*
    (colouredWeb (levelLabels i 0) w).EdgeMatrices A :=
  MonoidHom.pi fun x ↦ (Subgroup.inclusion (blockSubgroup_intervals_le
    (setOf_colourStarts_eq i x).subset)).comp (edgeMatrix i (webLevel x))

/-- The matrices of the vertices of the web of a closed braid. Between two letters, there is the
identity matrix. -/
def webVertices (x : (closedBraid w i).VertexSpace A) :
    (colouredWeb (levelLabels i 0) w).VertexMatrices A := fun a ↦
  ⟨Function.extend (levelVertex w) (fun t ↦ (vertexMatrix i t x).1) 1 a, by
    by_cases h : ∃ t, levelVertex w t = a
    · obtain ⟨t, rfl⟩ := h
      rw [levelVertex_injective.extend_apply]
      exact (vertexMatrix i t x).2
    · rw [Function.extend_apply' _ _ _ h]
      exact one_mem _⟩

theorem webVertices_levelVertex (x : (closedBraid w i).VertexSpace A) (t : Fin (w.length + 1)) :
    (webVertices i x (levelVertex w t)).1 = (vertexMatrix i t x).1 :=
  levelVertex_injective.extend_apply (fun t ↦ (vertexMatrix i t x).1) 1 t

theorem webVertices_letterStart (x : (closedBraid w i).VertexSpace A) (c : Fin w.length) :
    webVertices i x (letterStart w c.castSucc) = 1 := by
  refine Subtype.ext (Function.extend_apply' (fun t ↦ (vertexMatrix i t x).1)
    (1 : Fin (2 * w.length + 1) → GL (Fin _) A) _ ?_)
  rintro ⟨t, ht⟩
  induction t using Fin.lastCases with
  | last =>
    rw [levelVertex_last, letterStart, letterStart, Fin.ext_iff] at ht
    simp at ht
    omega
  | cast d =>
    rw [levelVertex_castSucc, letterMiddle, letterStart, Fin.ext_iff] at ht
    simp at ht
    omega

theorem exists_levelVertex_eq (a : Fin (2 * w.length + 1)) :
    (∃ t, levelVertex w t = a) ∨ ∃ c : Fin w.length, letterStart w c.castSucc = a := by
  obtain ⟨t, rfl⟩ | ⟨c, rfl⟩ := exists_letter_eq a
  · induction t using Fin.lastCases with
    | last => exact .inl ⟨_, levelVertex_last⟩
    | cast c => exact .inr ⟨c, rfl⟩
  · exact .inl ⟨_, levelVertex_castSucc c⟩

theorem webLevel_levelVertex_add_one (t : Fin (w.length + 1)) :
    webLevel (levelVertex w t + 1) = t + 1 := by
  induction t using Fin.lastCases with
  | last =>
    have h : letterStart w (Fin.last _) + 1 = letterStart w 0 := Fin.last_add_one _
    rw [levelVertex_last, h, webLevel_letterStart, Fin.last_add_one]
  | cast c =>
    rw [levelVertex_castSucc, letterMiddle_add_one, webLevel_letterStart, Fin.coeSucc_eq_succ]

theorem vertexMatrix_smul (g : (closedBraid w i).EdgeGroup A) (x : (closedBraid w i).VertexSpace A)
    (t : Fin (w.length + 1)) :
    letI := (closedBraid w i).action A
    (vertexMatrix i t (g • x)).1 =
      (edgeMatrix i t g).1 * (vertexMatrix i t x).1 * (edgeMatrix i (t + 1) g).1⁻¹ := by
  rw [← vertexMatrix_inward, ← vertexMatrix_outward]
  exact congrArg Subtype.val ((map_mul (vertexMatrix i t) _ _).trans
    (congrArg₂ (· * ·) (map_mul (vertexMatrix i t) (fun v ↦ LabelledDiagram.inward v g) x)
      (map_inv (vertexMatrix i t) fun v ↦ LabelledDiagram.outward v g)))

theorem webVertices_smul (g : (closedBraid w i).EdgeGroup A) (x : (closedBraid w i).VertexSpace A)
    (a : Fin (2 * w.length + 1)) :
    letI := (closedBraid w i).action A
    (webVertices i (g • x) a).1 = (edgeMatrix i (webLevel a) g).1 * (webVertices i x a).1 *
      (edgeMatrix i (webLevel (a + 1)) g).1⁻¹ := by
  obtain ⟨t, rfl⟩ | ⟨c, rfl⟩ := exists_levelVertex_eq a
  · rw [webVertices_levelVertex, webVertices_levelVertex, webLevel_levelVertex,
      webLevel_levelVertex_add_one]
    exact vertexMatrix_smul i g x t
  · rw [webVertices_letterStart, webVertices_letterStart, letterStart_add_one, webLevel_letterStart,
      webLevel_letterMiddle]
    simp

variable (k : Type) [CommRing k]

/-- The quotient stack of the diagram of a closed braid as that of its web. -/
def closedBraidWebMap : QuotientStack.Map (diagramStack (closedBraid w i) k)
    ((colouredWeb (levelLabels i 0) w).stack k) where
  onGroup A _ _ := webEdges i
  onPoints x := webVertices i x
  onGroup_mapGroup f g := funext fun x ↦ Subtype.ext congr(
    ($(map_edgeMatrix i f.toRingHom (webLevel x) g)).1).symm
  onPoints_mapPoint f x := funext fun a ↦ by
    obtain ⟨t, rfl⟩ | ⟨c, rfl⟩ := exists_levelVertex_eq a
    · refine Subtype.ext ((webVertices_levelVertex i _ t).trans ?_)
      have h := congr(($(map_vertexMatrix i f.toRingHom t x)).1)
      refine h.symm.trans ?_
      exact congrArg (GeneralLinearGroup.map f.toRingHom) (webVertices_levelVertex i x t).symm
    · refine (webVertices_letterStart i _ c).trans ?_
      exact ((congrArg (blockSubgroup.map _ f.toRingHom) (webVertices_letterStart i x c)).trans
        (map_one _)).symm
  onPoints_smul g x := funext fun a ↦ Subtype.ext (webVertices_smul i g x a)

theorem existsUnique_edgeMatrix (M : ∀ t, blockSubgroup (intervals (N := ∑ q, levelLabels i 0 q)
    (colourStarts (levelLabels i t))) A) :
    ∃! g : (closedBraid w i).EdgeGroup A, ∀ t, edgeMatrix i t g = M t :=
  have := (closedBraid w i).finite
  blockSubgroup.IsBlocks.existsUnique_symm (isBlocks_edge i) M

theorem existsUnique_vertexMatrix (M : ∀ t, blockSubgroup (intervals (N := ∑ q, levelLabels i 0 q)
    (colourStarts (levelBlockSizes w i t))) A) :
    ∃! x : (closedBraid w i).VertexSpace A, ∀ t, vertexMatrix i t x = M t :=
  blockSubgroup.IsBlocks.existsUnique_symm (isBlocks_vertex i) M

variable {i} in
theorem existsUnique_webEdges (u : (colouredWeb (levelLabels i 0) w).EdgeMatrices A)
    (hu : ∀ c : Fin w.length, (u (letterStart w c.castSucc)).1 = (u (letterMiddle w c)).1) :
    ∃! g, webEdges i g = u := by
  have h (x) := blockSubgroup_intervals_le (setOf_colourStarts_eq i x).superset (u x).2
  obtain ⟨g, hg, hg'⟩ := existsUnique_edgeMatrix i fun t ↦
    ⟨(u (letterStart w t)).1, by simpa only [webLevel_letterStart] using h (letterStart w t)⟩
  refine ⟨g, funext fun x ↦ Subtype.ext ?_, fun g' h ↦ hg' g' fun t ↦ Subtype.ext ?_⟩
  · refine congr(($(hg (webLevel x))).1).trans ?_
    obtain ⟨t, rfl⟩ | ⟨c, rfl⟩ := exists_letter_eq x
    · rw [webLevel_letterStart]
    · rw [webLevel_letterMiddle]
      exact hu c
  · refine Eq.trans ?_ congr(($h (letterStart w t)).1)
    exact congrArg (fun t ↦ (edgeMatrix i t g').1) (webLevel_letterStart t).symm

variable {i} in
theorem existsUnique_webVertices (y : (colouredWeb (levelLabels i 0) w).VertexMatrices A)
    (hy : ∀ c : Fin w.length, y (letterStart w c.castSucc) = 1) : ∃! x, webVertices i x = y := by
  obtain ⟨x, hx, hx'⟩ := existsUnique_vertexMatrix i fun t ↦ y (levelVertex w t)
  refine ⟨x, funext fun a ↦ ?_, fun x' h ↦ hx' x' fun t ↦ Subtype.ext ?_⟩
  · obtain ⟨t, rfl⟩ | ⟨c, rfl⟩ := exists_levelVertex_eq a
    · exact Subtype.ext ((webVertices_levelVertex i x t).trans congr(($(hx t)).1))
    · exact (webVertices_letterStart i x c).trans (hy c).symm
  · exact (webVertices_levelVertex i x' t).symm.trans congr(($h (levelVertex w t)).1)

theorem letterMiddle_injective : Function.Injective (letterMiddle w) := fun c d h ↦
  Fin.castSucc_injective _ (by rw [← webLevel_letterMiddle, h, webLevel_letterMiddle])

theorem letterStart_notMem_range (t : Fin (w.length + 1)) :
    letterStart w t ∉ Set.range (letterMiddle w) := by
  rintro ⟨c, hc⟩
  have := Fin.ext_iff.1 hc
  simp only [letterMiddle, letterStart] at this
  omega

/-- The quotient stack of the diagram of a closed braid is that of its web. -/
theorem isEquivalence_closedBraidWebMap : (closedBraidWebMap i k).IsEquivalence := by
  intro A _ _
  let W := colouredWeb (levelLabels i 0) w
  let φ := closedBraidWebMap i k
  have hW (u : (W.stack k).Group A) (y : (W.stack k).Points A) (c : Fin w.length) :
      (W.points A (u • y) (letterStart w c.castSucc)).1 =
        (W.group A u (letterStart w c.castSucc)).1 * (W.points A y (letterStart w c.castSucc)).1 *
          (W.group A u (letterMiddle w c)).1⁻¹ :=
    letterStart_add_one c ▸ congr(($(W.points_smul u y (letterStart w c.castSucc))).1)
  refine ⟨fun x y u hxy ↦ ?_, fun y ↦ ?_⟩
  · have h₁ (x) (c : Fin w.length) : (W.points A (φ.onPoints x) (letterStart w c.castSucc)).1 = 1 :=
      congrArg Subtype.val (webVertices_letterStart i x c)
    obtain ⟨g, hg, hg'⟩ := existsUnique_webEdges (W.group A u) fun c ↦ by
      have h := hW u (φ.onPoints x) c
      rwa [hxy, h₁, h₁, mul_one, eq_comm, mul_inv_eq_one] at h
    replace hg : φ.onGroup A g = u := hg
    refine ⟨g, ⟨?_, hg⟩, fun g' h ↦ hg' g' h.2⟩
    refine (existsUnique_webVertices (webVertices i y) (webVertices_letterStart i y)).unique ?_ rfl
    exact (φ.onPoints_smul g x).trans (hg ▸ hxy)
  · let v (x : W.Edge) : GL (Fin _) A :=
      Function.extend (letterMiddle w) (fun c ↦ (W.points A y (letterStart w c.castSucc)).1⁻¹) 1 x
    have h₀ (t) : v (letterStart w t) = 1 :=
      Function.extend_apply' _ _ _ (letterStart_notMem_range t)
    have h₁ (c) : v (letterMiddle w c) = (W.points A y (letterStart w c.castSucc)).1⁻¹ :=
      letterMiddle_injective.extend_apply _ _ _
    have hv (x) : v x ∈ blockSubgroup (W.edge x) A := by
      obtain ⟨t, rfl⟩ | ⟨c, rfl⟩ := exists_letter_eq x
      · rw [h₀]
        exact one_mem _
      · rw [h₁]
        have h : wordColours (levelLabels i 0) w 0 (letterStart w c.castSucc) =
            levelLabels i (webLevel (letterMiddle w c)) := by
          rw [wordColours_letterStart, endColours_take, webLevel_letterMiddle]
        exact inv_mem (blockSubgroup_intervals_le ((setOf_colourStarts_eq i _).subset.trans
          (congrArg colourStarts h).superset) (W.points A y (letterStart w c.castSucc)).2)
    let u : (W.stack k).Group A := (W.group A).symm fun x ↦ ⟨v x, hv x⟩
    obtain ⟨x, hx, -⟩ := existsUnique_webVertices (W.points A (u⁻¹ • y)) fun c ↦ by
      refine Subtype.ext ((hW _ y c).trans ?_)
      change (v _)⁻¹ * _ * (v _)⁻¹⁻¹ = 1
      rw [h₀, h₁, inv_one, one_mul, inv_inv, mul_inv_cancel]
    replace hx : φ.onPoints x = u⁻¹ • y := hx
    exact ⟨x, u, hx ▸ smul_inv_smul u y⟩

variable {k} [Algebra k A]

theorem det_submatrix_strand (c : Fin w.length) (x : (closedBraid w i).VertexSpace A)
    {μ : Fin n → ℕ} (hμ : μ = levelLabels i c.castSucc) (hN : ∑ q, μ q = ∑ q, levelLabels i 0 q)
    (hN' : ∑ q, (μ ∘ adjSwap n w[c].1) q = ∑ q, levelLabels i 0 q) :
    ((vertexMatrix i c.castSucc x).1.1.submatrix (strand μ (hi n w[c].1) rfl hN)
      (strand (μ ∘ adjSwap n w[c].1) (lo n w[c].1) (Singular.colour_swap_lo μ w[c].1) hN')).det =
        LabelledDiagram.minor (D := closedBraid w i) c x := by
  subst hμ
  have h₀ := (congrArg (fun ν ↦ ∑ r ∈ Finset.Iio (hi n w[c].1), ν r)
    (levelBlockSizes_castSucc i c)).trans (sum_Iio_hi_levelColours _ _)
  have h₁ := sum_Iio_lo w[c].1 fun q hq hq' ↦ congrArg (levelLabels i c.castSucc)
    (Singular.adjSwap_apply_of_ne w[c].1 hq hq')
  refine congrArg det (ext fun r s ↦ ?_)
  refine Eq.trans ?_ ((isBlocks_vertex i c.castSucc).equiv_symm_apply (fun v ↦ x v.1) ⟨.inr c, rfl⟩
    (Fin.natAdd _ r) (Fin.castLE (Nat.le_add_left _ _) s))
  refine congrArg₂ (vertexMatrix i c.castSucc x).1.1 (Fin.ext ?_) (Fin.ext ?_)
  · change ∑ q ∈ Finset.Iio (hi n w[c].1), levelLabels i c.castSucc q + r.1 =
      ∑ q ∈ Finset.Iio (hi n w[c].1), levelBlockSizes w i c.castSucc q +
        (levelLabels i c.castSucc (lo n w[c].1) + r.1)
    rw [h₀, sum_Iio_hi, add_assoc]
  · exact congrArg (· + s.1) (h₁.trans h₀.symm)

/-- The square block of a letter is the block of the last rows and the first columns of the matrix
of the crossing. -/
theorem determinant_letterCorner (c : Fin w.length)
    (x : (diagramStack (closedBraid w i) k).Points A) :
    ((matrixStack.determinant _ k).pullback ((letterCorner (levelLabels i 0) w c).map k)).value
      ((closedBraidWebMap i k).onPoints x) = LabelledDiagram.minor (D := closedBraid w i) c x := by
  have h := (congrArg (fun a ↦ (webVertices i x a).1) (levelVertex_castSucc c)).symm.trans
    (webVertices_levelVertex i x c.castSucc)
  have hμ : Singular.endColours (w.take c) (levelLabels i 0) = levelLabels i c.castSucc :=
    endColours_take i c.castSucc
  refine Eq.trans ?_ (det_submatrix_strand i c x hμ (Singular.sum_endColours _ rfl _)
    ((Equiv.sum_comp _ _).trans (Singular.sum_endColours _ rfl _)))
  exact congrArg (fun M : GL (Fin _) A ↦ (M.1.submatrix _ _).det) h

/-- The open cell of a letter is the big Bruhat cell of its crossing. -/
theorem onPoints_mem_letterCell_iff (c : Fin w.length)
    (x : (diagramStack (closedBraid w i) k).Points A) :
    (closedBraidWebMap i k).onPoints x ∈ (letterCell (levelLabels i 0) w c k).1 A ↔
      IsUnit (LabelledDiagram.minor (D := closedBraid w i) c x) := by
  rw [← determinant_letterCorner]
  rfl

end WebsterWilliamson
