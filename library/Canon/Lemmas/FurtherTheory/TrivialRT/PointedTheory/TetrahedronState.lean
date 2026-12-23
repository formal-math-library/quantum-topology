import Canon.DefectTQFT.TuraevViro.OrbifoldDatum
import Canon.Lemmas.DefectTQFT.TrivialRT.Diagonal.Exponents
import Canon.Lemmas.DefectTQFT.TrivialRT.Diagonal.Owners
import Canon.Lemmas.DefectTQFT.TrivialRT.Diagonal.PointFaces
import Canon.Lemmas.FurtherTheory.TrivialRT.DualRegions
import Canon.Lemmas.FurtherTheory.TrivialRT.PointedTheory.BallCells
import Canon.Lemmas.FurtherTheory.TrivialRT.PointedTheory.TetrahedronBall
import Canon.Lemmas.FurtherTheory.TrivialRT.EulerValue.Framings

/-!
# The state of the ball around a point dual to a tetrahedron

The ball around a point of the orbifold datum of a spherical category is the dual of a tetrahedron.
With diagonal weights its state sum is a sum over the colours of the four faces.

## Main results

* `FurtherTheory.stateSum_ball`: the state sum of the ball is the state of the point label.
-/

universe u v₁ u₁

open CategoryTheory MonoidalCategory Finset DefectTQFT DefectTQFT.StratifiedComplex
  DefectTQFT.Ribbonisation

noncomputable section

namespace FurtherTheory

open DatumSphere Diagonal DualCells

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsAdditiveSpherical k C] {n : ℕ} {S : Fin n → C}
  {hS : ∀ i, IsSimpleObject k (S i)} {ψ : Fin n → kˣ} {φ : kˣ} {ε : ℤˣ}
  {A : OrbifoldLabels (_root_.trivialRTData k)} {D : StratifiedComplex (trivialRTLabel k) 0}

theorem orderEmbOfFin_univ_four (h : (univ : Finset (Fin 4)).card = 4) (i : Fin 4) :
    univ.orderEmbOfFin h i = i :=
  (congrFun (orderEmbOfFin_unique h (f := id) (fun _ => mem_univ _) strictMono_id) i).symm

theorem barycentreNumber_univ : barycentreNumber (univ : Finset (Fin 4)) = 15 := by decide

theorem barycentreNumber_erase :
    ∀ i : Fin 4, barycentreNumber (univ.erase i) = oppositeFace i := by decide

/-- The number of the edge of the slot `j` of the face opposite to `i`. -/
abbrev slotNumber (i : Fin 4) (j : Fin 3) : ℕ := barycentreNumber (slotEdge i j)

section Cells

variable (hD : D = A.dualComplex 0 (N := 4) ⊤ fun _ => ε)
include hD

/-- An edge of a line of the dual of a tetrahedron. -/
theorem exists_lineCell_eq (l : LineCell D) : ∃ i, l.cell = {oppositeFace i, 15} := by
  subst hD
  obtain ⟨T, σ, -, hT, h4, -, hl, -⟩ := exists_lineChain _ _ A l
  obtain rfl : σ = univ := (card_eq_iff_eq_univ σ).1 h4
  obtain ⟨i, hi, -⟩ := exists_face hT h4 (subset_univ T)
  have : T = univ.erase i := by
    rw [hi]
    ext x
    simp [orderEmbOfFin_univ_four]
  exact ⟨i, by rw [hl, this, chainCell, image_insert, image_singleton, barycentreNumber_univ,
    barycentreNumber_erase]⟩

/-- The labels of the surfaces and lines of the dual of a tetrahedron. -/
theorem label_eq_of_dualComplex :
    (∀ t : SurfaceCell D, t.label = A.label 1) ∧ ∀ l : LineCell D, l.label = A.label 0 := by
  subst hD
  refine ⟨fun t => ?_, fun l => ?_⟩
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, ht⟩ := exists_surfaceChain _ _ A t
    exact ht
  · obtain ⟨-, -, -, -, -, -, -, hl⟩ := exists_lineChain _ _ A l
    exact hl

/-- A triangle of a surface of the dual of a tetrahedron. -/
theorem exists_surfaceCell_eq (t : SurfaceCell D) :
    ∃ i j, t.cell = {slotNumber i j, oppositeFace i, 15} := by
  subst hD
  obtain ⟨e, T, σ, hσ, he, hT, h4, heT, hTσ, ht, -⟩ := exists_surfaceChain _ _ A t
  obtain ⟨l, hl⟩ := exists_lineCell (sgn := fun _ => ε) A hσ hT h4 hTσ
  obtain ⟨j, hj⟩ := exists_sheetEdge hT h4 hl t (by
    rw [hl, ht, chainCell_subset_chainCell]
    exact subset_insert _ _)
  obtain rfl : σ = univ := (card_eq_iff_eq_univ σ).1 h4
  obtain ⟨i, hi, hij⟩ := exists_face hT h4 (subset_univ T)
  have h' : ∀ s : Finset (Fin 4), s.image (univ.orderEmbOfFin h4) = s := fun s => by
    ext x
    simp [orderEmbOfFin_univ_four]
  rw [h'] at hi
  exact ⟨i, j, by rw [hj, hij j, h', hi, chainCell, image_insert, image_insert, image_singleton,
    barycentreNumber_univ, barycentreNumber_erase]⟩

omit [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] in
/-- The numbers of the sheets at a line of the dual of a tetrahedron. -/
theorem number_eq_of_cell_eq (hline : (A.label 0 : trivialRTLabel k 1) = sphericalLine S ψ φ)
    {l : LineCell D} {i : Fin 4} (hl : l.cell = {oppositeFace i, 15}) (m : Marking l) (j : Fin 3)
    (t : {t : SurfaceCell D // l.cell ⊆ t.cell})
    (ht : t.1.cell = {slotNumber i j, oppositeFace i, 15}) : (m.number t : ℕ) = j := by
  subst hD
  have hT : (univ.erase i).card = 3 := by rw [card_erase_of_mem (mem_univ i)]; rfl
  have h4 : (univ : Finset (Fin 4)).card = 4 := rfl
  have h' : ∀ s : Finset (Fin 4), s.image (univ.orderEmbOfFin h4) = s := fun s => by
    ext x
    simp [orderEmbOfFin_univ_four]
  obtain ⟨i', hi, hij⟩ := exists_face hT h4 (subset_univ _)
  rw [h'] at hi
  obtain rfl : i = i' := by
    by_contra hne
    exact notMem_erase i' univ (hi ▸ mem_erase.2 ⟨Ne.symm hne, mem_univ _⟩)
  refine DualCells.number_eq (T := univ.erase i) (σ := univ) hT h4 ?_ (subset_univ _) hline m j t ?_
  · rw [hl, chainCell, image_insert, image_singleton, barycentreNumber_univ, barycentreNumber_erase]
  · rw [ht, hij j, h', chainCell, image_insert, image_insert, image_singleton,
      barycentreNumber_univ, barycentreNumber_erase]

/-- The contraction at the barycentre of a tetrahedron. -/
theorem exists_pointWeight_eq (hline : (A.label 0 : trivialRTLabel k 1) = sphericalLine S ψ φ)
    (hpos : IsSphericalPointLabel S hS ψ φ 1 A.pos)
    (hneg : IsSphericalPointLabel S hS ψ φ (-1) A.neg)
    {M M' : StratifiedComplex (trivialRTLabel k) 1} {fi fo : ℕ → ℕ} {μ : ObjectMarking M}
    {ν : ObjectMarking M'} (d : Decoration D fi fo μ ν) (z : PointVertex D) :
    z.1.1 = 15 ∧ ∃ E : Fin 4 ≃ {e : LineCell D // z.1.1 ∈ e.cell},
      (∀ i, (E i).1.cell = {oppositeFace i, 15}) ∧
        ∀ x, d.1.pointWeight x z = ∑ s, sphericalPointWeight S hS ε s *
          ∏ i, siteKernel S ψ φ (E i).1 z.1.1 (GraphChoices.endIndex x (E i).1 z.1.1) (s i) := by
  subst hD
  obtain ⟨σ, h4, -, hz, E, hE, hx⟩ := DualCells.exists_pointWeight_eq hline hpos hneg d z
  obtain rfl : σ = univ := (card_eq_iff_eq_univ σ).1 h4
  refine ⟨hz.trans barycentreNumber_univ, E, fun i => (hE i).trans ?_, hx⟩
  rw [orderEmbOfFin_univ_four, chainCell, image_insert, image_singleton, barycentreNumber_univ,
    barycentreNumber_erase]

/-- The edge of a triangle of a surface lies in its simplices inside the surface. -/
theorem slotNumber_mem {s : Finset ℕ} {σ : SurfaceLabel k} (hs : D.label s = some ⟨2, σ⟩)
    {i : Fin 4} {j : Fin 3} (h : s ⊆ {slotNumber i j, oppositeFace i, 15}) :
    slotNumber i j ∈ s := by
  subst hD
  obtain ⟨c, rfl, hc, hsmall, hx⟩ := exists_chainCell _ _ A hs
  obtain ⟨hmem, -⟩ := dualCell_mem_subset _ hc
  have h2 : (dualCell c).card = 2 := by
    have := congrArg (fun z : Σ i, trivialRTLabel k i => (z.1 : ℕ)) hx
    simp only [stratum_fst A (card_pos.2 (PreAbstractSimplicialComplex.isRelLowerSet_faces _
      (hc.2.1 _ hmem)).1) (hsmall _ hmem)] at this
    change (2 : ℕ) = _ at this
    have := hsmall _ hmem
    omega
  have h' := h (barycentreNumber_mem_chainCell.2 hmem)
  rw [mem_insert, mem_insert, mem_singleton, ← barycentreNumber_erase, ← barycentreNumber_univ,
    barycentreNumber_inj, barycentreNumber_inj, barycentreNumber_inj] at h'
  rcases h' with h' | h' | h'
  · exact barycentreNumber_mem_chainCell.2 (h' ▸ hmem)
  · rw [h', card_erase_of_mem (mem_univ i)] at h2
    exact absurd h2 (by decide)
  · rw [h'] at h2
    exact absurd h2 (by decide)

/-- The barycentre of an edge lies inside a surface. -/
theorem label_slotNumber (i : Fin 4) (j : Fin 3) :
    D.label {slotNumber i j} = some ⟨2, A.label 1⟩ := by
  subst hD
  have h2 : (slotEdge i j).card = 2 := (slotEdge_spec i j).1
  have hc : ({slotEdge i j} : Finset (Finset (Fin 4))) ∈
      (barycentricSubdivision (⊤ : PreAbstractSimplicialComplex (Fin 4))).faces :=
    ⟨singleton_nonempty _, fun s hs => mem_singleton.1 hs ▸ card_pos.1 (by omega), by simp⟩
  have h := label_chainCell _ (fun _ => ε) A hc (by simp [h2])
  rw [dualCell_eq _ hc (mem_singleton_self _) (by simp), h2, chainCell, image_singleton] at h
  exact h

end Cells

section Ends

variable {O M : StratifiedComplex (trivialRTLabel k) 1} (hO : ∀ s, s ∉ O.faces)
  (hM : ∀ s, s ∈ M.faces ↔ s ∈ D.faces ∧ 15 ∉ s)
include hO hM

/-- The weight of a simplex of the ball. -/
theorem simplexWeight_ball {s : Finset ℕ} (hs : s ∈ D.faces) :
    simplexWeight O M id id s = if 15 ∈ s then 2 else 1 := by
  have h : s ∈ (·.image id) '' O.faces ∨ s ∈ (·.image id) '' M.faces ↔ 15 ∉ s := by
    refine ⟨?_, fun h => .inr ⟨s, (hM s).2 ⟨hs, h⟩, image_id⟩⟩
    rintro (⟨t, ht, -⟩ | ⟨t, ht, rfl⟩)
    exacts [absurd ht (hO t), fun h => ((hM t).1 ht).2 (image_id (s := t) ▸ h)]
  unfold simplexWeight
  by_cases h15 : 15 ∈ s
  · rw [if_neg fun h' => h.1 h' h15, if_pos h15]
  · rw [if_pos (h.2 h15), if_neg h15]

/-- The insertions in the four regions of the ball. -/
theorem regionWeight_ball (hD : D = A.dualComplex 0 (N := 4) ⊤ fun _ => ε)
    (hA : (A.label 2 : trivialRTLabel k 3) = ULift.up φ) (g : GraphChoices D) :
    g.regionWeight O M id id = (φ : k) ^ 4 := by
  classical
  subst hD
  have h4 : ∀ s : Finset (Fin 4), s.card ≤ 4 := fun s => (card_le_univ s).trans (by simp)
  rw [regionWeight_dualComplex _ hA (fun s _ => h4 s) (fun m => if m = univ then 2 else 1) ?_ g]
  · have : ∑ v : Fin 4, ∑ s with s ∈ (⊤ : PreAbstractSimplicialComplex (Fin 4)).faces ∧ v ∈ s,
        (-1 : ℤ) ^ s.card * (if s = univ then 2 else 1) = 4 := by
      have h : ∀ v : Fin 4, (univ.filter fun s : Finset (Fin 4) =>
          s ∈ (⊤ : PreAbstractSimplicialComplex (Fin 4)).faces ∧ v ∈ s) =
          univ.filter fun s : Finset (Fin 4) => v ∈ s := fun v => filter_congr fun s _ =>
        ⟨fun h => h.2, fun h => ⟨⟨v, h⟩, h⟩⟩
      simp only [h]
      decide +kernel
    rw [this]
    norm_cast
  · intro c hc m hm hmax
    have hs := label_chainCell _ (fun _ => ε) A hc fun s _ => h4 s
    rw [simplexWeight_ball hO hM (mem_faces.2 (by rw [hs]; rfl)), ← barycentreNumber_univ]
    exact if_congr (barycentreNumber_mem_chainCell.trans
      ⟨fun h => univ_subset_iff.1 (hmax _ h), fun h => h ▸ hm⟩) rfl rfl

end Ends

/-- The faces of a simplex of a surface by their numbers. -/
theorem oppositeFace_mem_iff : ∀ i i' j,
    oppositeFace i ∈ ({slotNumber i' j, oppositeFace i', 15} : Finset ℕ) ↔ i = i' := by
  decide +kernel

/-- The letters of the edges by their numbers. -/
theorem letters_eq_iff : ∀ i j i' j',
    letters i j = letters i' j' ↔ slotNumber i j = slotNumber i' j' := by
  decide +kernel

/-- The edge of a simplex of a surface by its number. -/
theorem slotNumber_mem_iff : ∀ i j i' j',
    slotNumber i j ∈ ({slotNumber i' j', oppositeFace i', 15} : Finset ℕ) ↔
      letters i j = letters i' j' := by
  decide +kernel

/-- The numbers of edges, of faces and of the tetrahedron are different. -/
theorem slotNumber_ne : ∀ i j, slotNumber i j ≠ 15 ∧ oppositeFace i ≠ 15 := by
  decide +kernel

section Weights

variable {O M : StratifiedComplex (trivialRTLabel k) 1} (hO : ∀ s, s ∉ O.faces)
  (hM : ∀ s, s ∈ M.faces ↔ s ∈ D.faces ∧ 15 ∉ s)
  (hD : D = A.dualComplex 0 (N := 4) ⊤ fun _ => ε)
include hO hM hD

omit hO hM in
/-- Simplices that meet inside a surface of the ball have the same colour. -/
theorem colour_interiorPair {v : Fin 6 → Fin n} {κ : SurfaceCell D → Fin n}
    (hκ : ∀ i j t, t.cell = {slotNumber i j, oppositeFace i, 15} → κ t = v (letters i j))
    (q : InteriorPair D) : κ q.1.1 = κ q.1.2.1 := by
  obtain ⟨i, j, hi⟩ := exists_surfaceCell_eq hD q.1.1
  obtain ⟨i', j', hi'⟩ := exists_surfaceCell_eq hD q.1.2.1
  obtain ⟨-, h₁, h₂, ⟨σ, hσ⟩, -⟩ := q.2
  have hmem := h₂ (slotNumber_mem hD hσ (hi ▸ h₁))
  rw [hi', slotNumber_mem_iff] at hmem
  rw [hκ _ _ _ hi, hκ _ _ _ hi', hmem]

omit [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] in
/-- The insertions in the surfaces of the ball, one for each edge of the tetrahedron. -/
theorem prod_surfaceWeights {m : ObjectMarking O} {m' : ObjectMarking M}
    (d : Decoration D id id m m') (h : IsDiagonal S ψ φ D d.1 O M id id)
    (hw : ∀ q : InteriorPair D, simplexWeight O M id id q.1.2.2 = 2) (e₀ : Fin 4 ≃ LineCell D)
    (he₀ : ∀ i, (e₀ i).cell = {oppositeFace i, 15}) [Fintype (SurfaceCell D)]
    [Fintype (InteriorPair D)] [Fintype (EndFlag D id M)] (v : Fin 6 → Fin n)
    (κ : SurfaceCell D → Fin n)
    (hκ : ∀ i j t, t.cell = {slotNumber i j, oppositeFace i, 15} → κ t = v (letters i j)) :
    (∏ t, ψ (κ t) ^ d.1.triangleExponent O M id id t) *
        (∏ q : InteriorPair D, ψ (κ q.1.1) ^ (-simplexWeight O M id id q.1.2.2)) *
        (∏ q : EndFlag D id M, ψ (κ q.1.2) ^ (-1 : ℤ)) = ∏ c, ψ (v c) := by
  classical
  have := Fintype.ofFinite (SurfaceVertex D)
  have : IsEmpty (SurfaceCell O) := ⟨fun t => hO _ t.mem_faces⟩
  have : IsEmpty (EndFlag D id O) := ⟨fun q => isEmptyElim q.1.1⟩
  have : Fintype (EndFlag D id O) := Fintype.ofIsEmpty
  choose I J hIJ using exists_surfaceCell_eq hD
  have hκ' (t) : κ t = v (letters (I t) (J t)) := hκ _ _ _ (hIJ t)
  have hanchor (z : SurfaceVertex D) : slotNumber (I (d.anchor z)) (J (d.anchor z)) = z.1.1 :=
    mem_singleton.1 (slotNumber_mem hD z.2 (hIJ _ ▸ singleton_subset_iff.2 (d.anchor_mem z).1))
  have key := prod_exponents (c := d.1) h κ (colour_interiorPair hD hκ) hw fun t =>
    ⟨⟨t, (e₀ (I t)).cell, by rw [he₀, hIJ]; exact subset_insert _ _, (e₀ (I t)).card_eq⟩,
      ⟨rfl, _, rfl⟩, ?_⟩
  · rw [univ_eq_empty (α := EndFlag D id O), prod_empty, one_mul] at key
    refine key.trans (Fintype.prod_bijective (fun z => letters (I (d.anchor z)) (J (d.anchor z)))
      ⟨fun z z' hzz => ?_, fun c => ?_⟩ _ _ fun z => ?_)
    · have h' := (letters_eq_iff _ _ _ _).1 hzz
      rw [hanchor, hanchor] at h'
      obtain ⟨⟨m, y⟩, hm⟩ := z
      obtain ⟨⟨m', y'⟩, hm'⟩ := z'
      obtain rfl : m = m' := h'
      obtain rfl : y = y' := eq_of_heq (Sigma.mk.inj (Option.some.inj (hm.symm.trans hm'))).2
      rfl
    · obtain ⟨i, j, rfl⟩ := (by decide : ∀ c, ∃ i j, letters i j = c) c
      exact ⟨⟨(slotNumber i j, A.label 1), label_slotNumber hD i j⟩,
        (letters_eq_iff _ _ _ _).2 (hanchor _)⟩
    · rw [simplexWeight_ball hO hM (mem_faces.2 (by rw [z.2]; rfl)), if_neg, zpow_one, hκ']
      rw [mem_singleton, ← hanchor]
      exact (slotNumber_ne _ _).1.symm
  · rintro ⟨t', f, hf, _⟩ ⟨h₁, l, h₂⟩
    obtain rfl : t' = t := h₁
    obtain rfl : f = l.cell := h₂
    obtain ⟨i, rfl⟩ := e₀.surjective l
    have hi := hf (he₀ i ▸ mem_insert_self _ _)
    rw [hIJ, oppositeFace_mem_iff] at hi
    obtain rfl := hi
    rfl

end Weights

section State

variable {O : StratifiedComplex (trivialRTLabel k) 1}
  {K : StratifiedComplex (trivialRTLabels k PEmpty.{u + 2}) 1} {x : trivialRTLabel k 0}
  (hlt : ∀ v ∈ (K.mapLabel higherLabel).vertices, v < 15)
  (hD : ballComplex (K.mapLabel higherLabel) 15 x ε = A.dualComplex 0 (N := 4) ⊤ fun _ => ε)
  (hline : (A.label 0 : trivialRTLabel k 1) = sphericalLine S ψ φ)
  {m : ObjectMarking O} {μ : EndFraming K}
  (d : Decoration (ballComplex (K.mapLabel higherLabel) 15 x ε) id id m
    (endFraming EulerRT.fixesStrata_higherLabel K μ))
  (h : IsDiagonal S ψ φ (ballComplex (K.mapLabel higherLabel) 15 x ε) d.1 O
    (K.mapLabel higherLabel) id id)
include hlt hD hline h

omit [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] in
/-- The coordinates of a state at the boundary of the ball, point by point. -/
theorem finprod_coords_eq (a : EndColouring K)
    (e₀ : Fin 4 ≃ LineCell (ballComplex (K.mapLabel higherLabel) 15 x ε))
    (he₀ : ∀ i, (e₀ i).cell = {oppositeFace i, 15}) (s : Fin 4 → TriangleColour k S)
    (κ : SurfaceCell (ballComplex (K.mapLabel higherLabel) 15 x ε) → Fin n)
    (hκ : ∀ i j t, t.cell = {slotNumber i j, oppositeFace i, 15} → κ t = (s i).edge S j) :
    ∏ᶠ q : {q : Fin 4 × LineCell K // q.2.cell = {oppositeFace q.1}},
        (if K.orient q.1.2.cell = 1 then lineCoord ψ φ S (a.2 q.1.2) (s q.1.1)
          else lineVec ψ φ S (a.2 q.1.2) (s q.1.1)) *
        ∏ᶠ t : {t : SurfaceCell K // q.1.2.cell ⊆ t.cell},
          flagCoord n (a.1 t.1) ((s q.1.1).edge S (Fin.ofNat 3 ((μ q.1.2).number t))) =
      (∏ᶠ q : EndIncidence (ballComplex (K.mapLabel higherLabel) 15 x ε) id
        (K.mapLabel higherLabel), edgeKernel S ψ φ q.1.2.1 q.1.2.2.1
          ((endColouring EulerRT.fixesStrata_higherLabel K a).2 q.1.1) (s (e₀.symm q.1.2.1))) *
        ∏ᶠ q : EndFlag (ballComplex (K.mapLabel higherLabel) 15 x ε) id (K.mapLabel higherLabel),
          flagCoord n ((endColouring EulerRT.fixesStrata_higherLabel K a).1 q.1.1) (κ q.1.2) := by
  classical
  let hf := EulerRT.fixesStrata_higherLabel (k := k)
  have ha : 15 ∉ (K.mapLabel higherLabel).vertices := fun h => lt_irrefl _ (hlt 15 h)
  have hsub : ∀ {i i'} {t : SurfaceCell (ballComplex (K.mapLabel higherLabel) 15 x ε)} {j},
      (e₀ i).cell ⊆ t.cell → t.cell = {slotNumber i' j, oppositeFace i', 15} → i = i' :=
    fun {i i' t j} hit ht => (oppositeFace_mem_iff i i' j).1
      (ht ▸ hit (he₀ i ▸ mem_insert_self _ _))
  have : Fintype {q : Fin 4 × LineCell K // q.2.cell = {oppositeFace q.1}} := Fintype.ofFinite _
  have (p : LineCell K) : Fintype {t : SurfaceCell K // p.cell ⊆ t.cell} := Fintype.ofFinite _
  have := Fintype.ofFinite
    (EndFlag (ballComplex (K.mapLabel higherLabel) 15 x ε) id (K.mapLabel higherLabel))
  have := Fintype.ofFinite
    (EndIncidence (ballComplex (K.mapLabel higherLabel) 15 x ε) id (K.mapLabel higherLabel))
  let p (i : Fin 4) : LineCell K := (lineCell hf K).symm ((ballLine x ε ha).symm (e₀ i))
  have hp : ∀ i, (p i).cell = {oppositeFace i} := fun i => by
    change (e₀ i).cell.erase 15 = _
    rw [he₀, pair_comm, erase_insert (by simpa using (slotNumber_ne i 0).2.symm)]
  simp only [finprod_eq_prod_of_fintype]
  rw [← Fintype.prod_bijective (fun i => ⟨(i, p i), hp i⟩) ⟨?_, ?_⟩ _ _ fun i => rfl,
    prod_mul_distrib]
  · refine congrArg₂ (· * ·) (Fintype.prod_bijective (fun i => ⟨(lineCell hf K (p i),
      ⟨e₀ i, oppositeFace i, he₀ i ▸ mem_insert_self _ _⟩), image_id.trans (hp i)⟩)
      ⟨fun i j hij => ?_, fun q => ?_⟩ _ _ fun i => ?_) ?_
    · exact e₀.injective (congrArg (fun q => q.1.2.1) hij)
    · obtain ⟨⟨q, e, v, hv⟩, hq⟩ := q
      obtain ⟨i, rfl⟩ := e₀.surjective e
      have hq' : q.cell = {v} := image_id.symm.trans hq
      obtain rfl : v = oppositeFace i := (mem_insert.1 (he₀ i ▸ hv)).resolve_right fun h =>
        notMem_of_label ha q.label_eq (hq' ▸ mem_singleton.2 (mem_singleton.1 h).symm)
      exact ⟨i, Subtype.ext (Prod.ext (LineCell.ext_cell ((hp i).trans hq'.symm)) rfl)⟩
    · let q := lineCell hf K (p i)
      have hface := mem_faces.2 (Option.isSome_iff_exists.2 ⟨_, q.label_eq⟩)
      have hlt' : oppositeFace i < 15 :=
        hlt _ (mem_vertices_of_mem hface (hp i ▸ mem_singleton_self _))
      have hor := orient_ballComplex (x := x) (ε := ε) ha
        (t := q.cell) ⟨_, q.label_eq, q.card_eq⟩
      rw [show q.cell = _ from hp i, pair_comm, ← he₀, shuffleSign_singleton_right,
        filter_false_of_mem fun m hm => (mem_singleton.1 hm ▸ hlt').not_gt, card_empty, pow_zero,
        mul_one] at hor
      change _ = -K.orient {oppositeFace i} at hor
      have hhead : GraphChoices.IsHead (e₀ i) (oppositeFace i) ↔ K.orient (p i).cell = 1 := by
        have h15 : ¬ ∀ w ∈ (e₀ i).cell, w ≤ oppositeFace i := fun h =>
          hlt'.not_ge (h 15 (he₀ i ▸ mem_insert_of_mem (mem_singleton_self _)))
        rw [GraphChoices.IsHead, hor, hp, and_iff_right (he₀ i ▸ mem_insert_self _ _),
          iff_false_left h15]
        rcases Int.units_eq_one_or (K.orient {oppositeFace i}) with h | h <;> rw [h] <;> decide
      exact (if_congr hhead.symm rfl rfl).trans (by rw [edgeKernel, e₀.symm_apply_apply]; rfl)
    · rw [← Fintype.prod_sigma' fun i (t : {t : SurfaceCell K // (p i).cell ⊆ t.cell}) =>
        flagCoord n (a.1 t.1) ((s i).edge S (Fin.ofNat 3 ((μ (p i)).number t)))]
      let σ (t : SurfaceCell K) := ballSurface x ε ha (surfaceCell hf K t)
      have hsurf : ∀ i (t : {t : SurfaceCell K // (p i).cell ⊆ t.cell}),
          (e₀ i).cell ⊆ (σ t.1).cell := fun i t => by
        rw [he₀, pair_comm, ← hp]
        exact insert_subset_insert _ t.2
      refine Fintype.prod_bijective (fun q => ⟨(surfaceCell hf K q.2.1, σ q.2.1), by
        rw [image_id]; exact subset_insert _ _⟩) ⟨?_, ?_⟩ _ _ ?_
      · rintro ⟨i, t⟩ ⟨j, t'⟩ htt
        have h₁ : t.1 = t'.1 := (surfaceCell hf K).injective (congrArg (fun q => q.1.1) htt)
        obtain ⟨i', j', ht⟩ := exists_surfaceCell_eq hD (σ t.1)
        obtain rfl : i = j := (hsub (hsurf i t) ht).trans (hsub (h₁ ▸ hsurf j t') ht).symm
        exact Sigma.ext rfl (heq_of_eq (Subtype.ext h₁))
      · rintro ⟨⟨t, t'⟩, htt⟩
        obtain ⟨i, j, ht⟩ := exists_surfaceCell_eq hD t'
        obtain rfl : ballSurface x ε ha t = t' := SurfaceCell.ext_cell (eq_of_subset_of_card_le
          (insert_subset (by simp [ht]) (image_id (s := t.cell) ▸ htt))
          (t'.card_eq.trans (ballSurface x ε ha t).card_eq.symm).le)
        refine ⟨⟨i, (surfaceCell hf K).symm t, ?_⟩, rfl⟩
        rw [hp, singleton_subset_iff]
        have : oppositeFace i ∈ (ballSurface x ε ha t).cell := by simp [ht]
        exact (mem_insert.1 this).resolve_left (slotNumber_ne _ 0).2
      · rintro ⟨i, t⟩
        obtain ⟨i', j, ht⟩ := exists_surfaceCell_eq hD (σ t.1)
        obtain rfl := hsub (hsurf i t) ht
        have hnum := d.turn_out (e₀ i) (lineCell hf K (p i)) (v := oppositeFace i)
          ⟨σ t.1, hsurf i t⟩ (sheets hf _ t) (σ t.1) (image_id.trans (hp i))
          (he₀ i ▸ mem_insert_self _ _) .refl (by rw [image_id]; exact subset_insert _ _)
        rw [rotation_eq (h.line_label _) (d.turn_isSymmetry _ _ (he₀ i ▸ mem_insert_self _ _)),
          number_eq_of_cell_eq hD hline (he₀ i) _ _ _ ht] at hnum
        refine congrArg (flagCoord n _) ((congrArg (TriangleColour.edge S _) (Fin.ext ?_)).trans
          (hκ i j _ ht).symm)
        exact (congrArg (· % 3) hnum.symm).trans (Nat.mod_eq_of_lt j.2)
  · exact fun i j hij => congrArg (fun q => q.1.1) hij
  · rintro ⟨⟨i, q⟩, hq⟩
    exact ⟨i, Subtype.ext (Prod.ext rfl (LineCell.ext_cell ((hp i).trans hq.symm)))⟩

/-- The state sum of the ball around a point of the datum is the state of the point label. -/
theorem stateSum_ball (hO : ∀ s, s ∉ O.faces)
    (hA : (A.label 2 : trivialRTLabel k 3) = ULift.up φ)
    (hpos : IsSphericalPointLabel S hS ψ φ 1 A.pos)
    (hneg : IsSphericalPointLabel S hS ψ φ (-1) A.neg)
    (hw : ∀ q : InteriorPair (ballComplex (K.mapLabel higherLabel) 15 x ε),
      simplexWeight O (K.mapLabel higherLabel) id id q.1.2.2 = 2)
    (i : ObjectColouring O) (a : EndColouring K) :
    d.1.stateSum id id i (endColouring EulerRT.fixesStrata_higherLabel K a) =
      sphericalPointState S hS ψ φ ε μ a := by
  classical
  have ha : 15 ∉ (K.mapLabel higherLabel).vertices := fun h => lt_irrefl _ (hlt 15 h)
  have hM : ∀ s, s ∈ (K.mapLabel higherLabel).faces ↔
      s ∈ (ballComplex (K.mapLabel higherLabel) 15 x ε).faces ∧ 15 ∉ s := fun s => by
    rw [mem_faces_ballComplex]
    constructor
    · intro hs
      have h15 : 15 ∉ s := fun h => ha (mem_vertices_of_mem hs h)
      exact ⟨.inr (by rwa [erase_eq_of_notMem h15]), h15⟩
    · rintro ⟨h | h, h15⟩
      · exact absurd (h ▸ mem_singleton_self 15) h15
      · rwa [erase_eq_of_notMem h15] at h
  choose hz E hE hpoint using exists_pointWeight_eq hD hline hpos hneg d
  have : Fintype (SurfaceCell (ballComplex (K.mapLabel higherLabel) 15 x ε)) :=
    Fintype.ofFinite (SurfaceCell (ballComplex (K.mapLabel higherLabel) 15 x ε))
  have : Fintype (LineCell (ballComplex (K.mapLabel higherLabel) 15 x ε)) :=
    Fintype.ofFinite (LineCell (ballComplex (K.mapLabel higherLabel) 15 x ε))
  rw [stateSum_eq_sum_colours h i _ (fun _ s => sphericalPointWeight S hS ε s) E
    fun x z => hpoint z x, regionWeight_ball hO hM hD hA]
  refine congrArg _ ?_
  let z₀ : PointVertex (ballComplex (K.mapLabel higherLabel) 15 x ε) :=
    ⟨(15, x), (label_ballComplex _).trans (if_pos rfl)⟩
  let e₀ : Fin 4 ≃ LineCell (ballComplex (K.mapLabel higherLabel) 15 x ε) :=
    (E z₀).trans (Equiv.subtypeUnivEquiv fun l => by
      obtain ⟨i, hi⟩ := exists_lineCell_eq hD l
      rw [hi]
      exact mem_insert_of_mem (mem_singleton_self _))
  have he₀ : ∀ i, (e₀ i).cell = {oppositeFace i, 15} := hE z₀
  choose I J hIJ using exists_surfaceCell_eq hD
  have hsub : ∀ t, (e₀ (I t)).cell ⊆ t.cell := fun t => by
    rw [he₀, hIJ]
    exact subset_insert _ _
  refine sum_comm.trans ((Fintype.sum_equiv (e₀.arrowCongr (Equiv.refl _)) _ _ fun s => ?_).symm)
  set ξ : LineCell (ballComplex (K.mapLabel higherLabel) 15 x ε) → TriangleColour k S :=
    e₀.arrowCongr (Equiv.refl _) s with hξ
  have hξs : ∀ i, ξ (e₀ i) = s i := fun i => by simp [hξ]
  let κ t := (s (I t)).edge S (J t)
  have hsheet : ∀ l t, sheetColour h l (ξ l) t = κ t.1 := fun l ⟨t, ht⟩ => by
    obtain ⟨i, rfl⟩ := e₀.surjective l
    have hi := ht (he₀ i ▸ mem_insert_self _ _)
    rw [hIJ, oppositeFace_mem_iff] at hi
    obtain rfl := hi
    rw [sheetColour, hξs]
    exact congrArg (TriangleColour.edge S _)
      (Fin.ext (number_eq_of_cell_eq hD hline (he₀ _) _ _ ⟨t, ht⟩ (hIJ t)))
  rw [Fintype.sum_eq_single κ fun κ' hκ' => ?_]
  swap
  · obtain ⟨t, ht⟩ := Function.ne_iff.1 hκ'
    refine mul_eq_zero_of_left (mul_eq_zero_of_left (mul_eq_zero_of_right _ ?_) _) _
    rw [finprod_eq_prod_of_fintype]
    exact prod_eq_zero (mem_univ (e₀ (I t)))
      (if_neg fun h' => ht ((h' ⟨t, hsub t⟩).trans (hsheet _ _)))
  have : IsEmpty (SurfaceCell O) := ⟨fun t => hO _ t.mem_faces⟩
  have : IsEmpty (LineCell O) :=
    ⟨fun t => hO _ (mem_faces.2 (Option.isSome_iff_exists.2 ⟨_, t.label_eq⟩))⟩
  have : IsEmpty (EndFlag (ballComplex (K.mapLabel higherLabel) 15 x ε) id O) :=
    ⟨fun q => isEmptyElim q.1.1⟩
  have : IsEmpty (EndIncidence (ballComplex (K.mapLabel higherLabel) 15 x ε) id O) :=
    ⟨fun q => isEmptyElim q.1.1⟩
  have : IsEmpty (GraphChoices.LineVertex (ballComplex (K.mapLabel higherLabel) 15 x ε) O
      (K.mapLabel higherLabel) id id) := ⟨fun z => by
    obtain ⟨⟨v, y⟩, hv, -, hv'⟩ := z
    refine hv' ⟨{v}, (hM _).2 ⟨mem_faces.2 (by rw [hv]; rfl), fun h15 => ?_⟩, image_id⟩
    obtain rfl : 15 = v := mem_singleton.1 h15
    rw [label_ballComplex, if_pos rfl] at hv
    exact absurd (Sigma.mk.inj (Option.some.inj hv)).1 (by decide)⟩
  let _ : Unique (PointVertex (ballComplex (K.mapLabel higherLabel) 15 x ε)) := ⟨⟨z₀⟩, fun z => by
    obtain ⟨⟨v, y⟩, hv⟩ := z
    obtain rfl : v = 15 := hz ⟨(v, y), hv⟩
    obtain rfl : y = x := eq_of_heq (Sigma.mk.inj (Option.some.inj (hv.symm.trans z₀.2))).2
    rfl⟩
  have hsheets : ∀ l, (∀ t : {t : SurfaceCell (ballComplex (K.mapLabel higherLabel) 15 x ε) //
      l.cell ⊆ t.cell}, κ t.1 = sheetColour h l (ξ l) t) = True := fun l =>
    eq_true fun t => (hsheet l t).symm
  have hdefault : (fun i => ξ (E default i).1) = s := funext hξs
  simp only [flagWeight, siteWeight, finprod_of_isEmpty, one_mul, finprod_unique, hdefault, hsheets,
    if_true, finprod_one, mul_one]
  by_cases hW : sphericalPointWeight S hS ε s = 0
  · simp only [hW, zero_mul, mul_zero]
  obtain ⟨v, hv⟩ := exists_colour S hS hW
  have hκ : ∀ i j t, t.cell = {slotNumber i j, oppositeFace i, 15} → κ t = v (letters i j) :=
    fun i j t ht => (hv _ _).trans (congrArg v ((slotNumber_mem_iff _ _ _ _).1
      (ht ▸ hIJ t ▸ mem_insert_self _ _)))
  have := Fintype.ofFinite (InteriorPair (ballComplex (K.mapLabel higherLabel) 15 x ε))
  have := Fintype.ofFinite
    (EndFlag (ballComplex (K.mapLabel higherLabel) 15 x ε) id (K.mapLabel higherLabel))
  have := Fintype.ofFinite
    (EndIncidence (ballComplex (K.mapLabel higherLabel) 15 x ε) id (K.mapLabel higherLabel))
  have hexp := congrArg Units.val (prod_surfaceWeights hO hM hD d h hw e₀ he₀ v κ hκ)
  have hsix : (∏ i, ψ ((s 3).edge S i)) * ψ ((s 0).edge S 0) * ψ ((s 0).edge S 2) *
      ψ ((s 1).edge S 0) = ∏ c, ψ (v c) := by
    rw [Fin.prod_univ_six, Fin.prod_univ_three]
    simp only [hv]
    change ψ (v 1) * ψ (v 0) * ψ (v 2) * ψ (v 4) * ψ (v 3) * ψ (v 5) =
      ψ (v 0) * ψ (v 1) * ψ (v 2) * ψ (v 3) * ψ (v 4) * ψ (v 5)
    ac_rfl
  rw [← hsix] at hexp
  simp only [Units.val_mul, Units.coe_prod] at hexp
  simp only [finprod_eq_prod_of_fintype, prod_mul_distrib,
    prod_congr rfl fun q _ => if_pos (colour_interiorPair hD hκ q)]
  refine (congrArg _ (finprod_coords_eq hlt hD hline d h a e₀ he₀ s κ fun i j t ht =>
    (hκ i j t ht).trans (hv i j).symm)).trans ?_
  have hξ' : ∀ l, s (e₀.symm l) = ξ l := fun _ => rfl
  simp only [finprod_eq_prod_of_fintype, hξ', Units.val_mul, Units.coe_prod, ← hexp]
  ring

end State

end FurtherTheory
