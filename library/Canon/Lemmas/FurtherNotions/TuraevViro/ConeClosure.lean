/-
The triangulated discs closed by one disc along the circle.
-/
import Canon.Lemmas.FurtherNotions.TuraevViro.ConeDisc
import Canon.Lemmas.StringNet.Walk
import Canon.TuraevViro.Extended.TriangulatedBordism

/-!
# The sphere with one disc

The disc with one triangle and the disc with three triangles around its centre are closed by a
disc along the circle, with the corner `0` as marked point.

## Main definitions

* `FurtherNotions.RoundTriangle.closureOfCells`: the cell decomposition given by numbers of the cells.
* `FurtherNotions.RoundTriangle.triangleClosure`, `coneClosure`: the cell decompositions.
* `FurtherNotions.RoundTriangle.triangleSurface`, `coneSurface`: the triangulated surfaces.
-/

open PreAbstractSimplicialComplex TuraevViro

noncomputable section

namespace FurtherNotions.RoundTriangle

/-! ### Decompositions with one disc -/

/-- A triangulated surface closed by one disc, given by a rotation `rot` of the darts and by the
numbers `cell` of the 2-cells to their left: `i` for the triangle `t i`, which is positive when
`e i` is true, and `m` for the disc, whose first side is `b`. -/
def closureOfCells {n m : ℕ} {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)}
    (rot : Equiv.Perm K.Dart) (t : Fin m → K.OrdTriangle) (e : Fin m → Bool)
    (cell : K.Dart → Fin (m + 1)) (b : K.Dart) (ht : Function.Bijective t)
    (he : ∀ i, ![(t i).1.1, (t i).1.2.1, (t i).1.2.2] ∈ P ↔ e i = true)
    (hv : ∀ x : Fin n, ∃ d : K.Dart, d.1.1 = x) (hK : ∀ s ∈ K.faces, s.card ≤ 3)
    (hrot : ∀ d d' : K.Dart, d.1.1 = d'.1.1 ↔ rot.SameCycle d d')
    (hcell : ∀ d d' : K.Dart, cell d = cell d' ↔ (rot⁻¹ * Dart.flip K).SameCycle d d')
    (hside : ∀ i, cell ((t i).side (e i) 0) = i.castSucc)
    (hnext : ∀ i j, (rot⁻¹ * Dart.flip K) ((t i).side (e i) j) = (t i).side (e i) (j + 1))
    (hb : cell b = Fin.last m)
    (hinj : ∀ d d' : K.Dart, cell d = Fin.last m → cell d' = Fin.last m → d.1.1 = d'.1.1 → d = d')
    (hopp : ∀ d : K.Dart, cell d = Fin.last m → cell d.swap ≠ Fin.last m) :
    DiscClosure K P fun _ : Fin 1 => b.1.1 :=
  have hs : ∀ i {inst}, (t i).side (@decide (![(t i).1.1, (t i).1.2.1, (t i).1.2.2] ∈ P) inst) =
      (t i).side (e i) := fun i inst => congrArg (t i).side (Bool.eq_iff_iff.2
        ((@decide_eq_true_iff _ inst).trans (he i)))
  let f : Fin (m + 1) → K.OrdTriangle ⊕ Fin 1 := Fin.snoc (fun i => Sum.inl (t i)) (Sum.inr 0)
  have hf : ∀ i, f i.castSucc = Sum.inl (t i) := fun i => Fin.snoc_castSucc _ _ i
  have hf' : f (Fin.last m) = Sum.inr 0 := Fin.snoc_last _ _
  have hlast : ∀ d j, f (cell d) = Sum.inr j → cell d = Fin.last m := fun d j h => by
    obtain ⟨i, hi⟩ | hi := Fin.eq_castSucc_or_eq_last (cell d)
    · rw [hi, hf] at h
      cases h
    · exact hi
  have hfi : Function.Injective f := fun x y h => by
    induction x using Fin.lastCases <;> induction y using Fin.lastCases <;>
      simp only [hf, hf', reduceCtorEq, Sum.inl.injEq] at h ⊢
    exact congrArg _ (ht.1 h)
  { rot := rot
    face := fun d => f (cell d)
    discBase := fun _ => b
    vert_surjective := hv
    card_le_three := hK
    vert_eq_iff := hrot
    face_eq_iff := fun d d' => hfi.eq_iff.trans (hcell d d')
    face_side := fun s => by
      obtain ⟨i, rfl⟩ := ht.2 s
      rw [hs, hside, hf]
    next_side := fun s j => by
      obtain ⟨i, rfl⟩ := ht.2 s
      rw [hs]
      exact hnext i j
    face_discBase := fun j => by rw [hb, hf', Fin.fin_one_eq_zero j]
    vert_discBase := fun _ => rfl
    disc_vertex_inj := fun d d' j j' h h' => hinj d d' (hlast d j h) (hlast d' j' h')
    disc_opposite := fun d j h => by
      obtain ⟨i, hi⟩ := Fin.exists_castSucc_eq.2 (hopp d (hlast d j h))
      exact ⟨t i, by rw [← hi, hf]⟩ }

/-! ### One triangle -/

/-- The complex of one triangle. -/
abbrev triangle : PreAbstractSimplicialComplex (Fin 3) where
  faces := {s | s.Nonempty}
  isRelLowerSet_faces _ hs := ⟨hs, fun _ _ ht => ht⟩

local instance (p : Fin 3 × Fin 3) : Decidable (p.1 ≠ p.2 ∧ {p.1, p.2} ∈ triangle.faces) :=
  decidable_of_iff (p.1 ≠ p.2) ⟨fun h => ⟨h, Finset.insert_nonempty _ _⟩, And.left⟩

/-- The next dart around the first vertex of the triangle. -/
def turnTriangle (d : triangle.Dart) : triangle.Dart :=
  ⟨(d.1.1, -(d.1.1 + d.1.2)), by
    obtain ⟨⟨a, b⟩, h, -⟩ := d
    revert a b
    decide, Finset.insert_nonempty _ _⟩

/-- The rotation of the triangle. -/
def triangleRot : Equiv.Perm triangle.Dart :=
  Function.Involutive.toPerm turnTriangle (by decide : ∀ d, turnTriangle (turnTriangle d) = d)

/-- The first side of the disc that closes the triangle. -/
abbrev triangleSide : triangle.Dart :=
  ⟨(0, 2), by decide, Finset.insert_nonempty _ _⟩

/-- The triangle, positively oriented and closed by a disc marked at its vertex `0`. -/
def triangleClosure {P : Set (Fin 3 → Fin 3)} (hP : ![0, 1, 2] ∈ P) :
    DiscClosure triangle P fun _ : Fin 1 => (0 : Fin 3) :=
  closureOfCells (m := 1) triangleRot
    (fun _ => ⟨(0, 1, 2), by decide, by decide, Finset.insert_nonempty _ _⟩) (fun _ => true)
    (fun d => if d.1.2 = d.1.1 + 1 then 0 else 1) triangleSide
    ⟨fun _ _ _ => Subsingleton.elim _ _, by
      have key : ∀ x y z : Fin 3, x < y → y < z → (0, 1, 2) = (x, y, z) := by decide
      exact fun ⟨⟨x, y, z⟩, h, h', _⟩ => ⟨0, Subtype.ext (key x y z h h')⟩⟩
    (fun _ => iff_of_true hP rfl) (by decide) (fun s _ => (Finset.card_le_univ s).trans (by simp))
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide)
    (by decide) (by decide)

/-! ### Three triangles -/

/-- The complex of the three triangles. -/
abbrev coneComplex : PreAbstractSimplicialComplex (Fin 4) :=
  cone.toPreAbstractSimplicialComplex

/-- Two vertices of the cone span an edge. -/
theorem pair_mem_cone (a b : Fin 4) : {a, b} ∈ cone.faces :=
  ⟨Finset.insert_nonempty _ _, by revert a b; decide⟩

local instance (p : Fin 4 × Fin 4) : Decidable (p.1 ≠ p.2 ∧ {p.1, p.2} ∈ coneComplex.faces) :=
  decidable_of_iff (p.1 ≠ p.2) ⟨fun h => ⟨h, pair_mem_cone _ _⟩, And.left⟩

/-- The second end of the next dart around the first vertex of the cone. -/
def turn : Fin 4 → Fin 4 → Fin 4 :=
  ![![0, 3, 1, 2], ![2, 1, 3, 0], ![3, 0, 2, 1], ![1, 2, 0, 3]]

/-- The next dart around the first vertex of the cone. -/
def turnCone (d : coneComplex.Dart) : coneComplex.Dart :=
  ⟨(d.1.1, turn d.1.1 d.1.2), by
    obtain ⟨⟨a, b⟩, h, -⟩ := d
    revert a b
    decide, pair_mem_cone _ _⟩

/-- The rotation of the cone. -/
def coneRot : Equiv.Perm coneComplex.Dart :=
  ⟨turnCone, fun d => turnCone (turnCone d), by decide, by decide⟩

/-- The first side of the disc that closes the cone. -/
abbrev coneSide : coneComplex.Dart :=
  ⟨(0, 2), by decide, pair_mem_cone _ _⟩

/-- The triangles of the cone. -/
def coneTriangle : Fin 3 → coneComplex.OrdTriangle :=
  ![⟨(0, 1, 3), by decide, by decide, by decide, by decide⟩,
    ⟨(1, 2, 3), by decide, by decide, by decide, by decide⟩,
    ⟨(0, 2, 3), by decide, by decide, by decide, by decide⟩]

/-- There are no others. -/
theorem bijective_coneTriangle : Function.Bijective coneTriangle := by
  refine ⟨fun i j h => ?_, fun ⟨⟨x, y, z⟩, h, h', _, hs⟩ => ?_⟩
  · have key : ∀ i j, (coneTriangle i).1 = (coneTriangle j).1 → i = j := by decide
    exact key i j (congrArg _ h)
  · have key : ∀ x y z : Fin 4, x < y → y < z → ¬ ({0, 1, 2} : Finset (Fin 4)) ⊆ {x, y, z} →
        ∃ i, (coneTriangle i).1 = (x, y, z) := by decide
    exact (key x y z h h' hs).imp fun i hi => Subtype.ext hi

/-- The three triangles, of which the first two are positive with increasing vertices, closed by a
disc marked at the vertex `0`. -/
def coneClosure {P : Set (Fin 3 → Fin 4)} (h013 : ![0, 1, 3] ∈ P) (h123 : ![1, 2, 3] ∈ P)
    (h023 : ![0, 2, 3] ∉ P) : DiscClosure coneComplex P fun _ : Fin 1 => (0 : Fin 4) :=
  closureOfCells (m := 3) coneRot coneTriangle ![true, true, false]
    (fun d => ![![3, 0, 3, 2], ![3, 3, 1, 0], ![2, 3, 3, 1], ![0, 1, 2, 3]] d.1.1 d.1.2)
    coneSide bijective_coneTriangle
    (fun i => by
      fin_cases i
      exacts [iff_of_true h013 rfl, iff_of_true h123 rfl, iff_of_false h023 Bool.noConfusion])
    (by decide)
    (fun s hs => by
      have key : ∀ s : Finset (Fin 4), ¬ ({0, 1, 2} : Finset (Fin 4)) ⊆ s → s.card ≤ 3 := by decide
      exact key s hs.2)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide)

/-! ### The sides of the disc -/

/-- The sides of a disc with three sides, by their two ends. -/
theorem map_walk_eq {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)}
    {v : Fin 1 → Fin n} (S : DiscClosure K P v) {L : List (Fin n × Fin n)}
    (h : (⇑(S.rot⁻¹ * Dart.flip K))^[3] (S.discBase 0) = S.discBase 0 ∧
      (∀ m < 3, 0 < m → (⇑(S.rot⁻¹ * Dart.flip K))^[m] (S.discBase 0) ≠ S.discBase 0) ∧
        (List.iterate (⇑(S.rot⁻¹ * Dart.flip K)) (S.discBase 0) 3).map (fun d => d.1) = L) :
    (StringNet.walk S.toMap (S.discBase 0)).map (fun d => d.1) = L :=
  (congrArg _ (StringNet.walk_eq_iterate S.toMap three_pos h.1 h.2.1)).trans h.2.2

/-- The sides of the disc that closes the triangle, from the marked vertex. -/
theorem walk_triangleClosure {P : Set (Fin 3 → Fin 3)} (hP : ![0, 1, 2] ∈ P) :
    (StringNet.walk (triangleClosure hP).toMap ((triangleClosure hP).discBase 0)).map
      (fun d => d.1) = [(0, 2), (2, 1), (1, 0)] := by
  refine map_walk_eq _ ?_
  show (⇑(triangleRot⁻¹ * Dart.flip triangle))^[3] triangleSide = triangleSide ∧
    (∀ m < 3, 0 < m → (⇑(triangleRot⁻¹ * Dart.flip triangle))^[m] triangleSide ≠ triangleSide) ∧
      (List.iterate (⇑(triangleRot⁻¹ * Dart.flip triangle)) triangleSide 3).map (fun d => d.1) = _
  decide +kernel

/-- The sides of the disc that closes the cone. -/
theorem walk_coneClosure {P : Set (Fin 3 → Fin 4)} (h013 : ![0, 1, 3] ∈ P) (h123 : ![1, 2, 3] ∈ P)
    (h023 : ![0, 2, 3] ∉ P) : (StringNet.walk (coneClosure h013 h123 h023).toMap
      ((coneClosure h013 h123 h023).discBase 0)).map (fun d => d.1) = [(0, 2), (2, 1), (1, 0)] := by
  refine map_walk_eq _ ?_
  show (⇑(coneRot⁻¹ * Dart.flip coneComplex))^[3] coneSide = coneSide ∧
    (∀ m < 3, 0 < m → (⇑(coneRot⁻¹ * Dart.flip coneComplex))^[m] coneSide ≠ coneSide) ∧
      (List.iterate (⇑(coneRot⁻¹ * Dart.flip coneComplex)) coneSide 3).map (fun d => d.1) = _
  decide +kernel

/-! ### The triangulated surfaces -/

variable {W : BordismB (BordismB.ClosedOrientedManifold.empty 1) BordismB.circle}
  {ι : W.carrier → ℂ} (h : BordismB.IsStandardDisc W ι)

/-- The triangle is positive. -/
theorem isPositiveOrdering_triangle :
    (discTriangulation h).IsPositiveOrdering W.orientation (![0, 1, 2] : Fin 3 → Fin 3) :=
  (Set.ext_iff.1 (setOf_isPositiveOrdering h) _).2 (Or.inl rfl)

/-- The standard disc with one triangle, marked at the corner `1`. -/
def triangleSurface : SurfaceTriangulation false W fun _ : Fin 1 => (1 : Circle) where
  triangulation := discTriangulation h
  smooth := isSmoothlyOrientable_discTriangulation h
  marked _ := (0 : Fin 3)
  simplex_marked _ := simplex_discTriangulation h 0
  closure := triangleClosure (isPositiveOrdering_triangle h)

/-- The standard disc with three triangles, marked at the corner `1`. -/
def coneSurface : SurfaceTriangulation false W fun _ : Fin 1 => (1 : Circle) where
  triangulation := coneTriangulation h
  smooth := isSmoothlyOrientable_coneTriangulation h
  marked _ := (0 : Fin 4)
  simplex_marked _ := simplex_coneTriangulation h 0
  closure := coneClosure (isPositiveOrdering_cone h).1 (isPositiveOrdering_cone h).2.1
    (isPositiveOrdering_cone h).2.2

end FurtherNotions.RoundTriangle
