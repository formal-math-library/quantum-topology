/-
Larger collapsed sets cancel by reflection.
-/
import Canon.Lemmas.Jacobi.Strands.Plane.Blocks

/-!
# Blocks with a reflection

A vertex with one outer edge and inner edges to `y` and `w` is reflected in their midpoint.  The
slopes of the two edges are exchanged, the collapsed configuration stays and the jump changes its
sign.  So the integral of the density of the block is zero.

## Main definitions

* `Jacobi.Strands.slotExchange`: the exchange of the two edges.
* `Jacobi.Strands.vertexReflection`: the linear part of the reflection on the coordinates.

## Main results

* `Jacobi.Strands.blockValue_eq_zero_of_hasReflection`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set Module
open scoped Classical

noncomputable section

namespace Jacobi.Strands

open Diagram

variable {t s n : ℕ} (p v w : Feet n) (col : Fin s → Fin n) (D : Diagram (Fin t) (Fin s))

/-- The exchange of the edges at the second and third slot from `i` of a vertex, with their other
ends. -/
def slotExchange (a : Fin t) (i : Fin 3) : Equiv.Perm (HalfEdge (Fin t) (Fin s)) :=
  Equiv.swap (Sum.inl (a, i + 1)) (Sum.inl (a, i + 2)) *
    Equiv.swap (D.pair (Sum.inl (a, i + 1))) (D.pair (Sum.inl (a, i + 2)))

/-- The linear part of the reflection of a vertex in the midpoint of the other ends of two of its
edges: the reflection on differences of configurations.  The reflection itself is affine.  It has
besides the constant offsets of the feet if one of the other ends is a leg, and these are left out
here (`vertexReflection_sub_apply`). -/
def vertexReflection (a : Fin t) (i : Fin 3) : PlaneCoord t s →ₗ[ℝ] PlaneCoord t s :=
  LinearMap.pi fun r => match r with
    | Sum.inl (Sum.inl (b, j)) => if b = a then
        (planePoint p v w col (vertexOf (D.pair (Sum.inl (a, i + 1)))) j).linear +
          (planePoint p v w col (vertexOf (D.pair (Sum.inl (a, i + 2)))) j).linear -
          LinearMap.proj (R := ℝ) (φ := fun _ : LineIndex (HalfEdge (Fin t) (Fin s)) => ℝ)
            (Sum.inl (Sum.inl (a, j)))
      else LinearMap.proj (R := ℝ) (φ := fun _ : LineIndex (HalfEdge (Fin t) (Fin s)) => ℝ)
        (Sum.inl (Sum.inl (b, j)))
    | r => LinearMap.proj (R := ℝ) (φ := fun _ : LineIndex (HalfEdge (Fin t) (Fin s)) => ℝ) r

variable {D}

/-- Two edges at a vertex to other vertices. -/
structure TwoEdges (D : Diagram (Fin t) (Fin s)) (a : Fin t) (i : Fin 3) : Prop where
  left_ne : vertexOf (D.pair (Sum.inl (a, i + 1))) ≠ Sum.inl a
  right_ne : vertexOf (D.pair (Sum.inl (a, i + 2))) ≠ Sum.inl a

namespace TwoEdges

variable {a : Fin t} {i : Fin 3}

theorem slots_ne (i : Fin 3) : i + 1 ≠ i + 2 ∧ i + 1 ≠ i ∧ i + 2 ≠ i := by
  revert i
  decide

theorem slot_ne (a : Fin t) (i : Fin 3) :
    (Sum.inl (a, i + 1) : HalfEdge (Fin t) (Fin s)) ≠ Sum.inl (a, i + 2) := fun e =>
  (slots_ne i).1 (Prod.ext_iff.1 (Sum.inl_injective e)).2

variable (h : TwoEdges D a i)
include h

theorem pair_ne_slot (j : Fin 3) :
    D.pair (Sum.inl (a, i + 1)) ≠ Sum.inl (a, j) ∧ D.pair (Sum.inl (a, i + 2)) ≠ Sum.inl (a, j) :=
  ⟨fun e => h.left_ne (by rw [e]; rfl), fun e => h.right_ne (by rw [e]; rfl)⟩

/-- The values of the exchange. -/
theorem slotExchange_apply :
    slotExchange D a i (Sum.inl (a, i + 1)) = Sum.inl (a, i + 2) ∧
    slotExchange D a i (Sum.inl (a, i + 2)) = Sum.inl (a, i + 1) ∧
    slotExchange D a i (D.pair (Sum.inl (a, i + 1))) = D.pair (Sum.inl (a, i + 2)) ∧
    slotExchange D a i (D.pair (Sum.inl (a, i + 2))) = D.pair (Sum.inl (a, i + 1)) ∧
    ∀ z, z ≠ Sum.inl (a, i + 1) → z ≠ Sum.inl (a, i + 2) → z ≠ D.pair (Sum.inl (a, i + 1)) →
      z ≠ D.pair (Sum.inl (a, i + 2)) → slotExchange D a i z = z := by
  have p1 := h.pair_ne_slot (i + 1)
  have p2 := h.pair_ne_slot (i + 2)
  refine ⟨?_, ?_, ?_, ?_, fun z h1 h2 h3 h4 => ?_⟩
  · rw [slotExchange, Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne (Ne.symm p1.1) (Ne.symm p1.2), Equiv.swap_apply_left]
  · rw [slotExchange, Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne (Ne.symm p2.1) (Ne.symm p2.2), Equiv.swap_apply_right]
  · rw [slotExchange, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne p1.2 p2.2]
  · rw [slotExchange, Equiv.Perm.mul_apply, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne p1.1 p2.1]
  · rw [slotExchange, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h3 h4,
      Equiv.swap_apply_of_ne_of_ne h1 h2]

omit h in
theorem sign_slotExchange : Equiv.Perm.sign (slotExchange D a i) = 1 := by
  rw [slotExchange, map_mul, Equiv.Perm.sign_swap (slot_ne a i),
    Equiv.Perm.sign_swap fun e => slot_ne a i (D.pair.injective e)]
  rfl

omit h in
/-- The half-edges of the two edges. -/
def slots (D : Diagram (Fin t) (Fin s)) (a : Fin t) (i : Fin 3) :
    Finset (HalfEdge (Fin t) (Fin s)) :=
  {Sum.inl (a, i + 1), Sum.inl (a, i + 2), D.pair (Sum.inl (a, i + 1)), D.pair (Sum.inl (a, i + 2))}

theorem slotExchange_slotExchange (z : HalfEdge (Fin t) (Fin s)) :
    slotExchange D a i (slotExchange D a i z) = z := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := h.slotExchange_apply
  by_cases h1 : z = Sum.inl (a, i + 1)
  · rw [h1, e1, e2]
  by_cases h2 : z = Sum.inl (a, i + 2)
  · rw [h2, e2, e1]
  by_cases h3 : z = D.pair (Sum.inl (a, i + 1))
  · rw [h3, e3, e4]
  by_cases h4 : z = D.pair (Sum.inl (a, i + 2))
  · rw [h4, e4, e3]
  rw [e5 z h1 h2 h3 h4, e5 z h1 h2 h3 h4]

theorem slotExchange_pair (z : HalfEdge (Fin t) (Fin s)) :
    slotExchange D a i (D.pair z) = D.pair (slotExchange D a i z) := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := h.slotExchange_apply
  by_cases h1 : z = Sum.inl (a, i + 1)
  · rw [h1, e3, e1]
  by_cases h2 : z = Sum.inl (a, i + 2)
  · rw [h2, e4, e2]
  by_cases h3 : z = D.pair (Sum.inl (a, i + 1))
  · rw [h3, D.pair_pair, e1, e3, D.pair_pair]
  by_cases h4 : z = D.pair (Sum.inl (a, i + 2))
  · rw [h4, D.pair_pair, e2, e4, D.pair_pair]
  rw [e5 z h1 h2 h3 h4, e5 _ (fun e => h3 (by rw [← e, D.pair_pair]))
    (fun e => h4 (by rw [← e, D.pair_pair])) (fun e => h1 (D.pair.injective e))
    fun e => h2 (D.pair.injective e)]

/-- On tails with the two slots the exchange keeps tails. -/
theorem slotExchange_mem {T : Finset (HalfEdge (Fin t) (Fin s))} (hT : D.IsEdgeDirection T)
    (h1 : Sum.inl (a, i + 1) ∈ T) (h2 : Sum.inl (a, i + 2) ∈ T) (z : HalfEdge (Fin t) (Fin s)) :
    slotExchange D a i z ∈ T ↔ z ∈ T := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := h.slotExchange_apply
  by_cases g1 : z = Sum.inl (a, i + 1)
  · rw [g1, e1]; exact iff_of_true h2 h1
  by_cases g2 : z = Sum.inl (a, i + 2)
  · rw [g2, e2]; exact iff_of_true h1 h2
  by_cases g3 : z = D.pair (Sum.inl (a, i + 1))
  · rw [g3, e3]; exact iff_of_false ((hT _).1 h2) ((hT _).1 h1)
  by_cases g4 : z = D.pair (Sum.inl (a, i + 2))
  · rw [g4, e4]; exact iff_of_false ((hT _).1 h1) ((hT _).1 h2)
  rw [e5 z g1 g2 g3 g4]

/-- Tails with the two slots among them. -/
theorem exists_tails {T : Finset (HalfEdge (Fin t) (Fin s))} (hT : D.IsEdgeDirection T) :
    ∃ T', D.IsEdgeDirection T' ∧ Sum.inl (a, i + 1) ∈ T' ∧ Sum.inl (a, i + 2) ∈ T' := by
  set h1 : HalfEdge (Fin t) (Fin s) := Sum.inl (a, i + 1)
  set h2 : HalfEdge (Fin t) (Fin s) := Sum.inl (a, i + 2)
  refine ⟨Finset.univ.filter fun z => z = h1 ∨ z = h2 ∨
    (z ≠ D.pair h1 ∧ z ≠ D.pair h2 ∧ z ∈ T), fun z => ?_, by simp, by simp⟩
  have p1 := h.pair_ne_slot (i + 1)
  have p2 := h.pair_ne_slot (i + 2)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases g1 : z = h1
  · subst g1
    exact iff_of_true (Or.inl rfl) fun e => by
      rcases e with e | e | e
      · exact p1.1 e
      · exact p2.1 e
      · exact e.1 rfl
  by_cases g2 : z = h2
  · subst g2
    exact iff_of_true (Or.inr (Or.inl rfl)) fun e => by
      rcases e with e | e | e
      · exact p1.2 e
      · exact p2.2 e
      · exact e.2.1 rfl
  by_cases g3 : z = D.pair h1
  · subst g3
    rw [D.pair_pair]
    exact iff_of_false (fun e => by
      rcases e with e | e | e
      · exact p1.1 e
      · exact p2.1 e
      · exact e.1 rfl) fun e => e (Or.inl rfl)
  by_cases g4 : z = D.pair h2
  · subst g4
    rw [D.pair_pair]
    exact iff_of_false (fun e => by
      rcases e with e | e | e
      · exact p1.2 e
      · exact p2.2 e
      · exact e.2.1 rfl) fun e => e (Or.inr (Or.inl rfl))
  have g1' : D.pair z ≠ D.pair h1 := fun e => g1 (D.pair.injective e)
  have g2' : D.pair z ≠ D.pair h2 := fun e => g2 (D.pair.injective e)
  have g3' : D.pair z ≠ h1 := fun e => g3 (by rw [← e, D.pair_pair])
  have g4' : D.pair z ≠ h2 := fun e => g4 (by rw [← e, D.pair_pair])
  simp [g1, g2, g3, g4, g1', g2', g3', g4', hT z]

end TwoEdges

variable (D)

/-- Two configurations `x` and `y` are reflected by sending each coordinate of the vertex to the sum
of those of the two other ends less itself, with the offsets of the feet.  The difference of the
results is the linear map on the difference `x - y`. -/
theorem vertexReflection_sub_apply (a : Fin t) (i j : Fin 3) (x y : PlaneCoord t s) :
    vertexReflection p v w col D a i (x - y) (Sum.inl (Sum.inl (a, j))) =
      (planePoint p v w col (vertexOf (D.pair (Sum.inl (a, i + 1)))) j x +
          planePoint p v w col (vertexOf (D.pair (Sum.inl (a, i + 2)))) j x -
          planePoint p v w col (Sum.inl a) j x) -
        (planePoint p v w col (vertexOf (D.pair (Sum.inl (a, i + 1)))) j y +
          planePoint p v w col (vertexOf (D.pair (Sum.inl (a, i + 2)))) j y -
          planePoint p v w col (Sum.inl a) j y) := by
  have h : ∀ b : Fin t ⊕ Fin s, (planePoint p v w col b j).linear (x - y) =
      planePoint p v w col b j x - planePoint p v w col b j y := fun b =>
    (planePoint p v w col b j).linearMap_vsub x y
  simp only [vertexReflection, LinearMap.pi_apply, if_true, LinearMap.sub_apply,
    LinearMap.add_apply, h, LinearMap.proj_apply]
  simp [planePoint, planeCoordinate]
  ring

theorem vertexReflection_apply_slot (a : Fin t) (i j : Fin 3) (y : PlaneCoord t s) :
    (planePoint p v w col (Sum.inl a) j).linear (vertexReflection p v w col D a i y) =
      (planePoint p v w col (vertexOf (D.pair (Sum.inl (a, i + 1)))) j).linear y +
        (planePoint p v w col (vertexOf (D.pair (Sum.inl (a, i + 2)))) j).linear y -
        (planePoint p v w col (Sum.inl a) j).linear y := by
  simp [planePoint, planeCoordinate, vertexReflection]

theorem vertexReflection_apply_other (a : Fin t) (i j : Fin 3) (y : PlaneCoord t s)
    {b : Fin t ⊕ Fin s} (hb : b ≠ Sum.inl a) :
    (planePoint p v w col b j).linear (vertexReflection p v w col D a i y) =
      (planePoint p v w col b j).linear y := by
  rcases b with b | l
  · have : b ≠ a := fun e => hb (congrArg Sum.inl e)
    simp [planePoint, planeCoordinate, vertexReflection, this]
  · fin_cases j <;> simp [planePoint, footMap, planeCoordinate, vertexReflection]

variable {D}

theorem det_vertexReflection {a : Fin t} {i : Fin 3} (h : TwoEdges D a i) :
    LinearMap.det (vertexReflection p v w col D a i) = -1 := by
  set R := vertexReflection p v w col D a i
  set P : LineIndex (HalfEdge (Fin t) (Fin s)) → Prop :=
    fun r => ∃ j, r = Sum.inl (Sum.inl (a, j))
  have hentry : ∀ r c, LinearMap.toMatrix' R r c = R (Pi.single c 1) r := fun r c => by
    rw [LinearMap.toMatrix'_apply]
  have hother : ∀ r, ¬P r → ∀ c, LinearMap.toMatrix' R r c = if r = c then 1 else 0 := by
    intro r hr c
    rw [hentry]
    rcases r with (⟨b, j⟩ | l) | k
    · have hb : b ≠ a := fun e => hr ⟨j, by rw [e]⟩
      simp [R, vertexReflection, hb, Pi.single_apply]
    · simp [R, vertexReflection, Pi.single_apply]
    · simp [R, vertexReflection, Pi.single_apply]
  have hblock : ∀ j k : Fin 3, LinearMap.toMatrix' R (Sum.inl (Sum.inl (a, j)))
      (Sum.inl (Sum.inl (a, k))) = if j = k then -1 else 0 := by
    intro j k
    rw [hentry]
    have h0 : ∀ b : Fin t ⊕ Fin s, b ≠ Sum.inl a → (planePoint p v w col b j).linear
        (Pi.single (Sum.inl (Sum.inl (a, k))) 1) = 0 := fun b hb => by
      rcases b with b | l
      · simp [planePoint, planeCoordinate, show b ≠ a from fun e => hb (congrArg Sum.inl e)]
      · fin_cases j <;> simp [planePoint, footMap, planeCoordinate]
    simp only [R, vertexReflection, LinearMap.pi_apply, if_true, LinearMap.sub_apply,
      LinearMap.add_apply, h0 _ h.left_ne, h0 _ h.right_ne, LinearMap.proj_apply, Pi.single_apply]
    rcases eq_or_ne j k with rfl | hjk
    · simp
    · simp [hjk]
  rw [← LinearMap.det_toMatrix',
    Matrix.twoBlockTriangular_det _ P fun r hr c hc => by
      rw [hother r hr, if_neg (show r ≠ c from fun e => hr (e ▸ hc))]]
  have e2 : ((LinearMap.toMatrix' R).toSquareBlockProp fun r => ¬P r) = 1 := by
    ext r c
    rw [Matrix.toSquareBlockProp_def, Matrix.of_apply, hother r r.2, Matrix.one_apply]
    exact if_congr Subtype.ext_iff.symm rfl rfl
  have e1 : (LinearMap.toMatrix' R).toSquareBlockProp P = -1 := by
    ext ⟨r, jr, rfl⟩ ⟨c, jc, rfl⟩
    rw [Matrix.toSquareBlockProp_def, Matrix.of_apply, hblock, Matrix.neg_apply, Matrix.one_apply]
    rcases eq_or_ne jr jc with rfl | hne
    · simp
    · simp [hne]
  rw [e1, e2, Matrix.det_one, mul_one, Matrix.det_neg, Matrix.det_one, mul_one]
  have hc : Fintype.card {r // P r} = 3 := by
    rw [Fintype.card_congr (Equiv.ofBijective (α := Fin 3)
      (fun j => (⟨_, j, rfl⟩ : {r // P r})) ⟨fun x y e => by simpa using e,
        fun ⟨r, j, hr⟩ => ⟨j, Subtype.ext hr.symm⟩⟩).symm, Fintype.card_fin]
  rw [hc]
  norm_num

variable {T : Finset (HalfEdge (Fin t) (Fin s))} (Φ : (LegPair col → SignType) → ℝ)
  (ψ : PlaneCoord t s → ℝ)

/-- **The exchange of the slopes changes the sign of a block with a reflection.** -/
theorem blockSum_reflect (hT : D.IsEdgeDirection T) {S : Finset (Fin t ⊕ Fin s)}
    (hS : IsBlockShape col D S) {a : Fin t} {i : Fin 3} (ha : Sum.inl a ∈ S)
    (hin : vertexOf (D.pair (Sum.inl (a, i + 1))) ∈ S ∧ vertexOf (D.pair (Sum.inl (a, i + 2))) ∈ S)
    (hout : vertexOf (D.pair (Sum.inl (a, i))) ∉ S) (hE : TwoEdges D a i)
    (h1T : Sum.inl (a, i + 1) ∈ T) (h2T : Sum.inl (a, i + 2) ∈ T)
    {u : HalfEdge (Fin t) (Fin s) → ℝ} (hne : blockSum p v w col D Φ ψ T S u ≠ 0) :
    blockSum p v w col D Φ ψ T S (u ∘ slotExchange D a i) =
      -blockSum p v w col D Φ ψ T S u := by
  obtain ⟨x, c₀, hx, hSx, hc₀, hr₀, heq⟩ :=
    exists_point_of_blockSum_ne_zero p v w col D Φ ψ hT hne
  set π := slotExchange D a i with hπ
  set L := planeSystem p v w col D T with hL
  set y₁ := vertexOf (D.pair (Sum.inl (a, i + 1)))
  set y₂ := vertexOf (D.pair (Sum.inl (a, i + 2)))
  set R := vertexReflection p v w col D a i
  obtain ⟨π1, π2, π3, π4, π5⟩ := hE.slotExchange_apply
  obtain ⟨a₀, ha₀, hrep, hcost⟩ := exists_anchor col ⟨_, ha⟩ hS.col_eq
  set r := setRepresentative S a₀
  set V := LinearMap.ker (offset p v w col r).linear
  set Z := innerSlots D S
  have hZr : ∀ h ∈ Z, r (vertexOf h) = r (vertexOf (D.pair h)) := fun h hh => by
    obtain ⟨e1, e2⟩ := mem_innerSlots.1 hh
    simp [r, setRepresentative, e1, e2]
  have hdim : finrank ℝ V + Z.card + 1 = Fintype.card (LineIndex (HalfEdge (Fin t) (Fin s))) := by
    have h1 := finrank_offset_ker p v w col hrep
    have h2 := card_movedSlots_setRepresentative D ha₀
    rw [hcost, hS.card_outer] at h2
    have e : finrank ℝ V = finrank ℝ (LinearMap.ker (offset p v w col r).linear) := rfl
    have e' : Z.card = (innerSlots D S).card := rfl
    have e'' : (movedSlots r).card = (movedSlots (setRepresentative S a₀)).card := rfl
    omega
  have hpoint : ∀ y ∈ V, ∀ b ∈ S, ∀ j,
      (planePoint p v w col b j).linear y = (planePoint p v w col a₀ j).linear y := by
    intro y hy b hb j
    rw [linear_planePoint_eq_of_offset p v w col hrep hy b j]
    simp [r, setRepresentative, hb]
  -- the reflection on the differences along the edges
  have hdiffR : ∀ h j y, (planeDiff p v w col D h j).linear (R y) =
      (if h ∈ TwoEdges.slots D a i then (-1 : ℝ) else 1) *
        (planeDiff p v w col D (π h) j).linear y +
        (if h = Sum.inl (a, i) then 2 * (planePoint p v w col (Sum.inl a) j).linear y -
            (planePoint p v w col y₁ j).linear y - (planePoint p v w col y₂ j).linear y
         else if h = D.pair (Sum.inl (a, i)) then (planePoint p v w col y₁ j).linear y +
            (planePoint p v w col y₂ j).linear y - 2 * (planePoint p v w col (Sum.inl a) j).linear y
         else 0) := by
    intro h j y
    have hyd : ∀ b, b ≠ Sum.inl a → (planePoint p v w col b j).linear (R y) =
        (planePoint p v w col b j).linear y :=
      fun b hb => vertexReflection_apply_other p v w col D a i j y hb
    have hya : (planePoint p v w col (Sum.inl a) j).linear (R y) =
        (planePoint p v w col y₁ j).linear y + (planePoint p v w col y₂ j).linear y -
          (planePoint p v w col (Sum.inl a) j).linear y :=
      vertexReflection_apply_slot p v w col D a i j y
    have hi1 : (Sum.inl (a, i) : HalfEdge (Fin t) (Fin s)) ∉ TwoEdges.slots D a i := by
      simp only [TwoEdges.slots, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun e => (TwoEdges.slots_ne i).2.1 (Prod.ext_iff.1 (Sum.inl_injective e)).2.symm,
        fun e => (TwoEdges.slots_ne i).2.2 (Prod.ext_iff.1 (Sum.inl_injective e)).2.symm,
        (hE.pair_ne_slot i).1.symm, (hE.pair_ne_slot i).2.symm⟩
    have hi2 : D.pair (Sum.inl (a, i)) ∉ TwoEdges.slots D a i := fun hm => by
      simp only [TwoEdges.slots, Finset.mem_insert, Finset.mem_singleton] at hm hi1
      rcases hm with e | e | e | e
      · exact hi1 (Or.inr (Or.inr (Or.inl (by rw [← e, D.pair_pair]))))
      · exact hi1 (Or.inr (Or.inr (Or.inr (by rw [← e, D.pair_pair]))))
      · exact hi1 (Or.inl (D.pair.injective e))
      · exact hi1 (Or.inr (Or.inl (D.pair.injective e)))
    have hib : vertexOf (D.pair (Sum.inl (a, i))) ≠ Sum.inl a := fun e => hout (e ▸ ha)
    by_cases hm : h ∈ TwoEdges.slots D a i
    · rw [if_pos hm, if_neg (fun e : h = Sum.inl (a, i) => hi1 (e ▸ hm)),
        if_neg (fun e : h = D.pair (Sum.inl (a, i)) => hi2 (e ▸ hm)), add_zero]
      simp only [TwoEdges.slots, Finset.mem_insert, Finset.mem_singleton] at hm
      simp only [planeDiff, AffineMap.sub_linear, LinearMap.sub_apply]
      rcases hm with rfl | rfl | rfl | rfl
      · rw [π1, show vertexOf (Sum.inl (a, i + 1) : HalfEdge (Fin t) (Fin s)) = Sum.inl a from rfl,
          show vertexOf (Sum.inl (a, i + 2) : HalfEdge (Fin t) (Fin s)) = Sum.inl a from rfl,
          hya, hyd y₁ hE.left_ne]
        ring
      · rw [π2, show vertexOf (Sum.inl (a, i + 1) : HalfEdge (Fin t) (Fin s)) = Sum.inl a from rfl,
          show vertexOf (Sum.inl (a, i + 2) : HalfEdge (Fin t) (Fin s)) = Sum.inl a from rfl,
          hya, hyd y₂ hE.right_ne]
        ring
      · rw [π3, D.pair_pair, D.pair_pair,
          show vertexOf (Sum.inl (a, i + 1) : HalfEdge (Fin t) (Fin s)) = Sum.inl a from rfl,
          show vertexOf (Sum.inl (a, i + 2) : HalfEdge (Fin t) (Fin s)) = Sum.inl a from rfl,
          hya, hyd y₁ hE.left_ne]
        ring
      · rw [π4, D.pair_pair, D.pair_pair,
          show vertexOf (Sum.inl (a, i + 1) : HalfEdge (Fin t) (Fin s)) = Sum.inl a from rfl,
          show vertexOf (Sum.inl (a, i + 2) : HalfEdge (Fin t) (Fin s)) = Sum.inl a from rfl,
          hya, hyd y₂ hE.right_ne]
        ring
    · rw [if_neg hm, one_mul]
      simp only [TwoEdges.slots, Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      obtain ⟨n1, n2, n3, n4⟩ := hm
      rw [π5 h n1 n2 n3 n4]
      simp only [planeDiff, AffineMap.sub_linear, LinearMap.sub_apply]
      by_cases g1 : h = Sum.inl (a, i)
      · subst g1
        rw [if_pos rfl, show vertexOf (Sum.inl (a, i) : HalfEdge (Fin t) (Fin s)) = Sum.inl a from rfl,
          hya, hyd _ hib]
        ring
      by_cases g2 : h = D.pair (Sum.inl (a, i))
      · subst g2
        rw [if_neg g1, if_pos rfl, D.pair_pair,
          show vertexOf (Sum.inl (a, i) : HalfEdge (Fin t) (Fin s)) = Sum.inl a from rfl,
          hya, hyd _ hib]
        ring
      rw [if_neg g1, if_neg g2, add_zero]
      have hva : ∀ z : HalfEdge (Fin t) (Fin s), z ≠ Sum.inl (a, i) → z ≠ Sum.inl (a, i + 1) →
          z ≠ Sum.inl (a, i + 2) → vertexOf z ≠ Sum.inl a := fun z m1 m2 m3 e => by
        rcases z with ⟨b, k⟩ | l
        · obtain rfl : b = a := Sum.inl_injective e
          have hall : ∀ k i : Fin 3, k = i ∨ k = i + 1 ∨ k = i + 2 := by decide
          rcases hall k i with rfl | rfl | rfl
          · exact m1 rfl
          · exact m2 rfl
          · exact m3 rfl
        · exact Sum.inr_ne_inl e
      rw [hyd _ (hva h g1 n1 n2), hyd _ (hva (D.pair h) (fun e => g2 (by rw [← e, D.pair_pair]))
        (fun e => n3 (by rw [← e, D.pair_pair])) (fun e => n4 (by rw [← e, D.pair_pair])))]
  have hπT : ∀ h, π h ∈ T ↔ h ∈ T := hE.slotExchange_mem hT h1T h2T
  have htail : ∀ h, π (tailIn D T h) = tailIn D T (π h) := fun h => by
    simp only [tailIn, hπT, apply_ite π]
    rw [hπ, hE.slotExchange_pair]
  have hslots : ∀ h, π h ∈ TwoEdges.slots D a i ↔ h ∈ TwoEdges.slots D a i := fun h => by
    have key : ∀ z, z ∈ TwoEdges.slots D a i → π z ∈ TwoEdges.slots D a i := fun z hz => by
      simp only [TwoEdges.slots, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      rcases hz with rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inl π1)
      · exact Or.inl π2
      · exact Or.inr (Or.inr (Or.inr π3))
      · exact Or.inr (Or.inr (Or.inl π4))
    refine ⟨fun hh => ?_, key h⟩
    have := key _ hh
    rwa [hπ, hE.slotExchange_slotExchange] at this
  have hpairslots : ∀ h, D.pair h ∈ TwoEdges.slots D a i ↔ h ∈ TwoEdges.slots D a i := fun h => by
    simp only [TwoEdges.slots, Finset.mem_insert, Finset.mem_singleton, D.pair.injective.eq_iff]
    constructor <;> rintro (e | e | e | e)
    · exact Or.inr (Or.inr (Or.inl (by rw [← e, D.pair_pair])))
    · exact Or.inr (Or.inr (Or.inr (by rw [← e, D.pair_pair])))
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr (Or.inl e))
    · exact Or.inr (Or.inr (Or.inr e))
    · exact Or.inl (by rw [e, D.pair_pair])
    · exact Or.inr (Or.inl (by rw [e, D.pair_pair]))
  have hslotsZ : ∀ h ∈ TwoEdges.slots D a i, h ∈ Z := fun h hh => by
    simp only [TwoEdges.slots, Finset.mem_insert, Finset.mem_singleton] at hh
    rw [mem_innerSlots]
    rcases hh with rfl | rfl | rfl | rfl
    · exact ⟨ha, hin.1⟩
    · exact ⟨ha, hin.2⟩
    · exact ⟨hin.1, by rw [D.pair_pair]; exact ha⟩
    · exact ⟨hin.2, by rw [D.pair_pair]; exact ha⟩
  have hπout : ∀ h, h ∉ TwoEdges.slots D a i → π h = h := fun h hh => by
    simp only [TwoEdges.slots, Finset.mem_insert, Finset.mem_singleton, not_or] at hh
    exact π5 h hh.1 hh.2.1 hh.2.2.1 hh.2.2.2
  have hπZ : ∀ h, π h ∈ Z ↔ h ∈ Z := fun h => by
    by_cases hm : h ∈ TwoEdges.slots D a i
    · exact iff_of_true (hslotsZ _ ((hslots h).2 hm)) (hslotsZ _ hm)
    · rw [hπout h hm]
  set ε : HalfEdge (Fin t) (Fin s) → ℝ := fun h => if h ∈ TwoEdges.slots D a i then -1 else 1
  have hεtail : ∀ h, ε (tailIn D T h) = ε h := fun h => by
    simp only [tailIn, ε]
    by_cases hh : h ∈ T
    · rw [if_pos hh]
    · rw [if_neg hh]
      exact if_congr (hpairslots h) rfl rfl
  have hinner : ∀ {h}, h ∈ Z → ∀ j y,
      (planeDiff p v w col D h j).linear (R y) = ε h * (planeDiff p v w col D (π h) j).linear y := by
    intro h hh j y
    obtain ⟨e1, e2⟩ := mem_innerSlots.1 hh
    rw [hdiffR, if_neg (fun e : h = Sum.inl (a, i) => hout (by rw [← e]; exact e2)),
      if_neg (fun e : h = D.pair (Sum.inl (a, i)) => hout (by rw [← e]; exact e1)), add_zero]
  have htailZ : ∀ h ∈ Z, tailIn D T h ∈ Z := fun h hh => by
    simp only [tailIn]
    split_ifs
    · exact hh
    · rw [mem_innerSlots, D.pair_pair]
      exact (mem_innerSlots.1 hh).symm
  have hfixed : ∀ y ∈ V, R y = y := fun y hy => by
    funext k
    rcases k with (⟨b, j⟩ | l) | k
    · by_cases hb : b = a
      · subst hb
        change (planePoint p v w col (Sum.inl b) j).linear (R y) =
          (planePoint p v w col (Sum.inl b) j).linear y
        rw [vertexReflection_apply_slot, hpoint y hy _ hin.1 j, hpoint y hy _ hin.2 j,
          hpoint y hy _ ha j]
        ring
      · exact vertexReflection_apply_other p v w col D a i j y
          (fun e => hb (Sum.inl_injective e))
    · exact vertexReflection_apply_other p v w col D a i 2 y (b := Sum.inr l) Sum.inr_ne_inl
    · simp [R, vertexReflection]
  let E : LineSystem.Exchange L L Z V :=
    { map := R
      perm := π
      sign := ε
      perm_mem := hπZ
      num_map := fun h hh y => by
        simp only [hL, planeSystem_num]
        rw [hinner (htailZ h hh), hεtail, htail, if_congr (hπT h).symm rfl rfl]
      den_map := fun h hh y => by
        simp only [hL, planeSystem_den]
        rw [hinner (htailZ h hh), hεtail, htail]
      fixed := hfixed
      num_fixed := fun h hh y _ => by
        have hm : h ∉ TwoEdges.slots D a i := fun e => hh (hslotsZ h e)
        simp only [ε, if_neg hm, one_mul, hπout h hm]
      den_fixed := fun h hh y _ => by
        have hm : h ∉ TwoEdges.slots D a i := fun e => hh (hslotsZ h e)
        simp only [ε, if_neg hm, one_mul, hπout h hm]
      norm_fixed := fun _ _ => rfl
      collapsed := fun y hy h hh =>
        (planeSystem_eq_zero_of_offset p v w col D hrep T (hZr h hh)).2 y hy }
  have hεprod : ∏ h, ε h = 1 := by
    rw [prod_eq_prod_tails D.pair_pair hT]
    refine Finset.prod_eq_one fun h _ => ?_
    simp only [ε, hpairslots h]
    split_ifs <;> norm_num
  have hzero : ∀ h ∈ Z, ∀ j, planeDiff p v w col D h j x = 0 := fun h hh j => by
    have := (hSx (vertexOf (D.pair h)) (vertexOf h)).2
      (Or.inr ⟨(mem_innerSlots.1 hh).2, (mem_innerSlots.1 hh).1⟩) j
    simpa [planeDiff, sub_eq_zero] using this
  -- an invariant function that vanishes at the configuration
  set z₁ := planePoint p v w col y₁ 2
  set z₂ := planePoint p v w col y₂ 2
  set za := planePoint p v w col (Sum.inl a) 2
  have hnz : (z₂ - z₁).linear (L.direction u) ≠ 0 ∨
      (z₁ + z₂ - (za + za)).linear (L.direction u) ≠ 0 := by
    by_contra hboth
    rw [not_or, not_not, not_not] at hboth
    obtain ⟨q1, q2⟩ := hboth
    simp only [AffineMap.sub_linear, AffineMap.add_linear, LinearMap.sub_apply,
      LinearMap.add_apply] at q1 q2
    refine hne (heq.trans (pointJump_eq_zero p v w col D Φ ψ (c := Sum.inl (Sum.inl (a, i + 1)))
      (hzero _ (hslotsZ _ (by simp [TwoEdges.slots])) 2) ?_))
    change (z₁ - za).linear (L.direction u) = 0
    simp only [AffineMap.sub_linear, LinearMap.sub_apply]
    linarith
  have hz : ∀ b ∈ S, planePoint p v w col b 2 x = za x := fun b hb =>
    (hSx b (Sum.inl a)).2 (Or.inr ⟨hb, ha⟩) 2
  have hRz : ∀ b, b ≠ Sum.inl a → ∀ y, (planePoint p v w col b 2).linear (R y) =
      (planePoint p v w col b 2).linear y := fun b hb y =>
    vertexReflection_apply_other p v w col D a i 2 y hb
  obtain ⟨cc, η, hη, hcR, hcV, hcx, hrate⟩ : ∃ (cc : PlaneCoord t s →ᵃ[ℝ] ℝ) (η : ℝ), η ≠ 0 ∧
      (∀ y, cc.linear (R y) = η * cc.linear y) ∧ (∀ y ∈ V, cc.linear y = 0) ∧ cc x = 0 ∧
      cc.linear (L.direction u) ≠ 0 := by
    rcases hnz with q | q
    · refine ⟨z₂ - z₁, 1, one_ne_zero, fun y => ?_, fun y hy => ?_, ?_, q⟩
      · simp only [AffineMap.sub_linear, LinearMap.sub_apply, one_mul, z₁, z₂]
        rw [hRz _ hE.left_ne, hRz _ hE.right_ne]
      · simp only [AffineMap.sub_linear, LinearMap.sub_apply, z₁, z₂]
        rw [hpoint y hy _ hin.1, hpoint y hy _ hin.2, sub_self]
      · simp [z₁, z₂, hz _ hin.1, hz _ hin.2]
    · refine ⟨z₁ + z₂ - (za + za), -1, by norm_num, fun y => ?_, fun y hy => ?_, ?_, q⟩
      · simp only [AffineMap.sub_linear, AffineMap.add_linear, LinearMap.sub_apply,
          LinearMap.add_apply, z₁, z₂, za]
        rw [hRz _ hE.left_ne, hRz _ hE.right_ne, vertexReflection_apply_slot]
        ring
      · simp only [AffineMap.sub_linear, AffineMap.add_linear, LinearMap.sub_apply,
          LinearMap.add_apply, z₁, z₂, za]
        rw [hpoint y hy _ hin.1, hpoint y hy _ hin.2, hpoint y hy _ ha, sub_self]
      · simp [z₁, z₂, hz _ hin.1, hz _ hin.2]
  have hd : (L.borderedMatrix cc u).det ≠ 0 := by rwa [← LineSystem.linear_direction]
  have hdet := E.det_mul hd hcV hcR hdim
  change (L.borderedMatrix cc (u ∘ π)).det * LinearMap.det R =
    η * (∏ h, ε h) * ((Equiv.Perm.sign π : ℤ) : ℝ) * (L.borderedMatrix cc u).det at hdet
  rw [det_vertexReflection p v w col hE, hεprod, hπ, TwoEdges.sign_slotExchange] at hdet
  simp only [Units.val_one, Int.cast_one, mul_one, mul_neg] at hdet
  rw [← hπ] at hdet
  have hd' : (L.borderedMatrix cc (u ∘ π)).det ≠ 0 := fun e => by
    rw [e, neg_zero] at hdet
    exact mul_ne_zero hη hd hdet.symm
  have hx' : L.OnLine (u ∘ π) x := by
    refine ⟨fun h => ?_, hx.2⟩
    by_cases hh : h ∈ Z
    · simp only [hL, planeSystem_num, planeSystem_den]
      rw [hzero _ (htailZ h hh), hzero _ (htailZ h hh), mul_zero]
    · rw [Function.comp_apply, hπout h fun e => hh (hslotsZ h e)]
      exact hx.1 h
  -- the new direction on the collapsed differences
  set d := L.direction u with hd0
  set d' := L.direction (u ∘ π) with hd'0
  have hV : d' + R d ∈ V := by
    set Z' := LineSystem.Exchange.borderedRows Z
    have hV' : ∀ y ∈ V, ∀ h ∈ Z',
        ((L.bordered cc).num h).linear y = 0 ∧ ((L.bordered cc).den h).linear y = 0 := by
      rintro y hy (h | k) hh
      · exact E.collapsed y hy h (by simpa [Z', LineSystem.Exchange.borderedRows] using hh)
      · obtain rfl : k = 1 := by simpa [Z', LineSystem.Exchange.borderedRows] using hh
        simp [LineSystem.bordered, hcV y hy]
    refine (L.bordered cc).mem_of_collapsed_rows Z' (u := LineSystem.extendSlopes (u ∘ π)) hd' V hV'
      (by
        simp only [Z', LineSystem.Exchange.borderedRows, Finset.card_disjSum, Finset.card_singleton]
        omega) ?_
    rintro (h | k) hh
    · have hh' : h ∈ Z := by simpa [Z', LineSystem.Exchange.borderedRows] using hh
      change (L.num h).linear (d' + R d) = (u ∘ π) h * (L.den h).linear (d' + R d)
      have m1 := L.num_direction (u ∘ π) h
      have m2 : (L.num h).linear (R d) = ε h * (L.num (π h)).linear d := E.num_map h hh' d
      have m3 : (L.den h).linear (R d) = ε h * (L.den (π h)).linear d := E.den_map h hh' d
      have m4 := L.num_direction u (π h)
      rw [← hd'0] at m1
      rw [← hd0] at m4
      rw [map_add, map_add, m2, m3, m4, m1, Function.comp_apply]
      ring
    · obtain rfl : k = 1 := by simpa [Z', LineSystem.Exchange.borderedRows] using hh
      have m1 : cc.linear d' = (L.borderedMatrix cc (u ∘ π)).det := L.linear_direction cc _
      have m2 : cc.linear (R d) = η * (L.borderedMatrix cc u).det := by
        rw [hcR, hd0, L.linear_direction]
      simp only [LineSystem.bordered, LineSystem.extendSlopes, Sum.elim_inr, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, AffineMap.const_linear, Pi.zero_apply, zero_mul, map_add, m1, m2]
      linarith
  have hrel : ∀ f : PlaneCoord t s →ᵃ[ℝ] ℝ, (∀ y ∈ V, f.linear y = 0) →
      f.linear d' = -f.linear (R d) := fun f hf => by
    have := hf _ hV
    rw [map_add] at this
    linarith
  -- the signs on the two sides
  set τ : Constraint t col → Constraint t col := Sum.map π id
  set ζ : Constraint t col → ℝ := Sum.elim ε fun _ => 1
  have hrate' : ∀ c, planeConstraint p v w col D c x = 0 →
      constraintRate p v w col D T (u ∘ π) c = -(ζ c * constraintRate p v w col D T u (τ c)) := by
    intro c hc
    rcases c with h | q
    · have hh : h ∈ Z := by
        rcases (planeConstraint_eq_zero_iff p v w col D hT hx hSx _).1 hc with e | e
        · exact absurd e.symm (pair_vertex_ne hS.not_rigid h)
        · exact mem_innerSlots.2 e
      change (planeDiff p v w col D h 2).linear d' = -(ε h * (planeDiff p v w col D (π h) 2).linear d)
      rw [hrel _ fun y hy => (planeDiff_eq_zero_of_offset p v w col D hrep (hZr h hh) 2).2 y hy,
        hinner hh]
    · have hq : Sum.inr q.1.1 ∈ S ∧ Sum.inr q.1.2 ∈ S := by
        rcases (planeConstraint_eq_zero_iff p v w col D hT hx hSx _).1 hc with e | e
        · exact absurd (Sum.inr_injective e) q.2.1
        · exact e
      change (planeConstraint p v w col D (Sum.inr q)).linear d' =
        -(1 * (planeConstraint p v w col D (Sum.inr q)).linear d)
      have f0 : ∀ y, (planeConstraint p v w col D (Sum.inr q)).linear y =
          (planePoint p v w col (Sum.inr q.1.2) 2).linear y -
            (planePoint (t := t) p v w col (Sum.inr q.1.1) 2).linear y := fun y => rfl
      rw [hrel _ fun y hy => by rw [f0, hpoint y hy _ hq.2, hpoint y hy _ hq.1, sub_self], f0,
        hRz _ Sum.inr_ne_inl, hRz _ Sum.inr_ne_inl, one_mul, f0]
  have hvalue : ∀ c, planeConstraint p v w col D (τ c) x = 0 ↔ planeConstraint p v w col D c x = 0 := by
    intro c
    rcases c with h | q
    · by_cases hm : h ∈ TwoEdges.slots D a i
      · exact iff_of_true (hzero _ (hslotsZ _ ((hslots h).2 hm)) 2) (hzero _ (hslotsZ _ hm) 2)
      · simp [τ, hπout h hm]
    · simp [τ]
  set a₁ := fun c => planeConstraint p v w col D c x
  set b₁ := constraintRate p v w col D T u
  set b₂ := constraintRate p v w col D T (u ∘ π)
  have hside : ∀ sg c, sideSigns a₁ b₂ sg c =
      (if ζ c < 0 then -1 else 1) * sideSigns a₁ b₁ (-sg) (τ c) := by
    intro sg c
    have hζ : ζ c = 1 ∨ ζ c = -1 := by
      rcases c with h | q
      · simp only [ζ, Sum.elim_inl, ε]; split_ifs <;> simp
      · simp [ζ]
    simp only [sideSigns, a₁, hvalue c]
    split_ifs with hc hz' hz'
    · rw [show b₂ c = -(ζ c * b₁ (τ c)) from hrate' c hc]
      rcases hζ with q | q <;> rw [q] at hz' ⊢
      · norm_num at hz'
      · simp
    · rw [show b₂ c = -(ζ c * b₁ (τ c)) from hrate' c hc]
      rcases hζ with q | q <;> rw [q] at hz' ⊢
      · simp [Left.sign_neg]
      · norm_num at hz'
    · exfalso
      rcases c with h | q
      · simp only [ζ, Sum.elim_inl, ε] at hz'
        split_ifs at hz' with hm
        · exact hc (hzero _ (hslotsZ _ hm) 2)
        · norm_num at hz'
      · simp [ζ] at hz'
        linarith
    · have e : τ c = c := by
        rcases c with h | q
        · refine congrArg Sum.inl (hπout h fun hm => hz' ?_)
          simp [ζ, ε, hm]
        · rfl
      rw [e, one_mul]
  have hflip : ∀ sg, orientedWeight col T Φ (sideSigns a₁ b₂ sg) =
      orientedWeight col T Φ (sideSigns a₁ b₁ (-sg)) := by
    intro sg
    have hfs : sideSigns a₁ b₂ sg =
        fun c => (if ζ c < 0 then -1 else 1) * sideSigns a₁ b₁ (-sg) (τ c) := funext (hside sg)
    rw [hfs, orientedWeight, orientedWeight]
    set σ := sideSigns a₁ b₁ (-sg)
    have hτ : ∀ c, τ (τ c) = c := fun c => by
      rcases c with h | q
      · exact congrArg Sum.inl (hE.slotExchange_slotExchange h)
      · rfl
    have hiff : (∃ c, (if ζ c < 0 then -1 else 1) * σ (τ c) = 0) ↔ ∃ c, σ c = 0 := by
      constructor
      · rintro ⟨c, hc⟩
        refine ⟨τ c, ?_⟩
        split_ifs at hc <;> simpa using hc
      · rintro ⟨c, hc⟩
        exact ⟨τ c, by rw [hτ, hc, mul_zero]⟩
    rw [if_congr hiff rfl rfl]
    split_ifs
    · rfl
    congr 1
    · have hterm : ∀ h ∈ T, (((if ζ (Sum.inl h) < 0 then -1 else 1) * σ (τ (Sum.inl h)) : SignType) : ℝ) =
          ε h * (σ (Sum.inl (π h)) : ℝ) := fun h _ => by
        simp only [ζ, Sum.elim_inl, ε, τ, Sum.map_inl]
        split_ifs with hm hlt hlt <;> first | (exfalso; linarith) | simp
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib]
      have h2 : ∏ h ∈ T, ε h = 1 := by
        have e : T.filter (· ∈ TwoEdges.slots D a i) = {Sum.inl (a, i + 1), Sum.inl (a, i + 2)} := by
          ext h
          simp only [TwoEdges.slots, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hh, e | e | e | e⟩
            · exact Or.inl e
            · exact Or.inr e
            · exact absurd (e ▸ hh) ((hT _).1 h1T)
            · exact absurd (e ▸ hh) ((hT _).1 h2T)
          · rintro (rfl | rfl)
            · exact ⟨h1T, Or.inl rfl⟩
            · exact ⟨h2T, Or.inr (Or.inl rfl)⟩
        rw [← Finset.prod_filter_mul_prod_filter_not T (· ∈ TwoEdges.slots D a i),
          Finset.prod_congr rfl (g := fun _ => (-1 : ℝ)) fun h hh => if_pos (Finset.mem_filter.1 hh).2,
          Finset.prod_congr rfl (g := fun _ => (1 : ℝ)) fun h hh => if_neg (Finset.mem_filter.1 hh).2,
          e, Finset.prod_const, Finset.card_pair (TwoEdges.slot_ne a i), Finset.prod_const_one]
        norm_num
      rw [h2, one_mul]
      exact Finset.prod_equiv π (fun h => (hπT h).symm) fun _ _ => rfl
    · refine congrArg Φ (funext fun q => ?_)
      norm_num [ζ, τ]
  have hpj : pointJump p v w col D Φ ψ T x (u ∘ π) = -pointJump p v w col D Φ ψ T x u := by
    simp only [pointJump, jump]
    rw [hflip 1, hflip (-1), neg_neg]
    ring
  have hr₀' : constraintRate p v w col D T (u ∘ π) (τ c₀) ≠ 0 := by
    show b₂ (τ c₀) ≠ 0
    rw [show b₂ (τ c₀) = -(ζ (τ c₀) * b₁ (τ (τ c₀))) from hrate' _ ((hvalue c₀).2 hc₀)]
    have e : τ (τ c₀) = c₀ := by
      rcases c₀ with h | q
      · exact congrArg Sum.inl (hE.slotExchange_slotExchange h)
      · rfl
    rw [e]
    refine neg_ne_zero.2 (mul_ne_zero ?_ hr₀)
    rcases c₀ with h | q
    · simp only [ζ, τ, Sum.map_inl, Sum.elim_inl, ε]; split_ifs <;> norm_num
    · simp [ζ, τ]
  rw [blockSum_eq p v w col D Φ ψ hT hx' hSx ((hvalue c₀).2 hc₀) hr₀', hpj, heq]

/-- The exchange keeps the product of the densities. -/
theorem slopeProduct_exchange (hT : D.IsEdgeDirection T) {a : Fin t} {i : Fin 3}
    (hE : TwoEdges D a i) (h1T : Sum.inl (a, i + 1) ∈ T) (h2T : Sum.inl (a, i + 2) ∈ T)
    (u : HalfEdge (Fin t) (Fin s) → ℝ) :
    slopeProduct D T (u ∘ slotExchange D a i) = slopeProduct D T u :=
  Finset.prod_equiv (slotExchange D a i) (fun h => (hE.slotExchange_mem hT h1T h2T h).symm)
    fun h _ => by simp [Function.comp_apply, hE.slotExchange_pair]

/-- **A block with a reflection integrates to zero.** -/
theorem blockValue_eq_zero_of_hasReflection (hT : D.IsEdgeDirection T)
    {S : Finset (Fin t ⊕ Fin s)} (hS : IsBlockShape col D S) (hR : HasReflection D S) :
    blockValue p v w col D Φ ψ T S = 0 := by
  obtain ⟨a, i, ha, hout, hin1, hin2, -, hne1, hne2⟩ := hR
  have hE : TwoEdges D a i := ⟨hne1, hne2⟩
  obtain ⟨T', hT', h1T, h2T⟩ := hE.exists_tails hT
  rw [← blockValue_tails p v w col D Φ ψ hT hT' S]
  set π := slotExchange D a i with hπ
  set g := fun u => slopeProduct D T' u * blockSum p v w col D Φ ψ T' S u
  have hflip : ∀ u, g (u ∘ π) = -g u := fun u => by
    simp only [g]
    rw [hπ, slopeProduct_exchange hT' hE h1T h2T]
    by_cases h0 : blockSum p v w col D Φ ψ T' S u = 0
    · rw [h0]
      by_cases h1 : blockSum p v w col D Φ ψ T' S (u ∘ slotExchange D a i) = 0
      · rw [h1]; ring
      have h2 := blockSum_reflect p v w col Φ ψ hT' hS ha ⟨hin1, hin2⟩ hout hE h1T h2T h1
      rw [show (u ∘ slotExchange D a i) ∘ slotExchange D a i = u from
        funext fun z => congrArg u (hE.slotExchange_slotExchange z), h0] at h2
      exact absurd (neg_eq_zero.1 h2.symm) h1
    · rw [blockSum_reflect p v w col Φ ψ hT' hS ha ⟨hin1, hin2⟩ hout hE h1T h2T h0]
      ring
  have h := integral_comp_perm π g
  simp only [hflip, integral_neg] at h
  change ∫ u, g u = 0
  linarith

end Jacobi.Strands

end
