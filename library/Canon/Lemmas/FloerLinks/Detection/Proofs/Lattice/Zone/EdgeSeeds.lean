/-
Lemmas only: entered subsquares next to an edge between two faces of a region.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.RefineSampled
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Zone.FaceSpread

/-!
# Entered subsquares next to edges

Near every point of an edge are subedges and the cubes on both sides of the subsquares at them.
Where two faces of the region run alike at the edge these subsquares are entries, and where they
are opposite, the subsquares of one face are entered with those of the other.  So entered
subsquares come as near as wanted to the points of the edge.

## Main results

* `FloerLinks.Lattice.IsInsertable.hasEnteredNear_of_suture`
* `FloerLinks.Lattice.IsInsertable.hasEnteredNear_of_glue`
-/

noncomputable section

open Set Filter Topology Grid.Cubical Canon.Sutured
open Canon (SphereThree)
open FloerLinks.Detection (sidePlane backStep edgeSquare exists_edgeSquare
  exists_axis_of_adjacent adjacent_of_boundary_ne_zero boundary_swap)
open FloerLinks.Sampling (point)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

variable {M : ℕ} {Ax : Plane} {a : Vertex} {q b q' b' : Bool} {z : ℝ × ℝ × ℝ}

/-- Two squares at an edge meet in the edge. -/
theorem pointCoord_of_mem_edgeSquares (hne : (q, b) ≠ (q', b'))
    (h₁ : z ∈ (edgeSquare Ax a q b).carrier) (h₂ : z ∈ (edgeSquare Ax a q' b').carrier) :
    (∀ i, pointCoord (sidePlane Ax i) z = normalCoord (sidePlane Ax i) a) ∧
      (normalCoord Ax a : ℝ) ≤ pointCoord Ax z ∧ pointCoord Ax z ≤ normalCoord Ax a + 1 := by
  have x₁ := pointCoord_mem_of_mem_carrier h₁
  have x₂ := pointCoord_mem_of_mem_carrier h₂
  have a₁ := x₁ Ax
  have b₁ := x₁ (sidePlane Ax true)
  have c₁ := x₁ (sidePlane Ax false)
  have b₂ := x₂ (sidePlane Ax true)
  have c₂ := x₂ (sidePlane Ax false)
  cases Ax <;> cases q <;> cases b <;> cases q' <;> cases b' <;>
    simp [edgeSquare, sidePlane, backStep, Plane.normal, normalCoord, Bool.forall_bool]
      at hne a₁ b₁ c₁ b₂ c₂ ⊢ <;>
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [a₁.1, a₁.2]

/-- The coordinates of the cubes at a subedge. -/
theorem normalCoord_subedge (M k : ℕ) (Ax : Plane) (a : Vertex) (q b up : Bool) (r : Plane) :
    (r = Ax ∧ normalCoord r ((edgeSquare Ax (subedgePoint M Ax a k) q b).cubeOn up) =
        M * normalCoord r a + k) ∨
      ∃ i, r = sidePlane Ax i ∧
        (normalCoord r ((edgeSquare Ax (subedgePoint M Ax a k) q b).cubeOn up) =
            M * normalCoord r a ∨
          normalCoord r ((edgeSquare Ax (subedgePoint M Ax a k) q b).cubeOn up) =
            M * normalCoord r a - 1) := by
  cases Ax <;> cases r <;> cases q <;> cases b <;> cases up <;>
    simp [edgeSquare, sidePlane, backStep, subedgePoint, Plane.normal, Square.cubeOn,
      normalCoord, Bool.exists_bool]

/-- **Near a point of an edge is a subedge**, with the centres of the cubes at it. -/
theorem exists_subedge_near (hM : 0 < M)
    (hz : ∀ i, pointCoord (sidePlane Ax i) z = normalCoord (sidePlane Ax i) a)
    (h₁ : (normalCoord Ax a : ℝ) ≤ pointCoord Ax z) (h₂ : pointCoord Ax z ≤ normalCoord Ax a + 1) :
    ∃ k < M, ∀ q b up,
      ‖point (M : ℝ)⁻¹ ((edgeSquare Ax (subedgePoint M Ax a k) q b).cubeOn up) - z‖ ≤
        (M : ℝ)⁻¹ := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  set u := (pointCoord Ax z - normalCoord Ax a) * M with hu
  have hu₀ : 0 ≤ u := mul_nonneg (by linarith) hM'.le
  have hu₁ : u ≤ M := mul_le_of_le_one_left hM'.le (by linarith)
  obtain ⟨k, hk, hku⟩ : ∃ k : ℕ, k < M ∧ (k : ℝ) ≤ u ∧ u ≤ k + 1 := by
    by_cases h : ⌊u⌋₊ < M
    · exact ⟨_, h, Nat.floor_le hu₀, (Nat.lt_floor_add_one u).le⟩
    · refine ⟨M - 1, by omega, ?_⟩
      have := (Nat.cast_le (α := ℝ)).2 (not_lt.1 h)
      have := Nat.floor_le hu₀
      rw [Nat.cast_sub hM, Nat.cast_one]
      constructor <;> linarith
  refine ⟨k, hk, fun q b up => norm_sub_le_iff_inBox.2 fun r => ?_⟩
  rw [pointCoord_point, div_sub' hM'.ne', abs_div, Nat.abs_cast, ← one_div,
    div_le_div_iff_of_pos_right hM', abs_le]
  rcases normalCoord_subedge M k Ax a q b up r with ⟨rfl, hn⟩ | ⟨i, rfl, hn | hn⟩ <;>
    rw [hn] <;> push_cast
  · rw [hu] at hku
    constructor <;> linarith [hku.1, hku.2]
  all_goals
    rw [hz i]
    constructor <;> linarith

variable {L : Layout}

/-- An edge with a value runs along an axis. -/
theorem Layout.exists_axisEdge {s : L.squares} {u v : Vertex} (h : L.edgeValue s u v ≠ 0) :
    ∃ (Ax : Plane) (a : Vertex) (σ : ℤ), (σ = 1 ∨ σ = -1) ∧
      ∀ x : L.squares, L.edgeValue x a (Ax.normal.translate a) = σ * L.edgeValue x u v := by
  obtain ⟨Ax, rfl | rfl⟩ :=
    exists_axis_of_adjacent (adjacent_of_boundary_ne_zero (right_ne_zero_of_mul h))
  · exact ⟨Ax, u, 1, .inl rfl, fun x => (one_mul _).symm⟩
  · exact ⟨Ax, v, -1, .inr rfl, fun x => by
      simp [Layout.edgeValue, Detection.edgeSign, boundary_swap _ v]⟩

variable {P : Piece SphereThree} {φ : SphereThree → ℂ} {ε κ : ℝ} {N : ℕ}
  {c₀ : Vertex} {e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree} {g : Space → ℂ}
  {R δ : ℝ} {l : ℝ × (Fin 3 → ℝ)} {s t : L.squares} {us ut : Bool} {u v : Vertex}

/-- The subsquares at a subedge are squares of the refined layout with the values of the edge. -/
theorem Layout.edgeValue_subedge (hM : 0 < M) {x : L.squares}
    (hx : edgeSquare Ax a q b = (x : Square)) {k : ℕ} (hk : k < M) :
    IsSubsquare M (x : Square) (edgeSquare Ax (subedgePoint M Ax a k) q b) ∧
      ∃ h : edgeSquare Ax (subedgePoint M Ax a k) q b ∈ (L.refined M).squares,
        (L.refined M).edgeValue ⟨_, h⟩ (subedgePoint M Ax a k)
            (Ax.normal.translate (subedgePoint M Ax a k)) =
          L.edgeValue x a (Ax.normal.translate a) := by
  have hsub : IsSubsquare M (x : Square) (edgeSquare Ax (subedgePoint M Ax a k) q b) :=
    hx ▸ (isSubsquare_edgeSquare_iff hM _ q b).2 ⟨onCoarse_subedgePoint Ax a k q, by
      simp [coarseCube_subedgePoint Ax a hk, onCoarse_subedgePoint]⟩
  refine ⟨hsub, (Layout.mem_refined hM _).2 ⟨x, x.2, hsub⟩, ?_⟩
  have := edgeSign_subedge (L := L) (L' := L.refined M) (P := Ax) (u := a) hk (q := q) (b := b)
    (by rw [hx]; exact (Layout.refined_keep hM hsub).1)
  rw [hx] at this
  exact this

/-- **Next to an edge where two faces run alike** there are entered subsquares. -/
theorem IsInsertable.hasEnteredNear_of_suture (hi : IsInsertable P φ ε N κ L c₀ e g)
    (hs : L.IsFaceOf c₀ s us) (hne : s ≠ t) (hv : L.edgeValue s u v ≠ 0)
    (ht : L.edgeValue t u v = L.edgeValue s u v) (hzs : z ∈ (s : Square).carrier)
    (hzt : z ∈ (t : Square).carrier) : HasEnteredNear N L c₀ g s us z := by
  intro η hη
  obtain ⟨Ax, a, σ, hσ, hval⟩ := Layout.exists_axisEdge hv
  have hsv : L.edgeValue s a (Ax.normal.translate a) ≠ 0 := by
    rw [hval]; rcases hσ with e | e <;> simp [e, hv]
  have htv : L.edgeValue t a (Ax.normal.translate a) =
      L.edgeValue s a (Ax.normal.translate a) := by
    rw [hval, hval, ht]
  obtain ⟨q, b, hsq⟩ := exists_edgeSquare (right_ne_zero_of_mul hsv)
  obtain ⟨q', b', htq⟩ := exists_edgeSquare (right_ne_zero_of_mul (htv.trans_ne hsv))
  simp only at hsq htq
  have hqb : (q, b) ≠ (q', b') := fun e => hne (Subtype.ext (by
    rw [← hsq, ← htq]; simp [Prod.mk.injEq] at e; rw [e.1, e.2]))
  obtain ⟨hz, hz₁, hz₂⟩ := pointCoord_of_mem_edgeSquares hqb (hsq ▸ hzs) (htq ▸ hzt)
  refine (holdsForFineSamplings_bounds N L c₀ g 0 one_pos one_pos hη 0).mono ?_
  rintro M R δ l ⟨-, -, -, -, hh, -, hgood⟩
  have hM := hgood.pos
  obtain ⟨k, hk, hnear⟩ := exists_subedge_near hM hz hz₁ hz₂
  obtain ⟨hsub, hm, hsk⟩ := Layout.edgeValue_subedge hM hsq hk
  obtain ⟨hsub', hm', htk⟩ := Layout.edgeValue_subedge hM htq hk
  refine ⟨_, hsub, (hnear q b us).trans hh, fun K S next hS c₁ hK hat hcol hc₁ => ?_⟩
  refine Layout.IsEnteredSquare.of_suture
    (hat.refine hi.regular hM (Layout.mem_refined hM) fun _ _ _ h => Layout.refined_keep hM h)
    (hcol.refined hS hM hc₁.symm.symm) (s := ⟨_, hm⟩) (t := ⟨_, hm'⟩) (fun e => hqb ?_)
    (hsk.trans_ne hsv) (by rw [htk, hsk, htv])
    ((Layout.faces_refined_iff hM hc₁ hsub).2 ⟨us, hs.2⟩)
  exact Detection.edgeSquare_injective (a₁ := (q, b)) (a₂ := (q', b')) (congrArg Subtype.val e)

/-- **Next to an edge where two faces are opposite** one face has entered subsquares where the
other has entered points. -/
theorem IsInsertable.hasEnteredNear_of_glue (hi : IsInsertable P φ ε N κ L c₀ e g)
    (hs : L.IsFaceOf c₀ s us) (ht' : L.IsFaceOf c₀ t ut) (hv : L.edgeValue s u v ≠ 0)
    (ht : L.edgeValue t u v = -L.edgeValue s u v) (hzs : z ∈ (s : Square).carrier)
    (hzt : z ∈ (t : Square).carrier) (hQ : z ∈ enteredPoints N L c₀ g s us) :
    HasEnteredNear N L c₀ g t ut z := by
  intro η hη
  obtain ⟨η₁, hη₁, hQ⟩ := hQ
  obtain ⟨Ax, a, σ, hσ, hval⟩ := Layout.exists_axisEdge hv
  have hsv : L.edgeValue s a (Ax.normal.translate a) ≠ 0 := by
    rw [hval]; rcases hσ with e | e <;> simp [e, hv]
  have htv : L.edgeValue t a (Ax.normal.translate a) =
      -L.edgeValue s a (Ax.normal.translate a) := by
    rw [hval, hval, ht, mul_neg]
  obtain ⟨q, b, hsq⟩ := exists_edgeSquare (right_ne_zero_of_mul hsv)
  obtain ⟨q', b', htq⟩ := exists_edgeSquare (right_ne_zero_of_mul
    (htv.trans_ne (neg_ne_zero.2 hsv)))
  simp only at hsq htq
  have hqb : (q, b) ≠ (q', b') := fun e => by
    obtain rfl : s = t := Subtype.ext (by
      rw [← hsq, ← htq]; simp [Prod.mk.injEq] at e; rw [e.1, e.2])
    omega
  obtain ⟨hz, hz₁, hz₂⟩ := pointCoord_of_mem_edgeSquares hqb (hsq ▸ hzs) (htq ▸ hzt)
  refine (hQ.and (holdsForFineSamplings_bounds N L c₀ g 0 one_pos one_pos
    (lt_min hη hη₁) 0)).mono ?_
  rintro M R δ l ⟨hQ, -, -, -, -, hh, -, hgood⟩
  have hM := hgood.pos
  obtain ⟨k, hk, hnear⟩ := exists_subedge_near hM hz hz₁ hz₂
  obtain ⟨hsub, hm, hsk⟩ := Layout.edgeValue_subedge hM hsq hk
  obtain ⟨hsub', hm', htk⟩ := Layout.edgeValue_subedge hM htq hk
  refine ⟨_, hsub', (hnear q' b' ut).trans (hh.trans (min_le_left _ _)),
    fun K S next hS c₁ hK hat hcol hc₁ => ?_⟩
  exact Layout.IsEnteredSquare.across_subedge hM
    (fun c hc => (Layout.sameRegion_refined_iff hM).2
      (hc₁.symm.trans ((mem_slabCubes hM).1 hc).1))
    (show c₁ ∉ coarseCube M ⁻¹' K from fun h => hK (hat.regions _ _ hc₁.symm h))
    (hat.refine hi.regular hM (Layout.mem_refined hM) fun _ _ _ h => Layout.refined_keep hM h)
    (hcol.refined hS hM hc₁) hgood.line (onCoarse_subedgePoint Ax a k)
    (s := ⟨_, hm⟩) (t := ⟨_, hm'⟩) (hsk.trans_ne hsv) (by rw [htk, hsk, htv])
    ((Layout.faces_refined_iff hM hc₁ hsub).2 ⟨us, hs.2⟩)
    ((Layout.faces_refined_iff hM hc₁ hsub').2 ⟨ut, ht'.2⟩)
    (hQ _ hsub ((hnear q b us).trans (hh.trans (min_le_right _ _))) K S next hS c₁ hK hat hcol hc₁)

end FloerLinks.Lattice

end
