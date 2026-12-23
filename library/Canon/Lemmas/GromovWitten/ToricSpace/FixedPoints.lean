/-
The fixed points of the torus on the toric threefold of a triangulation.
-/
import Canon.Lemmas.GromovWitten.ToricSpace.Curves
import Canon.Lemmas.GromovWitten.ToricSpace.OrbitCurves

/-!
# The fixed points of the torus on a toric threefold

The torus that fixes the volume form of the toric threefold of a triangulation has one fixed point
for every triangle, the origin of its chart.  On the compact invariant curve of an interior side two
points are fixed, those of the two triangles.

## Main definitions

* `GromovWitten.ToricTriangulation.fixedPoint`: the fixed point of a triangle.

## Main results

* `GromovWitten.ToricTriangulation.mem_range_fixedPoint_of_finite`: a finite set that is invariant
  under the torus consists of fixed points.
* `GromovWitten.ToricTriangulation.InteriorSide.line_mem_range_fixedPoint_iff`: the fixed points on
  an invariant curve.
-/

open Function Set
open scoped OnePoint

noncomputable section

namespace GromovWitten.ToricTriangulation

variable (X : ToricTriangulation)

/-- The **fixed point** of a triangle: the origin of its chart. -/
def fixedPoint (σ : Fin X.numTriangles) : X.ComplexPoints :=
  X.chartMap σ 0

variable {X}

theorem fixedPoint_mem_piece {σ : Fin X.numTriangles} {A : Set (ℤ × ℤ)} :
    X.fixedPoint σ ∈ X.piece A ↔ range (X.vertex σ) ⊆ A := by
  rw [fixedPoint, chartMap_mem_piece, range_subset_iff]
  exact forall_congr' fun i => ⟨fun h => by_contra fun hi => h hi rfl, fun h hi => absurd h hi⟩

theorem injective_fixedPoint : Injective X.fixedPoint := fun σ τ h => by
  refine X.range_injective (Subset.antisymm ?_ ?_)
  · rw [← fixedPoint_mem_piece, h, fixedPoint_mem_piece]
  · rw [← fixedPoint_mem_piece, ← h, fixedPoint_mem_piece]

/-- The torus fixes the points of the triangles. -/
@[simp]
theorem smul_fixedPoint (s : X.Vertex → Circle) (σ : Fin X.numTriangles) :
    s • X.fixedPoint σ = X.fixedPoint σ := by
  simp only [fixedPoint, smul_chartMap, Pi.zero_apply, mul_zero]
  rfl

/-- A **finite set that is invariant under the torus** consists of the fixed points of triangles. -/
theorem mem_range_fixedPoint_of_finite {B : Set X.ComplexPoints} (hB : B.Finite)
    (h : ∀ s ∈ X.volumeTorus, ∀ x ∈ B, s • x ∈ B) {x : X.ComplexPoints} (hx : x ∈ B) :
    x ∈ range X.fixedPoint := by
  obtain ⟨σ, hσ⟩ := exists_mem_piece x
  obtain ⟨u, rfl⟩ : ∃ u, X.chartMap σ u = x := ⟨_, chartMap_chart hσ⟩
  refine ⟨σ, congrArg _ (funext fun i => (by_contra fun hu => ?_ : u i = 0).symm)⟩
  obtain ⟨m, hm⟩ : ∃ m : Fin 3, m ≠ i := ⟨i + 1, by simp⟩
  have hk (a : Circle) : X.chartMap σ (fun l =>
      ((Pi.mulSingle i a * Pi.mulSingle m a⁻¹ : Fin 3 → Circle) l : ℂ) * u l) ∈ B := by
    obtain ⟨s, hs, h1⟩ := exists_chartCharacter_eq σ
      (c := Pi.mulSingle i a * Pi.mulSingle m a⁻¹) (by simp [Finset.prod_mul_distrib])
    have h2 := h s hs _ hx
    rw [smul_chartMap] at h2
    simpa only [h1] using h2
  have := hB.to_subtype
  have : Infinite Circle :=
    Circle.argEquiv.infinite_iff.2 (Ioc.infinite (neg_lt_self Real.pi_pos))
  refine not_injective_infinite_finite (fun a : Circle => (⟨_, hk a⟩ : B)) fun a b hab => ?_
  have h1 := congrFun ((isOpenEmbedding_chartMap σ).injective (congrArg Subtype.val hab)) i
  simp only [Pi.mul_apply, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hm.symm, mul_one] at h1
  exact Circle.ext (mul_right_cancel₀ hu h1)

namespace InteriorSide

variable (e : X.InteriorSide)

@[simp]
theorem line_zero : e.line ((0 : ℂ) : OnePoint ℂ) = X.fixedPoint e.source.1 :=
  congrArg (X.chartMap e.source.1) (Pi.single_zero _)

@[simp]
theorem line_infty : e.line ∞ = X.fixedPoint e.target.1 :=
  rfl

/-- The two triangles of a side are different. -/
theorem source_ne_target : e.source.1 ≠ e.target.1 := fun h =>
  e.apex_source_notMem ⟨e.source.2 + 2, by rw [apex, h]⟩

/-- The fixed points on an invariant curve are those of its two triangles. -/
theorem line_mem_range_fixedPoint_iff {z : OnePoint ℂ} :
    e.line z ∈ range X.fixedPoint ↔ z = (0 : ℂ) ∨ z = ∞ := by
  refine ⟨?_, ?_⟩
  · induction z using OnePoint.rec with
    | infty => exact fun _ => .inr rfl
    | coe u =>
      rintro ⟨τ, hτ⟩
      refine .inl (congrArg _ (by_contra fun hu => ?_))
      -- the curve is in a piece with two vertices
      have h1 : e.line (u : OnePoint ℂ) ∈ X.piece {e.start, e.finish} := by
        refine chartMap_mem_piece.2 fun i hi => ?_
        obtain rfl : i = e.source.2 + 2 := by
          have hcases (i k : Fin 3) : k = i ∨ k = i + 1 ∨ k = i + 2 := by decide +revert
          obtain rfl | rfl | rfl := hcases e.source.2 i
          exacts [absurd (.inl rfl) hi, absurd (.inr rfl) hi, rfl]
        rwa [Pi.single_eq_same]
      rw [← hτ, fixedPoint_mem_piece] at h1
      have h2 := ncard_le_ncard h1 (toFinite _)
      rw [← image_univ, ncard_image_of_injective _ (X.vertex_injective τ), ncard_univ,
        Nat.card_eq_fintype_card, Fintype.card_fin] at h2
      exact absurd (h2.trans (ncard_insert_le _ _)) (by simp)
  · rintro (rfl | rfl)
    exacts [⟨_, e.line_zero.symm⟩, ⟨_, rfl⟩]

end InteriorSide

end GromovWitten.ToricTriangulation
