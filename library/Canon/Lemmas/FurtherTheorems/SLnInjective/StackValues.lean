/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.CornerRows
import Canon.Lemmas.FurtherTheorems.SLnInjective.FaceCharts
import Canon.Lemmas.FurtherTheorems.SLnInjective.LayersPaths
import Canon.Lemmas.FurtherTheorems.SLnInjective.RowRelations
import Canon.Lemmas.FurtherTheorems.SLnInjective.TrivialArc

/-!
# Products of arcs and vertices in a triangle

For `SL₃`, the webs with one vertex and one edge to each side of the triangle have values which are
products of the values of two arcs.  So there is, for all numbers of arcs at the corners and of such
vertices, a web with the highest states and as many ends, and these webs have independent values.

## Main results

* `FurtherTheorems.SLnInjective.exists_tripod`: the values of the vertices.
* `FurtherTheorems.SLnInjective.exists_pieceProducts`: webs with independent values.
-/

open scoped Manifold ContDiff
open Set Skein Surface SLnTriangle

universe u

noncomputable section

namespace FurtherTheorems.SLnInjective

/-- The three ends on the side `0` of a trivial arc, an arc at the corner `0` and an arc at the
corner `1`, and the three other ends. -/
def tripodEnds : Fin 3 ⊕ Fin 3 ≃ Fin 2 ⊕ (Fin 2 ⊕ Fin 2) where
  toFun := Sum.elim ![.inr (.inr 1), .inr (.inl 0), .inl 0] ![.inl 1, .inr (.inl 1), .inr (.inr 0)]
  invFun := Sum.elim ![.inl 2, .inr 0] (Sum.elim ![.inl 1, .inr 1] ![.inr 2, .inl 0])
  left_inv := by decide
  right_inv := by decide

variable {D : Type u} [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
  [IsManifold (𝓡∂ 2) ∞ D] {o' : Manifold.Orientation (𝓡∂ 2) D}
  {τ : IdealTriangulation D Unit (Fin 3)} {R : Type*} [CommRing R] {w : Rˣ}
  {φ₀ : StatedSLnSkein 3 o' R (w ^ 3) →ₐ[R] FockGoncharovTorus R w τ 3}

/-- **The value of a vertex** with one edge to each side, a sink for `b = false`. -/
theorem exists_tripod (hτ : τ.IsSmooth (𝓡∂ 2) o') (hφ : IsSLnTriangleMap w τ () φ₀) (b : Bool) :
    ∃ z ∈ highestClasses o' R (w ^ 3) 3, ∃ u : Rˣ,
      φ₀ z = (u : R) • (arcValue w τ b 0 (2 : Fin 3) 2 * arcValue w τ (!b) 1 (2 : Fin 3) 1) := by
  have := τ.t2Space
  obtain ⟨x, hx⟩ := τ.edgeSet_nonempty (τ.side () 0)
  have hxw := wall_eq_edgeSet hx
  obtain ⟨κ, hκ⟩ := exists_isFaceCharts hτ
  obtain ⟨A, hA, uA, hA'⟩ := exists_trivialArc (o := o') (R := R) (v := w ^ 3) (n := 3)
    (by norm_num) (x := x) (connectedComponentIn_nonempty_iff.1 ⟨x, hxw ▸ hx⟩) b
  obtain ⟨G, hG, hG'⟩ := exists_isRow_arc (by norm_num) hφ b 0 fun _ => -1
  obtain ⟨H, hH, hH'⟩ := exists_isRow_arc (by norm_num) hφ (!b) 1 fun _ => -2
  have h := (hA.mul (by norm_num) (hG.mul (by norm_num) hH (by norm_num)) (by
    rintro i (j | j) <;> fin_cases i <;> norm_num)).reindex tripodEnds
  set F := fun s : Fin 3 ⊕ Fin 3 → Fin 3 =>
    A ((s ∘ tripodEnds.symm) ∘ Sum.inl) * (G (((s ∘ tripodEnds.symm) ∘ Sum.inr) ∘ Sum.inl) *
      H (((s ∘ tripodEnds.symm) ∘ Sum.inr) ∘ Sum.inr)) with hF
  have h' : IsRow o' (w ^ 3) (Sum.elim (fun _ : Fin 3 => b) ![!b, !b, !b])
      (Sum.elim (fun _ : Fin 3 => τ.edgeSet (τ.side () 0)) ![τ.edgeSet (τ.side () 0),
        τ.edgeSet (τ.side () 2), τ.edgeSet (τ.side () 1)])
      (Sum.elim ![-2, -1, 0] ![1, -1, -2]) F := by
    convert h using 1
    · funext i
      rcases i with i | i <;> fin_cases i <;> simp [tripodEnds]
    · funext i
      rcases i with i | i <;> fin_cases i <;> simp [tripodEnds, hxw]
    · funext i
      rcases i with i | i <;> fin_cases i <;> simp [tripodEnds]
  have hC : ∀ j : Fin 3, ![τ.edgeSet (τ.side () 0), τ.edgeSet (τ.side () 2),
      τ.edgeSet (τ.side () 1)] j = τ.edgeSet (τ.side () 0) →
        (∀ i, (![1, -1, -2] : Fin 3 → ℝ) j < ![-2, -1, 0] i) ∨
          ∀ i, (![-2, -1, 0] : Fin 3 → ℝ) i < ![1, -1, -2] j := fun j hj => by
    fin_cases j
    · refine .inr fun i => ?_
      fin_cases i <;> norm_num
    · exact absurd hj (edgeSet_ne (by decide))
    · exact absurd hj (edgeSet_ne (by decide))
  obtain ⟨V, hV, u, hu⟩ := h'.vertex hκ (by norm_num) (Fin.strictMono_iff_lt_succ.2 fun i => by
    fin_cases i <;> simp) hC
  refine ⟨V fun _ => 2, hV.mem_highestClasses fun _ => rfl, u (finRotate 3) * uA 0, ?_⟩
  have hval : ∀ σ : Equiv.Perm (Fin 3), φ₀ (F (Sum.elim σ fun _ => 2)) =
      (if σ 2 = 0 then (uA (σ 2) : R) else 0) •
        (arcValue w τ b 0 (σ 1) 2 * arcValue w τ (!b) 1 2 (σ 0)) := fun σ => by
    simp only [hF, map_mul, hA', hG', hH']
    show φ₀ (if σ 2 = 0 then (uA (σ 2) : R) • 1 else 0) *
      (arcValue w τ b 0 (σ 1) 2 * arcValue w τ (!b) 1 2 (σ 0)) = _
    split_ifs <;> simp
  simp only [Units.smul_def] at hu
  rw [hu, map_sum, Finset.sum_eq_single (finRotate 3)]
  · rw [map_smul, hval, smul_smul, Units.val_mul]
    rfl
  · intro σ _ hσ
    rw [map_smul, hval]
    by_cases h2 : σ 2 = 0
    · have h1 : σ 1 < 2 := by
        revert σ
        decide
      rw [arcValue_eq_zero h1, zero_mul, smul_zero, smul_zero]
    · rw [if_neg h2, zero_smul, smul_zero]
  · simp

/-- The vertices with the highest states. -/
theorem tripod_mem_leadExponents (hτ : τ.IsSmooth (𝓡∂ 2) o')
    (hφ : IsSLnTriangleMap w τ () φ₀) (b : Bool) :
    (3, bif b then leftExponent 0 + nextRightExponent 1 else rightExponent 0 + nextLeftExponent 1) ∈
      leadExponents (by norm_num) φ₀ := by
  obtain ⟨z, hz, u, hu⟩ := exists_tripod hτ hφ b
  refine ⟨z, hz, ?_⟩
  rw [hu]
  have h := hasLead_arcValue (τ := τ) (R := R) (w := w) b 0 (s := (2 : Fin 3)) rfl
  refine HasLead.smul ?_ u
  cases b
  · exact (congrArg (HasLead · _) (triangleExponent_add _ _)).mpr
      (h.mul hasLead_slnCornerValue_next)
  · exact (congrArg (HasLead · _) (triangleExponent_add _ _)).mpr (h.mul
      ((congrArg (HasLead _) slnReverseCornerValue_next).mpr (hasLead_e _)))

/-- The exponents of the products. -/
theorem stack_mem_leadExponents (hτ : τ.IsSmooth (𝓡∂ 2) o') (hφ : IsSLnTriangleMap w τ () φ₀)
    (d : (Fin 3 → ℕ) × (Fin 3 → ℕ) × ℤ) :
    (2 * ∑ a, (d.1 a + d.2.1 a) + 3 * d.2.2.natAbs, stackExponent d) ∈
      leadExponents (by norm_num) φ₀ := by
  have h := add_mem (sum_mem fun a (_ : a ∈ Finset.univ) =>
    add_mem (nsmul_mem (arc_mem_leadExponents (by norm_num) hφ true a) (d.1 a))
      (nsmul_mem (arc_mem_leadExponents (by norm_num) hφ false a) (d.2.1 a)))
    (add_mem (nsmul_mem (tripod_mem_leadExponents hτ hφ false) d.2.2.toNat)
      (nsmul_mem (tripod_mem_leadExponents hτ hφ true) (-d.2.2).toNat))
  convert h using 1
  refine Prod.ext ?_ (funext fun v => ?_)
  · simp [Fin.sum_univ_three]
    omega
  · simp [stackExponent, Fin.sum_univ_three]
    ring

/-- The numbers of arcs at the corners, in both directions, and of vertices, with a sign. -/
def PieceCount.stack {p q : Fin 3 → ℕ} (d : PieceCount p q) : (Fin 3 → ℕ) × (Fin 3 → ℕ) × ℤ :=
  (fun a => d.arc a (a + 2), fun a => d.arc (a + 2) a, d.tripod true - d.tripod false)

/-- The number of ends of the pieces. -/
theorem PieceCount.sum_eq {p q : Fin 3 → ℕ} (d : PieceCount p q) :
    2 * ∑ a, (d.stack.1 a + d.stack.2.1 a) + 3 * d.stack.2.2.natAbs = ∑ k, (p k + q k) := by
  have h₁ := d.sum_arc_add 0
  have h₂ := d.sum_arc_add 1
  have h₃ := d.sum_arc_add 2
  have h₄ := d.sum_arc_add' 0
  have h₅ := d.sum_arc_add' 1
  have h₆ := d.sum_arc_add' 2
  have h₇ := d.tripod_eq_zero
  simp only [Fin.sum_univ_three, d.arc_self] at h₁ h₂ h₃ h₄ h₅ h₆ ⊢
  show 2 * (d.arc 0 2 + d.arc 2 0 + (d.arc 1 0 + d.arc 0 1) + (d.arc 2 1 + d.arc 1 2)) +
    3 * (d.tripod true - d.tripod false : ℤ).natAbs = _
  omega

/-- The numbers of pieces are determined by the numbers of arcs at the corners and of vertices. -/
theorem PieceCount.eq_of_stack_eq {p q p' q' : Fin 3 → ℕ} {d : PieceCount p q}
    {d' : PieceCount p' q'} (h : d.stack = d'.stack) : d.arc = d'.arc ∧ d.tripod = d'.tripod := by
  have h0 := congrFun (congrArg Prod.fst h)
  have h1 := congrFun (congrArg (fun x => x.2.1) h)
  have h2 : (d.tripod true - d.tripod false : ℤ) = d'.tripod true - d'.tripod false :=
    congrArg (fun x => x.2.2) h
  have h3 := d.tripod_eq_zero
  have h4 := d'.tripod_eq_zero
  refine ⟨funext fun i => funext fun j => ?_, funext fun b => ?_⟩
  · by_cases hij : i = j
    · rw [hij, d.arc_self, d'.arc_self]
    · obtain rfl | rfl : j = i + 2 ∨ i = j + 2 := by
        revert i j
        decide
      exacts [h0 i, h1 j]
  · cases b <;> omega

/-- **Products of arcs and vertices for `SL₃`.**  Let the points on each side of the triangle be
sorted by their directions.  For all numbers of arcs and vertices with these ends there is a web
with the highest states and as many ends, and these webs have independent values. -/
theorem exists_pieceProducts (hτ : τ.IsSmooth (𝓡∂ 2) o') (hφ : IsSLnTriangleMap w τ () φ₀) :
    ∃ s : (Σ c : {c : Fin 3 → List Bool | ∀ k, ∃ i j,
        c k = List.replicate i true ++ List.replicate j false},
          PieceCount (fun k => (c.1 k).count false) (fun k => (c.1 k).count true)) →
            StatedSLnSkein 3 o' R (w ^ 3),
      (∀ p, s p ∈ highestClasses o' R (w ^ 3) (∑ k, (p.1.1 k).length)) ∧
        LinearIndependent R fun p => φ₀ (s p) := by
  refine exists_linearIndependent_values (by norm_num) (k := fun p => stackExponent p.2.stack)
    (fun p q h => ?_) fun p => ?_
  · obtain ⟨⟨c, hc⟩, d⟩ := p
    obtain ⟨⟨c', hc'⟩, d'⟩ := q
    obtain ⟨h1, h2⟩ := PieceCount.eq_of_stack_eq (stackExponent_injective h)
    obtain rfl : c = c' := funext fun k => by
      have h3 := (d.sum_arc_add k).symm.trans (h1 ▸ h2 ▸ d'.sum_arc_add k)
      have h4 := (d.sum_arc_add' k).symm.trans (h1 ▸ h2 ▸ d'.sum_arc_add' k)
      obtain ⟨i, j, hi⟩ := hc k
      obtain ⟨i', j', hi'⟩ := hc' k
      simp [hi, hi', List.count_replicate] at h3 h4
      rw [hi, hi', h3, h4]
    obtain ⟨a, t⟩ := d
    obtain ⟨a', t'⟩ := d'
    obtain rfl : a = a' := h1
    obtain rfl : t = t' := h2
    rfl
  · have h := stack_mem_leadExponents hτ hφ p.2.stack
    rw [p.2.sum_eq] at h
    convert h using 3
    exact (List.count_false_add_count_true _).symm

end FurtherTheorems.SLnInjective
