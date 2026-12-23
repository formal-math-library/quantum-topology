import Canon.Lemmas.QuantumTeichmuller.GaugeBoundary

/-!
# The weights of the edges are gauge invariant

A gauge transformation of the shapes of an ordered triangulation changes the angles of the
tetrahedra and not the weights of the edges.  Each change of an angle at an edge is a sum of two
terms, one for each side of the tetrahedron that contains the edge, and the terms of two sides that
are glued are opposite.

## Main results

* `FurtherNotions.KnotTriangulations.weightForm`: the weight of an edge as a linear function of the
  angles.
* `FurtherNotions.KnotTriangulations.isGaugeInvariant_weightForm`: it is gauge invariant.
-/

noncomputable section

open QuantumTeichmuller OrderedTriangulation TuraevViro

namespace FurtherNotions.KnotTriangulations

variable (X : OrderedTriangulation)

open Classical in
/-- The weight of the edge `d` as a linear function of the angles: the sum of the angles at the
edges of tetrahedra that form `d`. -/
def weightForm (d : X.Edge) : (X.Tet → Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
  ∑ x : X.Tet × TetEdge, if X.edge x.1 x.2 = d then
    (LinearMap.proj x.2.parameterIndex : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) ∘ₗ LinearMap.proj x.1 else 0

open Classical in
theorem weightForm_apply (d : X.Edge) (v : X.Tet → Fin 3 → ℝ) :
    weightForm X d v =
      ∑ x : X.Tet × TetEdge, if X.edge x.1 x.2 = d then v x.1 x.2.parameterIndex else 0 := by
  simp only [weightForm, LinearMap.coe_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun x _ => by split <;> simp

/-- On the angles of a shape it is the weight of the edge. -/
theorem weightForm_angle (d : X.Edge) (α : X.Shape) : weightForm X d α.angle = α.weight d :=
  weightForm_apply X d α.angle

/-- The edge of the side opposite to the vertex `i` that is opposite to the `p`-th vertex of the
side. -/
def sideEdge (i : Fin 4) (p : Fin 3) : TetEdge :=
  ⟨{i.succAbove (p + 1), i.succAbove (p + 2)}, by revert i p; decide⟩

theorem notMem_sideEdge (i : Fin 4) (p : Fin 3) : i ∉ (sideEdge i p).1 := by
  revert i p; decide

/-- In one tetrahedron: the difference of the sums of `G` over the next and over the previous pair
of opposite edges, taken at each edge with a coefficient `D`, is a sum over the sides and their
edges. -/
theorem sum_sideEdge (D G : TetEdge → ℝ) (ε : ℝ) :
    ∑ i : Fin 4, ∑ p : Fin 3, D (sideEdge i p) *
        ((-1) ^ (i : ℕ) * ε * (G (sideEdge i (p + 1)) - G (sideEdge i (p - 1)))) =
      ∑ s : TetEdge, D s * (ε * ((∑ s' : TetEdge,
          if s'.parameterIndex = s.parameterIndex + 1 then G s' else 0) -
        ∑ s' : TetEdge, if s'.parameterIndex = s.parameterIndex - 1 then G s' else 0)) := by
  have h : (Finset.univ : Finset TetEdge) = {⟨{0, 1}, rfl⟩, ⟨{0, 2}, rfl⟩, ⟨{0, 3}, rfl⟩,
      ⟨{1, 2}, rfl⟩, ⟨{1, 3}, rfl⟩, ⟨{2, 3}, rfl⟩} := by decide
  have e : ∀ i p, sideEdge i p = (![![⟨{2, 3}, rfl⟩, ⟨{1, 3}, rfl⟩, ⟨{1, 2}, rfl⟩],
      ![⟨{2, 3}, rfl⟩, ⟨{0, 3}, rfl⟩, ⟨{0, 2}, rfl⟩],
      ![⟨{1, 3}, rfl⟩, ⟨{0, 3}, rfl⟩, ⟨{0, 1}, rfl⟩],
      ![⟨{1, 2}, rfl⟩, ⟨{0, 2}, rfl⟩, ⟨{0, 1}, rfl⟩]] : Fin 4 → Fin 3 → TetEdge) i p := by decide
  have q : ∀ s : TetEdge, s.parameterIndex = if s.1 = {0, 1} ∨ s.1 = {2, 3} then 0 else
      if s.1 = {0, 2} ∨ s.1 = {1, 3} then 1 else 2 := by decide
  simp +decide [h, e, q, Fin.sum_univ_succ]
  ring

variable {X}

/-- The edges of two sides that are glued are the same in order. -/
theorem edge_sideEdge_partner (s : X.Tet × Fin 4) (p : Fin 3) :
    X.edge (X.partner s).1 (sideEdge (X.partner s).2 p) = X.edge s.1 (sideEdge s.2 p) := by
  by_cases h : X.partner s = s
  · rw [h]
  · exact (Quot.sound ⟨s.2, p + 1, p + 2, h, rfl, rfl, rfl⟩).symm

/-- **The weight of every edge is gauge invariant.** -/
theorem isGaugeInvariant_weightForm (d : X.Edge) : X.IsGaugeInvariant (weightForm X d) := by
  classical
  rw [isGaugeInvariant_iff_gaugeChange]
  intro g hg
  let A : X.Tet × Fin 4 → ℝ := fun s => ∑ p : Fin 3,
    (if X.edge s.1 (sideEdge s.2 p) = d then 1 else 0) *
      ((-1) ^ (s.2 : ℕ) * ((X.sign s.1 : ℤ) : ℝ) *
        (g (X.edge s.1 (sideEdge s.2 (p + 1))) - g (X.edge s.1 (sideEdge s.2 (p - 1)))))
  have hA : ∀ s, A (X.partner s) = -A s := fun s => by
    by_cases h : X.partner s = s
    · have h0 : ∀ p, g (X.edge s.1 (sideEdge s.2 p)) = 0 := fun p =>
        hg _ fun hint => hint s.1 s.2 _ h (notMem_sideEdge _ _) rfl
      simp [A, h, h0]
    · have hs : (-1 : ℝ) ^ ((X.partner s).2 : ℕ) * ((X.sign (X.partner s).1 : ℤ) : ℝ) =
          -((-1) ^ (s.2 : ℕ) * ((X.sign s.1 : ℤ) : ℝ)) := by
        have := congrArg (fun u : ℤˣ => ((u : ℤ) : ℝ)) (X.sign_partner s h)
        simpa using this
      simp only [A, edge_sideEdge_partner, hs, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun p _ => by ring
  have hsum : ∑ s, A s = 0 := by
    have h := Equiv.sum_comp (Function.Involutive.toPerm _ X.partner_involutive) A
    simp only [Function.Involutive.coe_toPerm, hA, Finset.sum_neg_distrib] at h
    linarith
  have h : weightForm X d (fun t j => Real.pi * X.cyclicDiff t (X.pairSum g t) j) =
      Real.pi * ∑ s, A s := by
    rw [weightForm_apply, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [show ∑ i, A (t, i) = _ from sum_sideEdge (fun s => if X.edge t s = d then 1 else 0)
      (fun s => g (X.edge t s)) _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [cyclicDiff, pairSum]
    split <;> simp
  rw [h, hsum, mul_zero]

end FurtherNotions.KnotTriangulations

end
