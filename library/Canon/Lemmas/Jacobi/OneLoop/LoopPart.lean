/-
The loop parts of a series of connected open diagrams.
-/
import Canon.Jacobi.LoopPart
import Canon.Lemmas.Jacobi.DegreeOnePart
import Canon.Lemmas.Jacobi.LegBound
import Canon.Lemmas.Jacobi.OneLoop.Structure
import Canon.Lemmas.RingTheory.GradedCompletion

/-!
# The loop parts of a series of connected diagrams

A connected diagram of degree `d` has a loop degree, which is at most `d`. So a series all of
whose terms are combinations of connected diagrams is the sum of its loop parts; its part without
loops lives in degree one and its part with one loop is a series of wheels with an even number of
spokes.

## Main results

* `Jacobi.component_eq_sum_loopPart`: the series is the sum of its loop parts.
* `Jacobi.loopPart_zero_eq_zero`: without a term of degree one there is no part without loops.
* `Jacobi.exists_loopPart_one_eq_wheels`: the part with one loop is a series of even wheels.
-/

noncomputable section

namespace Jacobi

open TangleSpace TangleDiagram

namespace TangleDiagram

variable (D : TangleDiagram Unit)

/-- A connected diagram has a leg. -/
theorem card_legs_pos_of_connected (hD : D.graph.Connected) : 0 < Fintype.card D.L := by
  obtain ⟨v | l⟩ := hD.1
  · obtain ⟨l, -⟩ := D.linked_leg v
    exact Fintype.card_pos_iff.mpr ⟨l⟩
  · exact Fintype.card_pos_iff.mpr ⟨l⟩

/-- A connected diagram has a loop degree, which is at most its degree. -/
theorem exists_hasLoopDegree_le (hD : D.graph.Connected) :
    ∃ n, n ≤ D.degree ∧ D.HasLoopDegree n := by
  have h1 := D.card_legs_pos_of_connected hD
  have h2 := D.graph.card_legs_le_of_connected hD
  obtain ⟨r, hr⟩ := D.even_card_halfEdge
  refine ⟨(Fintype.card D.V + 2 - Fintype.card D.L) / 2, ?_, hD, ?_⟩
  · unfold degree
    omega
  · omega

variable {D}

/-- The loop degree is unique. -/
theorem HasLoopDegree.unique {m n : ℕ} (hm : D.HasLoopDegree m) (hn : D.HasLoopDegree n) :
    m = n := by
  have := hm.2
  have := hn.2
  omega

end TangleDiagram

variable {k : Type*} [CommRing k] {d : ℕ} {x : OpenSpace k}

/-- A combination of connected diagrams of degree `d` is the sum of its components of loop degree
at most `d`. -/
theorem sum_loopComponent_eq_self
    (hx : x ∈ Submodule.span k
      {y | ∃ D : TangleDiagram Unit, D.graph.Connected ∧ D.degree = d ∧ y = of k _ D}) :
    ∑ n ∈ Finset.range (d + 1), loopComponent k n x = x := by
  refine Submodule.span_induction ?_ ?_ (fun a b _ _ ha hb => ?_) (fun c a _ ha => ?_) hx
  · rintro _ ⟨D, hc, hd, rfl⟩
    obtain ⟨m, hm, hDm⟩ := D.exists_hasLoopDegree_le hc
    rw [Finset.sum_eq_single_of_mem m (Finset.mem_range.mpr (by omega))]
    · rw [loopComponent_of, if_pos hDm]
    · intro n _ hn
      rw [loopComponent_of, if_neg (fun h => hn (h.unique hDm))]
  · simp
  · simp only [map_add, Finset.sum_add_distrib, ha, hb]
  · simp only [map_smul, ← Finset.smul_sum, ha]

/-- There is no connected diagram of degree zero. -/
theorem eq_zero_of_mem_connected_degree_zero
    (hx : x ∈ Submodule.span k
      {y | ∃ D : TangleDiagram Unit, D.graph.Connected ∧ D.degree = 0 ∧ y = of k _ D}) :
    x = 0 := by
  refine (Submodule.mem_bot k).mp (Submodule.span_le.mpr ?_ hx)
  rintro _ ⟨D, hc, hd, rfl⟩
  obtain ⟨r, hr⟩ := D.even_card_halfEdge
  have := D.card_legs_pos_of_connected hc
  unfold degree at hd
  omega

variable {k : Type*} [Field k] [CharZero k] {d : ℕ} {x : OpenSpace k}

/-- In degree at least two a combination of connected diagrams has no component without loops. -/
theorem loopComponent_zero_eq_zero (hd : 2 ≤ d)
    (hx : x ∈ Submodule.span k
      {y | ∃ D : TangleDiagram Unit, D.graph.Connected ∧ D.degree = d ∧ y = of k _ D}) :
    loopComponent k 0 x = 0 := by
  refine LinearMap.mem_ker.mp (Submodule.span_le.mpr ?_ hx)
  rintro _ ⟨D, hc, hD, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, loopComponent_of]
  split_ifs with h
  · have : Nonempty D.V := by
      have := h.2
      unfold degree at hD
      exact Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v⟩ := this
    exact of_eq_zero_of_card_lt D hc v (by have := h.2; omega)
  · rfl

/-- The component with one loop of a combination of connected diagrams of degree `d` is a
multiple of the wheel with `d` spokes. -/
theorem exists_loopComponent_one_eq_smul_wheel
    (hx : x ∈ Submodule.span k
      {y | ∃ D : TangleDiagram Unit, D.graph.Connected ∧ D.degree = d ∧ y = of k _ D}) :
    ∃ c : k, loopComponent k 1 x = c • wheel k d := by
  suffices h : loopComponent k 1 x ∈ Submodule.span k {wheel k d} by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h
    exact ⟨c, hc.symm⟩
  refine Submodule.span_le.mpr ?_ hx |> fun h => (Submodule.mem_comap.mp h)
  rintro _ ⟨D, hc, rfl, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, loopComponent_of]
  split_ifs with h
  · have hVL : Fintype.card D.V = Fintype.card D.L := by
      have := h.2
      omega
    obtain ⟨c, hc⟩ := exists_of_eq_smul_wheel (k := k) D h.1 hVL
    have hdeg : D.degree = Fintype.card D.V := by
      rw [TangleDiagram.degree, hVL]
      omega
    exact Submodule.mem_span_singleton.mpr ⟨c, by rw [hdeg]; exact hc.symm⟩
  · exact Submodule.zero_mem _

variable {X : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk))}

/-- The terms of a loop part. -/
theorem component_loopPart (n d : ℕ)
    (X : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk))) :
    GradedCompletion.component _ d (loopPart k n X) =
      loopComponent k n (GradedCompletion.component _ d X) :=
  GradedCompletion.component_mapL _ _ d X

/-- A series of connected diagrams is the sum of its loop parts. -/
theorem component_eq_sum_loopPart
    (hX : ∀ d, GradedCompletion.component _ d X ∈ Submodule.span k
      {y | ∃ D : TangleDiagram Unit, D.graph.Connected ∧ D.degree = d ∧ y = of k _ D}) (d : ℕ) :
    GradedCompletion.component _ d X =
      ∑ n ∈ Finset.range (d + 1), GradedCompletion.component _ d (loopPart k n X) := by
  simp only [component_loopPart, sum_loopComponent_eq_self (hX d)]

/-- A series of connected diagrams without a term of degree one has no part without loops. -/
theorem loopPart_zero_eq_zero
    (hX : ∀ d, GradedCompletion.component _ d X ∈ Submodule.span k
      {y | ∃ D : TangleDiagram Unit, D.graph.Connected ∧ D.degree = d ∧ y = of k _ D})
    (h1 : GradedCompletion.component _ 1 X = 0) :
    loopPart k 0 X = 0 := by
  refine GradedCompletion.ext fun d => ?_
  rw [map_zero, component_loopPart]
  match d with
  | 0 => rw [eq_zero_of_mem_connected_degree_zero (hX 0), map_zero]
  | 1 => rw [h1, map_zero]
  | d + 2 => exact loopComponent_zero_eq_zero (by omega) (hX (d + 2))

/-- The part with one loop of a series of connected diagrams is a series of wheels with an even
number of spokes. -/
theorem exists_loopPart_one_eq_wheels
    (hX : ∀ d, GradedCompletion.component _ d X ∈ Submodule.span k
      {y | ∃ D : TangleDiagram Unit, D.graph.Connected ∧ D.degree = d ∧ y = of k _ D}) :
    ∃ a : ℕ → k, a 0 = 0 ∧ (∀ d, Odd d → a d = 0) ∧
      ∀ d, GradedCompletion.component _ d (loopPart k 1 X) = a d • wheel k d := by
  choose c hc using fun d => exists_loopComponent_one_eq_smul_wheel (hX d)
  refine ⟨fun d => if d = 0 ∨ Odd d then 0 else c d, if_pos (Or.inl rfl),
    fun d hd => if_pos (Or.inr hd), fun d => ?_⟩
  rw [component_loopPart]
  dsimp only
  split_ifs with h
  · rw [zero_smul]
    rcases h with rfl | h
    · rw [eq_zero_of_mem_connected_degree_zero (hX 0), map_zero]
    · rw [hc d, wheel_eq_zero_of_odd (k := k) h, smul_zero]
  · exact hc d

end Jacobi

end
