import Canon.Lemmas.DefectTQFT.Orbifold.IntervalTriangulation
import Canon.Lemmas.DefectTQFT.Orbifold.OneDimensional
import Canon.Lemmas.FurtherTheory.DualStrata.Flags

/-!
# The signs of the triangulated interval

The edge of the interval is positive when its first vertex is on the incoming end, and negative
when it is on the outgoing one.  The middle of its dual has this sign, and the two halves run from
the first vertex to the second when it is positive.

## Main results

* `FurtherTheory.DualStrata.sign_interval`, `FurtherTheory.DualStrata.sign_flippedInterval`
* `FurtherTheory.DualStrata.orient_edge`: the dual of an edge.
-/

noncomputable section

open DefectTQFT Finset

namespace FurtherTheory.DualStrata

universe u

/-- The dual of an edge: its middle and its two halves. -/
theorem orient_edge {D : DefectData.{u} 1} (A : OrbifoldLabels D)
    {K : PreAbstractSimplicialComplex (Fin 2)} (hK : univ ∈ K.faces) {σ : Finset (Fin 2) → ℤˣ}
    {ε : ℤˣ} (hε : σ univ = ε) :
    (A.dualComplex 0 K σ).orient {3} = ε ∧ (A.dualComplex 0 K σ).orient {1, 3} = ε ∧
      (A.dualComplex 0 K σ).orient {2, 3} = -ε := by
  have h : ∀ (g : Fin 2 → Fin 2) (j : Fin 2), Function.Injective g → StrictMonoOn g (Set.Iic j) →
      (A.dualComplex 0 K σ).orient (flag g j) =
        (-1) ^ ((j : ℕ) * (1 - j)) * (ε * (-1) ^ inversions (List.ofFn g)) :=
    fun g j hg hj => by
      have hu : univ.image g = univ := image_univ_of_surjective (Finite.surjective_of_injective hg)
      refine (orient_flag hg A (hu.symm ▸ hK) rfl j hj).trans ?_
      rw [hu, hε, zero_mul, pow_zero, one_mul]
  refine ⟨(h id 1 Function.injective_id fun _ _ _ _ h => h).trans ?_,
    (h id 0 Function.injective_id fun _ _ _ _ h => h).trans ?_,
    (h Fin.rev 0 Fin.rev_injective ?_).trans ?_⟩
  · simp [inversions]
  · simp [inversions]
  · intro a ha b hb hab
    simp at ha hb
    omega
  · simp [inversions]

/-- The edge at the vertex of the incoming point has its sign, seen from that vertex. -/
theorem edgeSign_inVertex {Y : BordismB.ClosedOrientedManifold 0} {W : BordismB BordismB.point Y}
    {τ : OrderedTriangulation Y} (t : BordismTriangulation W PointModel.point τ)
    (i : Fin PointModel.point.toTriangulation.numVertices) (e : t.toTriangulation.Simplex 1)
    (he : t.inVertex i ∈ e.1) : t.edgeSign (t.inVertex i) e = 1 := by
  obtain ⟨e', hset, hsign⟩ := t.exists_one_edge.1 i
  have hmem : e ∈ t.edgesAt (t.inVertex i) := mem_filter.2 ⟨mem_univ _, he⟩
  rw [hset, mem_singleton] at hmem
  exact hmem ▸ hsign

/-- The first vertex of an edge on two vertices is the first of them. -/
theorem vertex_zero {f : Fin 2 → Fin 2} (hf : StrictMono f) : f 0 = 0 := by
  have h : f 0 < f 1 := hf Fin.zero_lt_one
  omega

theorem sign_interval (e : IntervalModel.interval.toTriangulation.Simplex 1) :
    IntervalModel.interval.sign e = 1 := by
  have he : e.1 = (univ : Finset (Fin 2)) := (card_eq_iff_eq_univ _).1 e.2.2
  have h := edgeSign_inVertex IntervalModel.interval ⟨0, Nat.one_pos⟩ e (he ▸ mem_univ _)
  have h0 : e.vertex 0 = IntervalModel.interval.inVertex ⟨0, Nat.one_pos⟩ :=
    vertex_zero e.vertex.strictMono
  rwa [BordismTriangulation.edgeSign, if_pos h0, Units.val_eq_one] at h

theorem sign_flippedInterval (e : IntervalModel.flippedInterval.toTriangulation.Simplex 1) :
    IntervalModel.flippedInterval.sign e = -1 := by
  have he : e.1 = (univ : Finset (Fin 2)) := (card_eq_iff_eq_univ _).1 e.2.2
  have h := edgeSign_inVertex IntervalModel.flippedInterval ⟨0, Nat.one_pos⟩ e (he ▸ mem_univ _)
  have h0 : e.vertex 0 ≠ IntervalModel.flippedInterval.inVertex ⟨0, Nat.one_pos⟩ := fun h0 =>
    absurd ((vertex_zero e.vertex.strictMono).symm.trans h0) (show (0 : Fin 2) ≠ 1 by decide)
  rw [BordismTriangulation.edgeSign, if_neg h0] at h
  rcases Int.units_eq_one_or (IntervalModel.flippedInterval.sign e) with h' | h'
  · rw [h'] at h
    split_ifs at h <;> simp at h
  · exact h'

end FurtherTheory.DualStrata

end
