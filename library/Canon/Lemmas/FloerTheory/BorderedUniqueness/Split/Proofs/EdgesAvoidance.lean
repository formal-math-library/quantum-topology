/-
Holomorphic triangles keep a closed set of the surface away from a neighbourhood of two edges.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Proofs.EdgeAvoidance
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRotationModuli

/-!
# Points kept away from two edges

If the closed set misses the circles of the second and of the third family, the times of meeting
it avoid both of these edges and so all three vertices: rotated once, a triangle has the second
family last and one of finitely many first vertices.

## Main results

* `FloerTheory.BorderedUniqueness.exists_compact_two_edge_times`: the times of meeting.
-/

open scoped Manifold ContDiff Topology
open Set Metric HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FarFloer.Based
open FloerAnalysis hiding MultiDiagram MultiAnalyticData
open SymmetricProductSpace (points)

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}

include Δ in
/-- **The times of meeting, two edges.**  A compact part of the disc off the closed edges of the
second and of the third family holds every time at which a holomorphic triangle from two first
vertices that avoids `D₀` has a point in `K`. -/
theorem exists_compact_two_edge_times (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (hadm : D.IsAdmissible) {D₀ : Set D.Surface} (hw : range D.w ⊆ D₀)
    (hoff : ∀ q ∈ D₀, q ∉ circleSet (D.curve i) ∪ circleSet (D.curve j) ∪ circleSet (D.curve l))
    {K : Set D.Surface} (hK : IsClosed K) (hKj : Disjoint K (circleSet (D.curve j)))
    (hKl : Disjoint K (circleSet (D.curve l)))
    (hKp : ∀ a, a = i ∨ a = j → ∀ p ∈ K, ∀ᶠ q in 𝓝 p,
      q ∉ circleSet (D.curve a) ∪ circleSet (D.curve l) →
        ∃ q₀ ∈ D₀, q₀ ∈ connectedComponentIn (circleSet (D.curve a) ∪ circleSet (D.curve l))ᶜ q)
    (hKp' : ∀ a, a = l ∨ a = i → ∀ p ∈ K, ∀ᶠ q in 𝓝 p,
      q ∉ circleSet (D.curve a) ∪ circleSet (D.curve j) →
        ∃ q₀ ∈ D₀, q₀ ∈ connectedComponentIn (circleSet (D.curve a) ∪ circleSet (D.curve j))ᶜ q)
    (x : D.Generator i j) (y : D.Generator j l) :
    ∃ Ω : Set ℂ, IsCompact Ω ∧ Ω ⊆ closedBall 0 1 ∧
      Disjoint Ω {z : ℂ | ‖z‖ = 1 ∧ z.re ≤ 0} ∧
      ∀ (f : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
        (v : SymmetricProductSpace D.Surface D.d),
        IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
          (torus (range ∘ D.curve l)) x.1 y.1 v f →
        IsHolomorphicDisk 𝓘(ℝ, Fin D.d → ℂ) StandardDisk.smulI f →
        (∀ z, ∀ r ∈ points (f z), r ∉ D₀) →
        ∀ z : closedBall (0 : ℂ) 1, (∃ p ∈ points (f z), p ∈ K) → (z : ℂ) ∈ Ω := by
  obtain ⟨Ω₁, hΩ₁, hsub₁, hd₁, h₁⟩ :=
    exists_compact_edge_times Δ hij hjl hil hadm hw hoff hK hKl hKp x y
  have hrot : ∀ v : D.Generator i l, ∃ Ω : Set ℂ, IsCompact Ω ∧ Ω ⊆ closedBall 0 1 ∧
      Disjoint Ω {z : ℂ | ‖z‖ = 1 ∧ z.re ≤ 0 ∧ 0 ≤ z.im} ∧
      ∀ (f : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
        (v' : SymmetricProductSpace D.Surface D.d),
        IsWhitneyTriangle (torus (range ∘ D.curve l)) (torus (range ∘ D.curve i))
          (torus (range ∘ D.curve j)) v.1 x.1 v' f →
        IsHolomorphicDisk 𝓘(ℝ, Fin D.d → ℂ) StandardDisk.smulI f →
        (∀ z, ∀ r ∈ points (f z), r ∉ D₀) →
        ∀ z : closedBall (0 : ℂ) 1, (∃ p ∈ points (f z), p ∈ K) → (z : ℂ) ∈ Ω := fun v =>
    exists_compact_edge_times Δ hil.symm hij hjl.symm hadm hw
      (fun q hq h => hoff q hq (by rcases h with (h | h) | h <;> simp [h])) hK hKj hKp'
      ⟨v.1, v.2.2, v.2.1⟩ x
  choose Ω' hΩ' _hsub' hd' h' using hrot
  have : Finite (D.Generator i l) := (D.pair i l hil).finite_generator
  set Ω₂ : Set ℂ := Subtype.val '' (vertexShift '' (Subtype.val ⁻¹' ⋃ v, Ω' v))
  have hΩ₂ : IsCompact Ω₂ := by
    have : CompactSpace (closedBall (0 : ℂ) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
    exact ((((isCompact_iUnion hΩ').isClosed.preimage continuous_subtype_val).isCompact).image
      vertexShift.continuous).image continuous_subtype_val
  refine ⟨Ω₁ ∩ Ω₂, hΩ₁.inter hΩ₂, inter_subset_left.trans hsub₁, disjoint_left.2 ?_,
    fun f v hf hhol hfD z hz => ⟨h₁ f v hf hhol hfD z hz, ?_⟩⟩
  · rintro z ⟨hz₁, _, ⟨w, hw', rfl⟩, rfl⟩ ⟨hn, hre⟩
    rcases le_total 0 (vertexShift w : ℂ).im with him | him
    · exact disjoint_left.1 hd₁ hz₁ ⟨hn, hre, him⟩
    obtain ⟨v, hv⟩ := mem_iUnion.1 hw'
    have hback : ((vertexShift (vertexShift (vertexShift w)) : closedBall (0 : ℂ) 1) : ℂ) = w :=
      congrArg Subtype.val (vertexShift_iterate_three w)
    have hn₂ : ‖(vertexShift (vertexShift w) : ℂ)‖ = 1 := (vertexShiftFun_circle hn).1
    have h₂ := (vertexShiftFun_arcs hn).2.1 hre him
    have h₃ := (vertexShiftFun_arcs hn₂).1 h₂
    refine disjoint_left.1 (hd' v) hv ⟨?_, ?_⟩
    · rw [← hback]
      exact (vertexShiftFun_circle hn₂).1
    · rw [← hback]
      exact h₃
  · have hv : v ∈ torus (range ∘ D.curve i) ∩ torus (range ∘ D.curve l) := by
      rw [← hf.2.2.1 ⟨Complex.I, by simp⟩ rfl]
      exact ⟨hf.2.2.2.1 _ (by simp) (by simp), hf.2.2.2.2.2 _ (by simp) (by simp) (by simp)⟩
    obtain ⟨_, -, hsm, heq⟩ := rotateTriangle_mem_triangleModuli (Im := 𝓘(ℝ, Fin D.d → ℂ))
      (J := fun _ => complexStructure (SymmetricProductSpace D.Surface D.d))
      (fun _ _ _ (w : Fin D.d → ℂ) => show Complex.I • Complex.I • w = -w by
        rw [smul_smul, Complex.I_mul_I, neg_one_smul])
      (ψ := Quot.mk _ ⟨f, hf⟩) ⟨hf, rfl, hhol.1, hhol.2⟩
    refine ⟨_, ⟨vertexShift (vertexShift z), mem_iUnion.2 ⟨⟨v, hv⟩, ?_⟩, rfl⟩,
      congrArg Subtype.val (vertexShift_iterate_three z)⟩
    refine h' ⟨v, hv⟩ (rotateTriangle f) y.1 hf.rotate ⟨hsm, heq⟩ (fun z' => ?_) _ ?_
    · rw [rotateTriangle_apply]
      exact hfD _
    · rwa [rotateTriangle_apply, vertexShift_iterate_three]

end FloerTheory.BorderedUniqueness

end
