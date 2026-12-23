/-
The shifted submanifold over an edge of the cube.
-/
import Canon.Lemmas.FurtherNotions.AbouzaidSmith.Edge.Splitting
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Planes.VertexSections
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.Edges

/-!
# The edges of a shifted submanifold

Over an edge of the cube all planes but one are far out on an axis.  There the shifted submanifold
is a product of its part over the edge with lines parallel to the axes.

## Main definitions

* `SymplecticKhovanov.edgePart V S k`: the part over the edge at `S` in the direction `k`.

## Main results

* `SymplecticKhovanov.IsResolved.mem_shift_iff_edge`: the shifted submanifold near an edge.
* `SymplecticKhovanov.IsResolved.tangentVectors_shift_edge`: its tangent vectors.
-/

open Function Set HeegaardFloer SeidelSmith
open scoped Manifold ContDiff Topology

noncomputable section

namespace SymplecticKhovanov

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {d n : ℕ} {M : Type*} [TopologicalSpace M]

/-- The part of a submanifold over the edge of the cube at `S` in the direction `k`. -/
def edgePart (V : Set (M × (Fin (n + 1) → ℂ))) (S : Fin (n + 1) → Bool) (k : Fin (n + 1)) :
    Set (M × (Fin 1 → ℂ)) := edgeInclusion (corner 2 S) k ⁻¹' V

variable [ChartedSpace (Fin d → ℂ) M] {L : (Fin (n + 1) → Bool) → Set M}
  {V : Set (M × (Fin (n + 1) → ℂ))} {S : Fin (n + 1) → Bool} {k : Fin (n + 1)}

omit [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] in
/-- The points of a shifted subset. -/
theorem mem_shiftPlanes_iff {N : ℕ} {V : Set (M × (Fin N → ℂ))} {p : M × (Fin N → ℂ)} :
    p ∈ shiftPlanes 1 '' V ↔ shiftPlanes (-1) p ∈ V := by
  refine ⟨?_, fun h => ⟨_, h, ?_⟩⟩
  · rintro ⟨q, hq, rfl⟩
    rwa [shiftPlanes_neg_shiftPlanes]
  · simpa using shiftPlanes_neg_shiftPlanes (-1) p

omit [ChartedSpace (Fin d → ℂ) M] in
/-- The points of the shifted submanifold over an edge. -/
theorem edgeInclusion_mem_shift_iff {p : M × (Fin 1 → ℂ)} :
    edgeInclusion (vertex S) k p ∈ shiftPlanes 1 '' V ↔ p ∈ shiftPlanes 1 '' edgePart V S k := by
  rw [mem_shiftPlanes_iff, mem_shiftPlanes_iff]
  refine iff_of_eq (congrArg (· ∈ V) (Prod.ext rfl (funext fun l => ?_)))
  by_cases hl : l = k
  · subst hl
    simp [shiftPlanes, edgeInclusion]
  · simp [shiftPlanes, edgeInclusion, hl, vertex, diagonalShift_neg_diagonalShift]

omit [ChartedSpace (Fin d → ℂ) M] in
/-- The points of the lines over an edge. -/
theorem edgeInclusion_mem_lines_iff {L₀ : Set M} {p : M × (Fin 1 → ℂ)} :
    edgeInclusion (vertex S) k p ∈ L₀ ×ˢ antidiagonal (n + 1) ↔ p ∈ L₀ ×ˢ antidiagonal 1 := by
  refine and_congr_right fun _ => ⟨fun h l => ?_, fun h l => ?_⟩
  · simpa [edgeInclusion, Subsingleton.elim l 0] using h k
  · by_cases hl : l = k
    · subst hl
      simpa [edgeInclusion] using h 0
    · simpa [edgeInclusion, hl] using vertex_mem_antidiagonal S l

/-- **Near an edge** the shifted submanifold is a product. -/
theorem IsResolved.mem_shift_iff_edge (hV : IsResolved (d := d) L V) {p : M × (Fin (n + 1) → ℂ)}
    (hp : ∀ l, l ≠ k → ‖p.2 l - vertex S l‖ ≤ 1 / 4) :
    p ∈ shiftPlanes 1 '' V ↔ edgeProjection k p ∈ shiftPlanes 1 '' edgePart V S k ∧
      k.removeNth (p.2 - vertex S) ∈ axes (k.removeNth S) := by
  refine (iff_of_forall_update (Q := fun ζ => (p.1, ζ) ∈ shiftPlanes 1 '' V)
    (O := fun l => {z | if l = k then z = p.2 k else ‖z - vertex S l‖ ≤ 1 / 4})
    (P := fun l => {z | l ≠ k → if S l then (z - vertex S l).im = 0 else (z - vertex S l).re = 0})
    (ζ₀ := update (vertex S) k (p.2 k)) (fun ζ hζ l hl => ?_) (fun l => ?_) fun l => ?_).trans
      (and_congr ?_ ?_)
  · by_cases hlk : l = k
    · refine ⟨fun h => absurd hlk h, fun z hz => ?_⟩
      have h1 : ζ l = p.2 k := by simpa [hlk] using hl
      have h2 : z = p.2 k := by simpa [hlk] using hz.1
      rwa [h2, ← h1, update_eq_self]
    · have hl' : ‖ζ l - vertex S l‖ ≤ 1 / 4 := by simpa [hlk] using hl
      have hw (u : ℂ) (hu : ‖u‖ ≤ 1 / 4) :
          diagonalShift (-1) (vertex S l + u) = corner 2 S l + u := by
        rw [← diagonalShift_add hu, diagonalShift_neg_diagonalShift]
      have hq := mem_shiftPlanes_iff.1 hζ
      have hql : (shiftPlanes (-1) (p.1, ζ)).2 l = corner 2 S l + (ζ l - vertex S l) := by
        rw [← hw _ hl', add_sub_cancel]
        rfl
      have hn (u : ℂ) (hu : ‖u‖ ≤ 1 / 4) : 1 / 2 ≤ ‖corner 2 S l + u‖ := by
        have h := norm_sub_le_norm_add (corner 2 S l) u
        have h' : ‖corner 2 S l‖ = 2 := norm_corner zero_le_two S l
        linarith
      have hc := (hV.mem_cross _ hq l).2 (by rw [hql]; exact hn _ hl')
      rw [hql] at hc
      have hre := abs_le.1 ((Complex.abs_re_le_norm _).trans hl')
      have him := abs_le.1 ((Complex.abs_im_le_norm _).trans hl')
      have hu : if S l then (ζ l - vertex S l).im = 0 else (ζ l - vertex S l).re = 0 := by
        simp only [corner] at hc
        split_ifs at hc ⊢ with h
        · simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_add] at hc
          exact (mul_eq_zero.1 hc).resolve_left (by linarith)
        · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] at hc
          have h1 := (mul_eq_zero.1 hc).resolve_right (by linarith)
          linarith
      refine ⟨fun _ => hu, fun z hz => mem_shiftPlanes_iff.2 ?_⟩
      have hz' : ‖z - vertex S l‖ ≤ 1 / 4 := by simpa [hlk] using hz.1
      have hz2 := hz.2 hlk
      have hc' (c : ℝ) (h : c * (corner 2 S l + (ζ l - vertex S l)) =
          corner 2 S l + (z - vertex S l)) : shiftPlanes (-1) (p.1, update ζ l z) ∈ V := by
        have h1 := hV.update_mem _ hq l (by rw [hql]; exact hn _ hl') c (by
          rw [hql, h]
          exact hn _ hz')
        rw [hql, h, ← hw _ hz', add_sub_cancel] at h1
        refine (congrArg (fun ξ => (p.1, ξ) ∈ V) (funext fun i => ?_)).mp h1
        by_cases hi : i = l
        · subst hi
          simp [shiftPlanes]
        · simp [shiftPlanes, hi]
      generalize z - vertex S l = u' at hz2 hc'
      generalize ζ l - vertex S l = u at hre him hu hc'
      refine hc' ((2 + u'.re + u'.im) / (2 + u.re + u.im)) ?_
      have h0 : 2 + u.re + u.im ≠ 0 := by linarith
      simp only [corner]
      split_ifs at hu hz2 ⊢
      · have h1 (v : ℂ) (hv : v.im = 0) : (2 : ℝ) + v = ((2 + v.re + v.im : ℝ) : ℂ) :=
          Complex.ext (by simp [hv]) (by simp [hv])
        rw [h1 u hu, h1 u' hz2, ← Complex.ofReal_mul, div_mul_cancel₀ _ h0]
      · have h1 (v : ℂ) (hv : v.re = 0) :
            (2 : ℝ) * Complex.I + v = ((2 + v.re + v.im : ℝ) : ℂ) * Complex.I :=
          Complex.ext (by simp [hv]) (by simp [hv])
        rw [h1 u hu, h1 u' hz2, ← mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ _ h0]
  · by_cases hl : l = k
    · subst hl
      simp
    · simp [hl]
  · by_cases hl : l = k
    · subst hl
      simp
    · simpa [hl] using hp l hl
  · exact edgeInclusion_mem_shift_iff (p := edgeProjection k p)
  · constructor
    · exact fun h i => h (k.succAbove i) (k.succAbove_ne i)
    · exact fun h => Fin.succAboveCases k (fun h => absurd rfl h) fun i _ => h i

/-- **The tangent vectors** of the shifted submanifold over an edge. -/
theorem IsResolved.tangentVectors_shift_edge (hV : IsResolved (d := d) L V)
    (p : M × (Fin 1 → ℂ)) :
    tangentVectors (d := d + (n + 1)) (shiftPlanes 1 '' V) (edgeInclusion (vertex S) k p) =
      {v | (edgeSplitting d k).fst v ∈
          tangentVectors (d := d + 1) (shiftPlanes 1 '' edgePart V S k) p ∧
        (edgeSplitting d k).snd v ∈ axes (k.removeNth S)} := by
  have h1 : ∀ᶠ q : M × (Fin (n + 1) → ℂ) in 𝓝 (edgeInclusion (vertex S) k p),
      ∀ l, l ≠ k → ‖q.2 l - vertex S l‖ < 1 / 4 := by
    refine Filter.eventually_all.2 fun l => ?_
    by_cases hl : l = k
    · exact .of_forall fun q h => absurd hl h
    · have hc : Continuous fun q : M × (Fin (n + 1) → ℂ) => ‖q.2 l - vertex S l‖ := by fun_prop
      have h2 := hc.continuousAt.eventually_lt (x₀ := edgeInclusion (vertex S) k p)
        (g := fun _ => (1 / 4 : ℝ)) continuousAt_const (by simp [edgeInclusion, hl])
      exact h2.mono fun q hq _ => hq
  refine (tangentVectors_congr (T' := {q : M × (Fin (n + 1) → ℂ) |
    edgeProjection k q ∈ shiftPlanes 1 '' edgePart V S k ∧
      k.removeNth q.2 ∈ {w | w - k.removeNth (vertex S) ∈ axes (k.removeNth S)}})
    (h1.mono fun q hq => hV.mem_shift_iff_edge fun l hl => (hq l hl).le)).trans ?_
  rw [tangentVectors_apart, edgeProjection_edgeInclusion]
  have h2 : k.removeNth (edgeInclusion (vertex S) k p).2 = k.removeNth (vertex S) := by
    simp [edgeInclusion]
  rw [h2, tangentVectors_sub_mem]
  rfl

end SymplecticKhovanov
