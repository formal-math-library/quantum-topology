/-
Labels across a step between two winding families one turn apart.
-/
import Canon.Lemmas.FloerAnalysis.TRI.TriangleIndex
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.SurgeryLabel

/-!
# Labels across one step of the winding

A triangle with two of its families labelled changes the label by the turns by which the two
lifts differ at its vertex on both.  Lifts on the planes of the bands about a winding family give
lifts along all graphs in them.  At a common point of graphs over two winding families with as
many turns the lifts differ as the levels do, and a point of a graph near a crossing of the core
has the label of the crossing.

## Main results

* `FloerAnalysis.Surgery.surgeryLabel_eq_add_of_triangleClass`: triangles shift the label.
-/

open Set Function Filter Metric HeegaardFloer
open scoped Manifold ContDiff Topology Real TensorProduct

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d N : ℕ}

section Triangle

variable [T2Space S] {a b c : Fin d → Circle → S} {f : C(S, Circle)} {Hb Hc : Fin d → ℝ → ℝ}
  {nb nc m : Fin d → ℤ} {s r : Fin d → ℝ} {x y v : SymmetricProductSpace S d}

/-- **Triangles shift the label** by the turns by which the lifts along the last two families
differ at their common vertex, whose parameters `r` and `s` on the two families may differ. -/
theorem surgeryLabel_eq_add_of_triangleClass (ha : CurveFamily.IsCurveFamily a)
    (hb : CurveFamily.IsCurveFamily b) (hc : CurveFamily.IsCurveFamily c)
    (hfa : ∀ i u, f (a i u) = 1) (hHb : ∀ k, IsCircleLift f (b k) (Hb k))
    (hHc : ∀ k, IsCircleLift f (c k) (Hc k))
    (hnb : ∀ k θ, Hb k (θ + 2 * π) = Hb k θ + nb k * (2 * π))
    (hnc : ∀ k θ, Hc k (θ + 2 * π) = Hc k θ + nc k * (2 * π))
    (hNb : ∀ k, (nb k : ZMod N) = 0) (hNc : ∀ k, (nc k : ZMod N) = 0)
    (hyb : SymmetricProductSpace.mk (fun k => b k (Circle.exp (r k))) = y)
    (hyc : SymmetricProductSpace.mk (fun k => c k (Circle.exp (s k))) = y)
    (hm : ∀ k, Hc k (s k) - Hb k (r k) = m k * (2 * π))
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v) :
    surgeryLabel N c Hc v = surgeryLabel N b Hb x + ∑ k, (m k : ZMod N) := by
  obtain ⟨⟨u, hu⟩, -⟩ := Quot.exists_rep ψ
  have hu' := hu
  obtain ⟨hvert, hedge⟩ := Polygon.isPolygonMap_of_isWhitneyTriangle
    (a := a) (b := b) (c := c) hu'
  obtain ⟨hx, -, hv, hra, -⟩ := hu
  set C := Polygon.triangleFamilies a b c with hC
  have hfam : ∀ i < 3, CurveFamily.IsCurveFamily (C i) := fun i hi => by
    match i, hi with
    | 0, _ => exact ha
    | 1, _ => exact hc
    | 2, _ => exact hb
  choose V hV using fun i (hi : i < 3) =>
    exists_isBoundaryLift (hfam i hi) (t₀ := Polygon.triangleTimes i)
      (t₁ := Polygon.triangleTimes (i + 1)) fun t ht => hedge i hi t ht
  set v' : ℕ → Fin d → ℝ → ℝ := fun i => if h : i < 3 then V i h else fun _ _ => 0 with hv'
  have hlift : ∀ i < 3, IsBoundaryLift (C i) u (Polygon.triangleTimes i)
      (Polygon.triangleTimes (i + 1)) (v' i) := fun i hi => by
    simp only [hv', dif_pos hi]
    exact hV i hi
  let H : ℕ → Fin d → ℝ → ℝ := fun i => match i with | 0 => 0 | 1 => Hc | _ => Hb
  have key := sum_circleLift_increase_eq_zero f u (m := 3) Polygon.triangleTimes_le
    Polygon.triangleTimes_three hlift (H := H) fun i hi k => by
      match i, hi with
      | 0, _ => exact isCircleLift_zero (hfa k)
      | 1, _ => exact hHc k
      | 2, _ => exact hHb k
  have hends : ∀ i < 3,
      SymmetricProductSpace.mk (fun k => C i k (Circle.exp (v' i k (Polygon.triangleTimes i)))) =
          Polygon.triangleVertices x y v i ∧
        SymmetricProductSpace.mk
            (fun k => C i k (Circle.exp (v' i k (Polygon.triangleTimes (i + 1))))) =
          Polygon.triangleVertices x y v (i + 1) := fun i hi =>
    ⟨((hlift i hi).2 _ (left_mem_Icc.2 (Polygon.triangleTimes_le i hi))).trans (hvert i hi.le),
      ((hlift i hi).2 _ (right_mem_Icc.2 (Polygon.triangleTimes_le i hi))).trans
        (hvert (i + 1) hi)⟩
  -- the parameters of the middle vertex
  have hpar : ∀ {e : Fin d → Circle → S}, CurveFamily.IsCurveFamily e → ∀ {θ p : Fin d → ℝ},
      SymmetricProductSpace.mk (fun k => e k (Circle.exp (θ k))) = y →
      SymmetricProductSpace.mk (fun k => e k (Circle.exp (p k))) = y →
      ∀ k, ∃ l : ℤ, θ k = p k + l * (2 * π) := fun he θ p h h' k => by
    have := congrFun ((torusParam_mk he _).symm.trans
      ((congrArg (torusParam _) (h.trans h'.symm)).trans (torusParam_mk he _))) k
    exact Circle.exp_eq_exp.1 this
  choose lc hlc using hpar hc (hends 1 (by omega)).2 hyc
  choose lb hlb using hpar hb (hends 2 (by omega)).1 hyb
  -- the turns at the other vertices
  have hone : ∀ {z : SymmetricProductSpace S d}, z ∈ torus (range ∘ a) →
      ∀ {e : Fin d → Circle → S} {E : Fin d → ℝ → ℝ}, (∀ k, IsCircleLift f (e k) (E k)) →
      ∀ {θ : Fin d → ℝ}, SymmetricProductSpace.mk (fun k => e k (Circle.exp (θ k))) = z →
      ∀ k, ∃ l : ℤ, E k (θ k) = l * (2 * π) := fun hz _ _ hE θ hθ k => by
    subst hθ
    obtain ⟨σ, hσ⟩ := mk_mem_torus_iff.1 hz
    obtain ⟨r, hr⟩ := hσ k
    exact (hE k).exists_eq_int_mul (hr ▸ hfa (σ k) r)
  have hxa : x ∈ torus (range ∘ a) := hx ⟨-Complex.I, by simp⟩ rfl ▸ hra _ (by simp) (by simp)
  have hva : v ∈ torus (range ∘ a) := hv ⟨Complex.I, by simp⟩ rfl ▸ hra _ (by simp) (by simp)
  choose kv hkv using hone hva hHc (hends 1 (by omega)).1
  choose kx hkx using hone hxa hHb (hends 2 (by omega)).2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at key
  simp only [H, Pi.zero_apply, sub_zero, Finset.sum_const_zero, zero_add,
    Finset.sum_sub_distrib] at key
  have hR : (∑ k, (kv k : ℝ)) * (2 * π) =
      (∑ k, ((kx k : ℝ) + m k + (lc k * nc k : ℤ) - (lb k * nb k : ℤ))) * (2 * π) := by
    have e1 : ∀ k,
        Hc k (v' 1 k (Polygon.triangleTimes 2)) - Hb k (v' 2 k (Polygon.triangleTimes 2)) =
        ((m k : ℝ) + (lc k * nc k : ℤ) - (lb k * nb k : ℤ)) * (2 * π) := fun k => by
      rw [hlc k, hlb k, IsCircleLift.add_int_mul (hnc k), IsCircleLift.add_int_mul (hnb k)]
      linarith [hm k]
    have e2 := Finset.sum_congr rfl fun k (_ : k ∈ (Finset.univ : Finset (Fin d))) => e1 k
    simp only [hkv, hkx, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_add_distrib]
      at key e2 ⊢
    linarith
  have hZ : ∑ k, kv k = ∑ k, (kx k + m k + lc k * nc k - lb k * nb k) := by
    exact_mod_cast mul_right_cancel₀ Real.two_pi_pos.ne' hR
  have e3 := congrArg (Int.cast (R := ZMod N)) hZ
  push_cast at e3
  simp only [hNb, hNc, mul_zero, add_zero, sub_zero, Finset.sum_add_distrib] at e3
  have ev : surgeryLabel N c Hc v = ∑ k, (kv k : ZMod N) := by
    rw [← show _ = v from (hends 1 (by omega)).1]
    exact surgeryLabel_eq_sum hc hnc hNc hkv
  have ex : surgeryLabel N b Hb x = ∑ k, (kx k : ZMod N) := by
    rw [← show _ = x from (hends 2 (by omega)).2]
    exact surgeryLabel_eq_sum hb hnb hNb hkx
  rw [ev, ex, e3]

end Triangle

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery
