/-
The polygons of the index formula in the proofs and the official Whitney polygons.
-/
import Canon.Lemmas.FloerAnalysis.TRI.PolygonIndex
import Canon.Published2.WhitneyPolygon.Basic

/-!
# Polygons on the tori of families of curves

The index formula for polygons in the proofs takes maps of the disk whose edges lie on the tori of
families of curves, the vertices being numbered counterclockwise.  Officially the subsets for the
sides are arbitrary and the vertices are numbered clockwise.  Read in the other direction the
polygons of the proofs are the official ones for tori.

## Main definition

* `Published2.Links.PolygonMap.vertices`: the vertices of a polygon of the proofs, clockwise.

## Main results

* `Published2.Links.PolygonMap.isPolygonMap_iff`: the polygons of the proofs are official ones.
* `Published2.Links.PolygonMap.exists_vertices`: all positions of the vertices occur.
-/

open Complex HeegaardFloer Metric Set

noncomputable section

namespace Published2.Links.PolygonMap

/-- The vertices at the angles `t 0 < t 1 < ⋯ < t (m + 1) = t 0 + 2 π`, in clockwise order: the
vertex of index `j` has the angle `t (m + 1 - j)`. -/
@[simps]
def vertices {m : ℕ} {t : ℕ → ℝ} (ht : ∀ i ≤ m, t i < t (i + 1))
    (hm : t (m + 1) = t 0 + 2 * Real.pi) : PolygonVertices m where
  angle j := t (m + 1 - j)
  strictAnti_angle := Fin.strictAnti_iff_succ_lt.2 fun j => by
    have h := ht (m - j) (Nat.sub_le m j)
    rwa [← Nat.sub_add_comm (Nat.lt_succ_iff.1 j.2), ← Nat.add_sub_add_right m 1 j] at h
  angle_last := by simp [hm]

/-- All positions of the vertices of official polygons occur. -/
theorem exists_vertices {m : ℕ} (P : PolygonVertices m) :
    ∃ (t : ℕ → ℝ) (ht : ∀ i ≤ m, t i < t (i + 1)) (hm : t (m + 1) = t 0 + 2 * Real.pi),
      vertices ht hm = P := by
  have hlt : ∀ i, m + 1 - i < m + 2 := fun i => by omega
  refine ⟨fun i => P.angle ⟨m + 1 - i, hlt i⟩, fun i hi => P.strictAnti_angle ?_, ?_, ?_⟩
  · rw [Fin.lt_def]
    show m + 1 - (i + 1) < m + 1 - i
    omega
  · have h0 : (⟨m + 1 - (m + 1), hlt _⟩ : Fin (m + 2)) = 0 := Fin.ext (Nat.sub_self _)
    have h1 : (⟨m + 1 - 0, hlt _⟩ : Fin (m + 2)) = Fin.last (m + 1) := rfl
    beta_reduce
    rw [h0, h1, P.angle_last, sub_add_cancel]
  · obtain ⟨a, ha, hl⟩ := P
    have h : (fun j : Fin (m + 2) => a ⟨m + 1 - (m + 1 - j), hlt _⟩) = a :=
      funext fun j => congrArg a (Fin.ext (Nat.sub_sub_self (Nat.lt_succ_iff.1 j.2)))
    simp only [vertices, h]

variable {S : Type*} {d : ℕ} {X : Type*} [TopologicalSpace X]

/-- The extension of a map of the disk to the plane agrees with it on the disk. -/
theorem diskExtension_coe (u : C(closedBall (0 : ℂ) 1, X)) (z : closedBall (0 : ℂ) 1) :
    diskExtension u z = u z :=
  dif_pos z.2

/-- The polygons of the proofs with the vertices `x i` at increasing angles `t i` and the edges on
the tori of the curves `c i` are the official Whitney polygons with these vertices and tori, in the
opposite order. -/
theorem isPolygonMap_iff (q : (Fin d → S) → X) {m : ℕ} {t : ℕ → ℝ}
    (ht : ∀ i ≤ m, t i < t (i + 1)) (hm : t (m + 1) = t 0 + 2 * Real.pi)
    (c : ℕ → Fin d → Circle → S) (x : ℕ → X) (u : C(closedBall (0 : ℂ) 1, X)) :
    FloerAnalysis.Polygon.IsPolygonMap q (m + 1) t c x u ↔
      x (m + 1) = x 0 ∧ IsWhitneyPolygon (vertices ht hm)
        (fun j => torus.model q fun k => range (c (m - j) k)) (fun i => x (m - i)) (x 0) u := by
  have hexp : Complex.exp (t (m + 1) * I) = Complex.exp (t 0 * I) := by
    rw [hm, ofReal_add, add_mul, Complex.exp_add, ofReal_mul, ofReal_ofNat, exp_two_pi_mul_I,
      mul_one]
  have hmem : ∀ s : ℝ, Complex.exp (s * I) ∈ closedBall (0 : ℂ) 1 := fun s =>
    mem_closedBall_zero_iff.2 (norm_exp_ofReal_mul_I s).le
  have hext : ∀ s : ℝ, diskExtension u (Complex.exp (s * I)) = u ⟨_, hmem s⟩ := fun s =>
    diskExtension_coe u ⟨_, hmem s⟩
  have hu : ∀ (s : ℝ) (z : closedBall (0 : ℂ) 1), (z : ℂ) = Complex.exp (s * I) →
      u z = diskExtension u (Complex.exp (s * I)) := fun s z hz => by rw [← hz, diskExtension_coe]
  constructor
  · rintro ⟨hv, he⟩
    have hx : x (m + 1) = x 0 := by
      rw [← hv _ le_rfl, ← hv 0 (Nat.zero_le _), hexp]
    refine ⟨hx, fun z hz => ?_, fun i z hz => ?_, fun j s hs z hz => ?_⟩
    · rw [hu _ z hz, ← hx]
      exact hv _ le_rfl
    · have e : m + 1 - ((i.succ.castSucc : Fin (m + 2)) : ℕ) = m - i :=
        Nat.add_sub_add_right m 1 i
      rw [hu _ z hz, vertices_angle, e]
      exact hv _ (by omega)
    · have e : m + 1 - ((j.succ : Fin (m + 2)) : ℕ) = m - j := Nat.add_sub_add_right m 1 j
      have e' : m + 1 - ((j.castSucc : Fin (m + 2)) : ℕ) = m - j + 1 :=
        Nat.sub_add_comm (Nat.lt_succ_iff.1 j.2)
      rw [vertices_angle, vertices_angle, e, e'] at hs
      rw [hu _ z hz]
      exact he _ (by omega) s hs
  · rintro ⟨hx, hy, hv, he⟩
    refine ⟨fun i hi => ?_, fun i hi s hs => ?_⟩
    · rw [hext]
      rcases Nat.eq_zero_or_pos i with rfl | h0
      · exact hy _ hexp.symm
      rcases hi.eq_or_lt with rfl | hi'
      · exact (hy _ rfl).trans hx.symm
      have e : m + 1 - (m - i + 1) = i := by omega
      have h := hv ⟨m - i, by omega⟩ ⟨_, hmem (t i)⟩
        (show _ = Complex.exp ((t (m + 1 - (m - i + 1)) : ℝ) * I) by rw [e])
      exact h.trans (congrArg x (Nat.sub_sub_self (Nat.lt_succ_iff.1 hi')))
    · rw [hext]
      have e : m + 1 - (m - i + 1) = i := by omega
      have e' : m + 1 - (m - i) = i + 1 := by omega
      have h := he ⟨m - i, by omega⟩ s
        (show s ∈ Icc (t (m + 1 - (m - i + 1))) (t (m + 1 - (m - i))) by rwa [e, e'])
        ⟨_, hmem s⟩ rfl
      beta_reduce at h
      rwa [show m - ((⟨m - i, by omega⟩ : Fin (m + 1)) : ℕ) = i from
        Nat.sub_sub_self (Nat.lt_succ_iff.1 hi)] at h

end Published2.Links.PolygonMap
