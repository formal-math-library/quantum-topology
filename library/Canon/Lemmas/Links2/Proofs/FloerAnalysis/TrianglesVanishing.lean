/-
Triangles of index zero that vanish at given points, and the official rigid triangles.
-/
import Canon.FloerAnalysis.TriangleMap
import Canon.Lemmas.FloerAnalysis.SURG.TriangleParity

/-!
# Triangles that vanish at given points: agreement with the rigid triangles

`FloerAnalysis.Surgery.trianglesVanishingAt M i j l K x y v D` are the triangles of index zero whose
class has multiplicity zero at all points of a set `D`.  The official `FloerAnalysis.rigidTriangles`
are those that avoid the basepoints of a finite family.

## Main results

* `Published2.Links.RigidTriangles.trianglesVanishingAt_range`: for a finite family of points off
  the curves they are the rigid triangles that avoid these points.
* `Published2.Links.RigidTriangles.mem_trianglesVanishingAt_iff`: for any set of points off the
  curves they are the triangles that are rigid for all finite families in the set.
-/

open Set HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Surgery
open scoped Manifold

namespace Published2.Links.RigidTriangles

variable {N : ℕ} {M : MultiDiagram N} {i j l : Fin N}
  {K : ℂ → ∀ x : SymmetricProductSpace M.Surface M.d,
    TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x}
  {x y v : SymmetricProductSpace M.Surface M.d}

/-- A class avoids a finite family of points off the curves exactly if it has multiplicity zero at
each of them. -/
theorem isWFreeTriangle_iff {k : ℕ} {w : Fin k → M.Surface}
    (hw : ∀ p ∈ range w,
      p ∉ circleSet (M.curve i) ∧ p ∉ circleSet (M.curve j) ∧ p ∉ circleSet (M.curve l))
    (ψ : TriangleClass (torus (range ∘ M.curve i)) (torus (range ∘ M.curve j))
      (torus (range ∘ M.curve l)) x y v) :
    IsWFreeTriangle w ψ ↔ ∀ p ∈ range w, IsTriangleMultiplicity p ψ 0 := by
  refine ⟨?_, fun h m n => ⟨fun hn => ?_, fun hn => hn ▸ h _ ⟨m, rfl⟩⟩⟩
  · rintro h _ ⟨m, rfl⟩
    exact (h m 0).2 rfl
  · obtain ⟨h₁, h₂, h₃⟩ := hw _ ⟨m, rfl⟩
    exact (existsUnique_isTriangleMultiplicity (fun c hc => h₁ (mem_iUnion.2 ⟨c, hc⟩))
      (fun c hc => h₂ (mem_iUnion.2 ⟨c, hc⟩)) (fun c hc => h₃ (mem_iUnion.2 ⟨c, hc⟩)) ψ).unique hn
      (h _ ⟨m, rfl⟩)

/-- **Finite families of points.**  For points off the curves the triangles of index zero that
vanish at them are the official rigid triangles that avoid them. -/
theorem trianglesVanishingAt_range {k : ℕ} {w : Fin k → M.Surface}
    (hw : ∀ p ∈ range w,
      p ∉ circleSet (M.curve i) ∧ p ∉ circleSet (M.curve j) ∧ p ∉ circleSet (M.curve l)) :
    trianglesVanishingAt M i j l K x y v (range w) =
      rigidTriangles (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve l) w K x y v := by
  ext u
  exact exists_congr fun ψ => and_congr (isWFreeTriangle_iff hw ψ).symm Iff.rfl

/-- The triangles of index zero that vanish at the basepoints of the diagram are the official rigid
triangles of the diagram. -/
theorem trianglesVanishingAt_basepoints :
    trianglesVanishingAt M i j l K x y v (range M.w) =
      rigidTriangles (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve l) M.w K x y v :=
  trianglesVanishingAt_range (by
    rintro _ ⟨m, rfl⟩
    exact ⟨M.w_notMem m i, M.w_notMem m j, M.w_notMem m l⟩)

/-- **Any set of points.**  A triangle of index zero vanishes at a set of points off the curves
exactly if it is an official rigid triangle for every finite family of points of the set. -/
theorem mem_trianglesVanishingAt_iff {D : Set M.Surface}
    (hD : ∀ p ∈ D,
      p ∉ circleSet (M.curve i) ∧ p ∉ circleSet (M.curve j) ∧ p ∉ circleSet (M.curve l))
    {u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace M.Surface M.d)} :
    u ∈ trianglesVanishingAt M i j l K x y v D ↔
      ∀ (k : ℕ) (w : Fin k → M.Surface), range w ⊆ D →
        u ∈ rigidTriangles (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve l) w K
          x y v := by
  constructor
  · rintro ⟨ψ, hψ, hu⟩ k w hw
    exact ⟨ψ, (isWFreeTriangle_iff (fun p hp => hD p (hw hp)) ψ).2 fun p hp => hψ p (hw hp), hu⟩
  · intro h
    obtain ⟨ψ, -, hμ, hu⟩ := h 0 Fin.elim0 (by rintro _ ⟨m, -⟩; exact m.elim0)
    refine ⟨ψ, fun p hp => ?_, hμ, hu⟩
    obtain ⟨ψ', hψ', -, hu'⟩ := h 1 (fun _ => p) (by rintro _ ⟨-, rfl⟩; exact hp)
    obtain ⟨_, e, -⟩ := hu
    obtain ⟨_, e', -⟩ := hu'
    obtain rfl : ψ = ψ' := e.symm.trans e'
    exact (hψ' 0 0).2 rfl

end Published2.Links.RigidTriangles
