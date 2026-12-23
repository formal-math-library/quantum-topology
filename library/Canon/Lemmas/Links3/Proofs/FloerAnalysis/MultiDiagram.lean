/-
The triangles of a multi-diagram: the proof's classes and moduli spaces are the official ones.
-/
import Canon.Lemmas.FloerAnalysis.TRI.Assembly

/-!
# Triangles of a multi-diagram: two versions

The proof of the theorem on triangles and associativity writes the classes of triangles and their
moduli spaces for the generators of three families of a multi-diagram.  These are the official
classes and moduli spaces for the tori of the three families.  Nothing is lost by the restriction
to generators: three points of the symmetric product that a Whitney triangle connects are
generators.

## Main results

* `Published3.Links.triClass_eq_triangleClass`: the classes of triangles.
* `Published3.Links.mem_torus_of_triangleClass`: every official class for the tori of a
  multi-diagram connects generators.
* `Published3.Links.moduliPoints_eq_triangleModuli`: the moduli spaces.
-/

noncomputable section

open scoped Manifold
open HeegaardFloer FloerAnalysis Set

namespace Published3.Links

variable {n : ℕ} (D : MultiDiagram n) {i j l : Fin n}

/-- **Classes of triangles.**  The classes of triangles that connect three generators of a
multi-diagram are the official classes `π₂(x, y, v)` for the tori of the three families. -/
theorem triClass_eq_triangleClass (x : D.Generator i j) (y : D.Generator j l)
    (v : D.Generator i l) :
    D.TriClass x y v = TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x.1 y.1 v.1 :=
  rfl

/-- Three points of the symmetric product that an official class of triangles connects, for the
tori of three families, are generators of the three pairs of families. -/
theorem mem_torus_of_triangleClass {x y v : SymmetricProductSpace D.Surface D.d}
    (ψ : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x y v) :
    x ∈ torus (range ∘ D.curve i) ∩ torus (range ∘ D.curve j) ∧
      y ∈ torus (range ∘ D.curve j) ∩ torus (range ∘ D.curve l) ∧
      v ∈ torus (range ∘ D.curve i) ∩ torus (range ∘ D.curve l) := by
  obtain ⟨⟨u, h₁, h₂, h₃, ha, hb, hc⟩, -⟩ := Quot.exists_rep ψ
  have he : ∀ c : ℂ, ‖c‖ = 1 → c ∈ Metric.closedBall (0 : ℂ) 1 := fun c hc => by simp [hc]
  have hI : ‖(-Complex.I : ℂ)‖ = 1 := by simp
  exact ⟨h₁ ⟨_, he _ hI⟩ rfl ▸
      ⟨ha ⟨_, he _ hI⟩ hI (by simp), hb ⟨_, he _ hI⟩ hI (by simp) (by simp)⟩,
    h₂ ⟨-1, he _ (by simp)⟩ rfl ▸ ⟨hb ⟨-1, he _ (by simp)⟩ (by simp) (by simp) (by simp),
      hc ⟨-1, he _ (by simp)⟩ (by simp) (by simp) (by simp)⟩,
    h₃ ⟨Complex.I, he _ (by simp)⟩ rfl ▸ ⟨ha ⟨Complex.I, he _ (by simp)⟩ (by simp) (by simp),
      hc ⟨Complex.I, he _ (by simp)⟩ (by simp) (by simp) (by simp)⟩⟩

/-- **Moduli spaces of triangles.**  The space of triangles that the proof gives to a class of a
multi-diagram and a family `K` of almost complex structures is the official moduli space. -/
theorem moduliPoints_eq_triangleModuli (K : D.FamilyOn) {x : D.Generator i j}
    {y : D.Generator j l} {v : D.Generator i l} (ψ : D.TriClass x y v) :
    D.ModuliPoints K x y v ψ = ↥(triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K ψ) :=
  rfl

end Published3.Links
