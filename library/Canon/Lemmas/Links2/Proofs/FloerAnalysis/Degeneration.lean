/-
Generators, discs and triangles of the degeneration parity and the official ones.
-/
import Canon.FloerAnalysis.Diagram
import Canon.Lemmas.FloerAnalysis.MINUS.Degeneration.Triangle
import Canon.Lemmas.FloerAnalysis.TRI.TriangleIndex

/-!
# Generators, discs and triangles of the degeneration parity

The proof of the degeneration parity has its own names for the common points of two tori, for the
discs of a class up to translation and for the rigid triangles at three generators.

## Main results

* `Published2.Links.FloerAnalysis.gen_eq_generator`: the common points of the two tori of a pointed
  Heegaard diagram are its generators.
* `Published2.Links.FloerAnalysis.orbits_eq_unparametrizedModuli`: the discs up to translation are
  the official unparametrised moduli space.
* `Published2.Links.FloerAnalysis.triangleEquivRigidTriangles`,
  `Published2.Links.FloerAnalysis.triangleEquiv`: the triangles that avoid given basepoints, or all
  triangles, are the official rigid triangles for these basepoints, or for none.
-/

open scoped Manifold
open Set HeegaardFloer FloerAnalysis.Degeneration

noncomputable section

namespace Published2.Links.FloerAnalysis

/-- The common points `FloerAnalysis.Degeneration.Gen` of the tori of two families of circles are,
for the two families of a pointed Heegaard diagram, the official generators
`FloerAnalysis.PointedDiagram.Generator` of the diagram. -/
theorem gen_eq_generator (D : _root_.FloerAnalysis.PointedDiagram) :
    Gen D.lower D.upper = D.Generator :=
  rfl

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d k : ℕ} {α β γ : Fin d → Circle → S}

/-- The discs `FloerAnalysis.Degeneration.Orbits` of a class up to translation are the official
space `HeegaardFloer.unparametrizedModuli` of the symmetric product and the two tori, for all
families of circles, paths of structures and classes. -/
theorem orbits_eq_unparametrizedModuli
    (J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    {x y : Gen α β} (φ : Cls α β x y) :
    Orbits α β J φ = unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J (torus (range ∘ α))
      (torus (range ∘ β)) (x : SymmetricProductSpace S d) y φ :=
  rfl

variable (hα : CurveFamily.IsCurveFamily α) (hβ : CurveFamily.IsCurveFamily β)
  (hγ : CurveFamily.IsCurveFamily γ) (hαβ : CurveFamily.Crosses α β)
  (hβγ : CurveFamily.Crosses β γ) (hαγ : CurveFamily.Crosses α γ)

include hα hβ hγ hαβ hβγ hαγ in
/-- A class of triangles of transverse families of circles that has index zero has no other
index. -/
theorem isTriangleIndex_iff_of_zero {x y v : SymmetricProductSpace S d}
    {ψ : _root_.FloerAnalysis.TriangleClass (torus (range ∘ α)) (torus (range ∘ β))
      (torus (range ∘ γ)) x y v}
    (h : _root_.FloerAnalysis.IsTriangleIndex (range ∘ α) (range ∘ β) (range ∘ γ) ψ 0) (μ : ℤ) :
    _root_.FloerAnalysis.IsTriangleIndex (range ∘ α) (range ∘ β) (range ∘ γ) ψ μ ↔ μ = 0 :=
  ⟨fun h' => (_root_.FloerAnalysis.Polygon.existsUnique_isTriangleIndex hα hβ hγ hαβ hβγ hαγ
    ψ).unique h' h, fun h' => h' ▸ h⟩

/-- The triangles `FloerAnalysis.Degeneration.Triangle` at three generators whose classes avoid the
basepoints `w` are the official rigid triangles `FloerAnalysis.rigidTriangles`, the same maps of the
disk, for three families of circles that cross each other transversally. -/
def triangleEquivRigidTriangles (w : Fin k → S)
    (K : ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (x : Gen α β) (y : Gen β γ) (v : Gen α γ) :
    {t : Triangle α β γ K x y v // _root_.FloerAnalysis.IsWFreeTriangle w t.1.1} ≃
      _root_.FloerAnalysis.rigidTriangles (range ∘ α) (range ∘ β) (range ∘ γ) w K
        (x : SymmetricProductSpace S d) y v :=
  Equiv.ofBijective
    (fun t => ⟨t.1.2.1, t.1.1.1, t.2,
      isTriangleIndex_iff_of_zero hα hβ hγ hαβ hβγ hαγ t.1.1.2, t.1.2.2⟩) <| by
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨⟨ψ, h0⟩, u, hu⟩, h⟩ ⟨⟨⟨ψ', h0'⟩, u', hu'⟩, h'⟩ he
      obtain rfl : u = u' := congrArg Subtype.val he
      obtain ⟨_, e₁, -⟩ := id hu
      obtain ⟨_, e₂, -⟩ := id hu'
      obtain rfl : ψ = ψ' := e₁.symm.trans e₂
      rfl
    · rintro ⟨u, ψ, hψ, hμ, hu⟩
      exact ⟨⟨⟨⟨ψ, (hμ 0).2 rfl⟩, ⟨u, hu⟩⟩, hψ⟩, rfl⟩

/-- The equivalence keeps the map of the disk. -/
@[simp]
theorem triangleEquivRigidTriangles_coe (w : Fin k → S)
    (K : ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (x : Gen α β) (y : Gen β γ) (v : Gen α γ)
    (t : {t : Triangle α β γ K x y v // _root_.FloerAnalysis.IsWFreeTriangle w t.1.1}) :
    (triangleEquivRigidTriangles hα hβ hγ hαβ hβγ hαγ w K x y v t :
      C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S d)) = t.1.2 :=
  rfl

/-- All the triangles `FloerAnalysis.Degeneration.Triangle` at three generators are the official
rigid triangles `FloerAnalysis.rigidTriangles` for the empty family of basepoints. -/
def triangleEquiv
    (K : ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (x : Gen α β) (y : Gen β γ) (v : Gen α γ) :
    Triangle α β γ K x y v ≃
      _root_.FloerAnalysis.rigidTriangles (range ∘ α) (range ∘ β) (range ∘ γ) Fin.elim0 K
        (x : SymmetricProductSpace S d) y v :=
  (Equiv.subtypeUnivEquiv fun _ i => i.elim0).symm.trans
    (triangleEquivRigidTriangles hα hβ hγ hαβ hβγ hαγ Fin.elim0 K x y v)

end Published2.Links.FloerAnalysis
