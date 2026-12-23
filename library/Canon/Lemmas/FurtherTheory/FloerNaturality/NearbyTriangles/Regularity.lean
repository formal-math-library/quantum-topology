/-
Regularity of the triangles of the families carried back from nearby surfaces.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.Setting
import Canon.Lemmas.FloerAnalysis.CONT.PersistenceRegularity
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.Windows
import Canon.Lemmas.FloerAnalysis.TRI.RestrictedPoints
import Canon.Lemmas.FloerAnalysis.TRI.TriangleSmallEnergy

/-!
# Regularity of triangles for nearby complex structures

A triangle of a family that is nearly symmetric through `Φ a`, followed by `Φ a`, is a triangle of
a family for the data on `T a`.  So it is smooth off the vertices, converges exponentially there,
and solves the equation in the three charts of the strip.

## Main results

* `comp_mem_triangleModuli`: the triangle on `T a`.
* `triangle_regularity`: smoothness up to the edges and convergence at the vertices.
* `isStripSolution_triangle`, `isStripSolution_interior`: the equation in the charts.
-/

open scoped Manifold ContDiff Topology
open Complex Metric Set Function FloerAnalysis HeegaardFloer HeegaardFloer.ModuliTransport

noncomputable section

namespace FurtherTheory.FloerNaturality

/-- A map of the disc that solves the equation of a family, followed by a diffeomorphism, solves
that of the family to which the diffeomorphism carries the first one. -/
theorem equation_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X X' : Type*} [TopologicalSpace X]
    [ChartedSpace H X] [IsManifold I ∞ X] [TopologicalSpace X'] [ChartedSpace H X']
    [IsManifold I ∞ X'] {φ : X ≃ₘ^∞⟮I, I⟯ X'} {J : EndomorphismFamily I X}
    {J' : EndomorphismFamily I X'}
    (hJ : ∀ z p v, mfderiv I I φ p (J z p v) = J' z (φ p) (mfderiv I I φ p v))
    {u : C(closedBall (0 : ℂ) 1, X)}
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (diskExtension u) (ball 0 1))
    (heq : ∀ z ∈ ball (0 : ℂ) 1, mfderiv 𝓘(ℝ, ℂ) I (diskExtension u) z Complex.I =
      J z (diskExtension u z) (mfderiv 𝓘(ℝ, ℂ) I (diskExtension u) z (1 : ℂ))) :
    ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (diskExtension ((φ.toHomeomorph : C(X, X')).comp u)) (ball 0 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1,
        mfderiv 𝓘(ℝ, ℂ) I (diskExtension ((φ.toHomeomorph : C(X, X')).comp u)) z Complex.I =
          J' z (diskExtension ((φ.toHomeomorph : C(X, X')).comp u) z)
            (mfderiv 𝓘(ℝ, ℂ) I (diskExtension ((φ.toHomeomorph : C(X, X')).comp u)) z (1 : ℂ)) := by
  have hext : diskExtension ((φ.toHomeomorph : C(X, X')).comp u) = φ ∘ diskExtension u :=
    funext (MaslovTransport.diskExtension_comp _ u)
  rw [hext]
  refine ⟨φ.contMDiff.comp_contMDiffOn hsm, fun z hz => ?_⟩
  rw [mfderiv_comp z (φ.mdifferentiable (by simp) _)
    ((hsm.contMDiffAt (isOpen_ball.mem_nhds hz)).mdifferentiableAt (by simp))]
  change mfderiv I I φ (diskExtension u z) (mfderiv 𝓘(ℝ, ℂ) I (diskExtension u) z Complex.I) =
    J' z (φ (diskExtension u z))
      (mfderiv I I φ (diskExtension u z) (mfderiv 𝓘(ℝ, ℂ) I (diskExtension u) z (1 : ℂ)))
  rw [heq z hz, hJ]

section Charts

variable {N : ℕ} {D : MultiDiagram N} {Δ : MultiAnalyticData D} {S' : Type*} [TopologicalSpace S']
  [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S']
  {φ : SymmetricProductSpace D.Surface D.d ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ), 𝓘(ℝ, Fin D.d → ℂ)⟯
    SymmetricProductSpace S' D.d}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {R : ℝ} {K : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hK : IsTriangleFamilyThrough φ Δ.nearDiagonal Δ.metric Jab Jbc Jac R K)
  {i j l : Fin N} {x y v : SymmetricProductSpace D.Surface D.d}
  {ψ : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) x y v}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  (hu : u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K ψ)

include hK

/-- The members of the family have square `-1`. -/
theorem sq_of_mem_ball {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (p : SymmetricProductSpace D.Surface D.d)
    (w : TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p) : K z p (K z p w) = -w :=
  (hK.isNearlySymmetricThrough z (mem_puncturedTriangle_of_mem_ball hz)).isAlmostComplexPath.1 0
    (left_mem_Icc.2 zero_le_one) p w

include hu

/-- **The equation in the three charts**, for a triangle that is smooth off the vertices. -/
theorem isStripSolution_triangle
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin D.d → ℂ) ∞ (diskExtension u) puncturedTriangle) :
    IsStripSolution (torus (range ∘ D.curve l)) (torus (range ∘ D.curve i))
        (fun p => K (discChart 1 (p.1 + p.2 * I))) upperDomain (cornerForm 1 (diskExtension u)) ∧
      IsStripSolution (torus (range ∘ D.curve j)) (torus (range ∘ D.curve i))
        (fun p => K (discChart 1 (p.1 + p.2 * I))) lowerDomain (cornerForm 1 (diskExtension u)) ∧
      IsStripSolution (torus (range ∘ D.curve l)) (torus (range ∘ D.curve j))
        (fun p => K (discChart (-I) (p.1 + p.2 * I))) cornerDomain
        (cornerForm (-I) (diskExtension u)) := by
  obtain ⟨⟨-, -, -, hα, hβ, hγ⟩, -, -, heq⟩ := hu
  have hval : ∀ (z : ℂ) (hz : ‖z‖ = 1),
      diskExtension u z = u ⟨z, mem_closedBall_zero_iff.2 hz.le⟩ := fun z hz => by
    rw [diskExtension, dif_pos (mem_closedBall_zero_iff.2 hz.le)]
  have hJ := fun z (hz : z ∈ ball (0 : ℂ) 1) => sq_of_mem_ball hK hz
  exact ⟨isStripSolution_upper hJ hsm heq (fun z h h' => hval z h ▸ hα _ h h')
      (fun z h h' h'' => hval z h ▸ hγ _ h h' h''),
    isStripSolution_lower hJ hsm heq (fun z h h' => hval z h ▸ hα _ h h')
      (fun z h h' h'' => hval z h ▸ hβ _ h h' h''),
    isStripSolution_corner hJ hsm heq (fun z h h' h'' => hval z h ▸ hβ _ h h' h'')
      (fun z h h' h'' => hval z h ▸ hγ _ h h' h'')⟩

/-- A triangle solves the equation on the open strip in every turned chart. -/
theorem isStripSolution_interior {r : ℂ} (hr : ‖r‖ = 1) :
    IsStripSolution univ univ (fun p => K (discChart r (p.1 + p.2 * I)))
      (Ioo (0 : ℝ) 1 ×ˢ univ) (cornerForm r (diskExtension u)) := by
  obtain ⟨-, -, hsm, heq⟩ := hu
  exact ⟨isOpen_Ioo.prod isOpen_univ, fun p hp =>
    (contMDiffAt_cornerForm hr hsm hp.1.1).contMDiffWithinAt, fun p hp =>
      mfderiv_cornerForm_equation hr (fun z hz => sq_of_mem_ball hK hz) hsm heq hp.1.1,
    fun _ _ => mem_univ _, fun _ _ => mem_univ _⟩

end Charts

variable {N : ℕ} {D : MultiDiagram N} {Δ : MultiAnalyticData D}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {T : P → Type}
  [∀ a, TopologicalSpace (T a)] [∀ a, ChartedSpace ℂ (T a)] [∀ a, RiemannSurface (T a)]
  [∀ a, Nonempty (T a)]
  {h : ∀ a, D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T a}
  {Φ : ∀ a, SymmetricProductSpace D.Surface D.d ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ), 𝓘(ℝ, Fin D.d → ℂ)⟯
    SymmetricProductSpace (T a) D.d}
  {g' : ∀ a, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun x : T a => TangentSpace 𝓘(ℝ, ℂ) x}
  {U : Set P} {a₀ a : P} {W : Set (SymmetricProductSpace D.Surface D.d)}
  (hF : IsTrivialisedFamily h Φ Δ.metric g' U a₀ W) (ha : a ∈ U) (hWV : W ⊆ Δ.nearDiagonal)

include hF ha hWV

/-- The diffeomorphism carries the torus of a family to that of its image. -/
theorem mapsTo_torus (i : Fin N) :
    MapsTo (Φ a) (torus (range ∘ D.curve i)) (torus (range ∘ (diagramAt hF ha).curve i)) := by
  rintro _ ⟨p, hp, rfl⟩
  have hpW : SymmetricProductSpace.mk p ∉ W := fun hW => disjoint_left.1 (Δ.disjoint_closure i)
    (subset_closure (hWV hW)) ⟨p, hp, rfl⟩
  rw [hF.apply_of_notMem a ha p hpW]
  refine ⟨_, fun k => ?_, rfl⟩
  obtain ⟨s, hs⟩ := hp k
  exact ⟨s, congrArg (h a) hs⟩

variable {i j l : Fin N}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {R : ℝ} {K : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {x y v : SymmetricProductSpace D.Surface D.d}
  {ψ : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) x y v}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  (hu : u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K ψ)

include hu

/-- **The triangle on `T a`.**  A triangle of a family, followed by `Φ a`, is a triangle of the
family that `Φ a` carries it to. -/
theorem comp_mem_triangleModuli :
    ∃ ψ' : TriangleClass (torus (range ∘ (diagramAt hF ha).curve i))
        (torus (range ∘ (diagramAt hF ha).curve j)) (torus (range ∘ (diagramAt hF ha).curve l))
        (Φ a x) (Φ a y) (Φ a v),
      ((Φ a).toHomeomorph : C(_, SymmetricProductSpace (T a) D.d)).comp u ∈
        triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (pullbackFamily (Φ a).symm K) ψ' := by
  obtain ⟨⟨hx, hy, hv, hα, hβ, hγ⟩, -, hsm, heq⟩ := hu
  refine ⟨_, ⟨fun z hz => congrArg (Φ a) (hx z hz), fun z hz => congrArg (Φ a) (hy z hz),
    fun z hz => congrArg (Φ a) (hv z hz), fun z h₁ h₂ => mapsTo_torus hF ha hWV i (hα z h₁ h₂),
    fun z h₁ h₂ h₃ => mapsTo_torus hF ha hWV j (hβ z h₁ h₂ h₃),
    fun z h₁ h₂ h₃ => mapsTo_torus hF ha hWV l (hγ z h₁ h₂ h₃)⟩, rfl, equation_comp
      (fun z => intertwines_pullbackPath (Φ a).symm (fun _ => K z) |>.symm 0) hsm heq⟩

omit hu in
/-- **Regularity.**  A triangle of a family that is nearly symmetric through `Φ a` is smooth off the
vertices and converges exponentially there. -/
theorem triangle_regularity (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (hab : IsNearlySymmetricThrough (Φ a) Δ.nearDiagonal Δ.metric Jab)
    (hbc : IsNearlySymmetricThrough (Φ a) Δ.nearDiagonal Δ.metric Jbc)
    (hac : IsNearlySymmetricThrough (Φ a) Δ.nearDiagonal Δ.metric Jac)
    (hK : IsTriangleFamilyThrough (Φ a) Δ.nearDiagonal Δ.metric Jab Jbc Jac R K)
    {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l} {ψ : D.TriClass x y v}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K ψ) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin D.d → ℂ) ∞ (diskExtension u) puncturedTriangle ∧
      ConvergesExponentially 𝓘(ℝ, Fin D.d → ℂ)
        (fun p => cornerForm 1 (diskExtension u) (p.1, -p.2)) x.1 ∧
      ConvergesExponentially 𝓘(ℝ, Fin D.d → ℂ)
        (fun p => cornerForm (-I) (diskExtension u) (p.1, -p.2)) y.1 ∧
      ConvergesExponentially 𝓘(ℝ, Fin D.d → ℂ) (cornerForm 1 (diskExtension u)) v.1 := by
  have hpath := fun {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : IsNearlySymmetricThrough (Φ a) Δ.nearDiagonal Δ.metric J) =>
    (isNearlySymmetricThrough_iff hF ha hWV (intertwines_pullbackPath (Φ a).symm J).symm).1 hJ
  have hgen := fun {b c : Fin N} (q : D.Generator b c) =>
    (⟨mapsTo_torus hF ha hWV b q.2.1, mapsTo_torus hF ha hWV c q.2.2⟩ : Φ a q.1 ∈
      torus (range ∘ (diagramAt hF ha).curve b) ∩ torus (range ∘ (diagramAt hF ha).curve c))
  obtain ⟨ψ', hu'⟩ := comp_mem_triangleModuli hF ha hWV hu
  obtain ⟨hsm, hx, hy, hv⟩ := (dataAt hF ha hWV).triangle_regularity hij hjl hil (hpath hab)
    (hpath hbc) (hpath hac) (isTriangleFamily_pullbackFamily_symm hF ha hWV i j l hK)
    (x := ⟨_, hgen x⟩) (y := ⟨_, hgen y⟩) (v := ⟨_, hgen v⟩) hu'
  have hext : ∀ z, diskExtension u z = (Φ a).symm (diskExtension
      (((Φ a).toHomeomorph : C(_, SymmetricProductSpace (T a) D.d)).comp u) z) := fun z => by
    rw [MaslovTransport.diskExtension_comp]
    exact ((Φ a).symm_apply_apply _).symm
  have hcomp : ∀ {f : ℝ × ℝ → SymmetricProductSpace (T a) D.d}
      {g : ℝ × ℝ → SymmetricProductSpace D.Surface D.d} {q : SymmetricProductSpace D.Surface D.d},
      (∀ p, g p = (Φ a).symm (f p)) → ConvergesExponentially 𝓘(ℝ, Fin D.d → ℂ) f (Φ a q) →
      ConvergesExponentially 𝓘(ℝ, Fin D.d → ℂ) g q := fun {f g q} hg hf => by
    have hc := hf.comp (Φ a).symm.contMDiff
    rw [(Φ a).symm_apply_apply] at hc
    exact (funext hg : g = _) ▸ hc
  exact ⟨((Φ a).symm.contMDiff.comp_contMDiffOn hsm).congr fun z _ => hext z,
    hcomp (fun p => hext _) hx, hcomp (fun p => hext _) hy, hcomp (fun p => hext _) hv⟩

end FurtherTheory.FloerNaturality
