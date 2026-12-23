/-
The virtual class and the virtual normal bundle of the fixed maps with boundary, by their fibres.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.BareLocus
import Canon.Lemmas.GromovWitten.FixedMaps.BorderedDomain
import Canon.Lemmas.GromovWitten.FixedMaps.EvaluationMap
import Canon.Lemmas.GromovWitten.FixedMaps.FixedObstructions
import Canon.Lemmas.GromovWitten.FixedMaps.JoinEuler

/-!
# The classes of the open localisation formula by the deformations of the maps

Let `u : (Σ, ∂Σ) → (X, L)` be a stable map to the resolved conifold and the brane of a torus knot
that the circle fixes.  Its deformations are given by the cohomology groups `H⁰(Σ)` and `H¹(Σ)` of
the sheaf of the sections of `u^*TX` with boundary values tangent to `L`, and by the infinitesimal
automorphisms and deformations of `Σ`.  These are real representations of the circle.  We show that
they give the two classes in the localisation formula for the open invariants.

The part that the circle fixes gives the virtual class of the space of these maps.  There `Aut Σ`
and `H⁰(Σ)` cancel and `Def Σ` is the tangent space
(`GromovWitten.FixedMaps.joinTangent_weight_zero`), so this is the Euler class of `H¹(Σ)`.  In some
cases `Def Σ` also contains smoothings of nodes that the circle fixes; they do not change the class
(`GromovWitten.FixedMaps.NumberedGraph.pullback_glueLocus_locusVirtualClass_eq_of_sum`).  The part
that the circle moves is the virtual normal bundle.

## Main definitions

* `GromovWitten.FixedMaps.IsFixedPartClass`: a class is given by the part that the circle fixes.
* `GromovWitten.FixedMaps.IsMovingPartClass`: a class is given by the part that the circle moves.

## Main results

* `GromovWitten.FixedMaps.isFixedPartClass_iff`: the virtual class is the only one of the first
  kind.
* `GromovWitten.FixedMaps.isMovingPartClass_iff`: the Euler class of the virtual normal bundle is
  the only one of the second kind.
* `GromovWitten.FixedMaps.openInvariant_eq_of_isFixedPartClass`: the open invariants are the
  integrals that these classes give.
-/

open GromovWitten.TorusKnotBrane

noncomputable section

namespace GromovWitten.FixedMaps

variable {P Q g d h n a b e : ℕ} {Γ : FixedGraph g d h a b e} {m : Fin n → Fin a ⊕ Fin b}
  {μ : Fin h → ℕ} (hP : 0 < P) (hQ : 0 < Q) (hμ : ∀ j, 0 < μ j) (ε : ℝ)

namespace NumberedGraph

variable (G : NumberedGraph g h n d) (hPQ : P.Coprime Q) (hgd : 0 < d ∨ 2 < 2 * g + (h + n))
  (h0 : 0 < h)
  {B B' : TorusBundle (fun v => (G.graph.genus v : ℕ)) (numPoints G.graph G.mark)}

include h0

/-- **The virtual class** of the space of the fixed maps with boundary is the Euler class of every
bundle whose fibres are the obstructions `H¹(Σ)` that the circle fixes. -/
theorem pullback_glueLocus_locusVirtualClass_eq
    (hB : B.HasRealFibres (.fixed (.joinObstructions hP hQ hμ ε))) :
    ComplexCohomology.pullback (G.glueLocus ε hP hQ hPQ hμ hgd)
      (locusVirtualClass ε hP hQ hPQ hμ) =
        (B.eulerClass (two_lt_numPoints G.graph G.mark)).1 := by
  obtain ⟨S, W, -, hE, -, hW⟩ := exists_joinBundles G.graph G.mark hP hQ hμ ε h0
  rw [G.pullback_glueLocus_locusVirtualClass, FixedSpace.pullback_glue_virtualClass, mul_one,
    virtualClass_eq_eulerClass hP hQ hμ hW hE hB]

/-- **The Euler class of the virtual normal bundle** of the space of the fixed maps with boundary is
the quotient of those of any two bundles whose fibres are the parts of `H⁰(Σ) + Def Σ` and of
`H¹(Σ) + Aut Σ` that the circle moves. -/
theorem pullback_glueLocus_locusNormalClass_eq
    (hB : B.HasRealFibres (.moving (.prod (.joinSections hP hQ hμ ε)
      (.joinDomainDeformations P Q μ))))
    (hB' : B'.HasRealFibres (.moving (.prod (.joinObstructions hP hQ hμ ε)
      (.joinAutomorphisms P Q)))) :
    ComplexCohomology.pullback (G.glueLocus ε hP hQ hPQ hμ hgd)
      (locusNormalClass ε hP hQ hPQ hμ) = (orientationSign G.graph G.mark μ P Q •
        (B.positiveEulerClass (two_lt_numPoints G.graph G.mark) *
          Ring.inverse (B'.positiveEulerClass (two_lt_numPoints G.graph G.mark)))).1 := by
  obtain ⟨S, W, hS, hE, hSW, -⟩ := exists_joinBundles G.graph G.mark hP hQ hμ ε h0
  have h1 := Nat.add_pos_left hP Q
  rw [G.pullback_glueLocus_locusNormalClass, FixedSpace.pullback_glue_normalClass, mul_one,
    ← smul_normalClass_eq hP hQ hμ hSW hS (hasRealFibres_joinDomainDeformations h1 μ) hE
      (hasRealFibres_joinAutomorphisms h1) hB hB']
  rfl

/-- There are such bundles. -/
theorem exists_hasRealFibres :
    (∃ B : TorusBundle (fun v => (G.graph.genus v : ℕ)) (numPoints G.graph G.mark),
      B.HasRealFibres (.fixed (.joinObstructions hP hQ hμ ε))) ∧
    (∃ B : TorusBundle (fun v => (G.graph.genus v : ℕ)) (numPoints G.graph G.mark),
      B.HasRealFibres (.moving (.prod (.joinSections hP hQ hμ ε)
        (.joinDomainDeformations P Q μ)))) ∧
    ∃ B : TorusBundle (fun v => (G.graph.genus v : ℕ)) (numPoints G.graph G.mark),
      B.HasRealFibres (.moving (.prod (.joinObstructions hP hQ hμ ε)
        (.joinAutomorphisms P Q))) := by
  obtain ⟨S, W, hS, hE, -, -⟩ := exists_joinBundles G.graph G.mark hP hQ hμ ε h0
  have h1 := Nat.add_pos_left hP Q
  exact ⟨⟨_, hE.fixed⟩, ⟨_, hS.moving_prod (hasRealFibres_joinDomainDeformations h1 μ)⟩,
    _, hE.moving.moving_prod (hasRealFibres_joinAutomorphisms h1)⟩

end NumberedGraph

variable (hPQ : P.Coprime Q) (x : ComplexCohomology (BorderedMap.fixedLocus P Q ε g n d μ))

/-- The class `x` on the space of the fixed maps with boundary is **given by the fixed part of their
deformations**: its pullback to the maps with a numbered graph is the Euler class of every bundle
whose fibres are the obstructions `H¹(Σ)` that the circle fixes.  If the maps have no closed part,
there are no such obstructions, and `x = 1`. -/
def IsFixedPartClass : Prop :=
  if hgd : 0 < d ∨ 2 < 2 * g + (h + n) then
    ∀ (G : NumberedGraph g h n d)
      (B : TorusBundle (fun v => (G.graph.genus v : ℕ)) (numPoints G.graph G.mark)),
      B.HasRealFibres (.fixed (.joinObstructions hP hQ hμ ε)) →
        ComplexCohomology.pullback (G.glueLocus ε hP hQ hPQ hμ hgd) x =
          (B.eulerClass (two_lt_numPoints G.graph G.mark)).1
  else x = 1

/-- The class `x` on the space of the fixed maps with boundary is **given by the moving part of
their deformations**: its pullback to the maps with a numbered graph is the quotient of the Euler
classes of any two bundles whose fibres are the parts of `H⁰(Σ) + Def Σ` and of `H¹(Σ) + Aut Σ` that
the circle moves.  These are real representations; the sources leave their orientation open, which
is given by `orientationSign`.  If the maps have no closed part, `x` is this quotient for the only
one of them. -/
def IsMovingPartClass : Prop :=
  if hgd : 0 < d ∨ 2 < 2 * g + (h + n) then
    ∀ (G : NumberedGraph g h n d)
      (B B' : TorusBundle (fun v => (G.graph.genus v : ℕ)) (numPoints G.graph G.mark)),
      B.HasRealFibres (.moving (.prod (.joinSections hP hQ hμ ε)
        (.joinDomainDeformations P Q μ))) →
      B'.HasRealFibres (.moving (.prod (.joinObstructions hP hQ hμ ε)
        (.joinAutomorphisms P Q))) →
        ComplexCohomology.pullback (G.glueLocus ε hP hQ hPQ hμ hgd) x =
          (orientationSign G.graph G.mark μ P Q •
            (B.positiveEulerClass (two_lt_numPoints G.graph G.mark) *
              Ring.inverse (B'.positiveEulerClass (two_lt_numPoints G.graph G.mark)))).1
  else x = algebraMap ℂ _ (bareTangentEuler P Q ε μ n)

variable {hPQ x} (h0 : 0 < h)
include h0

/-- **The virtual class** is the only class that the fixed part of the deformations gives. -/
theorem isFixedPartClass_iff :
    IsFixedPartClass hP hQ hμ ε hPQ x ↔ x = locusVirtualClass ε hP hQ hPQ hμ := by
  by_cases hgd : 0 < d ∨ 2 < 2 * g + (h + n)
  · rw [IsFixedPartClass, dif_pos hgd]
    refine ⟨fun hx => ext_pullback_glueLocus ε hP hQ hPQ hμ hgd fun G => ?_, fun hx G B hB => ?_⟩
    · obtain ⟨B, hB⟩ := (G.exists_hasRealFibres hP hQ hμ ε h0).1
      rw [hx G B hB, G.pullback_glueLocus_locusVirtualClass_eq hP hQ hμ ε hPQ hgd h0 hB]
    · rw [hx, G.pullback_glueLocus_locusVirtualClass_eq hP hQ hμ ε hPQ hgd h0 hB]
  · rw [IsFixedPartClass, dif_neg hgd, (locusVirtualClass_eq_one ε hP hQ hPQ hμ hgd).2]

/-- **The Euler class of the virtual normal bundle** is the only class that the moving part of the
deformations gives. -/
theorem isMovingPartClass_iff :
    IsMovingPartClass hP hQ hμ ε hPQ x ↔ x = locusNormalClass ε hP hQ hPQ hμ := by
  by_cases hgd : 0 < d ∨ 2 < 2 * g + (h + n)
  · rw [IsMovingPartClass, dif_pos hgd]
    refine ⟨fun hx => ext_pullback_glueLocus ε hP hQ hPQ hμ hgd fun G => ?_,
      fun hx G B B' hB hB' => ?_⟩
    · obtain ⟨-, ⟨B, hB⟩, B', hB'⟩ := G.exists_hasRealFibres hP hQ hμ ε h0
      rw [hx G B B' hB hB', G.pullback_glueLocus_locusNormalClass_eq hP hQ hμ ε hPQ hgd h0 hB hB']
    · rw [hx, G.pullback_glueLocus_locusNormalClass_eq hP hQ hμ ε hPQ hgd h0 hB hB']
  · rw [IsMovingPartClass, dif_neg hgd, locusNormalClass_eq_bareTangentEuler ε hP hQ hPQ hμ hgd h0]

/-- **The open Gromov–Witten invariants are given by the deformations of the fixed maps** with
boundary.  They are the integrals of the pullbacks of classes `z k` along the evaluation maps over
the class `x` that the fixed part of the deformations gives, divided by the class `y` that the
moving part gives.  The classes `z k` on the fixed points of the circle on `X` are the restrictions
of equivariant classes on `X`, with the values `γ k 0` and `γ k 1`. -/
theorem openInvariant_eq_of_isFixedPartClass
    {x y : ComplexCohomology (BorderedMap.fixedLocus P Q ε g n d μ)}
    (hx : IsFixedPartClass hP hQ hμ ε hPQ x) (hy : IsMovingPartClass hP hQ hμ ε hPQ y)
    {γ : Fin n → Fin 2 → ℚ} {z : Fin n → ComplexCohomology (ULift.{1} (conifoldFixedPoints P Q))}
    (hz : ∀ k s, ComplexCohomology.valueAt ⟨⟨_, mk_endPoint_mem P Q s⟩⟩ (z k) =
      γ k (if s then 1 else 0)) :
    (openInvariant P Q g d μ (List.ofFn γ) : ℂ) = locusIntegral ε hP hQ hPQ hμ
      (x * Ring.inverse y * (List.ofFn fun k =>
        ComplexCohomology.pullback (evaluation hP hQ hPQ hμ k) (z k)).prod) := by
  rw [(isFixedPartClass_iff hP hQ hμ ε h0).1 hx, (isMovingPartClass_iff hP hQ hμ ε h0).1 hy,
    openInvariant_eq_locusIntegral ε hP hQ hPQ hμ h0 γ]
  exact congrArg (fun f => locusIntegral ε hP hQ hPQ hμ (_ * (List.ofFn f).prod))
    (funext fun k => (pullback_evaluation hP hQ hPQ hμ h0 k (hz k)).symm)

end GromovWitten.FixedMaps
