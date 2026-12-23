/-
The intersection numbers of triply periodic domains in the trace of the surgery on a framed link.
-/
import Canon.Lemmas.FloerTheory.CobordismDegree.DualPeriods
import Canon.Lemmas.HeegaardFloer.CobordismMap.Proofs.LinkTriple
import Canon.Lemmas.Knot.HalfSolvable.RationalCochains
import Canon.Lemmas.Manifold.HomologyIntersectionForm

/-!
# Intersection numbers of triply periodic domains in the four-manifold

Let `W` be the trace of a framed link and `(a, b, c, z)` a Heegaard triple subordinate to the link.
A triply periodic domain `P` gives a class `H(P)` of `H₂(W; ℤ)`: that of a two-chain of the surface
with the boundary of `P`, closed by two-chains of the handlebodies in which the circles bound.  The
intersection number that is read from the boundaries of two domains is that of their classes in `W`.

## Main results

* `FloerAnalysis.IsCobordismMap.IsLinkTriple.hasIntersectionPairing_iff_homologyForm`
-/

open scoped Manifold ContDiff
open AlgebraicTopology HeegaardFloer Manifold Set SingularCochain
open FloerTheory.AbsoluteGrading FloerTheory.CobordismDegree
open FloerTheory.NegativeDefinite.TraceSquare (Plane)

noncomputable section

namespace FloerAnalysis.IsCobordismMap

section CapClass

variable {X : Type} [TopologicalSpace X] {p q : ℕ}

/-- An integral relative cocycle, read with rational values. -/
theorem ratCochain_mem_relativeCocycles {S : Set X} {α : singularCochain X ℤ q}
    (hα : α ∈ relativeCocycles ℤ X ℤ S q) : ratCochain α ∈ relativeCocycles ℚ X ℚ S q := by
  refine mem_relativeCocycles_iff.2 ⟨mem_relativeCochains_iff_isVanishingOn.2
    (mem_relativeCochains_iff_isVanishingOn.1 hα.1).ratCochain, ?_⟩
  rw [← ratCochain_singularCoboundary, mem_singularCocycles_iff.1 hα.2]
  exact funext fun σ => Int.cast_zero

/-- **Duality with rational coefficients**: if the cap product of the cocycle `α` with `μ` is the
class of the cycle `ζ`, the value of a rational cocycle `w` on `ζ` is that of `w ∪ α` on `μ`. -/
theorem linearCombination_eq_cochainCup_ratCochain {μ : singularChain X (p + q)}
    {α : singularCochain X ℤ q} {ζ : singularChain X p} (hζ : singularChainBoundary X p ζ = 0)
    (h : IsHomologyIntersectionForm.IsCapClass μ α (cycleClass ℤ (singularChainComplexB ℤ X) p
      ((singularChainLinearEquivFinsupp ℤ X p).symm ζ)))
    {w : singularCochain X ℚ p} (hw : singularCoboundary ℚ X ℚ p w = 0) :
    Finsupp.linearCombination ℤ w ζ =
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℚ ℚ) p q w (ratCochain α)) μ := by
  obtain ⟨x, hx, hμ⟩ := h
  have h1 : singularCocycleEval ℤ p ⟨w, hw⟩ (((singularChainComplexB ℤ X).homologyπ p).hom x) =
      Finsupp.linearCombination ℤ w ζ := hx ▸ kronecker_mk_cycleClass_symm ⟨w, hw⟩ ζ hζ
  rw [← h1, singularCocycleEval_homologyπ,
    singularChainEval_eq_linearCombination_cochainCup α μ _ hμ w]
  refine congrArg (Finsupp.linearCombination ℤ · μ) (funext fun σ => ?_)
  rw [cochainCup_eq_cochainCupAux, cochainCup_eq_cochainCupAux, cochainCupAux_apply,
    cochainCupAux_apply]
  simp [ratCochain, mul_comm]

end CapClass

variable {M N : BordismB.ClosedOrientedManifold 3} {D : AnalyticDiagram M.orientation}
  {D' : AnalyticDiagram N.orientation} {r : ℕ}
  {T : Fin r → FramedSphere.Embedding M.orientation 1 2} {W : BordismB M N}
  {c : M.carrier × unitInterval → W.carrier} {h : Fin r → Plane × Plane → W.carrier}
  {e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface} {hd : D.genus + 1 - 1 = D'.genus + 1 - 1}

/-- **The intersection numbers `H(P) · H(P')` in the trace `W` of a framed link**, read from a
subordinate Heegaard triple.  For triply periodic domains `P i` let `ζ i` be two-cycles of `W` made
of a chain of the surface with the boundary of `P i` and of chains of the three handlebodies.  Then
the intersection numbers of the domains are the values on the classes of the `ζ i` of the
intersection form `Q` on `H₂(W; ℤ)`. -/
theorem IsLinkTriple.hasIntersectionPairing_iff_homologyForm (H : IsLinkTriple T W c h e hd)
    {Q : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W.carrier))}
    (hQ : IsHomologyIntersectionForm W.orientation Q) {ι : Type*} {P : ι → D.Surface → ℤ}
    {ja jb jc : ι → Fin (D.genus + 1 - 1) → ℤ} {ζ : ι → singularChain W.carrier 2}
    (hP : ∀ i, HasPeriodicBoundary D.lower D.upper (pull e hd D'.upper) D.basepoint (P i) (ja i)
      (jb i) (jc i))
    (hζ : ∀ i, IsClosedDomain (range fun p => c (D.inclusion p, 1))
      ((fun x => c (x, 1)) '' D.lowerBody) ((fun x => c (x, 1)) '' D.upperBody)
      (W.outEnd '' D'.upperBody) (fun k => (fun p => c (D.inclusion p, 1)) ∘ D.lower k)
      (fun k => (fun p => c (D.inclusion p, 1)) ∘ D.upper k)
      (fun k => (fun p => c (D.inclusion p, 1)) ∘ pull e hd D'.upper k) (ja i) (jb i) (jc i) (ζ i))
    (i j : ι) {q : ℤ} :
    HasIntersectionPairing D.lower D.upper (pull e hd D'.upper) D.basepoint (P i) (P j) q ↔
      q = Q (cycleClass ℤ (singularChainComplexB ℤ W.carrier) 2
          ((singularChainLinearEquivFinsupp ℤ W.carrier 2).symm (ζ i)))
        (cycleClass ℤ (singularChainComplexB ℤ W.carrier) 2
          ((singularChainLinearEquivFinsupp ℤ W.carrier 2).symm (ζ j))) := by
  have hT := H.isTwoHandleTriple
  have hζ0 : ∀ i, singularChainBoundary W.carrier 2 (ζ i) = 0 := fun i => by
    obtain ⟨p, -, u, -, v, -, w, -, -, -, -, h1, h2⟩ := hζ i
    rw [h2, map_sub, h1, sub_self]
  obtain ⟨⟨μ, hμ, hcap⟩, hval⟩ := hQ
  obtain ⟨α, hα⟩ := hcap (cycleClass ℤ (singularChainComplexB ℤ W.carrier) 2
    ((singularChainLinearEquivFinsupp ℤ W.carrier 2).symm (ζ i)))
  obtain ⟨β, hβ⟩ := hcap (cycleClass ℤ (singularChainComplexB ℤ W.carrier) 2
    ((singularChainLinearEquivFinsupp ℤ W.carrier 2).symm (ζ j)))
  obtain ⟨w, hwα⟩ : ∃ w : relativeCocycles ℚ W.carrier ℚ ((𝓡∂ 4).boundary W.carrier) 2,
      w.1 = ratCochain α.1 := ⟨⟨_, ratCochain_mem_relativeCocycles α.2⟩, rfl⟩
  obtain ⟨f, hfc, hf, φ, hφ⟩ := H.exists_isTrace w
  have key := sum_circlePeriods_eq_of_dual hT (hP i) (hP j) (H.isExteriorCocycle_iff.2 ⟨f, hfc, hφ⟩)
    fun φ' hφ' => by
      obtain ⟨f', hfc', hφ'⟩ := H.isExteriorCocycle_iff.1 hφ'
      obtain ⟨w', hf'⟩ := H.isLinkBordism.exists_isTrace_of_closed (g := f') (by
        rw [← mem_singularCocycles_iff, singularCocycles_one_eq]
        exact hfc')
      rw [← H.linearCombination_eq_sum hf' hφ' (hζ i), H.partnerForm_eq hfc hfc' hφ hφ',
        linearCombination_eq_cochainCup_ratCochain (hζ0 i) hα (mem_singularCocycles_iff.1 w'.2.2),
        ← hwα, hf'.linearCombination_cochainCup hμ hf]
  rw [← H.linearCombination_eq_sum hf hφ (hζ j), hwα, linearCombination_ratCochain,
    Int.cast_inj] at key
  have h1 : HasIntersectionPairing D.lower D.upper (pull e hd D'.upper) D.basepoint (P i) (P j)
      (Finsupp.linearCombination ℤ α.1 (ζ j)) := ⟨_, _, _, _, _, _, hP i, hP j, key⟩
  rw [hval μ α β _ _ hμ hα hβ, hβ.eq_singularCocycleEval ⟨α.1, α.2.2⟩,
    show singularCocycleEval ℤ 2 ⟨α.1, α.2.2⟩ _ = _ from
      kronecker_mk_cycleClass_symm ⟨α.1, α.2.2⟩ (ζ j) (hζ0 j)]
  exact ⟨fun h => h.unique (hasFreeSides_of_isPointedTriple hT.1) h1, fun h => h ▸ h1⟩

end FloerAnalysis.IsCobordismMap
