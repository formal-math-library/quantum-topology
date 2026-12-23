/-
A free module over two marked points gives vanishing twisted tilde homology.
-/
import Canon.Lemmas.Dowlin.DesignedCore
import Canon.Lemmas.Dowlin.DesignedEdge
import Canon.Lemmas.Dowlin.DesignedVertex
import Canon.Lemmas.FloerLinks.Detection.Page.Doubled
import Canon.Lemmas.FloerLinks.Detection.SplitOfFree
import Canon.Lemmas.FloerLinks.Detection.TwistedGrid.DesignedLink
import Canon.Lemmas.FloerLinks.Detection.TwistedTilde.CubeVanishes
import Canon.Lemmas.Khovanov.Basepoint.Invariance
import Mathlib.RingTheory.Algebraic.Basic

/-!
# Vanishing twisted homology from a free module

Choose a braid word whose designed grid presents the mirror image of the link, the closure diagram
of the changed word being a diagram of the link.  The module is an invariant, so it is free for
two arcs of that diagram on the two components; the doubled first page of the cube of the grid is
then acyclic, and a twist between the components has vanishing tilde homology.

## Main results

* `FloerLinks.Detection.vanishesOfFree`.
-/

open scoped Manifold
open Metric Diagram KhovanovB Grid Grid.BraidGrid Dowlin

namespace FloerLinks.Detection

/-- A multiple of a transcendental element by a non-zero integer is transcendental. -/
theorem transcendental_neg_two_mul_X : Transcendental ℤ (-2 * RatFunc.X : RatFunc ℚ) := by
  rw [transcendental_iff]
  intro P hP
  rw [← Polynomial.map_eq_zero_iff (f := algebraMap ℤ ℚ) (RingHom.injective_int _)]
  have hP' : (Polynomial.map (algebraMap ℤ ℚ) P).comp (Polynomial.C (-2) * Polynomial.X) = 0 := by
    refine RatFunc.algebraMap_injective ℚ ?_
    rw [map_zero, ← hP, Polynomial.comp_eq_aeval, Polynomial.aeval_map_algebraMap,
      ← Polynomial.aeval_algebraMap_apply, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X,
      map_neg, map_ofNat]
  exact (Polynomial.comp_eq_zero_iff.1 hP').resolve_right fun h => by
    simpa [Polynomial.natDegree_C_mul_X] using congrArg Polynomial.natDegree h.2

/-- **A free module gives vanishing twisted tilde homology** to the mirror image, over the
rational functions. -/
theorem vanishesOfFree {l : ℕ} (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l) :
    VanishesOfFree (RatFunc ℚ) L := by
  classical
  intro D o e p hD hp i j hij hfree
  obtain ⟨m, w, e', hm, hD', hG⟩ := exists_designed_mirror_link i.pos L
  obtain ⟨R, c, hR, hc, hO, hX, hi, hj⟩ :=
    exists_twistCell (flipWord w) w (length_flipWord w) (e := e') hij
  set r := (diagram w (crossings w)).O.symm R
  have hfree' :
      (letI := basepointModule (ZMod 2) (Braid.closureDiagram (flipWord w))
        ![colArc w (flipWord w) c, colArc w (flipWord w) r]
       Module.Free (BasepointAlgebra (ZMod 2) (Fin 2))
        (TotalHomology (ZMod 2) (Braid.closureDiagram (flipWord w)))) := by
    let := basepointModule (ZMod 2) D ![p i, p j]
    let := basepointModule (ZMod 2) (Braid.closureDiagram (flipWord w))
      ![colArc w (flipWord w) c, colArc w (flipWord w) r]
    obtain ⟨f⟩ := nonempty_basepointModule_linearEquiv (R := ZMod 2) hD hD' ![p i, p j]
      ![colArc w (flipWord w) c, colArc w (flipWord w) r] (by
        refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
        · simp [hp i, hi]
        · simp [hp j, hj])
    have := hfree
    exact Module.Free.of_equiv f
  obtain ⟨S⟩ := Grid.nonempty_signAssignment (size w)
  obtain ⟨shift, gen, hcyc, hdeg⟩ := exists_cyclic_gen w hm S
  have h : IsDesignedCube w hm S (familyGrading w) shift (crossingBase w) gen :=
    ⟨isGraded_family w hm S, hcyc, hdeg, edge_ne_zero_of_cyclic w hcyc⟩
  let φ : MvPolynomial (Fin (size w)) ℚ →+* MvPolynomial {x // x ≠ c} (RatFunc ℚ) :=
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap ℚ (RatFunc ℚ)))
      fun x => if hx : x = c then 0 else MvPolynomial.X ⟨x, hx⟩
  have hφc : φ (MvPolynomial.X c) = 0 := by simp [φ]
  have hφX : ∀ x : {x // x ≠ c}, φ (MvPolynomial.X x.1) = MvPolynomial.X x := fun x => by
    simp [φ, x.2]
  have hpage := isDoubledPageAcyclic_of_free h.model (j := r) (Ne.symm hO)
    ⟨BraidGrid.colSign w c, pow_ne_zero _ (by norm_num), arcsMap_X w _ c⟩
    ⟨BraidGrid.colSign w r, by simp [BraidGrid.colSign, ← pow_add, ← two_mul, pow_mul], arcsMap_X w _ r⟩
    hfree' (φ := φ) (fun q => by simp [φ]) hφc hφX
    (H := heightFiltration fun x => Dowlin.stateHeight (h.model.vertex x))
    (fun n v => mem_heightFiltration _)
    (γ := -2 * RatFunc.X) (by
      convert transcendental_neg_two_mul_X using 1
      exact Subsingleton.elim _ _)
  obtain ⟨start, L', hL', hiso⟩ := hG
  obtain ⟨τ, hτ⟩ := exists_twistedTildeVanishes_of_page h
    (fun t hmem => by
      obtain ⟨u, hu⟩ := (mem_pointRows_blockPoint w).1 hmem
      cases u
      exacts [(hR t).1 hu, (hR t).2 hu])
    (fun t hmem => by
      obtain ⟨u, hu⟩ := (mem_pointCols_blockPoint w).1 hmem
      cases u
      exacts [(hc t).1 hu, (hc t).2 hu])
    hO hX hφc hφX RatFunc.X_ne_zero hpage (Equiv.ofBijective _ hL'.1).symm
  exact ⟨_, _, Or.inr ⟨start, L', hL', hiso⟩, _, τ, hτ⟩

end FloerLinks.Detection
