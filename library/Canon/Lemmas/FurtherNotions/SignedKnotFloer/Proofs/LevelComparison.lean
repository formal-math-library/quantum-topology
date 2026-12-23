/-
Lemmas only: the signed disc homology of a doubly pointed diagram against signed grid homology.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.SpannedDiagram
import Canon.Lemmas.FurtherNotions.SignedKnotFloer.Proofs.BidegreeMoves
import Canon.Lemmas.FurtherNotions.SignedKnotFloer.Proofs.FingerBidegrees
import Canon.Lemmas.FurtherNotions.SignedKnotFloer.Proofs.GridBidegrees

/-!
# Signed discs and signed grids

Let a doubly pointed Heegaard diagram of a knot in the three-sphere be given, with complex and
symplectic data.  For a generic path of almost complex structures and every coherent system of
orientations, the complex that counts with signs the rigid discs that avoid both basepoints has in
every degree and level the signed hat grid homology of every grid of the knot, up to one shift of
both gradings.

## Main results

* `FurtherNotions.SignedKnotFloer.holdsForGenericPath_bidegreeGroup_addEquiv_gridGroup`: the comparison.
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.BP FarFloer.Signs
open _root_.Grid (Diagram SignAssignment)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.SignedKnotFloer

variable {D : PointedDiagram} {z : Finset D.Surface}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}

/-- The groups of the bidegrees are finitely generated. -/
theorem fg_bidegreeGroup
    (o : CoherentOrientation 𝒥 (torus (range ∘ D.lower)) (torus (range ∘ D.upper)))
    (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    (N : D.Generator → ℤ × ℤ) (b : ℤ × ℤ) : AddGroup.FG (bidegreeGroup D z o J N b) := by
  have : Finite D.Generator := D.finite_generator
  exact Module.Finite.iff_addGroup_fg.1 (inferInstanceAs (Module.Finite ℤ (_ ⧸ _)))

/-- The groups of the bidegrees vanish in low levels. -/
theorem exists_subsingleton_bidegreeGroup
    (o : CoherentOrientation 𝒥 (torus (range ∘ D.lower)) (torus (range ∘ D.upper)))
    (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    (N : D.Generator → ℤ × ℤ) :
    ∃ a, ∀ b : ℤ × ℤ, b.2 < a → Subsingleton (bidegreeGroup D z o J N b) := by
  have : Finite D.Generator := D.finite_generator
  obtain ⟨a, ha⟩ := (finite_range fun x => (N x).2).bddBelow
  refine ⟨a, fun b hb => ?_⟩
  have h0 : {x | N x = b} = ∅ := eq_empty_of_forall_notMem fun x hx =>
    (ha (mem_range_self x)).not_gt ((congrArg Prod.snd hx).trans_lt hb)
  unfold bidegreeGroup Finsupp.supportedHomology
  rw [h0, Finsupp.supported_empty, _root_.Grid.cyclesModBoundaries, inf_bot_eq]
  exact (Submodule.mkQ_surjective _).subsingleton

/-- **Signed discs and signed grids.**  For a doubly pointed Heegaard diagram of a knot in the
three-sphere, a generic path, every coherent system of orientations and every bigrading, the
homology of the signed disc complex in a degree and a level is, up to one shift of both, the signed
hat grid homology of every grid of the knot.

Route: the torus diagram of the grid has the groups of the doubly pointed diagram with one copy for
each further pair of basepoints, and those of the grid with as many; both are finitely generated, so
the copies cancel. -/
theorem holdsForGenericPath_bidegreeGroup_addEquiv_gridGroup
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (z : Fin D.k → D.Surface) (hk : D.k = 1)
    (hK : D.IsKnotDiagramOf (Manifold.sphereOrientation 3) z K) (A : AnalyticData D) :
    A.HoldsForGenericPath fun J =>
      ∀ (o : CoherentOrientation {J | A.IsPath J} (torus (range ∘ D.lower))
          (torus (range ∘ D.upper))) (N : D.Generator → ℤ × ℤ),
        IsBigrading D (Set.finite_range z).toFinset N → ∀ {m : ℕ} (G : Diagram (m + 1)),
          G.Presents K → ∀ (S : SignAssignment (m + 1)) (i : Fin (m + 1)), ∃ c : ℤ × ℤ, ∀ b,
            Nonempty (bidegreeGroup D (Set.finite_range z).toFinset o J N (b + c) ≃+
              gridGroup G S i b) := by
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have hR := Diag.isRigid_of_isKnotDiagramOf_sphere K D z hK
  obtain ⟨t, ht, hd, hform⟩ :=
    exists_hasBidegreeGroups_zero (P := ⟨D, (Set.finite_range z).toFinset⟩) hR
      (isDiagramOf_of_isKnotDiagramOf hK).isSpanned A
  refine ⟨t, ht, hd, fun J hJ o N hN m G hG S i => ?_⟩
  obtain ⟨a, ha⟩ := exists_subsingleton_bidegreeGroup (z := (Set.finite_range z).toFinset) o J.1 N
  obtain ⟨c, hc⟩ := exists_addEquiv_gridHomology_of_torusDiagram
    (GridConcordance.presents_transpose hG)
    (M := fun b => bidegreeGroup D (Set.finite_range z).toFinset o J.1 N b)
    (fg_bidegreeGroup o J.1 N) ha
    (form_torusDiagram (isKeptByRigidMoves_hasBidegreeGroups _)
      isDoubledByFingers_hasBidegreeGroups K D z hk hK hR.isAdmissible (hform J hJ o N hN) hG)
    S (G.O i)
  refine ⟨c, fun b => ?_⟩
  obtain ⟨e⟩ := hc b
  have f := Diagram.nonempty_gridHomology_linearEquiv_of_inv (G := G) (G' := G.transpose)
    ℤ rfl rfl S S {i} b.1 (s := fun _ => (b.2 : ℚ)) (s' := fun _ => (b.2 : ℚ)) fun _ => rfl
  rw [Finset.map_singleton] at f
  exact ⟨e.trans f.some.symm.toAddEquiv⟩

end FurtherNotions.SignedKnotFloer

end
