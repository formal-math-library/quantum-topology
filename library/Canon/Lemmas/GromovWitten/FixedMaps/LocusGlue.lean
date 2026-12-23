/-
The fixed maps with boundary, put together from stable curves.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.AssembledMap
import Canon.Lemmas.GromovWitten.FixedMaps.OpenLocalization

/-!
# The components of the space of the fixed maps with boundary

The stable maps `u : (Σ, ∂Σ) → (X, L)` to the resolved conifold and the brane of a torus knot that
the circle fixes, and that have a closed part, are put together from the stable curves at the
vertices of a numbered graph, the covers of the sphere and the discs.  So the products of the moduli
spaces of the curves are mapped to the space of these maps, and the classes on this space are given
by their pullbacks.

## Main definition

* `GromovWitten.FixedMaps.NumberedGraph.glueLocus`: the gluing map.

## Main results

* `GromovWitten.FixedMaps.exists_join_eq`: every fixed map with boundary arises in this way.
* `GromovWitten.FixedMaps.NumberedGraph.pullback_glueLocus_locusVirtualClass`,
  `NumberedGraph.pullback_glueLocus_locusNormalClass`, `NumberedGraph.pullback_glueLocus_locusEv`:
  the pullbacks of the classes in the localisation formula.
-/

open GromovWitten.TorusKnotBrane

noncomputable section

namespace GromovWitten.FixedMaps

variable {P Q g d h n : ℕ} {μ : Fin h → ℕ} (ε : ℝ) (hP : 0 < P) (hQ : 0 < Q) (hPQ : P.Coprime Q)
  (hμ : ∀ j, 0 < μ j) (hgd : 0 < d ∨ 2 < 2 * g + (h + n))

namespace NumberedGraph

variable (G : NumberedGraph g h n d)

/-- The **gluing map** of a numbered graph to the fixed maps with boundary: the curves at the
vertices are put together with the covers and the discs. -/
def glueLocus : C(G.Space, BorderedMap.fixedLocus P Q ε g n d μ) :=
  (joinFixedHomeomorph ε hP hQ hPQ hμ hgd : C(_, _)).comp ⟨G.glue, G.continuous_glue⟩

theorem pullback_glueLocus_closedPart (x : ComplexCohomology (FixedSpace g h n d)) :
    ComplexCohomology.pullback (G.glueLocus ε hP hQ hPQ hμ hgd)
      (ComplexCohomology.pullback (closedPart ε hP hQ hPQ hμ hgd) x) =
        ComplexCohomology.pullback ⟨G.glue, G.continuous_glue⟩ x :=
  (AlgebraicTopology.singularCohomologyRingMap_map ℂ _ _ _).trans
    (congrArg (ComplexCohomology.pullback · x) (ContinuousMap.ext fun y =>
      (joinFixedHomeomorph ε hP hQ hPQ hμ hgd).symm_apply_apply (G.glue y)))

/-- The pullback of the **virtual class** is that of the space of the closed parts. -/
theorem pullback_glueLocus_locusVirtualClass :
    ComplexCohomology.pullback (G.glueLocus ε hP hQ hPQ hμ hgd)
      (locusVirtualClass ε hP hQ hPQ hμ) = ComplexCohomology.pullback ⟨G.glue, G.continuous_glue⟩
        (FixedSpace.virtualClass (-(P + Q) * 1) (braneWeights P Q 1)) := by
  rw [locusVirtualClass, dif_pos hgd]
  exact G.pullback_glueLocus_closedPart ε hP hQ hPQ hμ hgd _

/-- The pullback of the Euler class of the **virtual normal bundle** is that of the space of the
closed parts, divided by the factors of the discs. -/
theorem pullback_glueLocus_locusNormalClass :
    ComplexCohomology.pullback (G.glueLocus ε hP hQ hPQ hμ hgd)
      (locusNormalClass ε hP hQ hPQ hμ) = (∏ j, discClass P Q (μ j) 1)⁻¹ •
        ComplexCohomology.pullback ⟨G.glue, G.continuous_glue⟩
          (FixedSpace.normalClass (fun j => 1 / μ j) (-(P + Q) * 1) (braneWeights P Q 1)) := by
  rw [locusNormalClass, dif_pos hgd, borderedNormalClass, map_smul,
    G.pullback_glueLocus_closedPart ε hP hQ hPQ hμ hgd]

/-- The pullback of the classes that come from `X` by the evaluation maps. -/
theorem pullback_glueLocus_locusEv (k : Fin n) (c : Fin 2 → ℂ) :
    ComplexCohomology.pullback (G.glueLocus ε hP hQ hPQ hμ hgd) (locusEv ε hP hQ hPQ hμ k c) =
      ComplexCohomology.pullback ⟨G.glue, G.continuous_glue⟩ (FixedSpace.ev k c) := by
  rw [locusEv, dif_pos hgd]
  exact G.pullback_glueLocus_closedPart ε hP hQ hPQ hμ hgd _

end NumberedGraph

/-- The first marked points of a map that is put together along a graph lie over `0`. -/
theorem AssembledMap.toFun_mark {a b e : ℕ} {Γ : FixedGraph g d h a b e} {m : Fin n → Fin a ⊕ Fin b}
    (A : AssembledMap Γ m) (j : Fin h) :
    A.map.toFun (A.map.curve.mark (j.castAdd n)) = (0 : ℂ) :=
  (A.isAssembly.toFun_mark _).trans (by simp [slotVertex, endPoint])

/-- The gluing map joins discs to the map that is put together from the curves. -/
theorem NumberedGraph.coe_glueLocus {G : NumberedGraph g h n d} (A : AssembledMap G.graph G.mark) :
    (G.glueLocus ε hP hQ hPQ hμ hgd fun v => .mk (A.part v) :
      BorderedMap.Moduli P Q ε g n d μ) = (join ε hP hQ hμ A.map A.toFun_mark).toModuli :=
  coe_joinFixed (hPQ := hPQ) (glueMap_mk G.exists_slot A.isAssembly).symm A.toFun_mark

include hPQ hgd in
/-- **Every fixed map with boundary** that has a closed part consists of a stable map that is put
together along a numbered graph, and of discs. -/
theorem exists_join_eq {u : BorderedMap P Q ε g n d μ}
    (hu : u.toModuli ∈ BorderedMap.fixedLocus P Q ε g n d μ) :
    ∃ (G : NumberedGraph g h n d) (A : AssembledMap G.graph G.mark),
      (join ε hP hQ hμ A.map A.toFun_mark).toModuli = u.toModuli := by
  obtain ⟨x, hx⟩ := (joinFixedHomeomorph ε hP hQ hPQ hμ hgd).surjective ⟨_, hu⟩
  obtain ⟨G, y, rfl⟩ := exists_glue_eq x
  obtain ⟨f, i, j, hA⟩ := exists_isAssembly (N := numPoints G.graph G.mark)
    (fun _ hv => (if_neg hv).symm) G.exists_slot fun v => (y v).out
  refine ⟨G, ⟨_, f, i, j, hA⟩, (G.coe_glueLocus ε hP hQ hPQ hμ hgd _).symm.trans
    (congrArg Subtype.val (Eq.trans ?_ hx))⟩
  exact congrArg (G.glueLocus ε hP hQ hPQ hμ hgd) (funext fun v => Quot.out_eq (y v))

/-- A class on the space of the fixed maps with boundary is determined by its pullbacks. -/
theorem ext_pullback_glueLocus {x y : ComplexCohomology (BorderedMap.fixedLocus P Q ε g n d μ)}
    (hxy : ∀ G : NumberedGraph g h n d,
      ComplexCohomology.pullback (G.glueLocus ε hP hQ hPQ hμ hgd) x =
        ComplexCohomology.pullback (G.glueLocus ε hP hQ hPQ hμ hgd) y) : x = y := by
  let F := joinFixedHomeomorph (μ := μ) ε hP hQ hPQ hμ hgd
  let f : C(FixedSpace g h n d, BorderedMap.fixedLocus P Q ε g n d μ) := F
  have h1 (x) : ComplexCohomology.pullback (closedPart ε hP hQ hPQ hμ hgd)
      (ComplexCohomology.pullback f x) = x :=
    (AlgebraicTopology.singularCohomologyRingMap_map ℂ _ _ _).trans
      ((congrArg (ComplexCohomology.pullback · x) (ContinuousMap.ext F.apply_symm_apply)).trans
        (AlgHom.congr_fun (AlgebraicTopology.singularCohomologyRingMap_id _) x))
  have h2 (G : NumberedGraph g h n d) (x) :=
    AlgebraicTopology.singularCohomologyRingMap_map ℂ f ⟨G.glue, G.continuous_glue⟩ x
  rw [← h1 x, ← h1 y]
  exact congrArg _ (FixedSpace.ext_pullback fun G => (h2 G x).trans ((hxy G).trans (h2 G y).symm))

end GromovWitten.FixedMaps
