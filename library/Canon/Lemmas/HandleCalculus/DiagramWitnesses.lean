/-
Facts that separate trisection diagrams and their data from near misses.
-/
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.HandleCalculus.KirbyDiagram.BoundaryModel
import Canon.Lemmas.Manifold3.Heegaard
import Canon.Lemmas.Trisection.SphereDiagram
import Canon.Lemmas.Trisection.TorusDiagram

/-!
# Facts about trisection diagrams and their data

In genus zero all three numbers of summands vanish, so empty systems on the sphere are no diagram
with another number.  Two curves cross only where they meet, and on the torus every datum lists the
crossings from the base point on.

## Main results

* `HandleCalculus.DiagramWitnesses.k_eq_zero`: in genus zero all parameters are zero.
* `HandleCalculus.DiagramWitnesses.curveA_eq`: the order along a curve of the torus diagram.
-/

open Set Metric
open scoped Manifold ContDiff Real

noncomputable section

namespace HandleCalculus.DiagramWitnesses

open Trisection

/-- In genus zero every pair is a diagram of the 3-sphere only: all parameters vanish. -/
theorem k_eq_zero {S : Type*} [TopologicalSpace S] {k : ℕ} {α β : Fin 0 → Circle → S}
    (h : IsDiagramOfSums 0 k α β) : k = 0 := by
  obtain ⟨j, H₁, H₂, -, -, hd⟩ := h
  obtain ⟨e⟩ := hd.isHeegaardSplitting.nonempty_homeomorph_sphere
  by_contra hk
  obtain ⟨x, hx⟩ := Model.infinite_fundamentalGroup_frontier (Nat.pos_of_ne_zero hk)
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have : SimplyConnectedSpace (frontier (model k)) := e.toHomotopyEquiv.simplyConnectedSpace
  exact not_finite (FundamentalGroup (frontier (model k)) x)

/-- Curves do not cross at angles at which they are apart, although their velocities there form a
positive frame. -/
theorem not_isCrossing_apart (ε : ℤˣ) :
    ¬ IsCrossing TorusDiagram.diagram.surface.orientation (TorusDiagram.curves 0 0)
      (TorusDiagram.curves 1 0) π 0 ε := fun h => by
  have h' := ((TorusCurves.curves_eq_iff _ _ _ _ _ _).1.1 h.1).1
  have := congrArg (fun z : Circle => (z : ℂ).re) h'
  simp at this
  norm_num at this

/-- In every datum of the torus diagram the `α`-curve meets first the `β`-curve at its base point,
then the `κ`-curve, and meets each once. -/
theorem curveA_eq (D : Code 1) (h : IsCode TorusDiagram.diagram D) :
    ∃ x z, D.curveA (0 : Fin 1) = [Sum.inl x, Sum.inr z] := by
  obtain ⟨pA, pB, pC, hA, hB, hC, sA, -, -, hab, -, hca⟩ := h
  have hπ : π ∈ Ico 0 (2 * π) := ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
  have h0 : (0 : ℝ) ∈ Ico 0 (2 * π) := ⟨le_rfl, Real.two_pi_pos⟩
  have ha := fun u v (hu : u ∈ Ico 0 (2 * π)) (hv : v ∈ Ico 0 (2 * π)) =>
    TorusCurves.angle_eq_of_curves_eq TorusCurves.Shear.id (i := 0) (j := 0) hu hv
  obtain ⟨x, hx, -, hpx, -⟩ := hab.2 (0 : Fin 1) (0 : Fin 1) 0 h0 0 h0
    ((ha 0 0 h0 h0).1.2 ⟨rfl, rfl⟩)
  obtain ⟨z, -, hz, -, hpz⟩ := hca.2 (0 : Fin 1) (0 : Fin 1) π hπ π hπ
    ((ha π π hπ hπ).2.2.2 ⟨rfl, rfl⟩)
  refine ⟨x, z, ?_⟩
  have hne : (D.curveA (0 : Fin 1)).Pairwise fun a b => pA a ≠ pA b :=
    (sA (0 : Fin 1)).imp fun h => ne_of_lt h
  have hangle : ∀ w ∈ D.curveA (0 : Fin 1),
      (∀ a, w = Sum.inl a → pA w = 0) ∧ ∀ a, w = Sum.inr a → pA w = π := by
    refine fun w hw => ⟨?_, ?_⟩ <;> rintro a rfl
    · obtain ⟨l, hl, hb⟩ := List.mem_flatten.1 (D.curveB_once.2 (Sum.inl a))
      obtain ⟨l', rfl⟩ := (List.mem_ofFn' _ _).1 hl
      have he := (hab.1 (0 : Fin 1) l' a hw hb).1
      rw [Subsingleton.elim (α := Fin 1) l' 0] at he
      exact ((ha _ _ (hA _) (hB _)).1.1 he).1
    · obtain ⟨l, hl, hb⟩ := List.mem_flatten.1 (D.curveC_once.2 (Sum.inr a))
      obtain ⟨l', rfl⟩ := (List.mem_ofFn' _ _).1 hl
      have he := (hca.1 l' (0 : Fin 1) a hb hw).1
      rw [Subsingleton.elim (α := Fin 1) l' 0] at he
      exact ((ha _ _ (hC _) (hA _)).2.2.1 he).2
  have hmem : ∀ w, w ∈ D.curveA (0 : Fin 1) ↔ w ∈ [Sum.inl x, Sum.inr z] := fun w => by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨fun hw => ?_, ?_⟩
    · have key : ∀ v ∈ D.curveA (0 : Fin 1), pA v = pA w → v = w := fun v hv he => by
        by_contra hvw
        have : Std.Symm fun a b => pA a ≠ pA b := ⟨fun _ _ h => h.symm⟩
        exact List.Pairwise.forall (R := fun a b => pA a ≠ pA b) hne hv hw hvw he
      rcases w with a | a
      · exact Or.inl (key _ hx (by rw [hpx, (hangle _ hw).1 a rfl])).symm
      · exact Or.inr (key _ hz (by rw [hpz, (hangle _ hw).2 a rfl])).symm
    · rintro (rfl | rfl) <;> assumption
  have hs2 : [(Sum.inl x : Fin D.numAB ⊕ Fin D.numCA), Sum.inr z].Pairwise
      fun a b => pA a < pA b := by simp [hpx, hpz, Real.pi_pos]
  refine List.Perm.eq_of_pairwise (le := fun a b => pA a < pA b)
    (fun _ _ _ _ h h' => absurd h' h.not_gt) (sA (0 : Fin 1)) hs2
    ((List.perm_ext_iff_of_nodup ?_ ?_).2 hmem)
  · exact (sA (0 : Fin 1)).imp fun h e => h.ne (congrArg pA e)
  · exact hs2.imp fun h e => h.ne (congrArg pA e)

end HandleCalculus.DiagramWitnesses
