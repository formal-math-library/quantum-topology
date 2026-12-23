/-
Jets of sections as vectors of the charts at the vertices of a graph.
-/
import Canon.Lemmas.GromovWitten.BehrendFantechi.ResidueDerivative
import Canon.Lemmas.GromovWitten.BehrendFantechi.SectionJets
import Canon.Lemmas.GromovWitten.BehrendFantechi.VertexJets
import Canon.Lemmas.GromovWitten.VirtualClass.ChartMap
import Canon.Lemmas.GromovWitten.VirtualClass.GraphValue

/-!
# Jets of sections in the charts of a graph

At every vertex of a numbered graph of fixed stable maps, the vectors of the chart are the sum of
the power series of sections and of the smoothings of the nodes at the vertex.  The derivative of
the residues depends only on the smoothings.

## Main definitions

* `GromovWitten.FixedMaps.VertexNode`: the nodes at a vertex that the torus smooths.
* `GromovWitten.FixedMaps.nodeLine`: the lines in which they are smoothed.

## Main results

* `GromovWitten.FixedMaps.exists_isJetSequence`
-/

open Filter Topology RiemannSurface StableMappingClass.Moduli GromovWitten.TorusKnotBrane
open scoped Nat

noncomputable section

namespace GromovWitten

/-- The chart with other labels of the covers and of the nodes. -/
theorem IsJetSequence.reindex {g n L L' r : ℕ} {ι κ κ' : Type} {w : ι → ℕ} {V : CurveBundle g n w}
    {μ k : Fin L → ℕ} {S : κ → CurveBundle g n fun _ : Unit => 1} {e : κ → ℕ} {A U}
    (h : IsJetSequence V μ k r S e A U) (hL : L' = L) (τ : κ' ≃ κ) {μ' k' : Fin L' → ℕ}
    {S' : κ' → CurveBundle g n fun _ : Unit => 1} {e' : κ' → ℕ} (hμ : ∀ i, μ (i.cast hL) = μ' i)
    (hk : ∀ i, k (i.cast hL) = k' i) (hS : ∀ j, S (τ j) = S' j) (he : ∀ j, e (τ j) = e' j) :
    ∃ A' U', IsJetSequence V μ' k' r S' e' A' U' ∧ ∀ C y j, HEq (U' C y j) (U C y (τ j)) := by
  subst hL
  obtain rfl : μ = μ' := funext hμ
  obtain rfl : k = k' := funext hk
  obtain rfl := funext hS
  obtain rfl := funext he
  refine ⟨A, fun C => .pi fun j => .proj (τ j) ∘ₗ U C,
    ⟨h.jet_congr, h.jet_eq_zero_iff, h.exists_jet_eq_iff.trans ?_, fun C u => ?_, h.jet_dilate,
      fun C t y j => h.smoothing_dilate C t y (τ j), h.jet_map,
      fun ψ hψ y j => h.smoothing_map ψ hψ y (τ j), h.tendsto_jet,
      fun H _ _ hy j => h.tendsto_smoothing H hy (τ j)⟩, fun _ _ _ => .rfl⟩
  · rw [funext_iff, funext_iff]
    exact τ.forall_congr_right.symm
  · obtain ⟨y, hy⟩ := h.surjective_smoothing C (Equiv.piCongrLeft (fun j => (S j).fibre C) τ u)
    exact ⟨y, funext fun j => (congrFun hy _).trans (Equiv.piCongrLeft_apply_apply ..)⟩

end GromovWitten

namespace GromovWitten.FixedMaps

variable {g d a b e : ℕ} (Γ : FixedGraph g d 0 a b e) (v : Fin a ⊕ Fin b)

/-- The **nodes at a vertex** that the torus smooths: those of a stable curve with the covers, or
the point in which two covers meet. -/
abbrev VertexNode : Type :=
  {_i : Fin (numPoints Γ ![] v) // ¬ IsPoint Γ ![] v} ⊕
    {_i : Unit // IsPoint Γ ![] v ∧ (coverEnds Γ ![] v).card = 2}

/-- The lines in which the nodes at a vertex are smoothed. -/
def nodeLine : VertexNode Γ v → CurveBundle (Γ.genus v) (numPoints Γ ![] v) fun _ : Unit => 1 :=
  Sum.elim (fun i => tangentBundle i.1) fun _ => .trivial _ _ _

/-- The weights with which the scalars smooth the nodes at a vertex. -/
def nodeExponent : VertexNode Γ v → ℕ :=
  Sum.elim (fun i => d ! / placeDegree Γ v i.1)
    fun _ => d ! / placeDegree Γ v 0 + d ! / placeDegree Γ v 1

/-- **The vectors of the chart at a vertex** are the sum of the power series of sections and of the
smoothings of the nodes.  At a vertex with a stable curve the nodes are smoothed by tangent vectors
at its marked points: the derivative of the residues is the sum of the values of the differentials
on those that belong to covers of degree one. -/
theorem exists_isJetSequence (hd : 0 < d) : ∃ A U, IsJetSequence (graphModel Γ hd v).bundle
    (fun i : Fin (slots Γ ![] v).length => placeDegree Γ v i) (fun i => d ! / placeDegree Γ v i)
    (freeOrder Γ v) (nodeLine Γ v) (nodeExponent Γ v) A U ∧
      ∃ (ρ : (graphModel Γ hd v).FibreResidue) (δ : ∀ C : StableNodalCurve _ _,
        (graphModel Γ hd v).bundle.fibre C →ₗ[ℂ] Module.Dual ℂ (regularOneForms C.node)),
          ρ.IsDerivative δ ∧ ∀ (h : ¬ IsPoint Γ ![] v) {C} {y} {u : Fin _ → ℂ},
            (∀ i, U C y (.inl ⟨i, h⟩) = u i) → ∀ θ, δ C y θ =
              ∑ i with placeDegree Γ v (i : Fin _) = 1, u i *
                coefficient (chartAt ℂ (C.mark i)) (C.mark i) θ.1 := by
  have hpos (i : ℕ) := placeDegree_pos (Γ := Γ) (v := v) i
  have hdvd (i : ℕ) := Nat.div_mul_cancel (placeDegree_dvd (v := v) (degree_dvd_factorial Γ) i)
  have hc : (coverEnds Γ ![] v).card = (slots Γ ![] v).length :=
    (Finset.card_eq_sum_ones _).trans ((sum_coverEnds fun _ _ => 1).trans (by simp))
  by_cases h : IsPoint Γ ![] v
  · have := length_slots_pos (Γ := Γ) (v := v) hd
    have hg : 2 * (Γ.genus v : ℕ) + (slots Γ ![] v).length ≤ 2 := h
    refine Exists.imp (fun _ => Exists.imp fun _ H => ⟨H,
      fibreResidueOfGenusZero (by omega) _, _, CurveBundle.FibreMap.isDerivative_zero _
        fun _ _ => rfl, fun h' => absurd h h'⟩) ?_
    by_cases h1 : (slots Γ ![] v).length = 1
    · have hr : freeOrder Γ v = 1 := if_pos ⟨h, h1⟩
      obtain ⟨_, _, _, hX⟩ := vertexModel_of_length_eq_one hd d.factorial_pos
        (degree_dvd_factorial Γ) (isMarkCoordinates_markCoordinates _ _ _) h h1
      have : IsEmpty (VertexNode Γ v) := ⟨Sum.rec (fun i => i.2 h) fun i => by have := i.2.2; omega⟩
      obtain ⟨A, U, H⟩ := exists_isJetSequence_cover (g := Γ.genus v) (n := numPoints Γ ![] v)
        (fun i => placeDegree Γ v i) (fun i => d ! / placeDegree Γ v i)
      rw [hr, graphModel, hX]
      obtain ⟨A, U, H, -⟩ := H.reindex h1 (Equiv.equivOfIsEmpty (VertexNode Γ v) _)
        (fun _ => rfl) (fun _ => rfl) isEmptyElim isEmptyElim
      exact ⟨A, U, H⟩
    · have h2 : (slots Γ ![] v).length = 2 := by omega
      have hr : freeOrder Γ v = 0 := if_neg fun h => h1 h.2
      obtain ⟨_, _, _, hX⟩ := vertexModel_of_length_eq_two hd d.factorial_pos
        (degree_dvd_factorial Γ) (isMarkCoordinates_markCoordinates _ _ _) h h2
      obtain ⟨A, U, H⟩ := exists_isJetSequence_nodeWeight (g := Γ.genus v)
        (n := numPoints Γ ![] v) (μ := fun i => placeDegree Γ v i)
        (k := fun i => d ! / placeDegree Γ v i) (fun i => hpos i) fun i => hdvd i
      have : IsEmpty {_i : Fin (numPoints Γ ![] v) // ¬ IsPoint Γ ![] v} := ⟨fun i => i.2 h⟩
      rw [hr, graphModel, hX]
      obtain ⟨A, U, H, -⟩ := H.reindex h2 ((Equiv.emptySum _ _).trans
          (Equiv.subtypeUnivEquiv fun _ => ⟨h, hc.trans h2⟩)) (S' := nodeLine Γ v)
        (e' := nodeExponent Γ v) (fun _ => rfl) (fun _ => rfl) (Sum.rec isEmptyElim fun _ => rfl)
        (Sum.rec isEmptyElim fun _ => rfl)
      exact ⟨A, U, H⟩
  · have hr : freeOrder Γ v = 0 := if_neg fun h' => h h'.1
    obtain ⟨hg, hN, hs, hn, hX⟩ := vertexModel_of_not_isPoint hd d.factorial_pos
      (degree_dvd_factorial Γ) (isMarkCoordinates_markCoordinates _ _ _) h
    obtain ⟨A, U, H, hU⟩ := exists_isJetSequence_polarBundle (g := Γ.genus v)
      (μ := fun i : Fin (numPoints Γ ![] v) => placeDegree Γ v i)
      (k := fun i => d ! / placeDegree Γ v i) (hn ▸ length_slots_pos hd) (fun i => hpos i)
      fun i => hdvd i
    have : IsEmpty {_i : Unit // IsPoint Γ ![] v ∧ (coverEnds Γ ![] v).card = 2} :=
      ⟨fun i => h i.2.1⟩
    rw [hr, graphModel, hX]
    obtain ⟨A, U', H, hU'⟩ := H.reindex hn ((Equiv.sumEmpty _ _).trans
        (Equiv.subtypeUnivEquiv fun _ => h)) (S' := nodeLine Γ v) (e' := nodeExponent Γ v)
      (fun _ => rfl) (fun _ => rfl) (Sum.rec (fun _ => rfl) isEmptyElim)
      (Sum.rec (fun _ => rfl) isEmptyElim)
    have hz := isMarkCoordinates_markCoordinates (Γ.genus v) (numPoints Γ ![] v) (d !)
    refine ⟨A, U', H, fibreResidueStable hg hz hN (fun i => hpos i) d.factorial_pos
      (fun i => hdvd i) hs, _, (isDerivative_polarDerivative hz hN (fun i => hpos i) _).onFst _,
        fun _ C y u hu θ => (polarDerivative_apply hz (fun i => hpos i) y.1 θ).trans ?_⟩
    have h1 i : (y.1 i).1 = u i :=
      (hU C y i).symm.trans ((eq_of_heq (hU' C y (.inl ⟨i, h⟩))).symm.trans (hu i))
    simp only [h1, Finset.sum_filter, ite_mul, zero_mul]

end GromovWitten.FixedMaps
