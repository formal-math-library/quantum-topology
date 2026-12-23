/-
Bordisms in four-manifolds with two lines which are nowhere perpendicular.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.LineCut

/-!
# Changes of the line of a bordism

A four-manifold with ends and a line is a bordism.  If the line is changed to another one which is
nowhere perpendicular to it and agrees with it on the ends, then the bordism does not change.

## Main results

* `FurtherProofs.InstantonKnot.IsLineSpace.exists_isLined`: the bordism.
* `FurtherProofs.InstantonKnot.Bordism.IsLined.exists_isIsomorphism_of_mul_ne_zero`: the bordisms
  of the two lines are isomorphic.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Function

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  NormedAddCommGroup.toAddCommGroup NormedShortcuts.continuousAdd
attribute [local instance 5000] NormedShortcuts.prod NormedShortcuts.pi NormedShortcuts.piLp
  NormedShortcuts.linear NormedShortcuts.real NormedShortcuts.complex NormedShortcuts.realComplex

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {M : Type} [TopologicalSpace M] [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) M]
  [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {P P' : M → Matrix (Fin 2) (Fin 2) ℂ} {ι κ : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice}

/-- **The bordism** of a four-manifold with ends and a line. -/
theorem IsLineSpace.exists_isLined [Finite ι] [Finite κ] [T2Space M] [SigmaCompactSpace M]
    {e : ∀ i, OpenPartialHomeomorph (ℝ × (N i).Space) M}
    {e' : ∀ k, OpenPartialHomeomorph (ℝ × (N' k).Space) M} (h : IsLineSpace T P e e') :
    ∃ (X : Bordism N N') (a : _) (S : _),
      X.IsLined T P univ (fun i => e i) (fun k => e' k) a S := by
  obtain ⟨T₁, F, S, hT, hF, hS⟩ := h.isLineField.exists_bundle T (K := Sum.elim N N')
    (c := Sum.rec e e') (Sum.rec h.isLineMark_incoming h.isLineMark_outgoing) (by
      rintro (i | i) (j | j) hij <;> exact h.disjoint hij)
  let X : Bordism N N' :=
    { Space := M
      frame := T₁
      bundle := F
      incoming := e
      outgoing := e'
      source_incoming := h.source_incoming
      source_outgoing := h.source_outgoing
      agreesAlong_incoming := fun i => (hS (.inl i)).1
      agreesAlong_outgoing := fun k => (hS (.inr k)).1
      isClosed_incoming := h.isClosed_incoming
      isClosed_outgoing := h.isClosed_outgoing
      disjoint := h.disjoint
      isCompact := h.isCompact
      exists_mem_target := h.exists_mem_target }
  exact ⟨X, .refl M, S, rfl, rfl, hT, hF, fun _ _ _ => rfl, fun _ _ _ => rfl,
    fun i p hp => (hS (.inl i)).2 p.1 (fun y => (h.source_incoming i).ge
      (show p.1 < 0 from hp.trans neg_one_lt_zero)) p.2,
    fun k p hp => (hS (.inr k)).2 p.1 (fun y => (h.source_outgoing k).ge
      (show 0 < p.1 from one_pos.trans hp)) p.2⟩

variable {X X' : Bordism N N'} {U : Set M} {e : ∀ i, ℝ × (N i).Space → M}
  {e' : ∀ k, ℝ × (N' k).Space → M} {a : OpenPartialHomeomorph X.Space M}
  {a' : OpenPartialHomeomorph X'.Space M} {R : X.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {R' : X'.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- **Bordisms of two lines** which are nowhere perpendicular and agree on the ends are
isomorphic. -/
theorem Bordism.IsLined.exists_isIsomorphism_of_mul_ne_zero (h : X.IsLined T P U e e' a R)
    (h' : X'.IsLined T P' U e e' a' R') (hP : ∀ z ∈ U, P z * P' z ≠ 0)
    (he : ∀ i p, p.1 < -1 → P' (e i p) = P (e i p))
    (he' : ∀ k p, 1 < p.1 → P' (e' k p) = P (e' k p)) :
    ∃ W, X.IsIsomorphism X' (a.trans a'.symm) W := by
  have hx (x : X.Space) : x ∈ a.source := h.source_eq ▸ mem_univ x
  have hx' (x : X'.Space) : x ∈ a'.source := h'.source_eq ▸ mem_univ x
  have hax (x : X.Space) : a x ∈ a'.target := by
    rw [h'.target_eq, ← h.target_eq]
    exact a.map_source (hx x)
  have haa (x : X.Space) : a' (a'.symm (a x)) = a x := a'.right_inv (hax x)
  have hj := h.isPositive.trans h'.isPositive.symm
  have hin (i : ι) (p : ℝ × (N i).Space) (hp : p.1 < -1) :
      a'.symm (a (X.incoming i p)) = X'.incoming i p := by
    rw [h.incoming i p hp, ← h'.incoming i p hp, a'.left_inv (hx' _)]
  have hout (k : κ) (p : ℝ × (N' k).Space) (hp : 1 < p.1) :
      a'.symm (a (X.outgoing k p)) = X'.outgoing k p := by
    rw [h.outgoing k p hp, ← h'.outgoing k p hp, a'.left_inv (hx' _)]
  have hone (x : X.Space) (hx : P' (a x) = P (a x)) :
      lineMap 1 (P' (a' (a'.symm (a x)))) (P (a x)) = .refl ℝ ℍ[ℝ] := by
    obtain ⟨s, hs⟩ := h.isLineBy.exists_projectsOnto x
    rw [haa, hx, hs.lineMap_one]
  have hU (x : X.Space) : P (a x) * 1 * P' (a' (a'.symm (a x))) ≠ 0 := by
    rw [mul_one, haa]
    exact hP _ (h.target_eq ▸ a.map_source (hx x))
  have hc := h.isLineBy.isCovered_lineMap h'.isLineBy (j := a.trans a'.symm) hj.contMDiffOn (A := 1)
    fun x _ => hU x
  refine ⟨fun x => (R x).symm.trans
    ((lineMap 1 (P' (a' (a'.symm (a x)))) (P (a x))).trans (R' (a'.symm (a x)))),
    eq_univ_of_forall fun x => ⟨hx x, hax x⟩, eq_univ_of_forall fun x => ⟨?_, ?_⟩, hj,
    fun x p q => h.isLineBy.lineMap_trans_mul h'.isLineBy (j := a.trans a'.symm) x p q, hc,
    fun i => ⟨1, fun p hp => ⟨hin i p hp, ?_⟩⟩, fun k => ⟨1, fun p hp => ⟨hout k p hp, ?_⟩⟩⟩
  · exact hx' x
  · show a' x ∈ a.target
    rw [h.target_eq, ← h'.target_eq]
    exact a'.map_source (hx' x)
  · have h1 : (fun y => P' (e i (p.1, y))) = fun y => P (e i (p.1, y)) :=
      funext fun y => he i (p.1, y) hp
    rw [hone _ (by rw [h.incoming i p hp, he i p hp]), hin i p hp, h.turn_incoming i p hp,
      h'.turn_incoming i p hp, h1, LinearIsometryEquiv.refl_trans,
      LinearIsometryEquiv.symm_trans_self]
  · have h1 : (fun y => P' (e' k (p.1, y))) = fun y => P (e' k (p.1, y)) :=
      funext fun y => he' k (p.1, y) hp
    rw [hone _ (by rw [h.outgoing k p hp, he' k p hp]), hout k p hp, h.turn_outgoing k p hp,
      h'.turn_outgoing k p hp, h1, LinearIsometryEquiv.refl_trans,
      LinearIsometryEquiv.symm_trans_self]

end FurtherProofs.InstantonKnot
