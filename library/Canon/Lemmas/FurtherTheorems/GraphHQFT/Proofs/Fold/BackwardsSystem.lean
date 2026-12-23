/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.RepsSum
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Layering.Classes

/-!
# Systems of tetrahedra read backwards

In a system all tetrahedra may be read with their vertices in the opposite order.  This is an even
permutation, so the signs stay.

## Main definitions

* `DefectTQFT.TetraSystem.backwards`: the system read backwards.

## Main results

* `FurtherTheorems.GraphHQFT.isGlued_backwards`: it is glued.
-/

open Set Function DefectTQFT DefectTQFT.TetraSystem DefectTQFT.SurgeryHQFT FieldTheoryResults.RimSystem
open StateSum (TetWeights assignSum assignSum_congr assignSum_congr_col)

universe w'

noncomputable section

namespace FurtherTheorems.GraphHQFT

section Simplex

variable {n : ℕ}

/-- A coordinate of a point of a simplex read backwards. -/
theorem map_rev_apply (y : stdSimplex ℝ (Fin n)) (i : Fin n) :
    stdSimplex.map Fin.rev y i = y i.rev := by
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_eq_single i.rev] <;>
    simp +contextual [Fin.rev_eq_iff]

/-- Reading backwards twice changes nothing. -/
@[simp]
theorem map_rev_map_rev (y : stdSimplex ℝ (Fin n)) :
    stdSimplex.map Fin.rev (stdSimplex.map Fin.rev y) = y :=
  stdSimplex.ext (funext fun i => by rw [map_rev_apply, map_rev_apply, Fin.rev_rev])

/-- A face read backwards. -/
theorem map_rev_succAbove (j : Fin (n + 1)) (q : stdSimplex ℝ (Fin n)) :
    stdSimplex.map Fin.rev (stdSimplex.map j.succAbove q) =
      stdSimplex.map j.rev.succAbove (stdSimplex.map Fin.rev q) := by
  rw [stdSimplex.map_comp_apply, stdSimplex.map_comp_apply]
  exact congrArg (fun f => stdSimplex.map f q) (funext fun i => Fin.rev_succAbove j i)

/-- The barycentre read backwards. -/
theorem map_rev_barycenter [NeZero n] :
    stdSimplex.map Fin.rev (stdSimplex.barycenter : stdSimplex ℝ (Fin n)) =
      stdSimplex.barycenter := stdSimplex.ext (funext fun i => by
  rw [map_rev_apply]
  show (stdSimplex.barycenter : stdSimplex ℝ (Fin n)).1 _ =
    (stdSimplex.barycenter : stdSimplex ℝ (Fin n)).1 _
  simp [stdSimplex.barycenter_apply])

end Simplex

variable {W : Type} [TopologicalSpace W] {B : Set W}

/-- **A system read backwards**: all tetrahedra with their vertices in the opposite order. -/
abbrev _root_.DefectTQFT.TetraSystem.backwards (T : TetraSystem W B) : TetraSystem W B where
  card := T.card
  cell t := (T.cell t).comp ⟨stdSimplex.map Fin.rev, stdSimplex.continuous_map _⟩
  positive := T.positive
  mate a := (T.mate (a.1, a.2.rev)).map fun b => (b.1, b.2.rev)
  mate_symm a b h := by
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 h
    simp [T.mate_symm _ _ hc]
  mate_ne a h := by
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 h
    exact T.mate_ne c (by simpa using hc)
  cell_face a b h q := by
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 h
    have e := T.cell_face _ _ hc (stdSimplex.map Fin.rev q)
    show T.cell _ (stdSimplex.map Fin.rev _) = T.cell _ (stdSimplex.map Fin.rev _)
    rw [map_rev_succAbove, map_rev_succAbove, Fin.rev_rev]
    exact e
  direction a b h := by
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 h
    have hu : ∀ j : Fin 4, DualModel.isUpper j.rev = !DualModel.isUpper j := by decide
    have e := T.direction _ _ hc
    simp only [hu] at e ⊢
    revert e
    cases T.positive a.1 <;> cases T.positive c.1 <;> cases DualModel.isUpper a.2 <;>
      cases DualModel.isUpper c.2 <;> decide
  cell_injective t t' y y' hy h := by
    have hy' : (Finset.univ.filter fun i => stdSimplex.map Fin.rev y i = 0).card ≤ 1 := by
      refine le_trans (Finset.card_le_card_of_injOn Fin.rev (fun i hi => ?_)
        Fin.rev_injective.injOn) hy
      simpa [map_rev_apply] using hi
    have h' : T.cell t (stdSimplex.map Fin.rev y) = T.cell t' (stdSimplex.map Fin.rev y') := h
    rcases T.cell_injective t t' _ _ hy' h' with ⟨ht, e⟩ | ⟨j, j', hm, hj, hj', e⟩
    · exact Or.inl ⟨ht, by simpa using congrArg (stdSimplex.map Fin.rev) e⟩
    · rw [map_rev_apply] at hj hj'
      refine Or.inr ⟨j.rev, j'.rev, by simp [hm], hj, hj', fun i => ?_⟩
      have := e i.rev
      rwa [map_rev_apply, map_rev_apply, Fin.rev_succAbove, Fin.rev_succAbove, Fin.rev_rev] at this
  cell_surjective x := by
    obtain ⟨t, y, rfl⟩ := T.cell_surjective x
    exact ⟨t, stdSimplex.map Fin.rev y, congrArg (T.cell t) (map_rev_map_rev y)⟩
  mem_boundary t y hy := by
    have hy' : (Finset.univ.filter fun i => stdSimplex.map Fin.rev y i = 0).card ≤ 1 := by
      refine le_trans (Finset.card_le_card_of_injOn Fin.rev (fun i hi => ?_)
        Fin.rev_injective.injOn) hy
      simpa [map_rev_apply] using hi
    refine (T.mem_boundary t _ hy').trans ⟨fun ⟨j, hj, hm⟩ => ⟨j.rev, ?_, ?_⟩,
      fun ⟨j, hj, hm⟩ => ⟨j.rev, ?_, ?_⟩⟩
    · rwa [map_rev_apply] at hj
    · simpa using hm
    · rwa [map_rev_apply, Fin.rev_rev]
    · simpa using hm

variable (T : TetraSystem W B)

/-- A system read backwards is glued. -/
theorem isGlued_backwards (hT : T.IsGlued) : T.backwards.IsGlued := by
  have key : ∀ z z', Relation.EqvGen T.Glue z z' → Relation.EqvGen T.backwards.Glue
      (z.1, stdSimplex.map Fin.rev z.2) (z'.1, stdSimplex.map Fin.rev z'.2) := by
    intro z z' h
    induction h with
    | rel z z' h =>
      obtain ⟨j, j', q, hm, hz, hz'⟩ := h
      refine .rel _ _ ⟨j.rev, j'.rev, stdSimplex.map Fin.rev q, ?_, ?_, ?_⟩
      · simp [TetraSystem.backwards, hm]
      · exact (congrArg _ hz).trans (map_rev_succAbove j q)
      · exact (congrArg _ hz').trans (map_rev_succAbove j' q)
    | refl z => exact .refl _
    | symm z z' _ ih => exact ih.symm
    | trans z z' z'' _ _ ih ih' => exact ih.trans _ _ _ ih'
  intro x x' h
  have := key _ _ (hT (x.1, stdSimplex.map Fin.rev x.2) (x'.1, stdSimplex.map Fin.rev x'.2) h)
  simpa using this

/-- The middle of an edge read backwards. -/
theorem edgeCentre_backwards (t : Fin T.card) (a b : Fin 4) :
    T.backwards.edgeCentre t a b = T.edgeCentre t b.rev a.rev := by
  refine congrArg (T.cell t) ((map_edgeMiddle Fin.rev a b).trans (edgeMiddle_comm _ _))

/-- The middle of a face read backwards. -/
theorem faceCentre_backwards (t : Fin T.card) (j : Fin 4) :
    T.backwards.faceCentre t j = T.faceCentre t j.rev := by
  refine congrArg (T.cell t) ((map_rev_succAbove j _).trans ?_)
  rw [map_rev_barycenter]
  rfl

/-- A system read backwards has the same middles of edges. -/
@[simp]
theorem edgeCentres_backwards : T.backwards.edgeCentres = T.edgeCentres := by
  ext p
  rw [mem_edgeCentres, mem_edgeCentres]
  refine ⟨fun ⟨t, a, b, h, e⟩ => ⟨t, b.rev, a.rev, Fin.rev_lt_rev.2 h, ?_⟩,
    fun ⟨t, a, b, h, e⟩ => ⟨t, b.rev, a.rev, Fin.rev_lt_rev.2 h, ?_⟩⟩
  · rw [← e, edgeCentre_backwards]
  · rw [← e, edgeCentre_backwards, Fin.rev_rev, Fin.rev_rev]

/-- A system read backwards has the same middles of faces. -/
@[simp]
theorem faceCentres_backwards : T.backwards.faceCentres = T.faceCentres := by
  ext p
  rw [mem_faceCentres, mem_faceCentres]
  refine ⟨fun ⟨t, j, e⟩ => ⟨t, j.rev, ?_⟩, fun ⟨t, j, e⟩ => ⟨t, j.rev, ?_⟩⟩
  · rw [← e, faceCentre_backwards]
  · rw [← e, faceCentre_backwards, Fin.rev_rev]

/-- A system read backwards has the same vertices. -/
@[simp]
theorem vertexPoints_backwards : T.backwards.vertexPoints = T.vertexPoints := by
  have h : ∀ t i, T.backwards.cell t (stdSimplex.vertex i) = T.cell t (stdSimplex.vertex i.rev) :=
    fun t i => congrArg (T.cell t) (stdSimplex.map_vertex _ _)
  ext p
  rw [mem_vertexPoints, mem_vertexPoints]
  refine ⟨fun ⟨t, i, e⟩ => ⟨t, i.rev, ?_⟩, fun ⟨t, i, e⟩ => ⟨t, i.rev, ?_⟩⟩
  · rw [← e, h]
  · rw [← e, h, Fin.rev_rev]

section Sum

variable {G : Type w'} [Group G] (ρ : PathDegree W G) {T}

/-- The degree of an edge read backwards is the inverse one. -/
theorem colourDeg_backwards (hT : T.IsGlued) {p : W} (hp : p ∈ T.edgeCentres) :
    colourDeg ρ T p = (colourDeg ρ T.backwards p)⁻¹ := by
  obtain ⟨t, a, b, hab, rfl⟩ := T.mem_edgeCentres.1 hp
  have h := colourDeg_edgeCentre ρ T.backwards (isGlued_backwards T hT) (t := t)
    (Fin.rev_lt_rev.2 hab)
  rw [edgeCentre_backwards, Fin.rev_rev, Fin.rev_rev] at h
  rw [h, colourDeg_edgeCentre ρ T hT hab]
  have e : ρ.deg (T.backwards.edge t a.rev b.rev) = ρ.deg (T.edge t a b) :=
    ρ.deg_eq_of_apply_eq _ _ fun s => congrArg (T.cell t) ((map_edgeCurve Fin.rev _ _ s).trans (by
      rw [Fin.rev_rev, Fin.rev_rev]))
  rw [e]
  exact eq_inv_of_mul_eq_one_left (by rw [← ρ.deg_edge_trans, ρ.deg_edge_self])

variable {k : Type*} {J J' I₀ : Type*} {gp gn : TetWeights k J I₀}
  {gp' gn' : TetWeights k J' I₀} {st : J → J → J → Finset I₀} {st' : J' → J' → J' → Finset I₀}
  {ℓ : J' ≃ J}

/-- The states of a face read backwards. -/
theorem stateSet_backwards (hst : ∀ a b c, st (ℓ a) (ℓ b) (ℓ c) = st' c b a) (χ : W → J') {x : W}
    (hx : x ∈ T.faceCentres) :
    stateSet T st (ℓ ∘ χ) x = stateSet T.backwards st' χ x := by
  obtain ⟨t, j, rfl⟩ := T.mem_faceCentres.1 hx
  have h : T.faceCentre t j = T.backwards.faceCentre t j.rev := by
    rw [faceCentre_backwards, Fin.rev_rev]
  rw [stateSet_faceCentre, h, stateSet_faceCentre]
  simp only [edgeCentre_backwards, Fin.rev_succAbove, Fin.rev_rev]
  exact hst _ _ _

/-- The weight of a tetrahedron read backwards. -/
theorem cellWeight_backwards
    (hgp : ∀ a b c d e f i₀ i₁ i₂ i₃, gp (ℓ d) (ℓ e) (ℓ c) (ℓ a) (ℓ b) (ℓ f) i₃ i₂ i₁ i₀ =
      gp' a b c d e f i₀ i₁ i₂ i₃)
    (hgn : ∀ a b c d e f i₀ i₁ i₂ i₃, gn (ℓ d) (ℓ e) (ℓ c) (ℓ a) (ℓ b) (ℓ f) i₃ i₂ i₁ i₀ =
      gn' a b c d e f i₀ i₁ i₂ i₃) (t : Fin T.card) (χ : W → J') (s : W → I₀) :
    cellWeight T gp gn t (ℓ ∘ χ) s = cellWeight T.backwards gp' gn' t χ s := by
  unfold cellWeight
  simp only [edgeCentre_backwards, faceCentre_backwards]
  cases T.positive t
  · exact hgn _ _ _ _ _ _ _ _ _ _
  · exact hgp _ _ _ _ _ _ _ _ _ _

/-- **The state sum of a system read backwards**, with labels `ℓ` of the inverse degrees. -/
theorem systemSumWith_backwards [Field k] [Nonempty J] [Nonempty J'] [Nonempty I₀] (hT : T.IsGlued)
    {col : G → Finset J} {col' : G → Finset J'} {d : J → k} {d' : J' → k}
    (hcol : ∀ g, col g⁻¹ = (col' g).map ℓ.toEmbedding) (hd : ∀ j, d (ℓ j) = d' j)
    (hst : ∀ a b c, st (ℓ a) (ℓ b) (ℓ c) = st' c b a)
    (hgp : ∀ a b c d e f i₀ i₁ i₂ i₃, gp (ℓ d) (ℓ e) (ℓ c) (ℓ a) (ℓ b) (ℓ f) i₃ i₂ i₁ i₀ =
      gp' a b c d e f i₀ i₁ i₂ i₃)
    (hgn : ∀ a b c d e f i₀ i₁ i₂ i₃, gn (ℓ d) (ℓ e) (ℓ c) (ℓ a) (ℓ b) (ℓ f) i₃ i₂ i₁ i₀ =
      gn' a b c d e f i₀ i₁ i₂ i₃) (c : k) {Φ : (W → J) → (W → I₀) → k}
    (hΦ : ∀ ⦃χ χ' s s'⦄, EqOn χ χ' ↑T.edgeCentres → EqOn s s' ↑T.faceCentres → Φ χ s = Φ χ' s') :
    systemSumWith ρ T.backwards gp' gn' col' st' d' c (fun χ s => Φ (ℓ ∘ χ) s) =
      systemSumWith ρ T gp gn col st d c Φ := by
  unfold systemSumWith
  rw [vertexPoints_backwards, edgeCentres_backwards, faceCentres_backwards]
  refine congrArg (_ * ·) (Eq.symm ?_)
  refine (assignSum_congr_of_eqOn (A := T.edgeCentres)
    (b' := fun _ => ℓ (Classical.arbitrary J')) (fun χ χ' he => ?_)
    fun x hx hx' => absurd hx hx').trans ?_
  · refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun p hp => congrArg d (he hp)) ?_
    exact (assignSum_congr_col (fun x hx => stateSet_congr_edgeCentres _ he hx) _ _).trans
      (assignSum_congr fun s _ _ => congrArg₂ (· * ·) (hΦ he fun _ _ => rfl)
        (prod_cellWeight_congr_centres gp gn he fun _ _ => rfl))
  refine (assignSum_map_values ℓ.toEmbedding (fun p hp => ?_) (fun _ => Classical.arbitrary _)
    _).trans (assignSum_congr fun χ _ _ => ?_)
  · rw [colourDeg_backwards ρ hT hp, hcol]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun p _ => hd _) ?_
  refine (assignSum_congr_col (fun x hx => stateSet_backwards hst χ hx) _ _).trans
    (assignSum_congr fun s _ _ => congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun t _ => ?_))
  exact cellWeight_backwards hgp hgn t χ s

end Sum

end FurtherTheorems.GraphHQFT

end
