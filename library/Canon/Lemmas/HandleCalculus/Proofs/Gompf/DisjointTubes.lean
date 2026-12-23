/-
Thin disjoint tubes about the simplices of one dimension.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.Skeleton

/-!
# Disjoint tubes about the simplices of one dimension

The points for which the barycentric coordinates of a simplex are larger than all others form an
open set that contains the interior of the simplex, and these open sets are disjoint for different
simplices of the same dimension.  So the simplices have disjoint tubes, which are as thin as one
likes.

## Main result

* `HandleCalculus.Gompf.exists_simplexTubes`
-/

open Set Function Filter Topology Metric
open HandleCalculus.Wall (ClosedFour squash squash_zero norm_squash_lt squash_eq_zero_iff)
open EulerVect (coords carrier mem_carrier continuous_coords mem_simplex_iff_carrier_subset
  mem_carrier_iff_pos)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

variable {N : ClosedFour} {T : TriangulationB N.carrier} {k l : ℕ}

/-- **Thin disjoint tubes.**  Let `U` be a neighbourhood of the simplices of dimension less than
`k`, and `W` one of the diagonal.  The simplices of dimension `k` have disjoint tubes about the
parts outside `U`, with normal planes so small that any two of their points are close. -/
theorem exists_simplexTubes (hT : T.IsOfClass (𝓡∂ 4) ∞) (hkl : k + l = 4) {U : Set N.carrier}
    (hU : IsOpen U) (hsU : skeleton T k ⊆ U) {W : Set (N.carrier × N.carrier)} (hW : IsOpen W)
    (hWd : ∀ q, (q, q) ∈ W) :
    ∃ φ : T.Simplex k → CellModel k l → N.carrier, (∀ s, IsSimplexTube s (φ s)) ∧
      (Pairwise fun s t => Disjoint (range (φ s)) (range (φ t))) ∧
      (∀ s, T.simplex s.1 ⊆ U ∪ φ s '' {p | ‖p.1‖ < 1 ∧ p.2 = 0}) ∧
      (∀ s, φ s '' {p | 1 ≤ ‖p.1‖ ∧ p.2 = 0} ⊆ U) ∧
      ∀ s x v v', (φ s (x, v), φ s (x, v')) ∈ W := by
  let V (s : Finset (Fin T.numVertices)) : Set N.carrier :=
    {x | ∀ i ∈ s, ∀ j, j ∉ s → coords T x j < coords T x i}
  have hV : ∀ s, IsOpen (V s) := fun s => by
    have hc := continuous_coords (T := T)
    simp only [V, ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ =>
      isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
        isOpen_lt (by fun_prop) (by fun_prop)
  have key : ∀ s : T.Simplex k, ∃ φ : CellModel k l → N.carrier, IsSimplexTube s φ ∧
      range φ ⊆ V s.1 ∧ T.simplex s.1 ⊆ U ∪ φ '' {p | ‖p.1‖ < 1 ∧ p.2 = 0} ∧
      φ '' {p | 1 ≤ ‖p.1‖ ∧ p.2 = 0} ⊆ U ∧ ∀ x v v', (φ (x, v), φ (x, v')) ∈ W := fun s => by
    obtain ⟨φ, h1, h2, h3, h4, h5⟩ := exists_isCellTube_simplex hT s hkl hU fun x hx =>
      hsU (Nat.lt_succ_iff.1 ((Finset.card_lt_card hx).trans_eq s.2.2))
    have hφ := h1.isLocalDiffeomorph.contMDiff.continuous
    have h6 : ∀ x, φ (x, 0) ∈ V s.1 := fun x i hi j hj => by
      have h7 := mem_simplex_iff_carrier_subset.1 ((h3 (x, 0)).2 rfl)
      have h8 : coords T (φ (x, 0)) j = 0 := by
        by_contra h
        exact hj (h7 (mem_carrier.2 h))
      rw [h8]
      exact mem_carrier_iff_pos.1 (h2 _ hi)
    obtain ⟨ε, hε, hεW⟩ : ∃ ε > 0, ∀ v v', ‖v‖ < ε → ‖v'‖ < ε → ∀ x, ‖x‖ ≤ 2 →
        φ (x, v) ∈ V s.1 ∧ (φ (x, v), φ (x, v')) ∈ W := by
      let P (z : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin l))
        (x : EuclideanSpace ℝ (Fin k)) : Prop := φ (x, z.1) ∈ V s.1 ∧ (φ (x, z.1), φ (x, z.2)) ∈ W
      have hP : IsOpen {z : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin l)) ×
          EuclideanSpace ℝ (Fin k) | P z.1 z.2} :=
        ((hV s.1).preimage (by fun_prop)).inter (hW.preimage (by fun_prop))
      have h7 : ∀ᶠ z in 𝓝 0, ∀ x ∈ closedBall 0 2, P z x :=
        (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun x _ =>
          hP.mem_nhds (x := (0, x)) ⟨h6 x, hWd _⟩
      obtain ⟨ε, hε, h8⟩ := Metric.eventually_nhds_iff.1 h7
      refine ⟨ε, hε, fun v v' hv hv' x hx => h8 (y := (v, v')) ?_ x (mem_closedBall_zero_iff.2 hx)⟩
      rw [dist_zero_right]
      exact max_lt hv hv'
    have h7 : ∀ x : EuclideanSpace ℝ (Fin k), ‖squash 2 x‖ ≤ 2 := fun x =>
      (norm_squash_lt two_pos x).le
    have h8 : ∀ x : EuclideanSpace ℝ (Fin k), 1 ≤ ‖x‖ → 1 ≤ ‖squash 2 x‖ := fun x hx => by
      simpa using div_le_norm_squash two_pos two_pos (x := x) (by nlinarith)
    refine ⟨φ ∘ Prod.map (squash 2) (squash ε), ⟨h1.thin two_pos hε, fun p => h2 _, fun p =>
      (h3 _).trans (squash_eq_zero_iff hε)⟩, ?_, ?_, ?_, fun x v v' => ?_⟩
    · rintro _ ⟨p, rfl⟩
      exact (hεW _ 0 (norm_squash_lt hε p.2) (by simpa) _ (h7 p.1)).1
    · refine fun q hq => (h4 hq).imp_right ?_
      rintro ⟨⟨x, v⟩, ⟨hx, hv⟩, rfl⟩
      obtain rfl : v = 0 := hv
      have hx' : ‖x‖ < 1 := hx
      obtain ⟨y, rfl⟩ := exists_squash_eq two_pos (hx'.trans one_lt_two)
      exact ⟨(y, 0), ⟨lt_of_not_ge fun h => (h8 y h).not_gt hx', rfl⟩, by simp [squash_zero]⟩
    · rintro _ ⟨⟨x, v⟩, ⟨hx, hv⟩, rfl⟩
      obtain rfl : v = 0 := hv
      exact h5 ⟨(squash 2 x, 0), ⟨h8 x hx, rfl⟩, by simp [squash_zero]⟩
    · exact (hεW _ _ (norm_squash_lt hε v) (norm_squash_lt hε v') _ (h7 x)).2
  choose φ h1 h2 h3 h4 h5 using key
  refine ⟨φ, h1, fun s t hst => disjoint_left.2 fun x hs ht => ?_, h3, h4, h5⟩
  have hc : s.1.card = t.1.card := s.2.2.trans t.2.2.symm
  obtain ⟨i, hi, hit⟩ := Finset.not_subset.1 fun h => hst
    (Subtype.ext (Finset.eq_of_subset_of_card_le h hc.ge))
  obtain ⟨j, hj, hjs⟩ := Finset.not_subset.1 fun h => hst
    (Subtype.ext (Finset.eq_of_subset_of_card_le h hc.le).symm)
  exact (h2 s hs i hi j hjs).asymm (h2 t ht j hj i hit)

end HandleCalculus.Gompf
