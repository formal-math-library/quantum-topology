/-
Propagation of vacua commutes with covariant constancy.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Connection.Forms
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Connection.Propagation
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Connection.Speed
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SecondKind.Extension
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Union.PathPoints
import Canon.Lemmas.FurtherProofs.LevelVacua.FlatSections
import Canon.Lemmas.FurtherProofs.LevelVacua.Propagation.Blocks

/-!
# Propagation along paths

A motion of a path of pointed curves is one of a path of extensions, with the same expansions at
the old points and power series at the new ones.  These kill the highest vectors of weight zero,
as Sugawara's operators of index at least `-1` do, and have no residues against the series of the
projective connection, so a covariantly constant family for more points propagates to one for
fewer.

## Main results

* `LevelVacua.fieldOperator_highestVector_eq_zero`: new points do not count.
* `LevelVacua.IsHorizontal.of_isPropagation`: propagation.
-/

open Set Filter Function Topology BordismB CFT LieAlgebra FarTopology.ConformalBlocks
open ModularFunctor
open scoped Manifold ContDiff TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace LevelVacua

variable {D : LevelData} {S : MarkedSurface} {m m' : ℕ}

/-- A field without pole kills the highest vector of weight zero. -/
theorem fieldOperator_highestVector_eq_zero {w : D.Label} (hw : w.1 = 0) {ℓ : LaurentSeries ℂ}
    (hℓ : ∀ k < 0, ℓ.coeff k = 0) : fieldOperator D w ℓ (D.highestVector w) = 0 := by
  rw [fieldOperator, LinearMap.neg_apply, LaurentSeries.seriesOperator_apply_eq_zero _ (N := -2)
    (fun n hn => ?_) (fun n hn => ?_), neg_zero]
  · refine Currents.sugawara_apply_eq_zero_of_nonneg_modes _ _ _ _ _ (fun p hp x => ?_) (by omega)
    exact op_highestVector_eq_zero hw _
      (fun i hi => HahnSeries.coeff_single_of_ne (by omega)) x
  · have h := HahnSeries.coeff_single_mul_add (r := (1 : ℂ)) (b := (-1 : ℤ)) (a := n + 1) (x := ℓ)
    rw [add_neg_cancel_right, one_mul] at h
    rw [h, hℓ (n + 1) (by omega)]

/-- On a tensor with highest vectors at the new points, a form which propagates takes the value of
the form for fewer points. -/
theorem IsPropagation.apply_tprod_extend {l : S.points → D.Label} {j : Fin m ↪ Fin m'}
    {Φ : Module.Dual ℂ (StateSpace D l m)} {Φ' : Module.Dual ℂ (StateSpace D l m')}
    (h : IsPropagation D j l Φ Φ') {u : ∀ i : PointIndex S m, D.module (pointWeight D l i)}
    {u' : ∀ i : PointIndex S m', D.module (pointWeight D l i)}
    (hl : ∀ p, u' (Sum.inl p) = u (Sum.inl p)) (hj : ∀ k, u' (Sum.inr (j k)) = u (Sum.inr k))
    (hnew : ∀ k ∉ range j, u' (Sum.inr k) = D.highestVector LabelSet.one)
    (ℓ : PointIndex S m → LaurentSeries ℂ) (ℓ' : PointIndex S m' → LaurentSeries ℂ)
    (hℓ : ∀ i, ℓ' (i.map id j) = ℓ i) (hℓ0 : ∀ k ∉ range j, ∀ n < 0, (ℓ' (Sum.inr k)).coeff n = 0) :
    Φ' (motionOperator D l ℓ' (PiTensorProduct.tprod ℂ u')) =
      Φ (motionOperator D l ℓ (PiTensorProduct.tprod ℂ u)) := by
  classical
  let := Classical.decEq (PointIndex S m)
  let := Classical.decEq (PointIndex S m')
  simp only [motionOperator, Fintype.sum_sum_type, LinearMap.add_apply, LinearMap.sum_apply,
    map_add, map_sum, PiTensorProduct.map_tprod]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun p _ => h _ _ (fun p' => ?_) (fun k => ?_)
    fun k hk => ?_) ?_
  · rcases eq_or_ne p' p with rfl | hp
    · simp only [Function.update_self]
      rw [hl p', ← hℓ (Sum.inl p')]
      rfl
    · rw [Function.update_of_ne (by simp [hp]), Function.update_of_ne (by simp [hp])]
      exact hl p'
  · rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp)]
    exact hj k
  · rw [Function.update_of_ne (by simp)]
    exact hnew k hk
  · rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map j)), Finset.sum_map]
    · refine Finset.sum_congr rfl fun k₀ _ => h _ _ (fun p => ?_) (fun k => ?_) fun k hk => ?_
      · rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp)]
        exact hl p
      · rcases eq_or_ne k k₀ with rfl | hk
        · simp only [Function.update_self]
          rw [hj k, ← hℓ (Sum.inr k)]
          rfl
        · rw [Function.update_of_ne (by simp [hk]), Function.update_of_ne (by simp [hk])]
          exact hj k
      · rw [Function.update_of_ne
          (by simp only [ne_eq, Sum.inr.injEq]; exact fun e => hk ⟨k₀, e.symm⟩)]
        exact hnew k hk
    · intro k _ hk
      have hk' : k ∉ range j := fun ⟨i, hi⟩ =>
        hk (Finset.mem_map.2 ⟨i, Finset.mem_univ i, hi⟩)
      refine (congrArg Φ' ((PiTensorProduct.tprod ℂ).map_coord_zero (Sum.inr k) ?_)).trans
        (map_zero Φ')
      simp only [Function.update_self]
      rw [hnew k hk']
      exact fieldOperator_highestVector_eq_zero rfl (hℓ0 k hk')

/-- **Propagation along paths.**  If a family for more points is covariantly constant along a
path of extensions and each of its forms propagates to that of a family for fewer points, the
latter is covariantly constant along the path of the curves with fewer points. -/
theorem IsHorizontal.of_isPropagation {j : Fin m ↪ Fin m'} {c : ℝ → PointedCurve S m}
    {c' : ℝ → PointedCurve S m'} (hc : PointedCurve.IsSmoothPath c)
    (hc' : PointedCurve.IsSmoothPath c') (hext : ∀ t, IsExtension j (c t) (c' t))
    (hex : ∀ t, ∀ k ∉ range j, ∃ s,
      letI := (c' t).complexStructure.chartedSpace
      IsProjectiveConnectionSeries S.surface S.lagrangian ((c' t).point (Sum.inr k))
        ((c' t).insertion.coord (Sum.inr k)) s)
    {l : S.points → D.Label} {Φ : ℝ → Module.Dual ℂ (StateSpace D l m)}
    {Φ' : ℝ → Module.Dual ℂ (StateSpace D l m')}
    (hprop : ∀ t, IsPropagation D j l (Φ t) (Φ' t)) (h : IsHorizontal D c' l Φ') :
    IsHorizontal D c l Φ := by
  classical
  intro t V ℓ σ hV hσ u
  obtain ⟨ℓ', hV', hℓ, hℓ0⟩ := exists_isMotion_of_isExtension hc hc' hext hV
  choose! s hs using hex t
  set σ' : PointIndex S m' → LaurentSeries ℂ := Sum.elim (fun p => σ (Sum.inl p))
    (Function.extend j (fun k => σ (Sum.inr k)) s)
  have hσold : ∀ i, σ' (i.map id j) = σ i := by
    rintro (p | k)
    · rfl
    · exact j.injective.extend_apply (fun k => σ (Sum.inr k)) s k
  have hσnew : ∀ k ∉ range j, σ' (Sum.inr k) = s k := fun k hk =>
    Function.extend_apply' (fun k => σ (Sum.inr k)) s k hk
  have hσ' : IsNormalisedConnectionAt (c' t) σ' := by
    rintro (p | k)
    · exact (hext t).isProjectiveConnectionSeries_iff (Sum.inl p) |>.1 (hσ (Sum.inl p))
    · by_cases hk : k ∈ range j
      · obtain ⟨k', rfl⟩ := hk
        have h := (hext t).isProjectiveConnectionSeries_iff (Sum.inr k') |>.1 (hσ (Sum.inr k'))
        rw [← hσold (Sum.inr k')] at h
        exact h
      · rw [hσnew k hk]
        exact hs k hk
  have hres : ∑ i, (σ' i * ℓ' i).coeff (-1) = ∑ i, (σ i * ℓ i).coeff (-1) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun p _ => ?_) ?_
    · have h1 := hσold (Sum.inl p)
      have h2 := hℓ (Sum.inl p)
      simp only [Sum.map_inl, id_eq] at h1 h2
      rw [h1, h2]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map j)), Finset.sum_map]
    · exact Finset.sum_congr rfl fun k _ => by
        have h1 := hσold (Sum.inr k)
        have h2 := hℓ (Sum.inr k)
        simp only [Sum.map_inr] at h1 h2
        rw [h1, h2]
    · intro k _ hk
      have hk' : k ∉ range j := fun ⟨i, hi⟩ =>
        hk (Finset.mem_map.2 ⟨i, Finset.mem_univ i, hi⟩)
      have hneg : ∀ n < 0, (σ' (Sum.inr k)).coeff n = 0 := by
        rw [hσnew k hk']
        obtain ⟨-, η, co, -, hneg, -⟩ := hs k hk'
        exact hneg
      exact LaurentSeries.coeff_mul_eq_zero_of_lt hneg (hℓ0 k hk') (by omega)
  induction u using PiTensorProduct.induction_on with
  | smul_tprod r u =>
    let u' : ∀ i : PointIndex S m', D.module (pointWeight D l i)
      | .inl p => u (.inl p)
      | .inr k => if hk : ∃ i, j i = k then u (.inr hk.choose) else
          D.highestVector LabelSet.one
    have hj : ∀ k, u' (.inr (j k)) = u (.inr k) := fun k => by
      have hk : ∃ i, j i = j k := ⟨k, rfl⟩
      refine (dif_pos hk).trans ?_
      rw [j.injective hk.choose_spec]
    have hnew : ∀ k ∉ range j, u' (.inr k) = D.highestVector LabelSet.one :=
      fun k hk => dif_neg hk
    have heq : ∀ τ, Φ' τ (PiTensorProduct.tprod ℂ u') = Φ τ (PiTensorProduct.tprod ℂ u) :=
      fun τ => hprop τ u u' (fun _ => rfl) hj hnew
    have hop : Φ' t (connectionOperator D l ℓ' σ' (PiTensorProduct.tprod ℂ u')) =
        Φ t (connectionOperator D l ℓ σ (PiTensorProduct.tprod ℂ u)) := by
      simp only [connectionOperator, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
        map_add, map_smul, heq t, hres]
      rw [(hprop t).apply_tprod_extend (fun _ => rfl) hj hnew ℓ ℓ' hℓ hℓ0]
    have hd := (h t V ℓ' σ' hV' hσ' (PiTensorProduct.tprod ℂ u')).const_mul r
    rw [hop] at hd
    simpa only [map_smul, smul_eq_mul, heq] using hd
  | add a b ha hb =>
    simp only [map_add]
    exact ha.add hb

end LevelVacua

end
