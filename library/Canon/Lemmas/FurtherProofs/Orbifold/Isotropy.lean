/-
The derivatives of the moves which keep a point of the manifold over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Moves
import Canon.Lemmas.FurtherProofs.Orbifold.Uniformized

/-!
# Moves which keep a point

In a gauge the derivatives of the moves which keep a point are isometries.  Coordinates near the
point are averaged over these moves; in the average the moves are linear.

## Main definitions

* `FurtherProofs.Orbifold.MetricFrame.isotropy`: the derivative of a move at a point.
* `FurtherProofs.Orbifold.MetricFrame.average`: the average of coordinates.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.average_move`: the moves in the averaged coordinates.
* `FurtherProofs.Orbifold.MetricFrame.mfderiv_average`: their differentials at the point.
-/

open scoped ContDiff Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {m m' m'' : Move I X}
  {y : Cover I X} {k l : T.cover.Index}

/-- The rotation between two gauges is that between the gauges to which a move carries them. -/
theorem MetricFrame.change_carry (hm : y ∈ (move m).source) (hk : y ∈ T.cover.source k)
    (hl : y ∈ T.cover.source l) :
    T.cover.change (T.carry m k) (T.carry m l) (move m y) = T.cover.change k l y := by
  ext i j
  have h : T.cover.gauge (T.carry m k) i (move m y) =
      ∑ j, T.cover.change k l y i j • T.cover.gauge (T.carry m l) j (move m y) := by
    rw [← T.mfderiv_gauge i hm hk, T.cover.gauge_eq_sum_change k l]
    refine (map_sum (mfderiv I I (move m) y) _ _).trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [← T.mfderiv_gauge j hm hl]
    exact map_smul (mfderiv I I (move m) y) _ _
  rw [T.cover.change_eq_coeff (T.mem_source_carry hm hl), h, map_sum]
  simp [(T.cover.isLocalFrameOn_gauge _).coeff_self (T.mem_source_carry hm hl)]

/-- The derivative of a move at a point which it keeps, in a gauge. -/
def MetricFrame.isotropy (T : MetricFrame I X n) (k : T.cover.Index) (y : Cover I X)
    (m : Move I X) : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  InstantonKnot.rotateForm (T.cover.change k (T.carry m k) y)
    (T.cover.change_mul_transpose k (T.carry m k) y)

/-- If a move is the composition of two other ones at points near `y`, so are the derivatives. -/
theorem MetricFrame.isotropy_eq (hk : y ∈ T.cover.source k) (hm : y ∈ (move m).source)
    (hm' : y ∈ (move m').source) (hm'' : y ∈ (move m'').source) (hy : move m y = y)
    (hy' : move m' y = y) (hy'' : move m'' y = y)
    (h : ∃ᶠ u in 𝓝 y, u ∈ regular ∧ move m'' u = move m (move m' u))
    (v : EuclideanSpace ℝ (Fin n)) :
    T.isotropy k y m'' v = T.isotropy k y m (T.isotropy k y m' v) := by
  have hk' := T.mem_source_carry hm' hk
  have hk'' := T.mem_source_carry hm'' hk
  have hl := T.mem_source_carry (m := m) (by rwa [hy']) hk'
  rw [hy'] at hk' hl
  rw [hy] at hl
  rw [hy''] at hk''
  -- the rotations agree at points near `y`
  have h1 : T.cover.change k (T.carry m'' k) y = T.cover.change k (T.carry m (T.carry m' k)) y := by
    ext i j
    have hc : Tendsto (move m'') (𝓝 y) (𝓝 y) := by
      have := (move m'').continuousAt hm''
      rwa [ContinuousAt, hy''] at this
    refine tendsto_nhds_unique_of_frequently_eq
      ((T.cover.contMDiffAt_change hk hk'' i j).continuousAt.tendsto.comp hc)
      ((T.cover.contMDiffAt_change hk hl i j).continuousAt.tendsto.comp hc) ?_
    have hc' : Tendsto (move m') (𝓝 y) (𝓝 y) := by
      have := (move m').continuousAt hm'
      rwa [ContinuousAt, hy'] at this
    refine (h.and_eventually (((T.cover.isOpen_source k).eventually_mem hk).and
      (((move m').open_source.eventually_mem hm').and
        (((move m'').open_source.eventually_mem hm'').and
          (hc'.eventually ((move m).open_source.eventually_mem hm)))))).mono ?_
    rintro u ⟨⟨hu, hu'⟩, hku, hmu', hmu'', hmu⟩
    have h2 := T.turn_carry ⟨hmu'', .inl hu⟩ hku
    have h3 := T.turn_carry ⟨hmu', .inl hu⟩ hku
    have h4 := T.turn_carry ⟨hmu, .inl ((move_mem_regular_iff m' hmu').2 hu)⟩
      (T.mem_source_carry hmu' hku)
    simp only [Function.comp_apply, InstantonKnot.MetricFrame.change]
    rw [h2, hu', h4, h3]
  have h2 := T.change_carry hm hk hk'
  rw [hy] at h2
  have h3 : T.cover.change k (T.carry m'' k) y =
      T.cover.change k (T.carry m k) y * T.cover.change k (T.carry m' k) y := by
    rw [h1, ← h2]
    simp only [InstantonKnot.MetricFrame.change]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (T.cover.turn (T.carry m k) y).transpose,
      T.cover.transpose_mul_turn, Matrix.one_mul]
  ext i
  simp only [isotropy, InstantonKnot.rotateForm_apply, h3]
  exact (InstantonKnot.sum_smul_sum_smul _ _ _ _).symm

/-- The average of the coordinates `φ` over moves which keep the point `y`. -/
def MetricFrame.average (T : MetricFrame I X n) (k : T.cover.Index) (y : Cover I X)
    (s : Finset (Move I X)) (φ : Cover I X → EuclideanSpace ℝ (Fin n)) (u : Cover I X) :
    EuclideanSpace ℝ (Fin n) :=
  (s.card : ℝ)⁻¹ • ∑ m ∈ s, (T.isotropy k y m).symm (φ (move m u))

variable {W : Set (Cover I X)} {s : Finset (Move I X)} {φ : Cover I X → EuclideanSpace ℝ (Fin n)}

/-- The moves which keep a point are continuous there. -/
theorem OrbifoldSpace.IsUniformized.tendsto_move (hW : IsUniformized W s) (hyW : y ∈ W)
    (hs : ∀ m ∈ s, move m y = y) (hm : m ∈ s) : Tendsto (move m) (𝓝 y) (𝓝 y) := by
  have := (move m).continuousAt (hW.subset_source hm hyW)
  rwa [ContinuousAt, hs m hm] at this

/-- **In the averaged coordinates the moves are linear.** -/
theorem MetricFrame.average_move [I.Boundaryless] (hk : y ∈ T.cover.source k)
    (hW : IsUniformized W s) (hyW : y ∈ W) (hs : ∀ m ∈ s, move m y = y)
    (hφ : ∀ᶠ u in 𝓝 y, ContinuousAt φ u) :
    ∀ᶠ u in 𝓝 y, ∀ m ∈ s,
      T.average k y s φ (move m u) = T.isotropy k y m (T.average k y s φ u) := by
  have hcomp : ∀ᶠ u in 𝓝 y, ∀ m ∈ s, ∀ m' ∈ s, ∀ m'' ∈ s, u ∈ regular →
      move m'' u = move m (move m' u) → ∀ v,
        T.isotropy k y m'' v = T.isotropy k y m (T.isotropy k y m' v) := by
    refine (eventually_all_finset s).2 fun m hm => (eventually_all_finset s).2 fun m' hm' =>
      (eventually_all_finset s).2 fun m'' hm'' => ?_
    by_contra h
    rw [not_eventually] at h
    have h1 : ∃ᶠ u in 𝓝 y, u ∈ regular ∧ move m'' u = move m (move m' u) :=
      h.mono fun u hu => by
        push Not at hu
        exact ⟨hu.1, hu.2.1⟩
    obtain ⟨u, hu⟩ := h.exists
    exact hu fun _ _ => isotropy_eq hk (hW.subset_source hm hyW) (hW.subset_source hm' hyW)
      (hW.subset_source hm'' hyW) (hs m hm) (hs m' hm') (hs m'' hm'') h1
  have hc : ∀ᶠ u in 𝓝 y, ContinuousAt (T.average k y s φ) u := by
    filter_upwards [(eventually_all_finset s).2 fun m hm =>
      (hW.tendsto_move hyW hs hm).eventually hφ, hW.isOpen.eventually_mem hyW] with u hu hu'
    have h : ContinuousAt (fun u => ∑ m ∈ s, (T.isotropy k y m).symm (φ (move m u))) u :=
      tendsto_finsetSum s fun m hm => (LinearIsometryEquiv.continuous _).continuousAt.comp
        ((hu m hm).comp ((move m).continuousAt (hW.subset_source hm hu')))
    exact h.const_smul (s.card : ℝ)⁻¹
  refine (eventually_all_finset s).2 fun m' hm' => ?_
  refine eventuallyEq_of_regular (g := fun u => T.average k y s φ (move m' u)) ?_ ?_ ?_
  · filter_upwards [(hW.tendsto_move hyW hs hm').eventually hc,
      hW.isOpen.eventually_mem hyW] with u hu hu'
    exact (hu.comp ((move m').continuousAt (hW.subset_source hm' hu'))).continuousWithinAt
  · exact hc.mono fun u hu =>
      ((LinearIsometryEquiv.continuous _).continuousAt.comp hu).continuousWithinAt
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hcomp.and
    (hW.isOpen.eventually_mem hyW))] with u hu ⟨hu', huW⟩
  have h1 : ∀ m ∈ s, ∃ m'' ∈ s, move m'' u = move m (move m' u) := fun m hm =>
    hW.surjOn huW ⟨hW.mapsTo hm (hW.mapsTo hm' huW), by
      rw [mem_preimage, mem_singleton_iff, proj_move m (hW.subset_source hm (hW.mapsTo hm' huW)),
        proj_move m' (hW.subset_source hm' huW)]⟩
  have : Nonempty (Move I X) := ⟨m'⟩
  choose! σ hσ hσ' using h1
  have hinj : InjOn σ s := fun a ha b hb hab => hW.injOn (hW.mapsTo hm' huW)
    ((move_mem_regular_iff m' (hW.subset_source hm' huW)).2 hu) ha hb (by
      simp only
      rw [← hσ' a ha, hab, hσ' b hb])
  simp only [MetricFrame.average, map_smul, map_sum]
  congr 1
  refine Finset.sum_nbij σ hσ hinj (Finset.surjOn_of_injOn_of_card_le σ hσ hinj le_rfl)
    fun m hm => ?_
  rw [hσ' m hm, LinearIsometryEquiv.symm_apply_eq, ← hu' m hm m' hm' (σ m) (hσ m hm) hu (hσ' m hm),
    LinearIsometryEquiv.apply_symm_apply]

/-- The averaged coordinates are smooth. -/
theorem MetricFrame.contMDiffAt_average (hW : IsUniformized W s) (hyW : y ∈ W)
    (hs : ∀ m ∈ s, move m y = y)
    (hφ : ∀ᶠ u in 𝓝 y, ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ φ u) :
    ∀ᶠ u in 𝓝 y, ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (T.average k y s φ) u := by
  filter_upwards [(eventually_all_finset s).2 fun m hm =>
    (hW.tendsto_move hyW hs hm).eventually hφ, hW.isOpen.eventually_mem hyW] with u hu hu'
  have h : ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
      (fun u => ∑ m ∈ s, (T.isotropy k y m).symm (φ (move m u))) u :=
    contMDiffAt_finsetSum fun m hm =>
      ((T.isotropy k y m).symm.contDiff.contMDiff.contMDiffAt).comp u ((hu m hm).comp u
        ((contMDiffOn_move m).contMDiffAt
          ((move m).open_source.mem_nhds (hW.subset_source hm hu'))))
  exact (contDiff_const_smul _).contMDiff.contMDiffAt.comp u h

/-- The average has the same differential at the point. -/
theorem MetricFrame.mfderiv_average (hk : y ∈ T.cover.source k) (hW : IsUniformized W s)
    (hyW : y ∈ W) (hs : ∀ m ∈ s, move m y = y)
    (hφ : ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ φ y)
    (hφ' : ∀ i, mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) φ y (T.cover.gauge k i y) =
        EuclideanSpace.single i (1 : ℝ)) (i : Fin n) :
    mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (T.average k y s φ) y (T.cover.gauge k i y) =
      EuclideanSpace.single i (1 : ℝ) := by
  have hd (m : Move I X) (hm : m ∈ s) :
      ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (fun u => φ (move m u)) y :=
    hφ.comp_of_eq ((contMDiffOn_move m).contMDiffAt ((move m).open_source.mem_nhds
      (hW.subset_source hm hyW))) (hs m hm)
  have hd' (m : Move I X) (hm : m ∈ s) : ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
      (fun u => (T.isotropy k y m).symm (φ (move m u))) y :=
    ((T.isotropy k y m).symm.contDiff.contMDiff.contMDiffAt).comp y (hd m hm)
  have h1 (m : Move I X) (hm : m ∈ s) :
      Manifold.frameDeriv (T.cover.gauge k) i (fun u => φ (move m u)) y =
        T.isotropy k y m (EuclideanSpace.single i (1 : ℝ)) := by
    have hmy := hW.subset_source hm hyW
    have h2 := mfderiv_comp y (g := φ) (by rw [hs m hm]; exact hφ.mdifferentiableAt (by simp))
      (((contMDiffOn_move m).contMDiffAt ((move m).open_source.mem_nhds hmy)).mdifferentiableAt
        (by simp))
    refine (DFunLike.congr_fun h2 _).trans ((congrArg (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) φ
      (move m y)) (T.mfderiv_gauge i hmy hk)).trans ?_)
    have h3 (z : Cover I X) (hz : z = y) :
        mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) φ z (T.cover.gauge (T.carry m k) i z) =
          ∑ j, T.cover.change (T.carry m k) k y i j • EuclideanSpace.single j (1 : ℝ) := by
      subst hz
      rw [T.cover.gauge_eq_sum_change (T.carry m k) k]
      refine (map_sum (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) φ z) _ _).trans
        (Finset.sum_congr rfl fun j _ => ?_)
      rw [← hφ' j]
      exact map_smul (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) φ z) _ _
    refine (h3 _ (hs m hm)).trans (PiLp.ext fun a => ?_)
    have h4 : (T.cover.change (T.carry m k) k y).transpose = T.cover.change k (T.carry m k) y := by
      simp [InstantonKnot.MetricFrame.change]
    simp [isotropy, InstantonKnot.rotateForm_apply, ← h4, Pi.single_apply]
  have h2 : Manifold.frameDeriv (T.cover.gauge k) i (T.average k y s φ) y =
      (s.card : ℝ)⁻¹ • ∑ m ∈ s, (T.isotropy k y m).symm
        (Manifold.frameDeriv (T.cover.gauge k) i (fun u => φ (move m u)) y) := by
    have h3 : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (fun u => ∑ m ∈ s, (T.isotropy k y m).symm (φ (move m u))) y :=
      (contMDiffAt_finsetSum hd').mdifferentiableAt (by simp)
    refine (Manifold.frameDeriv_clm_apply _ _ ((s.card : ℝ)⁻¹ • ContinuousLinearMap.id ℝ _)
      h3).trans ?_
    rw [smul_apply, ContinuousLinearMap.id_apply,
      Manifold.frameDeriv_finsetSum _ _ _ fun m hm => (hd' m hm).mdifferentiableAt (by simp)]
    exact congrArg _ (Finset.sum_congr rfl fun m hm => Manifold.frameDeriv_clm_apply _ _
      (T.isotropy k y m).symm.toContinuousLinearEquiv.toContinuousLinearMap
        ((hd m hm).mdifferentiableAt (by simp)))
  refine h2.trans ?_
  rw [Finset.sum_congr rfl fun m hm => by rw [h1 m hm, LinearIsometryEquiv.symm_apply_apply]]
  have h3 : (s.card : ℝ) ≠ 0 := by
    obtain ⟨m, hm, -⟩ := hW.surjOn hyW ⟨hyW, rfl⟩
    exact_mod_cast Finset.card_ne_zero_of_mem hm
  rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ h3, one_smul]

end FurtherProofs.Orbifold
