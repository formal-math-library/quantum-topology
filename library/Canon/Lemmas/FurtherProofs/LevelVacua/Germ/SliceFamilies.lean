/-
The functions of the smoothings of a set of curves as families over the slices.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Germ.NodalBounds
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Germ.SliceFamilies
import Canon.Lemmas.FurtherProofs.LevelVacua.Sewing.SewnKilling

/-!
# Families of functions over a set of curves

For curves with common bounds at the node the series across the node have one rate of growth, so
those whose first terms have common bounds sum to families over the slices.  These reach the
monomials up to poles of one order, are killed by the series sewn from vacua and have in each
slice all the functions which agree across the node at small parameters as values.

## Main results

* `LevelVacua.exists_sliceFamilies`: the families and their three properties.
-/

noncomputable section

open scoped TensorProduct Manifold ContDiff Topology
open BordismB CFT CFT.Propagation ModularFunctor Metric Set Filter LieAlgebra
  LieAlgebra.AffineLaurent

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] FarTopology.ConformalBlocks.parameterCommRing

open FarTopology.ConformalBlocks

namespace LevelVacua

variable {D : LevelData} {S S' : MarkedSurface} {p q : S.points}
  {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {m : ℕ}

open scoped Classical in
/-- **The functions of the smoothings of curves with common bounds** are families over the slices:
they reach the monomials up to poles of one order, the series sewn from vacua kill them, and in
each slice their values are all the functions which agree across the node. -/
theorem exists_sliceFamilies (G : S.Glueing p q g S') (γ : SewingFamily D)
    (hγ : ∀ a, IsSewingElements D a (LabelSet.dual a) (γ a)) {X : Type} (c : X → PointedCurve S m)
    {ρ : ℝ} {n : ℕ} {M R : ℝ} (hM : 0 ≤ M) (hR : 1 ≤ R) (hρ : 0 < ρ)
    (hb : ∀ x, HasNodalBounds (c x) p q ρ n M R) :
    ∃ (r₀ : ℝ) (hr₀ : 0 < r₀) (n₀ : ℤ)
      (E : Set (seriesFamilies (sliceFunctions X r₀) (PointIndex S' m))), r₀ ≤ ρ * ρ ∧
      (∀ i, ∀ k < (0 : ℤ), ∃ e ∈ E, ∀ xz j, ∀ d < n₀,
        (monomialAt i k j - e.1 xz j).coeff d = 0) ∧
      (∀ l μ x, ∀ Ψ ∈ vacua D (c x) (G.label l μ),
        ∀ F : StateSpace D l m →ₗ[ℂ] PowerSeries ℂ,
        (∀ w (d : ℕ), PowerSeries.coeff d (F w) = sewnCoeff G γ l μ d Ψ w) →
        ∀ e ∈ E, ∀ y v, curvePairing (slicesHom hr₀ x) F
          (familyAction (ι := PointIndex S' m)
            (ρ := fun i : PointIndex S' m => D.rep (pointWeight D l i))
            (fun _ => D.isSmoothModule_rep _) y e (constCurve _ v)) = 0) ∧
      ∀ x, ∀ z ∈ ball (0 : ℂ) r₀, z ≠ 0 → ∀ d : PointIndex S' m → LaurentSeries ℂ,
        (∃ f : (c x).complexStructure.Curve → ℂ,
          IsMatched (c x).insertion (Sum.inl p) (Sum.inl q) ρ z f ∧
          ∀ i, (d i).IsExpansionAtZero
            (f ∘ ((c x).insertion.coord (glueingPointIndex G i)).symm)) →
        ∃ e ∈ E, e.1 (x, z) = d := by
  let Q := fun x => (c x).insertion.reindex (branchPointEquiv (m := m) G)
  have hrQ : ∀ x, IsDiscRadius (Q x) ρ := fun x => (hb x).radius.reindex _
  have hext : ∀ x, discExterior (Q x) ρ = discExterior (c x).insertion ρ := fun x =>
    congrArg compl ((branchPointEquiv (m := m) G).surjective.iUnion_comp
      fun j => ((c x).insertion.coord j).symm '' ball 0 ρ)
  choose f₁ hf₁ using fun x (s : Bool) (k : ℕ) (hk : 1 ≤ k) => (hb x).branch s k hk
  choose tr htr htre using fun x => exists_markedFunctions_reindex (c x).insertion
    (branchPointEquiv (m := m) G)
  let gQ : ∀ x, Bool → ℕ → markedFunctions (Q x) := fun x s k =>
    if hk : 1 ≤ k then tr x (f₁ x s k hk) else 0
  have hp : branchPointEquiv (m := m) G (some none) = Sum.inl p := rfl
  have hq : branchPointEquiv (m := m) G none = Sum.inl q := rfl
  have hg : ∀ x s k, 1 ≤ k →
      (∀ s', ∀ j ≤ (0 : ℤ),
        (expansionHom (Q x) (gQ x s k) (branchPoint (some none) none s')).coeff j =
          if s' = s ∧ j = -(k : ℤ) then 1 else 0) ∧
      (∀ i, i ≠ some none → i ≠ none → ∀ j < -(n : ℤ),
        (expansionHom (Q x) (gQ x s k) i).coeff j = 0) ∧
      ∀ y ∈ discExterior (Q x) ρ, ‖(gQ x s k).1 y‖ ≤ M * R ^ k := by
    intro x s k hk
    obtain ⟨h1, h2, h3⟩ := hf₁ x s k hk
    simp only [gQ, dif_pos hk]
    refine ⟨fun s' j hj => ?_, fun i hia hib j hj => ?_, fun y hy => ?_⟩
    · rw [htre]
      cases s'
      exacts [hp.symm ▸ h1 false j hj, hq.symm ▸ h1 true j hj]
    · rw [htre]
      exact h2 _ (hp ▸ (branchPointEquiv G).injective.ne hia)
        (hq ▸ (branchPointEquiv G).injective.ne hib) j hj
    · rw [htr]
      exact h3 y (hext x ▸ hy)
  -- the rate and the radius
  set rate := ρ⁻¹ * R * (1 + 2 * max M 1)
  have hrate : 0 ≤ rate :=
    mul_nonneg (mul_nonneg (inv_nonneg.2 hρ.le) (zero_le_one.trans hR))
      (by linarith [le_max_right M 1])
  set ρ' := 3 / 2 * ρ
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), t < ρ * ρ ∧ t * rate < 1 ∧ t * (R / ρ') < 1 ∧
      2 * M * ((1 - t * (R / ρ'))⁻¹ - 1) < 1 := by
    have hc : ContinuousAt (fun t : ℝ => 2 * M * ((1 - t * (R / ρ'))⁻¹ - 1)) 0 := by
      fun_prop (disch := simp)
    refine (eventually_lt_nhds (mul_pos hρ hρ)).and ?_
    refine (((continuous_id.mul continuous_const).tendsto' 0 0 (zero_mul rate)).eventually
      (eventually_lt_nhds one_pos)).and ?_
    refine (((continuous_id.mul continuous_const).tendsto' 0 0 (zero_mul (R / ρ'))).eventually
      (eventually_lt_nhds one_pos)).and ?_
    exact hc.eventually_lt continuousAt_const (by simp)
  obtain ⟨t₀, ht₀, hsub⟩ := Metric.mem_nhds_iff.1 hev
  have hsmall : ∀ t : ℝ, 0 ≤ t → t ≤ t₀ / 2 → t < ρ * ρ ∧ t * rate < 1 ∧ t * (R / ρ') < 1 ∧
      2 * M * ((1 - t * (R / ρ'))⁻¹ - 1) < 1 := fun t ht htt =>
    hsub (mem_ball_zero_iff.2 (by rw [Real.norm_of_nonneg ht]; linarith))
  obtain ⟨hr₀ρ, hr₀S, -, -⟩ := hsmall (t₀ / 2) (by linarith) le_rfl
  refine ⟨t₀ / 2, half_pos ht₀, -(n : ℤ), sliceNodalFamilies Q ρ rate (t₀ / 2), hr₀ρ.le,
    fun i k hk => ?_, fun l μ x Ψ hΨ F hF e he y v => ?_, fun x z hz hz0 d ⟨f, hf, hd⟩ => ?_⟩
  · by_cases hkn : k < -(n : ℤ)
    · obtain ⟨k', rfl⟩ : ∃ k' : ℕ, k = -(k' : ℤ) := ⟨(-k).toNat, by omega⟩
      choose f hf hfi hfo hfb using fun x => (hb x).monomial (glueingPointIndex G i)
        (PointedCurve.glueingPointIndex_ne G i).1 (PointedCurve.glueingPointIndex_ne G i).2 k'
        (by omega)
      have hfQ : ∀ x, tr x (f x) ∈ nodalFunctions (Q x) (some none) none := fun x => by
        obtain ⟨h1, h2⟩ := (mem_nodalFunctions_iff _ _ _).1 (hf x)
        refine (mem_nodalFunctions_iff _ _ _).2 ⟨fun s j hj => ?_, ?_⟩
        · rw [htre]
          cases s
          exacts [hp.symm ▸ h1 false j hj, hq.symm ▸ h1 true j hj]
        · rw [htre, htre, hp, hq]
          exact h2
      choose u hu0 hu hpol hspan hgrow using fun x =>
        exists_isNodalSeries_of_rate (hrQ x) hR (hg x) (hfQ x) (A₀ := M * R ^ k')
          (mul_nonneg hM (pow_nonneg (zero_le_one.trans hR) _))
          (fun y hy => by rw [htr]; exact hfb x y (hext x ▸ hy))
      have hfj : ∀ x j, ∀ d < -(n : ℤ),
          (expansionHom (Q x) (u x 0) (some (some j))).coeff d =
            if j = i ∧ d = -(k' : ℤ) then 1 else 0 := by
        intro x j d hd
        rw [hu0, htre]
        change (expansionHom _ (f x) (glueingPointIndex G j)).coeff d = _
        by_cases hji : j = i
        · subst hji
          simpa using hfi x d hd
        · rw [if_neg fun h => hji h.1]
          refine hfo x _ (fun h => hji ?_) (PointedCurve.glueingPointIndex_ne G j).1
            (PointedCurve.glueingPointIndex_ne G j).2 d hd
          simpa using (branchPointEquiv (m := m) G).injective
            (a₁ := some (some j)) (a₂ := some (some i)) h
      exact exists_mem_sliceNodalFamilies_monomial hrQ hrate (half_pos ht₀) hr₀S hu
        (fun x l hl j => hpol x l hl _ (by simp) (by simp)) hkn hfj hgrow
    · refine ⟨0, zero_mem_sliceNodalFamilies, fun xz j d hd => ?_⟩
      rcases eq_or_ne j i with rfl | hji
      · have hdk : d ≠ k := by omega
        simp [monomialAt, hdk]
      · simp [monomialAt, Pi.single_eq_of_ne hji]
  · exact curvePairing_eq_zero_of_mem_sliceNodalFamilies _ hrQ hrate (half_pos ht₀) hr₀S x
      (fun f hf => curvePairing_sewnCoeff_eq_zero G γ hγ l μ (c x) (hrQ x) hrate (half_pos ht₀)
        hr₀S hΨ hF f hf y v) he
  · have hfQ : IsMatched (Q x) (some none) none ρ z f := (isMatched_reindex_iff _ _).2 hf
    obtain ⟨hzr, hzS, hzR, hsm⟩ :=
      hsmall ‖z‖ (norm_nonneg z) (mem_ball_zero_iff.1 hz).le
    obtain ⟨f₀, hf₀, hsum⟩ := hfQ.exists_eq_expansionSum (hg x) hM (zero_le_one.trans hR) (hrQ x)
      (ρ := ρ') (by simp only [ρ']; linarith) (by simp only [ρ']; linarith) hzr hz0 hzR
      (Option.some_ne_none _) hrate hzS hsm
    obtain ⟨A₀, hA₀, hA⟩ := exists_norm_le_discExterior (hrQ x) f₀
    obtain ⟨u, hu0, hu, -, hspan, -⟩ :=
      exists_isNodalSeries_of_rate (hrQ x) hR (hg x) hf₀ hA₀ hA
    obtain ⟨e, hE, he⟩ :=
      exists_mem_sliceNodalFamilies_eq hrQ hrate (half_pos ht₀) hr₀S x hu
    refine ⟨e, hE, funext fun i => ?_⟩
    have hi : branchPointEquiv (m := m) G (some (some i)) = glueingPointIndex G i := rfl
    rw [he, hsum u hu0 hu hspan (some (some i)) (by simp) (by simp) (d i)
      (show (d i).IsExpansionAtZero (f ∘ ((c x).insertion.coord
        (branchPointEquiv (m := m) G (some (some i)))).symm) by rw [hi]; exact hd i)]

end LevelVacua

end
