/-
Paths of framings along which the zeros of the combing rest.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.AngleHomotopy
import Canon.Lemmas.FurtherProofs.KuperbergFramed.PinnedRadial
import Canon.Lemmas.FurtherProofs.KuperbergFramed.StartSetPath

/-!
# Straightening a path of framings

On one side of a Heegaard surface two framings have the form of a presented framing, and they are
joined by framings whose combings have the same zeros on this side. If the first vector is never
radial near the zero in the chart, and leaves the other zeros along the circles, then the two
framings are joined by framings that keep this form.

## Main results

* `FurtherProofs.KuperbergFramed.isSideHomotopic_of_path`: the path of framings.
-/

open Set Filter Kuperberg Manifold Manifold3.KKT TranslationFilling
open scoped Manifold ContDiff Topology

namespace FurtherProofs.KuperbergFramed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {h : M → ℝ} {σ δ : ℝ} {g : ℕ} {γ : Fin g → Circle → M} {χ : VecThree → M}
  {A B E : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- A framing has the form of a presented one on one side if it has this form along the circles and
in the ball in which the fan starts. -/
theorem IsSidePinned.of_eqOn (hA : IsSidePinned h σ γ χ δ A)
    (hE : ∀ v ∈ startBall σ, E (χ v) = A (χ v)) (hB : ∀ j z, E (γ j z) = B (γ j z))
    (hzero : ∀ j, IsCombingZero B h (γ j 1) ∧ 0 < σ * frameGradient B h (γ j 1) 0)
    (hleaves : ∀ j, ∀ τ ∈ Ioo 0 δ,
      0 < frameVelocity B (γ j) τ 0 ∧ frameVelocity B (γ j) (-τ) 0 < 0)
    (hmem : ∀ p, h p = 0 → IsCombingZero E h p → 0 < σ * frameGradient E h p 0 →
      p ∈ sideZeros γ χ σ) : IsSidePinned h σ γ χ δ E := by
  refine ⟨fun j => ?_, fun j τ hτ => ?_, fun v hv => hE v hv ▸ hA.model v hv,
    fun v hv => hE v hv ▸ hA.vertical v hv, hmem⟩
  · simpa only [IsCombingZero, frameGradient, hB j 1] using hzero j
  · rw [frameVelocity_congr (F := B) .rfl (hB j _), frameVelocity_congr (F := B) .rfl (hB j _)]
    exact hleaves j τ hτ

variable [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}

/-- **A path of framings is straightened** if the zeros of the combing on one side rest, the first
vector leaves those on the circles along the circles, and it is never radial near the other one. -/
theorem isSideHomotopic_of_path (hσ : σ = 1 ∨ σ = -1)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hreg : ∀ p, h p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0)
    (hγ : ∀ j, Continuous (γ j)) (hγ0 : ∀ j z, h (γ j z) = 0)
    (hχ : IsSurfaceChart o h χ) (hoff : ∀ v, ‖v‖ ≤ 1 → ∀ j z, χ v ≠ γ j z) (hδ : 0 < δ)
    {K : unitInterval → (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
    (hK : Continuous fun q : (unitInterval × M) × VecThree =>
      (⟨q.1.2, K q.1.1 q.1.2 q.2⟩ : TangentBundle (𝓡 3) M))
    (hKf : ∀ t, IsFraming o (K t))
    (h0 : IsSidePinned h σ γ χ δ (K 0)) (h1 : IsSidePinned h σ γ χ δ (K 1))
    (hzero : ∀ t j, IsCombingZero (K t) h (γ j 1) ∧ 0 < σ * frameGradient (K t) h (γ j 1) 0)
    (hleaves : ∀ t j, ∀ τ ∈ Ioo 0 δ,
      0 < frameVelocity (K t) (γ j) τ 0 ∧ frameVelocity (K t) (γ j) (-τ) 0 < 0)
    (hmem : ∀ t p, h p = 0 → IsCombingZero (K t) h p → 0 < σ * frameGradient (K t) h p 0 →
      p = χ !₂[0, σ / 2, 0] ∨ ∃ j, p = γ j 1)
    (hp₀ : ∀ t, IsCombingZero (K t) h (χ !₂[0, σ / 2, 0]) ∧
      0 < σ * frameGradient (K t) h (χ !₂[0, σ / 2, 0]) 0)
    (hrad : ∀ᶠ v in 𝓝 (!₂[0, σ / 2, 0] : VecThree), v 2 = 0 → v ≠ !₂[0, σ / 2, 0] → ∀ t (a b : ℝ),
      a • gradVec (K t) h (χ v) + b • (K t (χ v)).symm
        (mfderiv (𝓡 3) (𝓡 3) χ v (v - !₂[0, σ / 2, 0] : VecThree)) ≠ EuclideanSpace.single 0 1) :
    IsSideHomotopic o h σ γ χ (K 0) (K 1) := by
  have hc : !₂[0, σ / 2, 0] ∈ startBall σ := Metric.mem_closedBall_self (by norm_num)
  have hsz (p : M) (hp : p = χ !₂[0, σ / 2, 0] ∨ ∃ j, p = γ j 1) : p ∈ sideZeros γ χ σ := by
    obtain rfl | ⟨j, rfl⟩ := hp
    · exact .inr ⟨_, hc, rfl⟩
    · exact .inl ⟨j, rfl⟩
  -- a function which separates the circles from the start ball
  obtain ⟨κ, hκ0, hκ1, hκ⟩ := exists_continuous_zero_one_of_isClosed (s := χ '' startBall σ)
    (t := ⋃ j, range (γ j)) ((isCompact_closedBall _ _).image hχ.1.continuous).isClosed
    (isClosed_iUnion_of_finite fun j => (isCompact_range (hγ j)).isClosed) <| by
      refine disjoint_left.2 ?_
      rintro _ ⟨v, hv, rfl⟩ hp
      obtain ⟨j, z, hz⟩ := mem_iUnion.1 hp
      exact hoff v (norm_le_one_of_mem_startBall hσ hv) j z hz.symm
  let k : M → unitInterval := fun p => ⟨κ p, hκ p⟩
  have hk : Continuous k := κ.continuous.subtype_mk _
  have hk0 (v) (hv : v ∈ startBall σ) : k (χ v) = 0 := Subtype.ext (hκ0 (mem_image_of_mem _ hv))
  have hk1 (j z) : k (γ j z) = 1 := Subtype.ext (hκ1 (mem_iUnion.2 ⟨j, z, rfl⟩))
  -- a path in which the time depends on the place
  have hcont {P : unitInterval → (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
      (hP : Continuous fun q : (unitInterval × M) × VecThree =>
        (⟨q.1.2, P q.1.1 q.1.2 q.2⟩ : TangentBundle (𝓡 3) M)) {s : unitInterval × M → unitInterval}
      (hs : Continuous s) : Continuous fun q : (unitInterval × M) × VecThree =>
        (⟨q.1.2, P (s q.1) q.1.2 q.2⟩ : TangentBundle (𝓡 3) M) :=
    hP.comp (f := fun q : (unitInterval × M) × VecThree => ((s q.1, q.1.2), q.2)) (by fun_prop)
  have hfr {P : unitInterval → (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
      (hP : Continuous fun q : (unitInterval × M) × VecThree =>
        (⟨q.1.2, P q.1.1 q.1.2 q.2⟩ : TangentBundle (𝓡 3) M)) (hPf : ∀ t, IsFraming o (P t))
      {s : M → unitInterval} (hs : Continuous s) : IsFraming o fun p => P (s p) p :=
    ⟨(hcont hP (s := fun z => s z.2) (by fun_prop)).comp
      (f := fun q : M × VecThree => (((0 : unitInterval), q.1), q.2)) (by fun_prop),
      fun p => (hPf (s p)).2 p⟩
  -- first the framing moves outside of the start ball
  let L : unitInterval → (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p := fun t p =>
    K (min t (k p)) p
  have hLf (t) : IsFraming o (L t) := hfr hK hKf (by fun_prop)
  have hL (t) : IsSidePinned h σ γ χ δ (L t) := h0.of_eqOn (B := K t)
    (fun v hv => by simp only [L, hk0 v hv, min_eq_right unitInterval.nonneg'])
    (fun j z => by simp only [L, hk1, min_eq_left unitInterval.le_one']) (hzero t) (hleaves t)
    fun p hp hz hpos => hsz p (hmem (min t (k p)) p hp hz hpos)
  have hKL : IsSideHomotopic o h σ γ χ (K 0) (L 1) := ⟨δ, hδ, L,
    hcont hK (s := fun z => min z.1 (k z.2)) (by fun_prop),
    funext fun p => by simp only [L, min_eq_left unitInterval.nonneg'], rfl, fun t => ⟨hLf t, hL t⟩⟩
  -- the end of the path is changed outside of the circles
  obtain ⟨G, ⟨δ', hδ', P, hP, hP0, hP1, hPt⟩, hG⟩ := exists_isSideHomotopic_startBall hσ hγ
    hχ hoff hh (hLf 1) (hKf 1) (hL 1) hδ h1
  let P' : unitInterval → (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p := fun t p =>
    P (min t (unitInterval.symm (k p))) p
  have hP'f (t) : IsFraming o (P' t) := hfr hP (fun t => (hPt t).1) (by fun_prop)
  have hP' (t) : IsSidePinned h σ γ χ δ' (P' t) := (hPt t).2.of_eqOn (B := P 0)
    (fun v hv => by
      simp only [P', hk0 v hv, unitInterval.symm_zero, min_eq_left unitInterval.le_one'])
    (fun j z => by simp only [P', hk1, unitInterval.symm_one, min_eq_right unitInterval.nonneg'])
    (hPt 0).2.zero (hPt 0).2.leaves fun p hp hz hpos => (hPt _).2.mem p hp hz hpos
  have hKP : IsSideHomotopic o h σ γ χ (K 1) (P' 1) := ⟨δ', hδ', P',
    hcont hP (s := fun z => min z.1 (unitInterval.symm (k z.2))) (by fun_prop),
    funext fun p => by simp only [P', min_eq_left unitInterval.nonneg', hP0], rfl,
    fun t => ⟨hP'f t, hP' t⟩⟩
  refine hKL.trans (IsSideHomotopic.trans ?_ hKP.symm)
  -- then it moves outside of the circles
  let N : unitInterval → (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p := fun t p =>
    K (max t (k p)) p
  let Q (E : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p) : Prop :=
    IsFraming o E ∧ (∀ j z, E (γ j z) = K 1 (γ j z)) ∧
      (∀ p, h p = 0 → unitNormal E h p 0 = σ → p = χ !₂[0, σ / 2, 0] ∨ ∃ j, p = γ j 1) ∧
      unitNormal E h (χ !₂[0, σ / 2, 0]) 0 = σ ∧ ∀ v ∈ startBall σ, v 2 = 0 → v ≠ !₂[0, σ / 2, 0] →
        (∀ t (a b : ℝ), a • gradVec (K t) h (χ v) + b • (K t (χ v)).symm
          (mfderiv (𝓡 3) (𝓡 3) χ v (v - !₂[0, σ / 2, 0] : VecThree)) ≠ EuclideanSpace.single 0 1) →
        ∀ a b : ℝ, a • gradVec E h (χ v) + b • (E (χ v)).symm
          (mfderiv (𝓡 3) (𝓡 3) χ v (v - !₂[0, σ / 2, 0] : VecThree)) ≠ EuclideanSpace.single 0 1
  have hNQ (t) : Q (N t) := by
    refine ⟨hfr hK hKf (by fun_prop), fun j z => ?_, fun p hp hz => ?_, ?_, fun v _ _ _ h => h _⟩
    · simp only [N, hk1, max_eq_right unitInterval.le_one']
    · obtain ⟨h2, h3⟩ := (unitNormal_eq_iff hσ).1 hz
      exact hmem _ p hp h2 h3
    · exact (unitNormal_eq_iff hσ).2 (hp₀ (max t (k _)))
  have hPQ (t) : Q (P' t) := by
    refine ⟨hP'f t, fun j z => ?_, fun p hp hz => ?_, ?_, fun v hv hv2 hvc _ =>
      (hP' t).ne_radial hσ hχ hh hv hv2 hvc⟩
    · simp only [P', hk1, unitInterval.symm_one, min_eq_right unitInterval.nonneg', hP0]
    · obtain ⟨h2, h3⟩ := (unitNormal_eq_iff hσ).1 hz
      obtain ⟨j, rfl⟩ | ⟨v, hv, rfl⟩ := (hP' t).mem p hp h2 h3
      · exact .inr ⟨j, rfl⟩
      have hv2 : v 2 = 0 := by
        rwa [← sign_eq_zero_iff, ← hχ.2.2.2, sign_eq_zero_iff]
      obtain ⟨h4, h5⟩ := (hP' t).modelCombing_eq_zero (hP'f t) hχ hh hv hv2 h2
        (right_ne_zero_of_mul h3.ne')
      exact .inl (by rw [eq_center_of_modelCombing hσ hv hv2 h4 h5])
    · exact h0.unitNormal_eq (hP' t) (hKf 0) (hP'f t) hσ hχ hh
        (by simpa using hχ.2.2.2 !₂[0, σ / 2, 0]) ((unitNormal_eq_iff hσ).2 (hp₀ 0))
  obtain ⟨J, hJ, hJ0, hJ1, hJQ⟩ := exists_framingPath_trans_of (Q := Q) (K := N) (L := P')
    (hcont hK (s := fun z => max z.1 (k z.2)) (by fun_prop))
    (hcont hP (s := fun z => min z.1 (unitInterval.symm (k z.2))) (by fun_prop))
    (funext fun p => by simp only [N, P', min_eq_left unitInterval.nonneg', hP0,
      max_eq_left unitInterval.le_one']) hNQ hPQ
  have hN0 : N 0 = L 1 := funext fun p => by
    simp only [N, L, max_eq_right unitInterval.nonneg', min_eq_right unitInterval.le_one']
  rw [← hN0, ← hJ0, ← hJ1]
  refine isSideHomotopic_of_rests (δ := min δ δ') hσ hh hreg hγ hγ0 hχ hoff (lt_min hδ hδ')
    hJ (fun t => (hJQ t).1) ?_ ?_ (fun v hv => ?_)
    (fun t j z => ((hJQ t).2.1 j z).trans ((hJQ 0).2.1 j z).symm) (fun t => (hJQ t).2.2.1)
    (fun t => (hJQ t).2.2.2.1) ?_
  · rw [hJ0, hN0]
    exact (hL 1).anti (min_le_left _ _)
  · rw [hJ1]
    exact (hP' 1).anti (min_le_right _ _)
  · rw [hJ1, hJ0, hN0, ← hG _ (mem_image_of_mem _ hv), ← hP1]
    simp only [P', hk0 v hv, unitInterval.symm_zero, min_self]
  · filter_upwards [hrad, Metric.closedBall_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 2)]
      with v hv hvb hv2 hvc t
    exact (hJQ t).2.2.2.2 v hvb hv2 hvc (hv hv2 hvc)

end FurtherProofs.KuperbergFramed
