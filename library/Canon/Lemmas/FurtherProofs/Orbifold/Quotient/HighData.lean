/-
Equations without solutions of low energy over quotients by involutions.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.HighData
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.NeckSolutions

/-!
# Equations without solutions of low energy over quotients

Let the double cover of a four-orbifold be a cylinder and the projective plane, joined along a
circle of latitude near a vertex of the plane.  Then there are no solutions of low energy over the
orbifold, also if the metric and the term are changed off the line opposite to the vertex.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsBelow.exists_eventually_mem_highData`
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {s : Finset (Move I M)} {m : Move I M} {N : SliceDatum (𝓡 3)}
  [CompactSpace (Cover (𝓡 3) N.Slice)]

/-- **Near a vertex there are no solutions of low energy** over a quotient by an involution.  The
metric and the term may be changed on a compact set `K` off the opposite line, and a part `B` of it
may be a neck of any length. -/
theorem QuaternionBundle.Ends.IsBelow.exists_eventually_mem_highData
    [ConnectedSpace (Cover (𝓡 3) N.Slice)]
    {W : F.Cobordism (fun _ : Fin 1 => N) fun _ : Fin 1 => N}
    {W' : F.onCover.Ends (fun k => (Sum.elim (fun _ : Fin 1 => N) (fun _ : Fin 1 => N) k).onCover)
      (Sum.elim (fun _ => -1) fun _ => 1)} (h : W.IsBelow W')
    {W₁ : F.onCover.Cobordism (fun _ : Fin 1 => N.onCover) fun _ : Fin 1 => N.onCover}
    (hW : W₁.IsReindexed W' (Equiv.refl _)) (hs : OrbifoldSpace.IsInvolution s m)
    (D : InstantonKnot.LatitudeSum W₁) (hE : finrank ℝ E = 4) (hN : N.term = 0)
    (hN' : N.onCover.term.IsRegular)
    (hM : ∀ U : Set (Cover I M), IsClopen U → U.Nonempty → ∃ x ∈ U, 0 < W₁.time x)
    (hT : ∀ B, N.onCover.term.IsCritical B →
      N.onCover.bundle.HasTwist (D.sum.tube '' {p | ‖p.2‖ < D.sum.size 2}) B) {j : Fin 3}
    (hj : j ≠ 2) {K L : Set M} (hK : IsCompact K) (hKj : Disjoint (proj ⁻¹' K) (D.line j))
    (hL : D.HasDiscsOff (D.line j ∪ proj ⁻¹' L)) (b : ℝ) :
    ∃ δ > 0, ∀ᶠ σ in comap Real.sigmoid (𝓝 ((j : ℕ) : ℝ)), ∀ r > 0, ∀ c ∈ Icc (0 : ℝ) 1,
      ∀ (G : T.Stretch) (τ : (M → FormSpace) → M → FormSpace) (B : Set M), MeasurableSet B →
        B ⊆ K ∩ L → (∀ y, proj y ∉ K → G.toFun (proj y) = (D.metric σ).toFun y) →
        (∀ x, proj x ∈ K \ B → G.cover.distortion x ≤ b) →
        (∀ A, F.IsConnection A → ∀ y, proj y ∉ K →
          τ A (proj y) = D.partialTerm r σ c (A ∘ proj) y) →
        (∀ A, F.IsConnection A → (∀ x (m : Fin 3),
          (F.stretch G).selfDualCurvature (G.components A) m x + τ A x m.succ = 0) →
            -δ ≤ ∫ x in B, F.chargeDensity A x ∂T.volume ∧
              ∫ x in K \ B, ∑ m : Fin 3, ‖τ A x m.succ‖ ^ 2 ∂(T.stretch G).volume ≤ δ) →
          (G, τ) ∈ W.highData (Real.pi ^ 2 / 4) := by
  obtain ⟨δ, hδ, h1⟩ := hs.exists_eventually_not_energy_le D hE hN' hM hT hj hK hKj hL b
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [h1] with σ h1 r hr c hc G τ B hB hBK hG hGb hτ hτB A hA hsol x hx
  by_contra! he
  obtain ⟨h2, h3⟩ := hτB A hA hsol
  refine h1 r hr c hc G B hB hBK hG hGb A hA (τ A) (hτ A hA) hsol h2 h3 ?_
  have : ConnectedSpace N.onCover.Slice := ‹ConnectedSpace (Cover (𝓡 3) N.Slice)›
  have : Nonempty M :=
    ⟨proj ((W₁.endAt (.inl 0)).map (0, (Classical.arbitrary N.onCover.Slice : N.onCover.Slice)))⟩
  have hA' : F.onCover.IsConnection (A ∘ proj) := QuaternionBundle.isConnection_comp_proj_iff.2 hA
  -- the solution over the manifold
  have hN₂ (k) : ((Sum.elim (fun _ => N) fun _ => N : Fin 1 ⊕ Fin 1 → SliceDatum (𝓡 3)) k).term =
      0 := by rcases k with k | k <;> exact hN
  have hW' : W'.IsReindexed W₁ (Equiv.refl _) := ⟨fun k => (hW.slice_eq k).symm,
    fun k => (hW.sign_eq k).symm, hW.time_eq.symm, fun k => (hW.endAt_heq k).symm⟩
  have hx' := h.comp_proj_mem_withLimits hN₂ hs.isUniformized hx
  rw [hW'.withLimits_eq (hW'.heq_limits _)] at hx'
  have hreg (k) : ((Sum.elim (fun _ => N.onCover) fun _ => N.onCover :
      Fin 1 ⊕ Fin 1 → InstantonKnot.SliceDatum (𝓡 3)) k).term.IsRegular := by
    rcases k with k | k <;> exact hN'
  have hcon (k) : ConnectedSpace ((Sum.elim (fun _ => N.onCover) fun _ => N.onCover :
      Fin 1 ⊕ Fin 1 → InstantonKnot.SliceDatum (𝓡 3)) k).Slice := by
    rcases k with k | k <;> exact ‹ConnectedSpace N.onCover.Slice›
  refine (InstantonKnot.QuaternionBundle.Ends.eventually_energy_le_iff hreg hA' hx'
    fun k => ?_).2 ?_
  · obtain ⟨R, hR⟩ := ((hs.isCompact_preimage hK).image
      W₁.isEndSystem.contMDiff.continuous).bddAbove
    refine ⟨max R 0, fun t y ht i => ?_⟩
    have h3 : W₁.time ((W₁.endAt k).map (t, y)) =
        Sum.elim (fun _ : Fin 1 => (-1 : ℝ)) (fun _ => 1) k * t := W₁.isEndSystem.apply_map k (t, y)
      ((InstantonKnot.MetricFrame.End.mem_source_map _ _).2 ((le_max_right _ _).trans_lt ht))
    set z := (W₁.endAt k).map (t, y)
    have hz : max R 0 < W₁.time z := ht.trans_eq h3.symm
    have hzK : proj z ∉ K := fun hc =>
      (hR (mem_image_of_mem _ hc)).not_gt ((le_max_left _ _).trans_lt hz)
    obtain ⟨p, hp, hpz⟩ := (D.isSplit hr σ).mem_cylinderPart ((le_max_right _ _).trans_lt hz)
    have h4 : G.toFun (proj z) = 1 := by
      rw [hG z hzK, ← hpz]
      exact (D.isSplit hr σ).metric_eq_one hp
    have h5 : τ A (proj z) = 0 := by
      obtain ⟨B', -, h5, h6⟩ := D.exists_partialTerm_outer hr σ c hA' hp
      rw [hτ A hA z hzK, ← hpz, h6, h5]
      exact PiLp.ext (Fin.cases rfl fun _ => rfl)
    have h6 : F.selfDualCurvature A i (proj z) = 0 := by
      have h6 : (F.stretch G).selfDualCurvature (G.components A) i (proj z) +
        τ A (proj z) i.succ = 0 := hsol (proj z) i
      simp only [QuaternionBundle.selfDualCurvature, F.curvature_stretch G (hA.1.isSmoothAt _), h4,
        h5, PropertyP.rotated_one, PiLp.zero_apply, add_zero] at h6
      exact h6
    have h7 (B) : (InstantonKnot.QuaternionBundle.Ends.toEnd W₁ k).term.toFun B y i = 0 := by
      rcases k with k | k <;> rfl
    exact (congrArg (_ + ·) (h7 _)).trans ((add_zero _).trans
      ((QuaternionBundle.selfDualCurvature_proj (hA.1.isDiffAt _) i).trans h6))
  · rw [← hW'.limitEnergy_eq, hs.charge_comp_proj hA]
    have h3 (k : Fin 1 ⊕ Fin 1) : ((Sum.elim (fun _ => N) fun _ => N :
        Fin 1 ⊕ Fin 1 → SliceDatum (𝓡 3)) k).value (x k) = 0 :=
      congrFun (congrArg SliceTerm.function (hN₂ k)) _
    have h4 (k : Fin 1 ⊕ Fin 1) : ((Sum.elim (fun _ => N) fun _ => N :
        Fin 1 ⊕ Fin 1 → SliceDatum (𝓡 3)) k).onCover.value (SliceDatum.coverClass (hN₂ k) (x k)) =
          0 := rfl
    simp only [QuaternionBundle.Ends.limitEnergy, h3, mul_zero, Finset.sum_const_zero,
      sub_zero] at he
    simp only [InstantonKnot.QuaternionBundle.Ends.limitEnergy, h4, mul_zero, Finset.sum_const_zero,
      sub_zero]
    linarith

end FurtherProofs.Orbifold
