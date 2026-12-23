/-
No solutions near the vertices of the projective plane.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.RegularEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.PlaneCharge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.PlaneExtension
import Canon.Lemmas.FurtherProofs.InstantonKnot.ShortArcs.DiscGauge
import Canon.Lemmas.FurtherProofs.InstantonKnot.ShortArcs.EndHolonomy
import Canon.Lemmas.FurtherProofs.InstantonKnot.ShortArcs.LatitudePinch
import Canon.Lemmas.FurtherProofs.InstantonKnot.ShortArcs.OtherMetric
import Canon.Lemmas.FurtherProofs.InstantonKnot.ShortArcs.PinchedSum

/-!
# Circles of latitude near a vertex

A cylinder and the projective plane are joined along a circle of latitude near a vertex of the
plane.  Then there are no solutions with little energy, also for metrics which are changed off the
line opposite to the vertex.

## Main result

* `FurtherProofs.InstantonKnot.LatitudeSum.eventually_not_energy_le`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Metric Manifold MeasureTheory Kirby
open Kirby.ProjectivePlane
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

open Circuit

/-- The facts about the ends for fewer perturbations. -/
theorem Perturbation.HasQuietEnds.mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
    {F : QuaternionBundle T} {P : Perturbation F} {𝓠 𝓠' : Set (Perturbation F)} {τ : M → ℝ}
    {𝓑 : Set (M → FormSpace)} (h : P.HasQuietEnds 𝓠 τ 𝓑) (h' : 𝓠' ⊆ 𝓠) :
    P.HasQuietEnds 𝓠' τ 𝓑 where
  finite := h.finite
  isConnection := h.isConnection
  exists_norm_le := h.exists_norm_le
  exists_toFun_eq R := (h.exists_toFun_eq R).imp fun _ h1 Q hQ => h1 Q (h' hQ)
  exists_toFun_eq_of_isQuiet := h.exists_toFun_eq_of_isQuiet.imp fun _ h1 =>
    h1.imp_right fun h2 => h2.imp fun _ h3 Q hQ => h3 Q (h' hQ)
  exists_isQuiet := h.exists_isQuiet.imp fun _ h1 => h1.imp_right fun h2 δ hδ =>
    (h2 δ hδ).imp fun _ h3 Q hQ => h3 Q (h' hQ)
  exists_isCut := h.exists_isCut.imp fun _ h1 => h1.imp_right fun h2 => h2.imp fun _ h3 η hη Q hQ =>
    h3 η hη Q (h' hQ)
  exists_hasGap := h.exists_hasGap
  exists_bounded := h.exists_bounded
  tendsto_zero := h.tendsto_zero

/-- The charge of the standard connection on the plane. -/
theorem integral_chargeDensity_zero [MeasurableSpace ProjectivePlane] [BorelSpace ProjectivePlane] :
    ∫ x, latitudeBundle.chargeDensity 0 x ∂latitudeFrame.volume = Real.pi ^ 2 / 2 := by
  simp only [chargeDensity_latitudeBundle]
  rw [integral_const, smul_eq_mul, mul_one, measureReal_def, volume_latitudeFrame_univ,
    ENNReal.toReal_ofReal (by positivity)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {N : SliceDatum (𝓡 3)} {W : F.Cobordism (fun _ : Fin 1 => N) fun _ : Fin 1 => N}

namespace LatitudeSum

variable (D : LatitudeSum W) {j : Fin 3}

/-- On the side of the cylinder the terms are those of the slices. -/
theorem exists_partialTerm_outer {r : ℝ} (hr : 0 < r) (s c : ℝ) {A : M → FormSpace}
    (hA : F.IsConnection A) {q : ℝ × N.Slice} (hq : q ∉ tubeBox D.sum.tube (D.sum.size 2)) :
    ∃ B, N.bundle.IsConnection B ∧
      D.fixedTerm.toFun A (D.sum.outer q) = liftForm (N.term.toFun B q.2) ∧
        D.partialTerm r s c A (D.sum.outer q) = D.fixedTerm.toFun A (D.sum.outer q) := by
  have hsub : tubeBox D.sum.tube (D.sum.size 1) ⊆ tubeBox D.sum.tube (D.sum.size 2) :=
    (D.sum.isTube.tubeBox_subset_interior (D.sum.strictMono_size (by decide))).trans interior_subset
  obtain ⟨B, -, hB, -, hBA, -⟩ := (D.isSplit hr s).exists_cylinder hA
  have h1 (q) (hq : q ∉ tubeBox D.sum.tube (D.sum.size 2)) : A (D.sum.outer q) = B q :=
    (hBA q fun h => hq (hsub h)).self_of_nhds.symm
  have h2 := (D.isSplit_fixedTerm s).term_outer hA hB h1 hq
  refine ⟨_, hB.isConnectionPath_timeSlice.isConnection q.1, h2, ?_⟩
  rw [partialTerm, (D.isSplit hr s).term_outer hA hB h1 hq, h2, sub_self, smul_zero, add_zero]

/-- The part of the sum off the set `K` and off the perturbation of the slices. -/
def freePart (K : Set M) : Set M :=
  {x | x ∉ K ∧ ∀ q ∉ tubeBox D.sum.tube (D.sum.size 2), D.sum.outer q = x →
    ∃ p, ‖p.2‖ < D.sum.size 2 ∧ D.sum.tube p = q.2}

/-- **The discs.**  The holonomies of the models on the ends around their boundaries are not close
to one. -/
theorem exists_discs [SigmaCompactSpace M] [ConnectedSpace N.Slice]
    (hE : Module.finrank ℝ E = 4) (hN : N.term.IsRegular)
    (hT : ∀ B, N.term.IsCritical B →
      N.bundle.HasTwist (D.sum.tube '' {p | ‖p.2‖ < D.sum.size 2}) B)
    {K : Set M} (hD : D.HasDiscsOff K) {𝓑 : Set (M → FormSpace)} {R : ℝ}
    (h𝓑 : ∀ B ∈ 𝓑, ∃ x : ∀ k, (W.toEnd k).term.CriticalClass, ∀ k t y,
      R < (W.toEnd k).toEnd.sign * t →
        B ((W.toEnd k).toEnd.map (t, y)) = liftForm ((x k).out.1 y)) :
    ∃ c > 0, ∃ a : ℝ, ∀ t, ∃ (T₁ : MetricFrame I M 4) (F₁ : QuaternionBundle T₁) (k : T₁.Index)
      (q : ℂ × ℂ → M), F.IsIdentification F₁.toMetricBundle (.refl M) ∧ T₁.IsDiscFamily k q ∧
        MapsTo q (closedBall 0 1) (D.freePart K) ∧ ∀ w ∈ closedBall (0 : ℂ) 1,
          (∀ s, t < W.time (rim q w s)) ∧ (∀ s, ∑ i, T₁.coeff i (rim q w s)
            (mfderiv 𝓘(ℝ) I (rim q w) s (1 : ℝ)) ^ 2 ≤ a ^ 2) ∧
          ∀ B ∈ 𝓑, c ≤ ‖PropertyP.transport (F₁.alongCurve k B (rim q w)) 1 - 1‖ := by
  have : Finite N.CriticalClass := N.term.finite_criticalClass hN
  choose c hc h1 using fun x : N.CriticalClass =>
    (D.isSplit one_pos 0).exists_le_norm_transport_sub_one x.out.2 (hT _ x.out.2)
  obtain ⟨c₀, hc₀, hc₀c⟩ : ∃ c₀ > 0, ∀ x, c₀ ≤ c x := by
    obtain ⟨C, hC⟩ := Finite.exists_le fun x => (c x)⁻¹
    exact ⟨(max C 1)⁻¹, by positivity, fun x =>
      inv_le_of_inv_le₀ (hc x) ((hC x).trans (le_max_left C 1))⟩
  obtain ⟨a₀, ha₀, h2, h3⟩ := (D.isSplit one_pos 0).exists_endAt_eq
  obtain ⟨a, ha⟩ := hD
  refine ⟨c₀, hc₀, a, fun t => ?_⟩
  obtain ⟨q, hq, ⟨V, hV, hV', hi, hd⟩, hqO, hqw⟩ := ha (|t| + a₀ + |R|)
  obtain ⟨T₁, F₁, k, hT₁, hF₁, hk⟩ := F.exists_isDiscFamily hE hq hV hV' hi hd
  refine ⟨T₁, F₁, k, q, hF₁, hk, fun p hp => ⟨(hqO p hp).1, fun q' hq' h => ?_⟩, fun w hw => ?_⟩
  · obtain ⟨z, v, hv, h4⟩ := (hqO p hp).2 q'.1 q'.2 hq' h
    exact ⟨(z, v), hv, h4⟩
  obtain ⟨h4, t', ν, z, v, ht', hν, h5⟩ := hqw w hw
  have ht := le_abs_self t
  have ht0 := abs_nonneg t
  have hR := le_abs_self R
  have hR0 := abs_nonneg R
  -- the boundaries lie on one end
  have h6 : (∀ y, t < W.time (D.sum.outer (t', y))) ∧ ∀ B ∈ 𝓑, ∃ x : N.CriticalClass,
      ∀ y, B (D.sum.outer (t', y)) = liftForm (x.out.1 y) := by
    rcases lt_abs.1 ht' with h | h
    · have hσ : 0 < t' - a₀ := by linarith
      have h7 (y : N.Slice) : D.sum.outer (t', y) = (W.endAt (.inr 0)).map (t' - a₀, y) := by
        have h8 := h3 _ hσ y
        rw [sub_add_cancel] at h8
        exact h8.symm
      refine ⟨fun y => ?_, fun B hB => (h𝓑 B hB).elim fun x hx => ⟨x (.inr 0), fun y =>
        (congrArg B (h7 y)).trans (hx (.inr 0) _ y ?_)⟩⟩
      · have h8 := W.isEndSystem.apply_map (.inr 0) (t' - a₀, y)
          (((W.endAt (.inr 0)).mem_source_map _).2 (by simpa using hσ))
        rw [h7]
        refine lt_of_lt_of_eq ?_ (h8.trans (one_mul _)).symm
        linarith
      · refine lt_of_lt_of_eq ?_ (one_mul _).symm
        linarith
    · have hσ : t' + a₀ < 0 := by linarith
      have h7 (y : N.Slice) : D.sum.outer (t', y) = (W.endAt (.inl 0)).map (t' + a₀, y) := by
        have h8 := h2 _ hσ y
        rw [add_sub_cancel_right] at h8
        exact h8.symm
      refine ⟨fun y => ?_, fun B hB => (h𝓑 B hB).elim fun x hx => ⟨x (.inl 0), fun y =>
        (congrArg B (h7 y)).trans (hx (.inl 0) _ y ?_)⟩⟩
      · have h8 := W.isEndSystem.apply_map (.inl 0) (t' + a₀, y)
          (((W.endAt (.inl 0)).mem_source_map _).2 (by simp; linarith))
        rw [h7]
        refine lt_of_lt_of_eq ?_ (h8.trans (neg_one_mul _)).symm
        linarith
      · refine lt_of_lt_of_eq ?_ (neg_one_mul _).symm
        linarith
  refine ⟨fun s => (h5 s).2 ▸ h6.1 _, fun s => ?_, fun B hB => ?_⟩
  · refine (Finset.sum_congr rfl fun i _ => ?_).trans_le (h4 s)
    congr 1
    refine congrFun (congrFun (T.eq_of_sum_smul_frame_eq (x := rim q w s)
      (A := fun _ i => T₁.coeff i (rim q w s) (mfderiv 𝓘(ℝ) I (rim q w) s (1 : ℝ)))
      (B := fun _ i => T.coeff i (rim q w s) (mfderiv 𝓘(ℝ) I (rim q w) s (1 : ℝ))) fun i => ?_) i) i
    rw [T.sum_coeff_smul, ← hT₁, T₁.sum_coeff_smul]
  · obtain ⟨x, hx⟩ := h6.2 B hB
    refine (hc₀c x).trans (h1 x T₁ F₁ k B (rim q w) t' ν z v hF₁ ?_ (fun s => ?_) (fun s => ?_) ?_
      hν h5 hx)
    · exact hq.comp (((contDiff_circleMap 0 1).comp (contDiff_const.mul contDiff_id)).prodMk
        contDiff_const).contMDiff
    · rw [rim, rim, mul_add, mul_one, periodic_circleMap]
    · refine hk.mapsTo ?_
      rw [mem_closedBall_zero_iff] at hw ⊢
      exact max_le (by simp) hw
    · linarith

/-- **Near a vertex there are no solutions with little energy**, also for metrics which are changed
off the opposite line. -/
theorem eventually_not_energy_le [ConnectedSpace N.Slice] (hE : Module.finrank ℝ E = 4)
    (hN : N.term.IsRegular) (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ x ∈ U, 0 < W.time x)
    (hT : ∀ B, N.term.IsCritical B →
      N.bundle.HasTwist (D.sum.tube '' {p | ‖p.2‖ < D.sum.size 2}) B)
    (hj : j ≠ 2) (hD : D.HasDiscs j) {K : Set M} (hK : IsCompact K) (hKD : K ⊆ D.affinePart j)
    (b : ℝ) : ∀ᶠ s in comap Real.sigmoid (𝓝 ((j : ℕ) : ℝ)), ∀ r > 0, ∀ c ∈ Icc (0 : ℝ) 1,
      ∀ G : T.Stretch, (∀ x ∉ K, G.toFun x = (D.metric s).toFun x) →
        (∀ x ∈ K, G.distortion x ≤ b) → ∀ A, F.IsConnection A → (∀ x (m : Fin 3),
          (F.stretch G).selfDualCurvature (G.components A) m x +
            D.partialTerm r s c A x m.succ = 0) →
              ¬ ∀ᶠ R in atTop, W.energy A R ≤ Real.pi ^ 2 / 2 := by
  borelize ProjectivePlane
  have : SigmaCompactSpace M :=
    ⟨⟨fun m => {x | W.time x ≤ m}, fun m => W.isEndSystem.isCompact_le m,
      eq_univ_of_forall fun x => mem_iUnion.2 (exists_nat_ge (W.time x))⟩⟩
  have (k : Fin 1 ⊕ Fin 1) : ConnectedSpace (W.toEnd k).toEnd.Slice := by
    rcases k with k | k <;> exact inferInstanceAs (ConnectedSpace N.Slice)
  obtain ⟨𝓑, h𝓑, h1⟩ := W.isEndSystem.exists_hasQuietEnds (Φ := W.toEnd)
    (by rintro (k | k) <;> exact hN) hM
  obtain ⟨R, hR⟩ := (D.isOver 1).isAdapted
  rw [(D.isOver 1).fixedTerm_eq] at hR
  obtain ⟨c₀, hc₀, a, h2⟩ := D.exists_discs hE hN hT hD fun B hB => h𝓑.exists_eq hB
  let ι := {z : (ℝ × ℝ × ℝ) × T.Stretch // 0 < z.1.2.1 ∧ z.1.2.2 ∈ Icc (0 : ℝ) 1 ∧
    (∀ x ∉ K, z.2.toFun x = (D.metric z.1.1).toFun x) ∧ ∀ x ∈ K, z.2.distortion x ≤ b}
  let l : Filter ι := comap (fun z => z.1.1.1) (comap Real.sigmoid (𝓝 ((j : ℕ) : ℝ)))
  obtain ⟨e, he, he'⟩ := D.exists_isPinched hj hK hKD (l := l) (s := fun z => z.1.1.1)
    (r := fun z => z.1.1.2.1) (c := fun z => z.1.1.2.2) (G := fun z => z.1.2) tendsto_comap
    (fun z => z.2.1) (fun z => z.2.2.1) (fun z => z.2.2.2.1) (fun z => z.2.2.2.2)
  choose T' F' Q' hS using fun z : ι => D.exists_isSplit z.2.1 z.1.1.1 z.1.1.2.2 hK hKD z.2.2.2.1
  let p : latitudeFrame.piece (some j) := ⟨chartInv j 0, chartInv_mem_affine j 0⟩
  have h3 := integral_chargeDensity_zero
  have h4 := he.eventually_not_energy_le (p := p) hE (by simp) hS hasOuterExtension_latitudeFrame
    (h3.trans_lt (by linarith [sq_pos_of_pos Real.pi_pos]))
    ((h1 _ R hR).mono (singleton_subset_iff.2 hR)) (fun z A hA x hx => ?_)
    (O := D.freePart (D.line j)) (fun L hL hLc => he' L hLc (disjoint_left.2 fun x hx => (hL hx).1))
    (fun z A hA x hx => ?_) hc₀ h2
  · rw [h3] at h4
    filter_upwards [eventually_comap.1 h4] with s hs r hr c hc G hG hGb
    exact hs ⟨((s, r, c), G), hr, hc, hG, hGb⟩ rfl
  · obtain ⟨q, hq, rfl⟩ := (hS z).mem_cylinderPart hx
    exact (D.exists_partialTerm_outer z.2.1 _ _ hA hq).choose_spec.2.2
  · obtain ⟨hx, q, hq, rfl⟩ := hx
    obtain ⟨B, hB, h5, h6⟩ := D.exists_partialTerm_outer z.2.1 z.1.1.1 z.1.1.2.2 hA hq
    obtain ⟨p, hp, hpq⟩ := hx.2 q hq rfl
    rw [h6, h5, ← hpq, (hS z).sliceTerm_eq_zero hB hp.le]
    exact PiLp.ext (Fin.cases rfl fun _ => rfl)

end LatitudeSum

end FurtherProofs.InstantonKnot
