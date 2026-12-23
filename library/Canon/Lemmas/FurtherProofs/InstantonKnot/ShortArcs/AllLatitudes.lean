/-
The solutions of low energy for all circles of latitude.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.ClassCharge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.HasLowest
import Canon.Lemmas.FurtherProofs.InstantonKnot.ShortArcs.Reflected
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.LatitudeRegular

/-!
# The solutions of low energy for all circles of latitude

A four-manifold is joined from a cylinder and the projective plane along a circle of latitude.  We
follow the circle from one vertex of the plane to another one.  On this path there is one solution
of low energy for each critical class of the slice.  Near the vertices there is none, also if the
metrics are moved to their images under the reflections in the lines of the plane.

## Main result

* `FurtherProofs.InstantonKnot.LatitudeSum.IsThin.exists_hasLowest_of_eventually`: the path.
* `FurtherProofs.InstantonKnot.LatitudeSum.IsThin.exists_hasLowest`: the path and the reflected
  metrics.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold MeasureTheory Filter Module Kirby
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- A smooth function which is constant before and after an interval.  Where its values lie between
`a'` and `b'` it is the identity. -/
private theorem exists_clamp {a a' b' b : ℝ} (h : a < a') (h' : a' < b') (h'' : b' < b) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ t ≤ a, f t = a) ∧ (∀ t ≥ b, f t = b) ∧
      (∀ t ∈ Icc a' b', f t = t) ∧ ∀ t, f t ∈ Ioo a' b' → t ∈ Ioo a' b' := by
  have h1 (t : ℝ) : Real.smoothTransition ((t - b') / (b - b')) = 0 ∨ b' < t := by
    rcases le_or_gt t b' with ht | ht
    · exact .inl (Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)))
    · exact .inr ht
  have h2 (t : ℝ) : Real.smoothTransition ((a' - t) / (a' - a)) = 0 ∨ t < a' := by
    rcases le_or_gt a' t with ht | ht
    · exact .inl (Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)))
    · exact .inr ht
  refine ⟨fun t => t + (a - t) * Real.smoothTransition ((a' - t) / (a' - a)) +
    (b - t) * Real.smoothTransition ((t - b') / (b - b')), ?_, fun t ht => ?_, fun t ht => ?_,
      fun t ht => ?_, fun t ht => ?_⟩
  · have h3 : ContDiff ℝ ∞ fun t : ℝ => Real.smoothTransition ((a' - t) / (a' - a)) :=
      Real.smoothTransition.contDiff.comp (by fun_prop)
    have h4 : ContDiff ℝ ∞ fun t : ℝ => Real.smoothTransition ((t - b') / (b - b')) :=
      Real.smoothTransition.contDiff.comp (by fun_prop)
    fun_prop
  · dsimp only
    rw [(h1 t).resolve_right (by linarith), Real.smoothTransition.one_of_one_le
      ((one_le_div (by linarith)).2 (by linarith))]
    ring
  · dsimp only
    rw [(h2 t).resolve_right (by linarith), Real.smoothTransition.one_of_one_le
      ((one_le_div (by linarith)).2 (by linarith))]
    ring
  · dsimp only
    rw [(h2 t).resolve_right (by linarith [ht.1]), (h1 t).resolve_right (by linarith [ht.2])]
    ring
  · have h3 := Real.smoothTransition.nonneg ((a' - t) / (a' - a))
    have h4 := Real.smoothTransition.le_one ((a' - t) / (a' - a))
    have h5 := Real.smoothTransition.nonneg ((t - b') / (b - b'))
    have h6 := Real.smoothTransition.le_one ((t - b') / (b - b'))
    dsimp only at ht
    by_contra hc
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hc
    rcases hc with hc | hc
    · rw [(h1 t).resolve_right (by linarith)] at ht
      nlinarith [ht.1]
    · rw [(h2 t).resolve_right (by linarith)] at ht
      nlinarith [ht.2]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {N : SliceDatum (𝓡 3)} {W : F.Cobordism (fun _ : Fin 1 => N) fun _ : Fin 1 => N}

namespace LatitudeSum

variable {D : LatitudeSum W} [MeasurableSpace ProjectivePlane] [BorelSpace ProjectivePlane]

open SliceDatum (limits)

/-- **The solutions of low energy for all circles of latitude.**  The path `g` runs from near one
vertex to near another one, so near that given properties hold there.  There is one solution of low
energy for each critical class. -/
theorem IsThin.exists_hasLowest_of_eventually [ConnectedSpace N.Slice] (hD : D.IsThin)
    (hE : finrank ℝ E = 4) (hN : N.term.IsRegular)
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ x ∈ U, 0 < W.time x)
    (hT : ∀ B, N.term.IsCritical B →
      N.bundle.HasTwist (D.sum.tube '' {p | ‖p.2‖ < D.sum.size 2}) B)
    (hi : ∀ B, N.term.IsCritical B → N.bundle.IsIrreducible B)
    (hd : ∀ j : Fin 2, D.HasDiscs j.castSucc) {p : Fin 2 → ℝ → Prop}
    (hp : ∀ j : Fin 2, ∀ᶠ s in comap Real.sigmoid (𝓝 ((j : ℕ) : ℝ)), p j s) :
    ∃ r > 0, ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ t ≤ -1 / 2, g t = g (-1)) ∧
      (∀ t ≥ 1 / 2, g t = g 1) ∧
      W.HasLowest (((D.family r).problem fun _ _ => ()).comp fun l : Unit × ℝ => g l.2)
        (Real.pi ^ 2 / 2) {x | ∃ s, x = limits s s} ∧ ∀ j : Fin 2, p j (g (2 * (j : ℕ) - 1)) := by
  have : SigmaCompactSpace M :=
    ⟨⟨fun m => {x | W.time x ≤ m}, fun m => W.isEndSystem.isCompact_le m,
      eq_univ_of_forall fun x => mem_iUnion.2 (exists_nat_ge (W.time x))⟩⟩
  have h0 : Tendsto Real.sigmoid atBot (𝓝 (((0 : Fin 2).castSucc : ℕ) : ℝ)) := by
    simpa using Real.tendsto_sigmoid_atBot
  have h1 : Tendsto Real.sigmoid atTop (𝓝 (((1 : Fin 2).castSucc : ℕ) : ℝ)) := by
    simpa using Real.tendsto_sigmoid_atTop
  have h2 (j : Fin 2) := (hp j).and (D.eventually_not_energy_le hE hN hM hT
    j.castSucc_lt_last.ne (hd j) isCompact_empty (empty_subset _) 0)
  obtain ⟨a₀, ha₀⟩ := eventually_atBot.1 (tendsto_iff_comap.1 h0 (h2 0))
  obtain ⟨b₀, hb₀⟩ := eventually_atTop.1 (tendsto_iff_comap.1 h1 (h2 1))
  have : Finite N.CriticalClass := N.term.finite_criticalClass hN
  choose t ht using fun s : N.CriticalClass => hD.exists_parameter s.out (hT _ s.out.2)
  obtain ⟨m, hm⟩ := Finite.exists_le fun s => |t s|
  obtain ⟨δ, hδ, hmδ⟩ : ∃ δ > 0, m < δ := ⟨max m 0 + 1, by linarith [le_max_right m 0],
    by linarith [le_max_left m 0]⟩
  have htδ (s) : t s ∈ Ioo (-δ) δ := abs_lt.1 ((hm s).trans_lt hmδ)
  obtain ⟨a, ha, haδ⟩ : ∃ a ≤ a₀, a < -δ := ⟨min a₀ (-δ) - 1, by linarith [min_le_left a₀ (-δ)],
    by linarith [min_le_right a₀ (-δ)]⟩
  obtain ⟨b, hb, hδb⟩ : ∃ b ≥ b₀, δ < b := ⟨max b₀ δ + 1, by linarith [le_max_left b₀ δ],
    by linarith [le_max_right b₀ δ]⟩
  have hab : a < b := by linarith
  have htab (s) : t s ∈ Ioo a b := ⟨haδ.trans (htδ s).1, (htδ s).2.trans hδb⟩
  -- the axis is cut off so close that this does not matter between `a` and `b`
  have hsin (s : ℝ) : 0 < Real.sin (Real.pi * s.sigmoid) := Real.sin_pos_of_pos_of_lt_pi
    (by positivity [s.sigmoid_pos]) (mul_lt_of_lt_one_right Real.pi_pos s.sigmoid_lt_one)
  obtain ⟨r, hr, hrs⟩ : ∃ r > 0, ∀ s ∈ Icc a b, r < Real.sin (Real.pi * s.sigmoid) / 2 := by
    obtain ⟨s₀, -, h3⟩ := (isCompact_Icc (a := a) (b := b)).exists_isMinOn (nonempty_Icc.2 hab.le)
      (f := fun s : ℝ => Real.sin (Real.pi * s.sigmoid)) (by fun_prop)
    refine ⟨Real.sin (Real.pi * s₀.sigmoid) / 4, by linarith [hsin s₀], fun s hs => ?_⟩
    have h4 : Real.sin (Real.pi * s₀.sigmoid) ≤ Real.sin (Real.pi * s.sigmoid) := h3 hs
    linarith [hsin s₀]
  have hN' (k : Fin 1 ⊕ Fin 1) :
      (Sum.elim (fun _ => N) (fun _ => N) k : SliceDatum (𝓡 3)).term.IsRegular := by
    rcases k with k | k <;> exact hN
  have hS (k : Fin 1 ⊕ Fin 1) :
      ConnectedSpace (Sum.elim (fun _ => N) (fun _ => N) k : SliceDatum (𝓡 3)).Slice := by
    rcases k with k | k <;> exact inferInstanceAs (ConnectedSpace N.Slice)
  have hlim (x : ∀ k : Fin 1 ⊕ Fin 1,
      (Sum.elim (fun _ => N) (fun _ => N) k : SliceDatum (𝓡 3)).CriticalClass) :
      ∃ s s' : N.CriticalClass, x = limits s s' := ⟨x (.inl 0), x (.inr 0), funext fun k => by
    rcases k with k | k <;> obtain rfl := Subsingleton.elim k 0 <;> rfl⟩
  have hbet (s s' : N.CriticalClass) :
      W.between (fun _ => s) (fun _ => s') = QuaternionBundle.Ends.withLimits W (limits s s') := by
    refine congrArg (QuaternionBundle.Ends.withLimits W) (funext fun k => ?_)
    rcases k with k | k <;> rfl
  have hone (s : ℝ) (A : M → FormSpace) (x : M) :
      D.partialTerm r s 1 A x = (D.family r).term s A x := by
    rw [partialTerm, one_smul, add_sub_cancel]
  have hz {x z} (hz : z ∈ ((D.family r).problem fun _ _ => ()).solutions
      {z | z.2 ∈ W.withLimits x}) (he : W.limitEnergy x (F.charge z.2) ≤ Real.pi ^ 2 / 2) :
      D.IsLow r z ∧ z.1 ∈ Ioo a b := by
    have h3 := (QuaternionBundle.Ends.eventually_energy_le_iff hN' hz.1.isField.1 hz.2
      ((D.isOver r).isAdapted.exists_isSolutionAfter hz.1.isField.1 hz.1.equation_eq_zero)).2 he
    refine ⟨⟨hz.1, h3⟩, ?_⟩
    have h4 (h : ∀ A, F.IsConnection A → (∀ x (m : Fin 3),
        (F.stretch (D.metric z.1)).selfDualCurvature ((D.metric z.1).components A) m x +
          D.partialTerm r z.1 1 A x m.succ = 0) →
            ¬∀ᶠ R in atTop, W.energy A R ≤ Real.pi ^ 2 / 2) : False :=
      h z.2 hz.1.isField.1 (fun x m => by
        rw [hone]
        exact IsLow.selfDualCurvature_add_eq_zero ⟨hz.1, h3⟩ x m) h3
    by_contra hc
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hc
    rcases hc with hc | hc
    · exact h4 ((ha₀ z.1 (hc.trans ha)).2 r hr 1 ⟨zero_le_one, le_rfl⟩ (D.metric z.1)
        (fun _ _ => rfl) fun _ h => h.elim)
    · exact h4 ((hb₀ z.1 (hb.le.trans hc)).2 r hr 1 ⟨zero_le_one, le_rfl⟩ (D.metric z.1)
        (fun _ _ => rfl) fun _ h => h.elim)
  -- the solution for each class, and its energy
  have hA (s : N.CriticalClass) : ∃ A ∈ QuaternionBundle.Ends.withLimits W (limits s s),
      D.IsLow r (t s, A) ∧ W.limitEnergy (limits s s) (F.charge A) = Real.pi ^ 2 / 2 := by
    obtain ⟨A, h3, h4, h5⟩ := (ht s r hr).1 (hrs _ (Ioo_subset_Icc_self (htab s))).le
    have h6 : (⟦s.out⟧ : N.CriticalClass) = s := Quotient.out_eq s
    rw [h6, hbet] at h3
    have hsol := (D.isOver r).isAdapted.exists_isSolutionAfter (P := D.family r) (l := t s)
      h4.isSolution.isField.1 h4.isSolution.equation_eq_zero
    exact ⟨A, h3, h4, tendsto_nhds_unique (W.tendsto_energy h4.isSolution.isField.1 h3 hsol
      (QuaternionBundle.Ends.integrable_chargeDensity hN' h4.isSolution.isField.1 h3 hsol))
        (tendsto_const_nhds.congr' (h5.mono fun _ h => h.symm))⟩
  choose A hAs hAl hAe using hA
  have key {x z} (h : z ∈ ((D.family r).problem fun _ _ => ()).solutions
      {z | z.2 ∈ W.withLimits x}) (he : W.limitEnergy x (F.charge z.2) ≤ Real.pi ^ 2 / 2) :
      ∃ s, x = limits s s ∧ z.1 = t s ∧ F.IsGaugeEquivalent z.2 (A s) := by
    obtain ⟨h3, h4⟩ := hz h he
    obtain ⟨s, s', rfl⟩ := hlim x
    have h5 : (⟦s.out⟧ : N.CriticalClass) = s := Quotient.out_eq _
    have h6 := (ht s r hr).2 z h3 (hrs _ (Ioo_subset_Icc_self h4)).le s'
    rw [h5] at h6
    obtain ⟨h7, rfl, h8⟩ := h6 ((hbet _ _).symm.subset h.2)
    exact ⟨s', rfl, h7, h8 (t s', A s') (hAl s') rfl s' ((hbet _ _).symm.subset (hAs s'))⟩
  have hcharge' {A B : M → FormSpace} (hA : F.IsConnection A) (h : F.IsGaugeEquivalent A B) :
      F.charge B = F.charge A := by
    obtain ⟨u, hu, rfl⟩ := h
    exact QuaternionBundle.charge_gaugeTransform hA hu
  have hlow : W.HasLowest ((D.family r).problem fun _ _ => ()) (Real.pi ^ 2 / 2)
      {x | ∃ s, x = limits s s} := by
    refine ⟨fun {x z} h he => ?_, ?_, fun {x z z'} h h' he he' => ?_⟩
    · obtain ⟨s, rfl, h3, h4⟩ := key h he
      refine ⟨⟨s, rfl⟩, ?_, ?_⟩
      · rw [← hcharge' h.1.isField.1 h4]
        exact hAe s
      · obtain ⟨h5, h6⟩ := hz h he
        refine hD.isRegular hN s.out (hi _ s.out.2) hr h5 (hrs _ (Ioo_subset_Icc_self h6))
          (y := s) ?_
        rw [Quotient.out_eq]
        exact (hbet _ _).symm.subset h.2
    · rintro x ⟨s, rfl⟩
      exact ⟨(t s, A s), ⟨(hAl s).isSolution, hAs s⟩, (hAe s).le⟩
    · obtain ⟨s, rfl, h3, h4⟩ := key h he
      obtain ⟨s', h5, h6, h7⟩ := key h' he'
      obtain rfl : s = s' := congrFun h5 (.inl 0)
      exact ⟨h3.trans h6.symm, h4.trans h7.symm⟩
  obtain ⟨g, hg, hga, hgb, hgi, hgi'⟩ := exists_clamp haδ (neg_lt_self hδ) hδb
  have h3 (u : ℝ) (hu : u ≤ -1 / 2) : g ((b - a) * u + (a + b) / 2) = a := hga _ (by nlinarith)
  have h4 (u : ℝ) (hu : u ≥ 1 / 2) : g ((b - a) * u + (a + b) / 2) = b := hgb _ (by nlinarith)
  refine ⟨r, hr, fun u => g ((b - a) * u + (a + b) / 2), by fun_prop,
    fun u hu => (h3 u hu).trans (h3 (-1) (by norm_num)).symm,
    fun u hu => (h4 u hu).trans (h4 1 (by norm_num)).symm,
    hlow.comp isOpen_Ioo (fun t ht => hgi t (Ioo_subset_Icc_self ht)) hgi' (fun x z h he => ?_)
      (by linarith) _, fun j => ?_⟩
  · obtain ⟨s, -, h5, -⟩ := key h he
    exact h5 ▸ htδ s
  · obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · exact (congrArg (p 0) (h3 _ (by norm_num))).mpr (ha₀ a ha).1
    · exact (congrArg (p 1) (h4 _ (by norm_num))).mpr (hb₀ b hb).1

/-- **The solutions of low energy for all circles of latitude.**  The path `g` runs from one vertex
to another one.  There is one solution of low energy for each critical class.  On the paths from the
ends of `g` to the reflected metrics there are none. -/
theorem IsThin.exists_hasLowest [ConnectedSpace N.Slice] (hD : D.IsThin) (hE : finrank ℝ E = 4)
    (hN : N.term.IsRegular) (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ x ∈ U, 0 < W.time x)
    (hT : ∀ B, N.term.IsCritical B →
      N.bundle.HasTwist (D.sum.tube '' {p | ‖p.2‖ < D.sum.size 2}) B)
    (hi : ∀ B, N.term.IsCritical B → N.bundle.IsIrreducible B)
    (hd : ∀ j : Fin 2, D.HasDiscs j.castSucc) {ρ : Fin 2 → M ≃ₘ⟮I, I⟯ M}
    (hρ : ∀ j : Fin 2, D.IsReflection j.castSucc (ρ j)) :
    ∃ r > 0, ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ t ≤ -1 / 2, g t = g (-1)) ∧
      (∀ t ≥ 1 / 2, g t = g 1) ∧
      W.HasLowest (((D.family r).problem fun _ _ => ()).comp fun l : Unit × ℝ => g l.2)
        (Real.pi ^ 2 / 2) {x | ∃ s, x = limits s s} ∧
      ∀ (j : Fin 2) (G' : T.Stretch), (∀ x, (G'.toFun x).PosDef) →
        (T.stretch G').IsIsometry (T.stretch (D.metric (g (2 * (j : ℕ) - 1))))
          (ρ j).toHomeomorph.toOpenPartialHomeomorph → ∀ c ∈ Icc (0 : ℝ) 1, ∀ G : T.Stretch,
            (∀ x, G.toFun x = (1 - c) • (D.metric (g (2 * (j : ℕ) - 1))).toFun x + c • G'.toFun x) →
              ∀ A, F.IsConnection A → (∀ x (m : Fin 3),
                (F.stretch G).selfDualCurvature (G.components A) m x +
                  (D.family r).term (g (2 * (j : ℕ) - 1)) A x m.succ = 0) →
                    ¬∀ᶠ R in atTop, W.energy A R ≤ Real.pi ^ 2 / 2 := by
  obtain ⟨r, hr, g, hg, h0, h1, h2, h3⟩ := hD.exists_hasLowest_of_eventually hE hN hM hT hi hd
    fun j => (hρ j).eventually_not_energy_le hE hN hM hT j.castSucc_lt_last.ne (hd j)
  refine ⟨r, hr, g, hg, h0, h1, h2, fun j G' hG' h5 c hc G hG A hA h6 =>
    h3 j G' hG' h5 r hr 1 ⟨zero_le_one, le_rfl⟩ c hc G hG A hA fun x m => ?_⟩
  rw [partialTerm, one_smul, add_sub_cancel]
  exact h6 x m

end LatitudeSum

end FurtherProofs.InstantonKnot
