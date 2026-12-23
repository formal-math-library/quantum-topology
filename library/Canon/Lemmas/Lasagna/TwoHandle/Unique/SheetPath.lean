/-
The sheets of the stages of a transverse isotopy.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Exists.Extract
import Canon.Lemmas.Lasagna.TwoHandle.Unique.Defs
import Canon.Lemmas.Lasagna.TwoHandle.Unique.LocalPath

/-!
# The sheets along a transverse isotopy

A standard filling is flat near the cocores.  Along an isotopy of standard fillings through
transverse ones the sheets of the stages can be followed in the time: they exist near every time,
and their labels continue along the interval.

## Main results

* `Lasagna.HandleChart.IsStandard.isFlatNear`: standard fillings are flat near the cocores.
* `Lasagna.HandleChart.exists_sheetPath`: the sheets of the stages.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Filter

noncomputable section

namespace Lasagna

/-- A smooth time that is the identity up to `1`, stays at least `1` from there on and never
passes `3 / 2`. -/
def cappedTime (t : ℝ) : ℝ := t + Real.smoothTransition (2 * t - 2) * (3 / 2 - t)

/-- The capped time is smooth. -/
theorem contDiff_cappedTime : ContDiff ℝ ∞ cappedTime :=
  contDiff_id.add ((Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul (contDiff_const.sub contDiff_id))

/-- Up to `1` the capped time is the identity. -/
theorem cappedTime_of_le {t : ℝ} (ht : t ≤ 1) : cappedTime t = t := by
  simp [cappedTime, Real.smoothTransition.zero_of_nonpos (by linarith : 2 * t - 2 ≤ 0)]

/-- The capped time never passes `3 / 2`. -/
theorem cappedTime_le (t : ℝ) : cappedTime t ≤ 3 / 2 := by
  rcases le_or_gt (3 / 2) t with h | h
  · simp [cappedTime, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 * t - 2)]
  · unfold cappedTime
    nlinarith [Real.smoothTransition.le_one (2 * t - 2)]

/-- The capped time does not change the stages of a time with flattened ends. -/
theorem smoothTransition_cappedTime (t : ℝ) :
    Real.smoothTransition (cappedTime t) = Real.smoothTransition t := by
  rcases le_or_gt t 1 with h | h
  · rw [cappedTime_of_le h]
  have h1 : 1 ≤ cappedTime t := by
    unfold cappedTime
    nlinarith [Real.smoothTransition.le_one (2 * t - 2),
      Real.smoothTransition.nonneg (2 * t - 2)]
  rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le h.le]

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W} {ι : Type} [Finite ι]
  {Ls : ι → SphereLink}

namespace HandleChart

variable {H : HandleChart o g η T} {k k' : (Fin m → ℕ) × (Fin m → ℕ)} {r r' : ℝ}
  {F G G' : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls}

/-- **Standard fillings are flat near the cocores**, and their balls are away from them. -/
theorem IsStandard.isFlatNear {D : Diagram Ls (cable T k)}
    (hF : H.IsStandard r D F) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) :
    H.IsFlatNear k ε F.surface ∧ ∀ j i, ∀ q ∈ handleTube ε, H i q ∉ (F.ball j).image := by
  obtain ⟨hr, hb, hc, hf, hn⟩ := hF
  have hout : ∀ i, ∀ q ∈ handleTube ε, ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      g (r • p) ≠ H i q := fun i q hq p hp he => by
    refine H.notMem_ball' i q.1 q.2 ((mem_ball_zero_iff.1 hq.1).le.trans h1)
      (mem_ball_zero_iff.1 hq.2) ⟨r • p, mem_ball_zero_iff.2 ?_, he⟩
    rw [norm_smul, Real.norm_of_nonneg hr.1.le]
    exact (mul_le_of_le_one_right hr.1.le (mem_closedBall_zero_iff.1 hp)).trans_lt hr.2
  have hcore : ∀ (a : Strand k) (w' : ℂ) (i : Fin m), ‖w'‖ ≤ 2 - r → ∀ q ∈ handleTube ε,
      H a.1 (w', a.point) = H i q → a.1 = i ∧ (w', a.point) = q := fun a w' i hw' q hq he =>
    H.injective' _ _ _ ⟨mem_ball_zero_iff.2 (hw'.trans_lt (by linarith [hr.1])),
      mem_ball_zero_iff.2 a.norm_point_lt⟩ _ (handleTube_subset h1 hq) he
  have htube : ∀ (a : Strand k), ∀ w ∈ ball (0 : ℂ) ε, (w, a.point) ∈ handleTube ε :=
    fun a w hw => ⟨hw, mem_ball_zero_iff.2 a.norm_point_lt⟩
  have hle : ∀ w ∈ ball (0 : ℂ) ε, ‖w‖ ≤ 2 - r := fun w hw => by
    linarith [mem_ball_zero_iff.1 hw, hr.2]
  have hsame : ∀ (a b : Strand k) (w w' : ℂ), a.1 = b.1 → (w', b.point) = (w, a.point) →
      b = a ∧ w' = w := fun a b w w' hab he =>
    ⟨Strand.point_injective hab.symm (congrArg Prod.snd he), congrArg Prod.fst he⟩
  refine ⟨⟨h0, h1, fun _ => contDiffOn_const, fun _ => contDiffOn_const,
    fun a _ _ => a.norm_point_lt, fun a b _ _ hab he => Strand.point_injective hab he,
    fun a w _ => by simp [Manifold.graphNormalPart],
    fun i w hw x hx => ⟨fun h => ?_, ?_⟩, fun a w hw q hq => ⟨fun h => ?_, ?_⟩,
    fun a w hw x hx => ⟨fun h => ?_, ?_⟩⟩, fun j i q hq hqb => ?_⟩
  · rw [hc] at h
    rcases h with ⟨a, w', hw', he⟩ | ⟨p, hp, he⟩
    · obtain ⟨ha, hq⟩ := hcore a w' i hw' _ ⟨hw, mem_ball_zero_iff.2 hx⟩ he.symm
      exact ⟨a, ha, congrArg Prod.snd hq⟩
    · exact absurd he (hout i _ ⟨hw, mem_ball_zero_iff.2 hx⟩ p (D.carrier_subset' hp))
  · rintro ⟨a, rfl, rfl⟩
    rw [hc]
    exact Or.inl ⟨a, w, hle w hw, rfl⟩
  · rw [hf] at h
    rcases h with ⟨b, w', u, v, hw', hd, rfl⟩ | ⟨p, hp, rfl⟩
    · obtain ⟨hab, hw'q⟩ := hcore b w' a.1 hw' _ (htube a w hw) hq
      obtain ⟨rfl, rfl⟩ := hsame a b w w' hab.symm hw'q
      exact ⟨u, v, hd, by simp⟩
    · exact absurd hq (hout a.1 _ (htube a w hw) p.1.proj
        (D.carrier_subset' (D.surface.proj_mem_carrier_of_mem_frames hp).1))
  · rintro ⟨u, v, hd, rfl⟩
    rw [hf]
    exact Or.inl ⟨a, w, u, v, hle w hw, hd, by simp⟩
  · rw [hn] at h
    rcases h with ⟨b, w', hw', rfl⟩ | ⟨v, hv, rfl⟩
    · obtain ⟨hab, hw'q⟩ := hcore b w' a.1 hw' _ (htube a w hw) hx
      obtain ⟨rfl, rfl⟩ := hsame a b w w' hab.symm hw'q
      rfl
    · exact absurd hx (hout a.1 _ (htube a w hw) v.proj
        (D.carrier_subset' (D.surface.proj_mem_carrier_of_mem_normal hv)))
  · rintro rfl
    rw [hn]
    exact Or.inl ⟨a, w, hle w hw, rfl⟩
  · obtain ⟨p, hp, he⟩ := hqb
    rw [hb j p hp] at he
    exact hout i q hq _ (ball_subset_closedBall (D.image_subset' j (mem_image_of_mem _ hp))) he

/-- Times about one point of the line. -/
theorem isPreconnected_inter_ball {I : Set ℝ} (hI : I.OrdConnected) (c τ : ℝ) :
    IsPreconnected (I ∩ ball c τ) := by
  rw [Real.ball_eq_Ioo]
  exact (hI.inter ordConnected_Ioo).isPreconnected

/-- **The sheets of the stages of a transverse isotopy** between standard fillings, followed in
the time. -/
theorem exists_sheetPath (hm : IsHandleMaps o T g η) {ψ : ℝ → W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W}
    (hψ : G.IsIsotopyTo ψ G')
    (htr : ∀ u ∈ Icc (0 : ℝ) 1, H.IsTransverse (fun j => ψ u '' (G.ball j).image)
      (Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ u)) (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ u)) ''
        G.surface.frames))
    {D : Diagram Ls (cable T k)} (hG : H.IsStandard r D G)
    {D' : Diagram Ls (cable T k')} (hG' : H.IsStandard r' D' G') :
    k' = k ∧ ∃ (σ : CablePerm k) (ε : ℝ) (z : ℝ → Strand k → ℂ → ℂ)
      (ν : ℝ → Strand k → ℂ → ℂ × ℂ), H.IsSheetPath σ ε ψ z ν G G' := by
  classical
  obtain ⟨hψs, hψ0, hψb, hψB, hψc, hψf, hψn⟩ := id hψ
  set θ : ℝ → W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W := fun t => ψ (Real.smoothTransition t)
  have hθ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) (𝓡∂ 4) ∞ fun p : ℝ × W => θ p.1 p.2 :=
    hψs.comp ((Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  have hIcc : ∀ t, Real.smoothTransition t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  let S := G.surface
  let B : ι → Set W := fun j => (G.ball j).image
  obtain ⟨K₀, hK₀, hK₀i, hSK₀, hBK₀⟩ := G.exists_compact_interior
  set K := (fun p : ℝ × W => ψ p.1 p.2) '' (Icc (0 : ℝ) 1 ×ˢ K₀)
  have hK : IsCompact K := (isCompact_Icc.prod hK₀).image hψs.continuous
  have hKi : ∀ x ∈ K, (𝓡∂ 4).IsInteriorPoint x := by
    rintro _ ⟨⟨u, x⟩, ⟨-, hx⟩, rfl⟩
    exact (Set.ext_iff.1 ((ψ u).preimage_interior (by simp : (∞ : WithTop ℕ∞) ≠ 0)) x).2
      (hK₀i x hx)
  have hSK : ∀ t, θ t '' S.carrier ⊆ K := fun t => image_subset_iff.2 fun x hx =>
    ⟨(Real.smoothTransition t, x), ⟨hIcc t, hSK₀ hx⟩, rfl⟩
  have hBK : ∀ t j, θ t '' B j ⊆ K := fun t j => image_subset_iff.2 fun x hx =>
    ⟨(Real.smoothTransition t, x), ⟨hIcc t, hBK₀ j hx⟩, rfl⟩
  have hBc : ∀ j, IsCompact (B j) := fun j => (G.ball j).isCompact_image
  have hnhds : ∀ {t₀ : ℝ} {k₀ : (Fin m → ℕ) × (Fin m → ℕ)} {ρ : ℝ} {z₀ : Strand k₀ → ℂ → ℂ}
      {ν₀ : Strand k₀ → ℂ → ℂ × ℂ}, H.IsSheets ρ (S.push (θ t₀)) z₀ ν₀ →
      (∀ j i, ∀ q ∈ handleTube ρ, H i q ∉ θ t₀ '' B j) →
      ∃ (τ ε : ℝ) (Z : ℝ → Strand k₀ → ℂ → ℂ) (N : ℝ → Strand k₀ → ℂ → ℂ × ℂ),
        0 < τ ∧ 0 < ε ∧ H.IsSheetsOn θ S B (ball t₀ τ) ε Z N ∧
          ∀ a, ∀ w ∈ ball (0 : ℂ) ε, Z t₀ a w = z₀ a w ∧ N t₀ a w = ν₀ a w :=
    fun h hB => exists_isSheetsOn_nhds hm hθ hBc hK hKi hSK hBK h hB
  -- sheets near every time
  have hlocal : ∀ c, ∃ (τ ε : ℝ) (k₁ : (Fin m → ℕ) × (Fin m → ℕ))
      (Z : ℝ → Strand k₁ → ℂ → ℂ) (N : ℝ → Strand k₁ → ℂ → ℂ × ℂ),
        0 < τ ∧ H.IsSheetsOn θ S B (ball c τ) ε Z N := by
    intro c
    obtain ⟨G₁, hG₁, -, -⟩ := G.exists_isIsotopyTo (ψ := fun u => ψ (u * Real.smoothTransition c))
      (hψs.comp (((contDiff_id.mul contDiff_const).contMDiff.comp contMDiff_fst).prodMk
        contMDiff_snd)) (fun x => by simp [hψ0]) (fun u x hx => hψb _ x hx)
    have hB₁ : ∀ j, θ c '' B j = (G₁.ball j).image := fun j => by
      rw [← image_image_ball hG₁]
      simp [θ, B]
    obtain ⟨-, -, -, -, hc, hf, hn⟩ := id hG₁
    simp only [one_mul] at hc hf hn
    have hT : H.IsTransverse (fun j => (G₁.ball j).image) G₁.surface.frames := by
      rw [show (fun j => (G₁.ball j).image) = fun j => ψ (Real.smoothTransition c) ''
        (G.ball j).image from funext fun j => (hB₁ j).symm, ← hf]
      exact htr _ (hIcc c)
    obtain ⟨k₁, ρ, z₀, ν₀, hz₀, hBρ⟩ := H.exists_isSheets hm G₁ hT
    obtain ⟨τ, ε, Z, N, hτ, -, hZ, -⟩ := hnhds (t₀ := c) (hz₀.of_eq hc hf hn) fun j i q hq => by
      rw [hB₁]
      exact hBρ j i q hq
    exact ⟨τ, ε, k₁, Z, N, hτ, hZ⟩
  -- up to the time `0` the stages are `G`
  have hid : ∀ t ≤ 0, ⇑(θ t) = _root_.id := fun t ht => funext fun x => by
    simp [θ, Real.smoothTransition.zero_of_nonpos ht, hψ0]
  have hflat : ∀ t ≤ 0, ∀ ε, 0 < ε → ε ≤ 1 → H.IsSheets ε (S.push (θ t))
      (fun (a : Strand k) _ => a.point) (fun _ _ => (0, Complex.I)) ∧
      ∀ j i, ∀ q ∈ handleTube ε, H i q ∉ θ t '' B j := fun t ht ε h0 h1 => by
    refine ⟨(hG.isFlatNear h0 h1).1.of_eq ?_ ?_ ?_, fun j i q hq => ?_⟩
    · simp [Surface.push, hid t ht, S]
    · simp [Surface.push, hid t ht, S, tangentMap_id, Prod.map]
    · simp [Surface.push, hid t ht, S, tangentMap_id]
    · rw [hid t ht, image_id]
      exact (hG.isFlatNear h0 h1).2 j i q hq
  let Good : Set ℝ := {b | 0 < b ∧ ∃ (ε : ℝ) (Z : ℝ → Strand k → ℂ → ℂ)
    (N : ℝ → Strand k → ℂ → ℂ × ℂ), 0 < ε ∧ H.IsSheetsOn θ S B (Iio b) ε Z N ∧
      ∀ a, ∀ w ∈ ball (0 : ℂ) ε, Z 0 a w = a.point ∧ N 0 a w = (0, Complex.I)}
  have hbase : ∃ b, b ∈ Good := by
    obtain ⟨h1, h2⟩ := hflat 0 le_rfl 1 one_pos le_rfl
    obtain ⟨τ, ε, Z, N, hτ, hε, hZ, hZ0⟩ := hnhds (t₀ := 0) h1 h2
    have hJ : H.IsSheetsOn θ S B (Iio (0 : ℝ)) 1 (fun _ (a : Strand k) _ => a.point)
        (fun _ _ _ => (0, Complex.I)) :=
      ⟨fun _ => contDiffOn_const, fun _ => contDiffOn_const,
        fun t ht => (hflat t (mem_Iio.1 ht).le 1 one_pos le_rfl).1,
        fun t ht => (hflat t (mem_Iio.1 ht).le 1 one_pos le_rfl).2⟩
    obtain ⟨Z', N', hU, hZ'⟩ := hZ.exists_union hJ isOpen_ball isOpen_Iio
      (inter_comm _ _ ▸ isPreconnected_inter_ball ordConnected_Iio _ _) (t₁ := -(τ / 2))
      ⟨by simp [abs_of_pos hτ, hτ], by simp [hτ]⟩
    refine ⟨τ, hτ, _, Z', N', lt_min hε one_pos, ?_, fun a w hw => ?_⟩
    · refine ⟨fun a => (hU.contDiffOn a).mono (prod_mono ?_ subset_rfl),
        fun a => (hU.contDiffOn_field a).mono (prod_mono ?_ subset_rfl),
        fun t ht => hU.isSheets t ?_, fun t ht => hU.notMem t ?_⟩
      all_goals
        first
          | intro t ht
          | skip
        rcases lt_or_ge t 0 with h | h
        · exact Or.inr h
        · exact Or.inl (by rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_nonneg h]; exact ht)
    · obtain ⟨e1, e2⟩ := hZ' 0 (mem_ball_self hτ)
      rw [e1, e2]
      exact hZ0 a w (ball_subset_ball (min_le_left _ _) hw)
  obtain ⟨b, ⟨hb0, ε, Z, N, hε, hZ, hZ0⟩, hb⟩ : ∃ b ∈ Good, 2 ≤ b := by
    by_contra hne
    push Not at hne
    have hbdd : BddAbove Good := ⟨2, fun b hb => (hne b hb).le⟩
    obtain ⟨τ, ε', k₁, Z₁, N₁, hτ, hZ₁⟩ := hlocal (sSup Good)
    obtain ⟨b, hb, hbc⟩ := exists_lt_of_lt_csSup hbase
      (show sSup Good - τ < sSup Good by linarith)
    have hbs : b ≤ sSup Good := le_csSup hbdd hb
    obtain ⟨hb0, ε, Z, N, hε, hZ, hZ0⟩ := hb
    obtain ⟨t₁, h1, h2⟩ := exists_between hbc
    obtain ⟨Z', N', hU, hZ'⟩ := hZ.exists_union hZ₁ isOpen_Iio isOpen_ball
      (isPreconnected_inter_ball ordConnected_Iio _ _) (t₁ := t₁)
      ⟨h2, by rw [Real.ball_eq_Ioo]; exact ⟨h1, by linarith⟩⟩
    have hsub : Iio (sSup Good + τ) ⊆ Iio b ∪ ball (sSup Good) τ := fun t ht => by
      rcases lt_or_ge t b with h | h
      · exact Or.inl h
      · exact Or.inr (by rw [Real.ball_eq_Ioo]; exact ⟨by linarith, ht⟩)
    have hpos : 0 < min ε ε' := (hU.isSheets 0 (Or.inl hb0)).pos
    have hnew : sSup Good + τ ∈ Good := ⟨by linarith, _, Z', N', hpos,
      ⟨fun a => (hU.contDiffOn a).mono (prod_mono hsub subset_rfl),
        fun a => (hU.contDiffOn_field a).mono (prod_mono hsub subset_rfl),
        fun t ht => hU.isSheets t (hsub ht), fun t ht => hU.notMem t (hsub ht)⟩,
      fun a w hw => by
        obtain ⟨e1, e2⟩ := hZ' 0 hb0
        rw [e1, e2]
        exact hZ0 a w (ball_subset_ball (min_le_left _ _) hw)⟩
    linarith [le_csSup hbdd hnew]
  -- the capped time
  let z : ℝ → Strand k → ℂ → ℂ := fun t => Z (cappedTime t)
  let ν : ℝ → Strand k → ℂ → ℂ × ℂ := fun t => N (cappedTime t)
  have hmem : ∀ t, cappedTime t ∈ Iio b := fun t => mem_Iio.2 (by linarith [cappedTime_le t])
  have hθc : ∀ t, θ (cappedTime t) = θ t := fun t =>
    congrArg ψ (smoothTransition_cappedTime t)
  have hcap : ContDiff ℝ ∞ fun p : ℝ × ℂ => (cappedTime p.1, p.2) :=
    (contDiff_cappedTime.comp contDiff_fst).prodMk contDiff_snd
  have hsheets : ∀ t, H.IsSheets ε (S.push (θ t)) (z t) (ν t) := fun t => by
    rw [← hθc t]
    exact hZ.isSheets _ (hmem t)
  -- the labels at the end
  have hεle : ε ≤ 1 := (hsheets 1).le_one
  have h0ε : (0 : ℂ) ∈ ball (0 : ℂ) ε := mem_ball_self hε
  have hend : H.IsSheets ε (S.push (θ 1)) (fun (a : Strand k') _ => a.point)
      fun _ _ => (0, Complex.I) := by
    refine (hG'.isFlatNear hε hεle).1.of_eq ?_ ?_ ?_ <;>
      simp only [θ, Real.smoothTransition.one]
    · exact hψc
    · exact hψf
    · exact hψn
  obtain ⟨e, he⟩ := (hsheets 1).exists_equiv hend
  obtain rfl : k' = k := eq_of_strand_equiv e fun a => (he a).1
  obtain ⟨σ, hσ⟩ := exists_cablePerm e fun a => (he a).1
  refine ⟨rfl, σ, ε, z, ν, hψ, hε,
    fun a => (hZ.contDiffOn a).comp hcap.contDiffOn fun p hp => ⟨hmem p.1, hp.2⟩,
    fun a => (hZ.contDiffOn_field a).comp hcap.contDiffOn fun p hp => ⟨hmem p.1, hp.2⟩,
    hsheets, fun t j i q hq => ?_, fun a w hw => ?_, fun a w hw => ?_⟩
  · have h := hZ.notMem _ (hmem t) j i q hq
    rwa [hθc] at h
  · simp only [z, ν, cappedTime_of_le (zero_le_one' ℝ)]
    exact hZ0 a w hw
  · rw [hσ a]
    have h1 : (e a).point = z 1 a w := eqOn_of_exists_eq (β := {c : Strand k' // c.1 = a.1})
      (g := fun c _ => c.1.point) (b₀ := ⟨e a, (he a).1.1⟩) (x₀ := 0)
      (convex_ball (0 : ℂ) ε).isPreconnected isOpen_ball ((hsheets 1).contDiffOn a).continuousOn
      (fun _ => continuousOn_const)
      (fun y hy => by
        obtain ⟨c, hc, hcz⟩ := (hend.carrier_iff a.1 y hy _ ((hsheets 1).norm_lt a y hy)).1
          (((hsheets 1).carrier_iff a.1 y hy _ ((hsheets 1).norm_lt a y hy)).2 ⟨a, rfl, rfl⟩)
        exact ⟨⟨c, hc⟩, hcz⟩)
      (fun y _ c c' hcc => Subtype.ext (Strand.point_injective (c.2.trans c'.2.symm) hcc))
      h0ε (he a).2 hw
    exact ⟨h1.symm, ((hsheets 1).field_eq hend (he a).1.1 hw hw h1).symm⟩

end HandleChart

end Lasagna

end
