/-
Cuts of one field moved into each other off a set below both.
-/
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.GradientField
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.PseudoGradient
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.Existence

/-!
# Moving by flows off a set

Two cuts of a field which divide its zeros in the same way and have a backward invariant closed set
strictly below them are moved into each other by flows of fields which vanish near that set: only
the orbit segments between the two levels are moved, and these do not meet the set.

## Main definitions and results

* `HandleCalculus.IsFlowMovableOff`: moved by flows which fix a neighbourhood of a set;
* `HandleCalculus.isFlowMovableOff_of_isFlowCut`: the two cuts.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace HandleCalculus

open Canon

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- A finite chain of times-one maps of flows of fields vanishing near `K` carries `U` onto
`V`. -/
def IsFlowMovableOff (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] (K U V : Set M) : Prop :=
  Relation.ReflTransGen (fun A B => ∃ (ψ : ℝ → M → M) (Y : M → EuclideanSpace ℝ (Fin n)),
    ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 n) M)) ∧
      IsFlowOf ψ Y ∧ (∀ x ∈ K, Y =ᶠ[𝓝 x] fun _ => 0) ∧ ψ 1 '' A = B) U V

namespace IsFlowMovableOff

variable {K K' U V W : Set M}

/-- Moving off a set is symmetric. -/
theorem symm (h : IsFlowMovableOff n K U V) : IsFlowMovableOff n K V U := by
  refine Relation.ReflTransGen.head_induction_on h .refl fun {A B} hAB _ hBV => hBV.tail ?_
  obtain ⟨ψ, Y, hY, hψ, hK, rfl⟩ := hAB
  refine ⟨fun t => ψ (-t), fun x => -Y x, hY.neg_section, hψ.reverse,
    fun x hx => (hK x hx).mono fun y hy => by simp [hy], ?_⟩
  rw [image_image]
  simp [hψ.neg_apply]

/-- Moving off a set is transitive. -/
theorem trans (h : IsFlowMovableOff n K U V) (h' : IsFlowMovableOff n K V W) :
    IsFlowMovableOff n K U W :=
  Relation.ReflTransGen.trans h h'

/-- Moving off a set is moving off a smaller one. -/
theorem mono (h : IsFlowMovableOff n K U V) (hK : K' ⊆ K) : IsFlowMovableOff n K' U V := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih =>
    obtain ⟨ψ, Y, hY, hψ, hYK, e⟩ := hs
    exact ih.tail ⟨ψ, Y, hY, hψ, fun x hx => hYK x (hK hx), e⟩

/-- Moving off a set is done by a diffeomorphism which fixes the set. -/
theorem exists_diffeomorph [T2Space M] (h : IsFlowMovableOff n K U V) :
    ∃ Φ : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ M, Φ '' U = V ∧ ∀ x ∈ K, Φ x = x := by
  induction h with
  | refl => exact ⟨Diffeomorph.refl (𝓡 n) M ∞, by simp, fun x _ => rfl⟩
  | tail _ hs ih =>
    obtain ⟨Φ, hΦ, hfix⟩ := ih
    obtain ⟨ψ, Y, hY, hψ, hK, rfl⟩ := hs
    refine ⟨Φ.trans (hψ.timeDiffeo 1), ?_, fun x hx => ?_⟩
    · rw [← hΦ, ← image_comp]
      rfl
    · show ψ 1 (Φ x) = x
      rw [hfix x hx]
      exact hψ.eq_self_of_field_eq_zero hY (hK x hx).self_of_nhds 1

end IsFlowMovableOff

/-- A continuous function without zero on a preconnected set has at `0` the sign of its limit
along a filter containing the set. -/
private theorem neg_iff_of_tendsto {g : ℝ → ℝ} (hg : Continuous g) {J : Set ℝ}
    (hJ : IsPreconnected J) (h0 : (0 : ℝ) ∈ J) (hne : ∀ t ∈ J, g t ≠ 0) {l : Filter ℝ} [l.NeBot]
    (hJl : J ∈ l) {v : ℝ} (hv : v ≠ 0) (hlim : Tendsto g l (𝓝 v)) : g 0 < 0 ↔ v < 0 := by
  refine ⟨fun hg0 => hv.lt_or_gt.resolve_right fun hpos => ?_, fun hneg => ?_⟩
  · obtain ⟨t, htJ, ht⟩ := (Eventually.and (show ∀ᶠ t in l, t ∈ J from hJl)
      (hlim.eventually (eventually_gt_nhds hpos))).exists
    obtain ⟨u, hu, hgu⟩ := hJ.intermediate_value h0 htJ hg.continuousOn ⟨hg0.le, ht.le⟩
    exact hne u hu hgu
  · obtain ⟨t, htJ, ht⟩ := (Eventually.and (show ∀ᶠ t in l, t ∈ J from hJl)
      (hlim.eventually (eventually_lt_nhds hneg))).exists
    by_contra! hg0
    obtain ⟨u, hu, hgu⟩ := hJ.intermediate_value htJ h0 hg.continuousOn ⟨ht.le, hg0⟩
    exact hne u hu hgu

variable [T2Space M] [CompactSpace M] {X : M → EuclideanSpace ℝ (Fin n)} {φ : ℝ → M → M}
  {h h' : M → ℝ} {N : Set M}

/-- Two cuts of a field with converging orbits which divide its zeros in the same way and lie
above a closed set which contains the backward orbits of its points are moved into each other off
that set. -/
theorem isFlowMovableOff_of_isFlowCut
    (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M))
    (hφ : IsFlowOf φ X)
    (hbot : ∀ x, ∃ a, X a = 0 ∧ Tendsto (fun t => φ t x) atBot (𝓝 a))
    (htop : ∀ x, ∃ b, X b = 0 ∧ Tendsto (fun t => φ t x) atTop (𝓝 b))
    (hh : IsFlowCut X h) (hh' : IsFlowCut X h') (hz : ∀ p, X p = 0 → (h p < 0 ↔ h' p < 0))
    (hN : IsClosed N) (hinv : ∀ x ∈ N, ∀ t ≤ 0, φ t x ∈ N)
    (hNh : ∀ x ∈ N, h x < 0) (hNh' : ∀ x ∈ N, h' x < 0) :
    IsFlowMovableOff n N {x | h x < 0} {x | h' x < 0} := by
  set D := IsFlowCut.crossed φ h
  have hD : IsFlowCut.crossed φ h' = D := by
    ext x
    obtain ⟨a, ha, hta⟩ := hbot x
    obtain ⟨b, hb, htb⟩ := htop x
    have hpos : ∀ {k : M → ℝ}, IsFlowCut X k → (0 < k b ↔ ¬k b < 0) := fun hk =>
      ⟨fun h0 => h0.asymm,
        fun h0 => lt_of_le_of_ne (not_lt.1 h0) (hk.ne_zero_of_field_eq_zero hb).symm⟩
    rw [hh'.mem_crossed_iff hφ ha hb hta htb, hh.mem_crossed_iff hφ ha hb hta htb, hz a ha,
      hpos hh, hpos hh', hz b hb]
  have hDo : IsOpen D := isOpen_iff_mem_nhds.2 fun x hx => (hh.contMDiffAt_crossTime hφ hx).1
  set T : M → ℝ := fun x => IsFlowCut.crossTime φ h x - IsFlowCut.crossTime φ h' x
  have hTs : ∀ x ∈ D, ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ T x := fun x hx =>
    (hh.contMDiffAt_crossTime hφ hx).2.sub (hh'.contMDiffAt_crossTime hφ (hD.symm ▸ hx)).2
  have hTinv : ∀ x ∈ D, ∀ s, T (φ s x) = T x := fun x hx s => by
    simp only [T, (hh.crossTime_flow hφ hx s).2, (hh'.crossTime_flow hφ (hD.symm ▸ hx) s).2]
    ring
  have hZD : ∀ x, h x = 0 → x ∈ D := fun x hx => ⟨0, by rwa [hφ.map_zero]⟩
  have hreach : ∀ x, h x = 0 → h' (φ (T x) x) = 0 := fun x hx => by
    have h0 : IsFlowCut.crossTime φ h x = 0 :=
      hh.crossTime_eq hφ (by simpa [hφ.map_zero] using hx)
    simpa [T, h0] using
      IsFlowCut.apply_crossTime (φ := φ) (h := h') (x := x) (hD.symm ▸ hZD x hx)
  -- the segments between the levels miss the set
  set S : Set M := (fun q : ℝ × M => φ (q.1 * T q.2) q.2) '' (Icc 0 1 ×ˢ {x | h x = 0})
  have hS : IsCompact S := (isCompact_Icc.prod (isClosed_eq hh.contMDiff.continuous
    continuous_const).isCompact).image_of_continuousOn <| hφ.continuous.comp_continuousOn
      ((continuousOn_fst.mul (ContinuousOn.comp
        (fun x hx => (hTs x (hZD x hx)).continuousAt.continuousWithinAt)
        continuousOn_snd fun q hq => hq.2)).prodMk continuousOn_snd)
  have hSO : S ⊆ D ∩ Nᶜ := by
    rintro _ ⟨⟨u, x⟩, ⟨hu, hx⟩, rfl⟩
    refine ⟨(hh.crossTime_flow hφ (hZD x hx) _).1, fun hmem => ?_⟩
    rcases le_or_gt 0 (u * T x) with hle | hle
    · have := hinv _ hmem (-(u * T x)) (by linarith)
      rw [← hφ.map_add, neg_add_cancel, hφ.map_zero] at this
      exact (hNh x this).ne hx
    · have hT0 : T x < 0 := by
        rcases lt_or_ge (T x) 0 with h0 | h0
        · exact h0
        · linarith [mul_nonneg hu.1 h0]
      have := hinv _ hmem (T x - u * T x)
        (by linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hu.2) hT0.le])
      rw [← hφ.map_add, sub_add_cancel] at this
      exact (hNh' _ this).ne (hreach x hx)
  obtain ⟨K, hK, hSK, hKO⟩ := exists_compact_between hS (hDo.inter hN.isOpen_compl) hSO
  obtain ⟨ρ, hρ0, hρ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 n)
    (isOpen_interior (s := K)).isClosed_compl hS.isClosed
      (disjoint_left.2 fun y hy hyS => hy (hSK hyS)) (n := (⊤ : ℕ∞))
  let k : M → ℝ := fun x => ρ x * T x
  have hρK : tsupport (ρ : M → ℝ) ⊆ K := closure_minimal (fun y (hy : ρ y ≠ 0) => by_contra
    fun hyK => hy (eventually_nhdsSet_iff_forall.1 hρ0 y
      fun hyi => hyK (interior_subset hyi)).self_of_nhds) hK.isClosed
  have hk : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ k := contMDiff_of_tsupport fun y hy =>
    ρ.contMDiff.contMDiffAt.mul (hTs y (hKO (hρK (tsupport_mul_subset_left hy))).1)
  let Y : M → EuclideanSpace ℝ (Fin n) := fun x => k x • X x
  have hY : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 n) M) :=
    hk.smul_section hX
  have hYN : ∀ x ∈ N, Y =ᶠ[𝓝 x] fun _ => 0 := fun x hx => by
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun hxK => (hKO hxK).2 hx] with y hy
    simp [Y, k, image_eq_zero_of_notMem_tsupport fun h' => hy (hρK h')]
  obtain ⟨ψ, hψ⟩ := exists_isFlowOf hY
  have hmove : ∀ x, h x = 0 → ψ 1 x = φ (T x) x := by
    intro x hx
    have hφT : IsFlowOf (fun u => φ (u * T x)) fun y => T x • X y :=
      ⟨hφ.contMDiff.comp (((contDiff_id.mul contDiff_const).contMDiff.comp
          contMDiff_fst).prodMk contMDiff_snd),
        fun y => by simp [hφ.map_zero], fun s t y => by simp [add_mul, hφ.map_add],
        fun y => ((hφ.isIntegralCurve y).comp_mul (T x))⟩
    have hc : Continuous fun u => φ (u * T x) x :=
      hφ.continuous.comp ((continuous_id.mul continuous_const).prodMk continuous_const)
    have hO : IsOpen ((fun u => φ (u * T x) x) ⁻¹' interior {y | ρ y = 1}) :=
      isOpen_interior.preimage hc
    have hI : ∀ u ∈ Icc (0 : ℝ) 1,
        u ∈ (fun u => φ (u * T x) x) ⁻¹' interior {y | ρ y = 1} := fun u hu =>
      mem_interior_iff_mem_nhds.2
        (eventually_nhdsSet_iff_forall.1 hρ1 _ ⟨(u, x), ⟨hu, hx⟩, rfl⟩)
    obtain ⟨a, ha, hao⟩ := Metric.isOpen_iff.1 hO 0 (hI 0 (left_mem_Icc.2 zero_le_one))
    obtain ⟨b, hb, hbo⟩ := Metric.isOpen_iff.1 hO 1 (hI 1 (right_mem_Icc.2 zero_le_one))
    refine (hφT.eqOn_of_forall_eq hψ hY (x := x) (a := -a) (b := 1 + b)
      ⟨by linarith, by linarith⟩ (fun u hu => ?_) (show (1 : ℝ) ∈ _ from
        ⟨by linarith, by linarith⟩)).trans (by simp)
    have hmem : u ∈ (fun u => φ (u * T x) x) ⁻¹' interior {y | ρ y = 1} := by
      rcases lt_or_ge u 0 with h0 | h0
      · exact hao (by simp [abs_lt]; constructor <;> linarith [hu.1])
      rcases le_or_gt u 1 with h1 | h1
      · exact hI u ⟨h0, h1⟩
      · exact hbo (by simp [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.2])
    have h1 : φ (u * T x) x ∈ {y | ρ y = 1} := interior_subset hmem
    simp [Y, k, show ρ (φ (u * T x) x) = 1 from h1, hTinv x (hZD x hx)]
  have hiff : ∀ x, h' (ψ 1 x) = 0 ↔ h x = 0 := by
    intro x
    refine ⟨fun h'x => ?_, fun hx => by rw [hmove x hx]; exact hreach x hx⟩
    have hy : ψ 1 x ∈ D := hD ▸ ⟨0, by rwa [hφ.map_zero]⟩
    set y := φ (-IsFlowCut.crossTime φ h (ψ 1 x)) (ψ 1 x)
    have hy0 : h y = 0 := IsFlowCut.apply_crossTime hy
    have e : ψ 1 y = ψ 1 x := by
      rw [hmove y hy0, hTinv _ hy]
      simp only [y, T, hh'.crossTime_eq hφ (x := ψ 1 x) (t := 0)
        (by simpa [hφ.map_zero] using h'x), sub_zero, hφ.apply_neg]
    have e' := congrArg (ψ (-1)) e
    rw [hψ.neg_apply, hψ.neg_apply] at e'
    exact e' ▸ hy0
  have hsign : ∀ x, h' (ψ 1 x) < 0 ↔ h x < 0 := by
    intro x
    have hco : ∀ {u : M → ℝ}, Continuous u → Continuous fun t => u (φ t x) := fun hu =>
      hu.comp (hφ.continuous.comp (continuous_id.prodMk continuous_const))
    have hcψ : Continuous fun y => h' (ψ 1 y) := hh'.contMDiff.continuous.comp
      (hψ.continuous.comp (continuous_const.prodMk continuous_id))
    have main : ∀ (J : Set ℝ), IsPreconnected J → (0 : ℝ) ∈ J → (∀ t ∈ J, h (φ t x) ≠ 0) →
        ∀ (l : Filter ℝ) [l.NeBot], J ∈ l → ∀ p, X p = 0 →
          Tendsto (fun t => φ t x) l (𝓝 p) → (h' (ψ 1 x) < 0 ↔ h x < 0) := by
      intro J hJ h0 hne l _ hJl p hp htp
      have hl : Tendsto (fun t => h' (ψ 1 (φ t x))) l (𝓝 (h' p)) := by
        have := (hcψ.tendsto p).comp htp
        rwa [hψ.eq_self_of_field_eq_zero hY (show Y p = 0 by simp [Y, hp]) 1] at this
      have k1 := neg_iff_of_tendsto (hco hcψ) hJ h0 (fun t ht h1 => hne t ht ((hiff _).1 h1))
        hJl (hh'.ne_zero_of_field_eq_zero hp) hl
      have k2 := neg_iff_of_tendsto (hco hh.contMDiff.continuous) hJ h0 hne hJl
        (hh.ne_zero_of_field_eq_zero hp) ((hh.contMDiff.continuous.tendsto p).comp htp)
      simp only [hφ.map_zero] at k1 k2
      rw [k1, k2, hz p hp]
    rcases lt_trichotomy (h x) 0 with hlt | heq | hgt
    · obtain ⟨a, ha, hta⟩ := hbot x
      refine main (Iic 0) isPreconnected_Iic self_mem_Iic (fun t ht h0 => ?_) atBot
        (Iic_mem_atBot 0) a ha hta
      rcases (mem_Iic.1 ht).eq_or_lt with rfl | ht'
      · rw [hφ.map_zero] at h0; linarith
      · have := hh.pos_of_lt hφ h0.ge ht'
        rw [hφ.map_zero] at this; linarith
    · simp [(hiff x).2 heq, heq]
    · obtain ⟨b, hb, htb⟩ := htop x
      refine main (Ici 0) isPreconnected_Ici self_mem_Ici (fun t ht h0 => ?_) atTop
        (Ici_mem_atTop 0) b hb htb
      rcases (mem_Ici.1 ht).eq_or_lt with rfl | ht'
      · rw [hφ.map_zero] at h0; linarith
      · linarith [hh.pos_of_lt hφ (s := 0) (t := t) (x := x)
          (by rw [hφ.map_zero]; exact hgt.le) ht']
  refine .single ⟨ψ, Y, hY, hψ, hYN, ?_⟩
  ext y
  refine ⟨?_, fun hy => ⟨ψ (-1) y, ?_, hψ.apply_neg _ _⟩⟩
  · rintro ⟨x, hx, rfl⟩
    exact (hsign x).2 hx
  · refine (hsign _).1 ?_
    rw [hψ.apply_neg]
    exact hy

/-- Two cuts of a pseudo-gradient which divide its critical points in the same way and lie above a
closed set which contains the backward orbits of its points are moved into each other off it. -/
theorem isFlowMovableOff_of_isPseudoGradient {f : M → ℝ} (hXf : IsPseudoGradient f X)
    (hf : IsMorseFunction (𝓡 n) f) (hφ : IsFlowOf φ X) (hh : IsFlowCut X h)
    (hh' : IsFlowCut X h') (hz : ∀ p, IsCriticalPoint (𝓡 n) f p → (h p < 0 ↔ h' p < 0))
    (hN : IsClosed N) (hinv : ∀ x ∈ N, ∀ t ≤ 0, φ t x ∈ N)
    (hNh : ∀ x ∈ N, h x < 0) (hNh' : ∀ x ∈ N, h' x < 0) :
    IsFlowMovableOff n N {x | h x < 0} {x | h' x < 0} := by
  have hψ := hXf.isLyapunovFlow hf hφ
  refine isFlowMovableOff_of_isFlowCut hXf.contMDiff_field hφ (fun x => ?_)
    (fun x => hψ.exists_tendsto x) hh hh' (fun p hp => hz p (hXf.eq_zero_iff.1 hp)) hN hinv hNh hNh'
  obtain ⟨a, ha, hal⟩ := hψ.reverse.exists_tendsto x
  exact ⟨a, ha, by simpa [comp_def] using hal.comp tendsto_neg_atBot_atTop⟩

end HandleCalculus

end
