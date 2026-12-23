/-
Fans carried by a map which is defined near a handlebody only.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.ChartFunction
import Canon.Lemmas.FurtherProofs.KuperbergFramed.CompactChart
import Canon.Lemmas.FurtherProofs.KuperbergFramed.NearbyFan
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.FanInclusion

/-!
# Fans up to homotopy under maps of a handlebody

An injective local diffeomorphism of a neighbourhood of a handlebody onto itself carries fans up to
homotopy. The framing has to be carried along by it only as far as its first vector is concerned.

## Main results

* `FurtherProofs.KuperbergFramed.HasLooseFan.of_vector_map`.
-/

open Set Filter Module Function Kuperberg Manifold Manifold3.KKT
open IsPresentedFraming (IsFan)
open scoped Manifold ContDiff Topology

namespace FurtherProofs.KuperbergFramed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {h : M → ℝ} {σ δ : ℝ} {g : ℕ} {γ : Fin g → Circle → M} {χ : VecThree → M}
  {F F' : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {O : Set M}

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] in
/-- An injective local diffeomorphism of an open set carries frames to frames. -/
theorem exists_frame_map_injOn {T : M → M} {U : Set M}
    (hT : ∀ p ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ T p) (hi : InjOn T U)
    (F : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p) :
    ∃ L : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p,
      ∀ p ∈ U, ∀ v, L (T p) v = mfderiv (𝓡 3) (𝓡 3) T p (F p v) := by
  have hex (q : M) : ∃ L : VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) q, ∀ p ∈ U, T p = q →
      ∀ v, HEq (L v) (mfderiv (𝓡 3) (𝓡 3) T p (F p v)) := by
    by_cases hq : q ∈ T '' U
    · obtain ⟨p, hp, rfl⟩ := hq
      refine ⟨(F p).trans ((hT p hp).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv,
        fun p' hp' e v => ?_⟩
      obtain rfl := hi hp' hp e
      exact HEq.rfl
    · exact ⟨F q, fun p hp e => absurd ⟨p, hp, e⟩ hq⟩
  choose L hL using hex
  exact ⟨L, fun p hp v => eq_of_heq (hL (T p) p hp rfl v)⟩

/-- **A fan is carried by a map which is defined near the handlebody only**, and the last two
vectors of the framing do not matter where the first one points outwards. -/
theorem HasLooseFan.of_vector_map (hF : HasLooseFan o h σ γ χ F) (hσ : σ = 1 ∨ σ = -1)
    (hγ : ∀ j, Continuous (γ j)) (hχ : Continuous χ)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hreg : ∀ p, h p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0)
    (hF' : IsFraming o F') {T : M → M}
    (hT : ∀ p, 0 ≤ σ * h p → IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ T p ∧ o.PreservesAt o T p)
    (hTi : InjOn T {p | 0 ≤ σ * h p}) (hTh : T '' {p | 0 ≤ σ * h p} = {p | 0 ≤ σ * h p})
    (hT0 : ∀ p, 0 ≤ σ * h p → (h (T p) = 0 ↔ h p = 0)) (hO : IsOpen O)
    (hZO : sideZeros γ χ σ ⊆ O) (hTO : ∀ p ∈ O, T p = p) (hFO : ∀ p ∈ O, F' p = F p)
    (hout : ∀ p ∉ O, h p = 0 → σ * frameGradient F h p 0 < 0)
    (hvec : ∀ p, 0 ≤ σ * h p → ∃ c : ℝ, 0 < c ∧ F' (T p) (EuclideanSpace.single 0 1) =
      c • mfderiv (𝓡 3) (𝓡 3) T p (F p (EuclideanSpace.single 0 1))) :
    HasLooseFan o h σ (fun j z => T (γ j z)) χ F' := by
  obtain ⟨G, Θ, ⟨δ, hδ, K, hK, rfl, rfl, hp⟩, hΘ⟩ := hF
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  set B := {p | 0 ≤ σ * h p} with hB
  set Q := B ∪ χ '' startBall σ
  have hQ : IsCompact Q :=
    (isClosed_le continuous_const (continuous_const.mul hh.continuous)).isCompact.union
      ((isCompact_closedBall _ _).image hχ)
  have hχO : χ '' startBall σ ⊆ O := subset_union_right.trans hZO
  have hid {p} (hpO : p ∈ O) : T =ᶠ[𝓝 p] id := (hO.eventually_mem hpO).mono hTO
  -- the map near the handlebody
  let U : Set M := {p | IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ T p ∧ o.PreservesAt o T p}
  have hU : IsOpen U := isOpen_iff_mem_nhds.2 fun p ⟨⟨Φ, hpΦ, hΦ⟩, hpo⟩ => by
    filter_upwards [Φ.open_source.mem_nhds hpΦ, hpo.eventually
      ((IsLocalDiffeomorphAt.contMDiffAt ⟨Φ, hpΦ, hΦ⟩).of_le (by simp))] with q hq hqo
    exact ⟨⟨Φ, hq, hΦ⟩, hqo⟩
  have hQU : Q ⊆ U := union_subset hT fun p hpχ => by
    have h1 := (o.preservesAt_id p).congr_of_eventuallyEq (hid (hχO hpχ)).symm
    exact ⟨h1.isLocalDiffeomorphAt BoundarylessManifold.isInteriorPoint
      ((hO.eventually_mem (hχO hpχ)).mono fun q hq =>
        contMDiffAt_id.congr_of_eventuallyEq (hid hq)), h1⟩
  have hTB {p} (hpQ : p ∈ Q) : T p ∈ B ↔ p ∈ B := by
    refine ⟨fun h1 => ?_, fun h1 => hTh.subset ⟨p, h1, rfl⟩⟩
    rcases hpQ with h2 | h2
    exacts [h2, hTO p (hχO h2) ▸ h1]
  have hQi : InjOn T Q := fun p hpQ q hqQ hpq => by
    by_cases hpB : p ∈ B
    · exact hTi hpB ((hTB hqQ).1 (hpq ▸ (hTB hpQ).2 hpB)) hpq
    · have hqB : q ∉ B := fun h1 => hpB ((hTB hpQ).1 (hpq ▸ (hTB hqQ).2 h1))
      rwa [hTO p (hχO (hpQ.resolve_left hpB)), hTO q (hχO (hqQ.resolve_left hqB))] at hpq
  have : Nonempty M := ⟨χ 0⟩
  obtain ⟨e, hQe, heU, rfl, he, he'⟩ :=
    exists_openPartialHomeomorph_of_isCompact hQ hU hQU hQi fun p hp => (hQU hp).1
  have hBe : B ⊆ e.source := subset_union_left.trans hQe
  have heB {p} (hpe : p ∈ e.source) : e p ∈ B ↔ p ∈ B := by
    refine ⟨fun h1 => ?_, fun h1 => hTh.subset ⟨p, h1, rfl⟩⟩
    obtain ⟨q, hq, hqp⟩ := hTh.superset h1
    rwa [← e.injOn (hBe hq) hpe hqp]
  have hsgn {p} (hpe : p ∈ e.source) : SignType.sign (h (e p)) = SignType.sign (h p) := by
    have h1 : SignType.sign (σ * h (e p)) = SignType.sign (σ * h p) := by
      by_cases hpB : p ∈ B
      · have h2 : 0 ≤ σ * h (e p) := (heB hpe).2 hpB
        have h3 : 0 ≤ σ * h p := hpB
        by_cases hp0 : h p = 0
        · rw [(hT0 p hpB).2 hp0, hp0]
        · rw [sign_pos (h2.lt_of_ne' (mul_ne_zero hσ0 fun h4 => hp0 ((hT0 p hpB).1 h4))),
            sign_pos (h3.lt_of_ne' (mul_ne_zero hσ0 hp0))]
      · rw [sign_neg (not_le.1 fun h2 => hpB ((heB hpe).1 h2)), sign_neg (not_le.1 hpB)]
    rcases hσ with rfl | rfl
    · simpa using h1
    · simpa [Left.sign_neg] using h1
  have hgrad {p} (hpe : p ∈ e.source) (hp0 : h p = 0) : ∃ r : ℝ, 0 < r ∧
      ∀ w : VecThree, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (e p) (mfderiv (𝓡 3) (𝓡 3) e p w) =
        r • mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p w := by
    have h1 := mfderiv_comp p (hh.mdifferentiableAt (x := e p) (by simp))
      ((heU hpe).1.mdifferentiableAt (by simp))
    have h2 : h (e p) = 0 := by rw [← sign_eq_zero_iff, hsgn hpe, hp0, sign_zero]
    obtain ⟨r, hr, h3⟩ := exists_pos_smul_mfderiv (E := VecThree) (f := h) (f' := h ∘ e) (p := p)
      (hh.mdifferentiableAt (by simp)) ((hh.mdifferentiableAt (by simp)).comp p
        ((heU hpe).1.mdifferentiableAt (by simp)))
      ((e.open_source.eventually_mem hpe).mono fun q hq => hsgn hq) hp0 (hreg p hp0) fun h4 => by
        refine hreg _ h2 (ContinuousLinearMap.ext fun w => ?_)
        obtain ⟨v, rfl⟩ := ((heU hpe).1.mfderivToContinuousLinearEquiv (by simp)).surjective w
        exact congrArg (fun D : VecThree →L[ℝ] ℝ => D v) (h1.symm.trans h4)
    exact ⟨r, hr, fun w => congrArg (fun D : VecThree →L[ℝ] ℝ => D w) (h1.symm.trans h3)⟩
  -- the frames which are carried by it
  choose L hL using fun t => exists_frame_map_injOn (fun p hp => (heU hp).1) e.injOn (K t)
  have hLO (t) {p} (hpO : p ∈ O) (hpQ : p ∈ Q) : L t p = K t p := LinearEquiv.ext fun v => by
    have key : ∀ q, e p = q → (L t q v : VecThree) = mfderiv (𝓡 3) (𝓡 3) e p (K t p v) := by
      rintro _ rfl
      exact hL t p (hQe hpQ) v
    refine (key p (hTO p hpO)).trans ?_
    rw [(hid hpO).mfderiv_eq, mfderiv_id]
    rfl
  have hLc : Continuous fun q : (unitInterval × e.target) × VecThree =>
      (⟨q.1.2, L q.1.1 q.1.2 q.2⟩ : TangentBundle (𝓡 3) M) := by
    have h1 : ContinuousOn (tangentMap (𝓡 3) (𝓡 3) e) (Bundle.TotalSpace.proj ⁻¹' e.source) :=
      (he.continuousOn_tangentMapWithin (by simp) e.open_source.uniqueMDiffOn).congr fun x hx =>
        (tangentMapWithin_eq_tangentMap (e.open_source.uniqueMDiffOn _ hx)
          ((heU hx).1.mdifferentiableAt (by simp))).symm
    have h2 : Continuous fun q : (unitInterval × e.target) × VecThree =>
        (⟨e.symm q.1.2, K q.1.1 (e.symm q.1.2) q.2⟩ : TangentBundle (𝓡 3) M) :=
      hK.comp (((continuous_fst.comp continuous_fst).prodMk (e.continuousOn_symm.comp_continuous
        (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)) fun q => q.1.2.2)).prodMk
          continuous_snd)
    refine (h1.comp_continuous h2 fun q => e.map_target q.1.2.2).congr fun ⟨⟨t, q, hq⟩, v⟩ => ?_
    obtain ⟨p, hpe, rfl⟩ : ∃ p ∈ e.source, e p = q := ⟨e.symm q, e.map_target hq, e.right_inv hq⟩
    change tangentMap (𝓡 3) (𝓡 3) e (⟨e.symm (e p), K t (e.symm (e p)) v⟩ :
      TangentBundle (𝓡 3) M) = ⟨e p, L t (e p) v⟩
    rw [e.left_inv hpe, tangentMap, hL t p hpe]
  have hLo (t) (q) (hq : q ∈ e.target) : _root_.Orientation.map (Fin (finrank ℝ VecThree)) (L t q)
      ((Orientation.euclidean 3).toFun 0) = o.toFun q := by
    obtain ⟨p, hpe, rfl⟩ : ∃ p ∈ e.source, e p = q := ⟨e.symm q, e.map_target hq, e.right_inv hq⟩
    obtain ⟨A, hA, hAo⟩ := (heU hpe).2
    have h1 : L t (e p) = (K t p).trans A := LinearEquiv.ext fun v => by
      rw [hL t p hpe, LinearEquiv.trans_apply, hA]
    rw [h1]
    refine (Orientation.map_trans_apply (K t p) A _).trans ?_
    rw [(hp t).1.2 p]
    exact (Orientation.reindex_finCongr_self _ _).symm.trans hAo
  -- they have the same form, and a fan
  have hγB (j z) : γ j z ∈ B := by simp [hB, eq_zero_of_isFan hσ0 hΘ j z]
  obtain ⟨δ', hδ', hnear⟩ := exists_pos_forall_mem_of_sideZeros hO hZO hγ
  have hsurf {q} (hq : h q = 0) : ∃ p ∈ B, h p = 0 ∧ e p = q := by
    obtain ⟨p, hpB, rfl⟩ := hTh.superset (show q ∈ B by simp [hB, hq])
    exact ⟨p, hpB, (hT0 p hpB).1 hq, rfl⟩
  have hpin (t) : IsSidePinned h σ (fun j z => e (γ j z)) χ (min δ δ') (L t) := by
    refine (hp t).2.congr hδ' (fun j τ hτ => ⟨hTO _ (hnear j τ hτ), hLO t (hnear j τ hτ)
      (.inl (hγB j _))⟩) (fun v hv => hLO t (hχO ⟨v, hv, rfl⟩) (.inr ⟨v, hv, rfl⟩))
        fun q hq hz hpos => ?_
    obtain ⟨p, hpB, hp0, rfl⟩ := hsurf hq
    obtain ⟨r, hr, hrw⟩ := hgrad (hBe hpB) hp0
    have h1 (i) : frameGradient (L t) h (e p) i = r * frameGradient (K t) h p i := by
      rw [frameGradient, hL t p (hBe hpB)]
      exact hrw _
    simp only [IsCombingZero, h1, mul_left_comm σ] at hz hpos
    have h2 := (hp t).2.mem p hp0 ⟨(mul_eq_zero.1 hz.1).resolve_left hr.ne',
      (mul_eq_zero.1 hz.2).resolve_left hr.ne'⟩ ((mul_pos_iff_of_pos_left hr).1 hpos)
    rwa [hTO p (hZO h2)]
  have hfan : IsFan (L 1) B {p | σ * h p ≤ 0} (fun j z => e (γ j z)) σ
      (fun q => χ (!₂[0, σ / 2, 0] + q)) (e ∘ Θ) := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hΘ.map_injOn e.open_source (fun p hpe => (heU hpe).1)
      e.injOn (hL 1) hBe hTh.symm (S' := {p | σ * h p ≤ 0}) (fun p hpe => by
        rw [mem_ofPred_eq, mem_ofPred_eq, ← sign_nonpos_iff, sign_mul, hsgn hpe, ← sign_mul,
          sign_nonpos_iff]) hσ0
    exact ⟨h1, h2, h3, h4, h5, fun v hv hv2 => (h6 v hv hv2).trans (hTO _ (hχO
      (mem_image_of_mem _ (add_fanInversion_mem_startBall hv2)))), h7⟩
  refine hasLooseFan_of_near hσ (fun j => e.continuousOn.comp_continuous (hγ j) fun z =>
    hBe (hγB j z)) hχ hh.continuous hF' e.open_target ?_ hLc hLo (lt_min hδ hδ') hpin hfan hO ?_
      (fun p hpO hpQ => (hFO p hpO).trans (hLO 0 hpO hpQ).symm) (fun q hqO hq => ?_) fun q hqB => ?_
  · rintro q (hqB | hqχ)
    · obtain ⟨p, hpB, rfl⟩ := hTh.superset hqB
      exact e.map_source (hBe hpB)
    · exact hTO q (hχO hqχ) ▸ e.map_source (hQe (.inr hqχ))
  · rintro _ (⟨j, rfl⟩ | hqχ)
    · have h1 : γ j 1 ∈ O := hZO (.inl ⟨j, rfl⟩)
      exact mem_of_eq_of_mem (hTO _ h1) h1
    · exact hχO hqχ
  · obtain ⟨p, hpB, hp0, rfl⟩ := hsurf hq
    obtain ⟨r, hr, hrw⟩ := hgrad (hBe hpB) hp0
    obtain ⟨c, hc, h1⟩ := hvec p hpB
    have h2 : frameGradient F' h (e p) 0 = c * (r * frameGradient (K 0) h p 0) := by
      rw [frameGradient, h1, map_smul]
      exact congrArg (c * ·) (hrw _)
    rw [h2, mul_left_comm, mul_left_comm σ]
    exact mul_neg_of_pos_of_neg hc (mul_neg_of_pos_of_neg hr (hout p (fun h3 =>
      hqO ((hTO p h3).symm ▸ h3)) hp0))
  · obtain ⟨p, hpB, rfl⟩ := hTh.superset hqB
    obtain ⟨c, hc, h1⟩ := hvec p hpB
    exact ⟨c, hc, by rw [hL 0 p (hBe hpB), h1]⟩

end FurtherProofs.KuperbergFramed
