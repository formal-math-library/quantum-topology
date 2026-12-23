/-
Isotopic links off fixed circles are joined by isotopies off them and strip crossings.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Crossings.Crossing
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Crossings.Level
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Crossings.Linearise
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Crossings.Times

/-!
# Links moving through circles

An isotopy between links off fixed circles is first given transverse crossings at distinct times.
Between them nothing crosses, and across each of them the link passes a circle in a strip.  So
the ends are joined by isotopies off the circles and strip crossings; in a level of a function
these are the level moves.

## Main results

* `HandleCalculus.Cerf.isJoinedOff_of_isotopy`.
* `HandleCalculus.Cerf.eqvGen_isLevelMove`.
-/

noncomputable section

open Set Filter Metric Function Real
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] {m k : ℕ} {τ : Fin k → ℝ × ℂ → N}
  {K : ℝ → Fin m → ℝ × ℂ → N}

/-- Across a transverse crossing at time zero at the parameter zero, in frames where the tangent
there is `1` and the velocity points to the side of `I`, the sides are joined. -/
theorem exists_isGermJoined_across_normal (hτ : IsTubes τ)
    (hK : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 3) ∞
      fun q : ℝ × ℝ × ℂ => K q.1 i q.2)
    (hper : ∀ u i t w, K u i (t + 2 * π, w) = K u i (t, w)) (hcores : IsCores (K 0))
    {i : Fin m} {a : Fin k} {γ : ℝ × ℝ → ℝ × ℂ} (hγ : ContDiffAt ℝ ∞ γ 0) (hγ0 : γ 0 = 0)
    (hev : ∀ᶠ q in 𝓝 0, τ a (γ q) = K q.1 i (q.2, 0))
    (hs : fderiv ℝ (fun q => (γ q).2) 0 (0, 1) = 1)
    (hu : 0 < (fderiv ℝ (fun q => (γ q).2) 0 (1, 0)).im)
    (honly : ∀ j b s t, K 0 j (s, 0) = τ b (t, 0) → j = i ∧ ∃ n : ℤ, s = n * (2 * π)) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ), IsGermJoined τ (K (-x)) (K x) := by
  -- coordinates of the link at the crossing
  have hG : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (K 0 i) := hcores.contMDiff i
  have h00 : K 0 i 0 = τ a 0 := by
    have h := hev.self_of_nhds
    rw [hγ0] at h
    simpa [Prod.mk_zero_zero] using h.symm
  obtain ⟨Γ, hΓ, hΓ0, hΓev⟩ := hτ.exists_coord hG (y := 0) h00
  have hΓd : ∀ᶠ q in 𝓝 0, ContDiffAt ℝ ∞ Γ q := hΓ.mono fun q hq =>
    contDiffAt_of_contMDiffAt_prodModels hq
  have hs' : (fderiv ℝ Γ 0 (1, 0)).2 = 1 := by
    have hz : HasFDerivAt (fun q => (γ q).2) (fderiv ℝ (fun q => (γ q).2) 0) 0 :=
      (hγ.snd.differentiableAt (by simp)).hasFDerivAt
    have h1 : HasDerivAt (fun s : ℝ => (γ (0, s)).2) 1 0 := by
      have h := hz.comp_hasDerivAt (0 : ℝ) (f := fun s : ℝ => ((0 : ℝ), s))
        ((hasDerivAt_const _ (0 : ℝ)).prodMk (hasDerivAt_id _))
      exact h.congr_deriv hs
    have h2 : HasDerivAt (fun s : ℝ => (Γ (s, 0)).2) (fderiv ℝ Γ 0 (1, 0)).2 0 := by
      have h := ((hΓd.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.snd).comp_hasDerivAt
        (0 : ℝ) (f := fun s : ℝ => ((s, 0) : ℝ × ℂ))
        ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const _ (0 : ℂ)))
      exact h
    refine (h2.congr_of_eventuallyEq ?_).unique h1
    have c1 : Tendsto (fun s : ℝ => ((s, 0) : ℝ × ℂ)) (𝓝 0) (𝓝 0) :=
      (continuous_id.prodMk continuous_const).tendsto' _ _ rfl
    have c2 : Tendsto (fun s : ℝ => ((0, s) : ℝ × ℝ)) (𝓝 0) (𝓝 0) :=
      (continuous_const.prodMk continuous_id).tendsto' _ _ rfl
    filter_upwards [c1.eventually hΓev, c2.eventually hev] with s h3 h4
    exact (hτ.injective a a _ _ _ _ (h4.trans h3.symm)).2.1
  -- the normal form and the straight model
  obtain ⟨G₁, Γ₁, e, he, hG₁, hG₁only, hΓ₁, hΓ₁0, hΓ₁ev, hn, hs₁, hj₁⟩ :=
    exists_normalForm hτ hcores hΓd hΓ0 hΓev hs' honly
  obtain ⟨G₂, η₀, hG₂, hG₂only, hη₀, hwin, hj₂⟩ :=
    exists_straight hτ hG₁ hΓ₁ hΓ₁0 hΓ₁ev he hn hs₁ hG₁only
  obtain ⟨δ, hδ, hcross⟩ := exists_isGermJoined_of_straight hτ hG₂ he hη₀ hwin hG₂only
  have hside := (eventually_isGermJoined_sidePush hτ hK hper hcores hγ hγ0 hev hs hu honly).and
    (hj₁.and hj₂)
  have hneg : Tendsto (fun x : ℝ => -x) (𝓝[>] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_neg.tendsto' 0 0 neg_zero).mono_left nhdsWithin_le_nhds),
      eventually_nhdsWithin_of_forall fun x (hx : (0 : ℝ) < x) => neg_ne_zero.2 hx.ne'⟩
  filter_upwards [hneg.eventually hside,
    (tendsto_id'.2 (nhdsWithin_mono 0 fun x (hx : (0 : ℝ) < x) => hx.ne')).eventually hside,
    Ioo_mem_nhdsGT hδ] with x hn' hp hx
  exact hn'.1.symm.trans (hn'.2.1.trans (hn'.2.2.trans ((hcross x hx).trans
    (hp.2.2.symm.trans (hp.2.1.symm.trans hp.1)))))

/-- Across a transverse crossing which is alone at its time the two sides are joined. -/
theorem exists_isGermJoined_across (hτ : IsTubes τ)
    (hK : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 3) ∞
      fun q : ℝ × ℝ × ℂ => K q.1 i q.2)
    (hper : ∀ u i t w, K u i (t + 2 * π, w) = K u i (t, w)) {u₀ : ℝ} (hcores : IsCores (K u₀))
    {i : Fin m} {a : Fin k} {s₀ : ℝ} (htr : IsTransverseCrossing τ K i a (u₀, s₀))
    (honly : ∀ j b s t, K u₀ j (s, 0) = τ b (t, 0) → j = i ∧ ∃ n : ℤ, s - s₀ = n * (2 * π))
    (hiso : ∀ᶠ u in 𝓝[≠] u₀, ∀ j b s t, K u j (s, 0) ≠ τ b (t, 0)) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ), IsGermJoined τ (K (u₀ - x)) (K (u₀ + x)) := by
  obtain ⟨γ, hγ, hγ0, hev, hb⟩ := htr
  set z : ℝ × ℝ → ℂ := fun q => (γ q).2
  set L := fderiv ℝ z (u₀, s₀)
  set c := L (0, 1)
  set d := L (1, 0)
  have hc : c ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd
    (hb.1 (show L (0, 1) = L 0 by rw [map_zero]; exact h)) :)
  have hd : (c⁻¹ * d).im ≠ 0 := fun h => by
    have hr : c⁻¹ * d = ((c⁻¹ * d).re : ℂ) := Complex.ext (by simp) (by simp [h])
    have hd' : d = ((c⁻¹ * d).re : ℂ) * c := by
      rw [← hr, mul_right_comm, inv_mul_cancel₀ hc, one_mul]
    refine one_ne_zero (congrArg Prod.fst
      (hb.1 (show L (1, -(c⁻¹ * d).re) = L 0 from ?_)) :)
    rw [map_zero, show ((1 : ℝ), -(c⁻¹ * d).re) = (1, 0) + (-(c⁻¹ * d).re) • ((0 : ℝ), (1 : ℝ)) by
      simp, map_add, map_smul]
    show d + (-(c⁻¹ * d).re) • c = 0
    rw [Complex.real_smul, Complex.ofReal_neg, neg_mul, ← hd', add_neg_cancel]
  obtain ⟨σ, hσ, hσI⟩ : ∃ σ : ℂ → ℂ, (σ = id ∨ σ = starRingEnd ℂ) ∧ 0 < (σ (c⁻¹ * d)).im := by
    rcases lt_or_gt_of_ne hd with h | h
    · exact ⟨starRingEnd ℂ, Or.inr rfl, by rw [Complex.conj_im]; linarith⟩
    · exact ⟨id, Or.inl rfl, h⟩
  obtain ⟨S, hS⟩ : ∃ S : ℂ →L[ℝ] ℂ, ∀ w, S w = σ w := by
    rcases hσ with rfl | rfl
    · exact ⟨ContinuousLinearMap.id ℝ ℂ, fun w => rfl⟩
    · exact ⟨(Complex.conjCLE : ℂ →L[ℝ] ℂ), fun w => rfl⟩
  have hσσ : ∀ w, σ (σ w) = w := fun w => by rcases hσ with rfl | rfl <;> simp
  have hσ0 : σ 0 = 0 := by rw [← hS, map_zero]
  set t₀ := (γ (u₀, s₀)).1
  have hτ' := hτ.frame t₀ hc hσ
  set K' : ℝ → Fin m → ℝ × ℂ → N := fun u j p => K (u₀ + u) j (p.1 + s₀, p.2)
  set γ' : ℝ × ℝ → ℝ × ℂ := fun q => ((γ (u₀ + q.1, s₀ + q.2)).1 - t₀, S (c⁻¹ * z (u₀ + q.1, s₀ + q.2)))
  have hK' : ∀ j, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 3) ∞
      fun q : ℝ × ℝ × ℂ => K' q.1 j q.2 := fun j =>
    (hK j).comp (((contDiff_const.add contDiff_id).contMDiff.comp contMDiff_fst).prodMk
      (((contDiff_id.add contDiff_const).contMDiff.comp (contMDiff_fst.comp contMDiff_snd)).prodMk
        (contMDiff_snd.comp contMDiff_snd)))
  have hper' : ∀ u j t w, K' u j (t + 2 * π, w) = K' u j (t, w) := fun u j t w => by
    show K (u₀ + u) j (t + 2 * π + s₀, w) = K (u₀ + u) j (t + s₀, w)
    rw [add_right_comm, hper]
  have hshift : ∀ (T : Fin m → ℝ × ℂ → N), IsCores T →
      IsCores fun j => T j ∘ fun p : ℝ × ℂ => p + (s₀, 0) := fun T hT =>
    isCores_comp (S := {0}) hT.contMDiff hT.periodic
      (fun j s w hw => by rw [mem_singleton_iff] at hw; rw [hw]; exact hT.mfderiv_bijective j s)
      (fun j l s t w hw w' hw' h => by
        rw [mem_singleton_iff] at hw hw'
        subst hw hw'
        exact ⟨(hT.injective j l s t h).1, rfl, (hT.injective j l s t h).2⟩)
      (fun _ => contDiff_id.add contDiff_const) (fun _ t w => by simp [add_right_comm])
      (fun _ s t h => by simpa using h)
      (fun _ s => by rw [fderiv_add_const, fderiv_fun_id]; exact bijective_id) fun _ s => by simp
  have hcores' : IsCores (K' 0) := by
    convert hshift _ hcores using 1
    funext j p
    simp [K', Prod.add_def]
  have hmap : Tendsto (fun q : ℝ × ℝ => (u₀ + q.1, s₀ + q.2)) (𝓝 0) (𝓝 (u₀, s₀)) :=
    (by fun_prop : Continuous fun q : ℝ × ℝ => (u₀ + q.1, s₀ + q.2)).tendsto' _ _ (by simp)
  have hγs : ContDiffAt ℝ ∞ γ (u₀ + (0 : ℝ × ℝ).1, s₀ + (0 : ℝ × ℝ).2) := by simpa using hγ
  have hγt : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => γ (u₀ + q.1, s₀ + q.2)) 0 :=
    ContDiffAt.comp (g := γ) (0 : ℝ × ℝ) hγs (by fun_prop)
  have hγ' : ContDiffAt ℝ ∞ γ' 0 :=
    (hγt.fst.sub contDiffAt_const).prodMk
      (S.contDiff.contDiffAt.comp (0 : ℝ × ℝ) (contDiffAt_const.mul hγt.snd))
  have hγ'0 : γ' 0 = 0 := by
    simp [γ', t₀, z, hγ0, Prod.ext_iff]
  have hev' : ∀ᶠ q in 𝓝 0, frame τ t₀ c σ a (γ' q) = K' q.1 i (q.2, 0) := by
    filter_upwards [hmap.eventually hev] with q hq
    show τ a (t₀ + ((γ _).1 - t₀), c * σ (S (c⁻¹ * z _))) = K (u₀ + q.1) i (q.2 + s₀, 0)
    rw [add_sub_cancel, hS, hσσ, ← mul_assoc, mul_inv_cancel₀ hc, one_mul, add_comm q.2, ← hq]
  have hz' : HasFDerivAt (fun q => (γ' q).2)
      (S.comp (c⁻¹ • L)) 0 := by
    have h1 : HasFDerivAt (fun q : ℝ × ℝ => (u₀ + q.1, s₀ + q.2))
        (ContinuousLinearMap.id ℝ (ℝ × ℝ)) 0 := (hasFDerivAt_id (0 : ℝ × ℝ)).const_add (u₀, s₀)
    have h2 : HasFDerivAt z L ((fun q : ℝ × ℝ => (u₀ + q.1, s₀ + q.2)) 0) := by
      simpa using (hγ.snd.differentiableAt (by simp)).hasFDerivAt
    have h3 := h2.comp 0 h1
    rw [ContinuousLinearMap.comp_id] at h3
    exact S.hasFDerivAt.comp 0 (h3.const_mul c⁻¹)
  have honly' : ∀ j b s t, K' 0 j (s, 0) = frame τ t₀ c σ b (t, 0) →
      j = i ∧ ∃ n : ℤ, s = n * (2 * π) := fun j b s t h => by
    obtain ⟨hj, n, hn⟩ := honly j b (s + s₀) (t₀ + t) (by simpa [K', frame, hσ0] using h)
    exact ⟨hj, n, by linarith⟩
  have h := exists_isGermJoined_across_normal hτ' hK' hper' hcores' hγ' hγ'0 hev'
    (by rw [hz'.fderiv]; simp [hS, c, hc]; rcases hσ with rfl | rfl <;> simp)
    (by rw [hz'.fderiv]; simpa [hS, d] using hσI) honly'
  -- back to the given parameters
  obtain ⟨U, hU, hU0, hUc⟩ := exists_isCores (P := ℝ) hK hper (isCompact_singleton (x := u₀))
    fun u hu => (mem_singleton_iff.1 hu).symm ▸ hcores
  have hback : ∀ᶠ u in 𝓝[≠] (0 : ℝ), IsGermJoined τ (K (u₀ + u)) (K' u) := by
    have ht : Tendsto (fun u : ℝ => u₀ + u) (𝓝[≠] 0) (𝓝[≠] u₀) :=
      tendsto_nhdsWithin_iff.2
        ⟨((continuous_const.add continuous_id).tendsto' 0 u₀ (add_zero u₀)).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun u (hu : u ≠ 0) => by simpa using hu⟩
    filter_upwards [ht.eventually hiso,
      ht.eventually (eventually_nhdsWithin_of_eventually_nhds (hU.mem_nhds (hU0 rfl)))] with u hu huU
    have hT := hUc _ huU
    have hj := isGermJoined_comp hτ hT.contMDiff hT.periodic (S := {0})
      (fun j s w hw => by rw [mem_singleton_iff] at hw; rw [hw]; exact hT.mfderiv_bijective j s)
      (fun j l s t w hw w' hw' h => by
        rw [mem_singleton_iff] at hw hw'
        subst hw hw'
        exact ⟨(hT.injective j l s t h).1, rfl, (hT.injective j l s t h).2⟩)
      (Ψ := fun v _ p => p + (v * s₀, 0))
      (fun _ => contDiff_snd.add ((contDiff_fst.mul contDiff_const).prodMk contDiff_const))
      (fun v _ t w => by simp [add_right_comm]) (fun v _ _ s t h => by simpa using h)
      (fun v _ _ s => by rw [fderiv_add_const, fderiv_fun_id]; exact bijective_id)
      (fun v _ _ s => by simp) fun v _ j b s t => by simpa using hu j b (s + v * s₀) t
    convert hj using 1
    · funext j p
      simp [Prod.add_def]
    · funext j p
      simp [K', Prod.add_def]
  have hneg : Tendsto (fun x : ℝ => -x) (𝓝[>] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_neg.tendsto' 0 0 neg_zero).mono_left nhdsWithin_le_nhds),
      eventually_nhdsWithin_of_forall fun x (hx : (0 : ℝ) < x) => neg_ne_zero.2 hx.ne'⟩
  filter_upwards [h, hneg.eventually hback,
    (tendsto_id'.2 (nhdsWithin_mono 0 fun x (hx : (0 : ℝ) < x) => hx.ne')).eventually hback]
    with x hx h1 h2
  exact h1.trans ((hx.of_frame hc hσ).trans h2.symm)

/-- Links joined along a family with finitely many times of crossing, each with one transverse
crossing, are joined as germs. -/
theorem isGermJoined_of_finite (hτ : IsTubes τ)
    (hK : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 3) ∞
      fun q : ℝ × ℝ × ℂ => K q.1 i q.2)
    (hper : ∀ u i t w, K u i (t + 2 * π, w) = K u i (t, w))
    (hcores : ∀ u ∈ Icc (0 : ℝ) 1, IsCores (K u))
    (hoff : ∀ u ∈ ({0, 1} : Set ℝ), ∀ i a s t, K u i (s, 0) ≠ τ a (t, 0))
    (htrans : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i a s t, K u i (s, 0) = τ a (t, 0) →
      IsTransverseCrossing τ K i a (u, s))
    (hfin : {u ∈ Icc (0 : ℝ) 1 | ∃ i a s t, K u i (s, 0) = τ a (t, 0)}.Finite)
    (hsep : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j a b s s' t t', K u i (s, 0) = τ a (t, 0) →
      K u j (s', 0) = τ b (t', 0) → i = j ∧ ∃ n : ℤ, s - s' = n * (2 * π)) :
    IsGermJoined τ (K 0) (K 1) := by
  set Z := {u ∈ Icc (0 : ℝ) 1 | ∃ i a s t, K u i (s, 0) = τ a (t, 0)}
  have hseg : ∀ a b : ℝ, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 →
      (∀ u ∈ uIcc a b, u ∉ Z) → IsGermJoined τ (K a) (K b) := fun a b ha hb hab => by
    have hmem : ∀ v ∈ Icc (0 : ℝ) 1, a + v * (b - a) ∈ uIcc a b := fun v hv => by
      rcases le_total a b with h | h
      · rw [uIcc_of_le h]
        constructor <;> nlinarith [hv.1, hv.2]
      · rw [uIcc_of_ge h]
        constructor <;> nlinarith [hv.1, hv.2]
    have hI : ∀ v ∈ Icc (0 : ℝ) 1, a + v * (b - a) ∈ Icc (0 : ℝ) 1 := fun v hv =>
      uIcc_subset_Icc ha hb (hmem v hv)
    simpa using isGermJoined_of_family hτ (K := fun v => K (a + v * (b - a)))
      (fun j => (hK j).comp (((contDiff_const.add (contDiff_id.mul contDiff_const)).contMDiff.comp
        contMDiff_fst).prodMk contMDiff_snd))
      (fun v => hper _) (fun v hv => hcores _ (hI v hv))
      fun v hv j b s t h => hab _ (hmem v hv) ⟨hI v hv, j, b, s, t, h⟩
  have hloc : ∀ u₀ ∈ Icc (0 : ℝ) 1, ∃ δ > 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      u ∉ Z → v ∉ Z → dist u u₀ < δ → dist v u₀ < δ → IsGermJoined τ (K u) (K v) := by
    intro u₀ hu₀
    obtain ⟨δ, hδ, hδZ⟩ := Metric.mem_nhds_iff.1
      ((hfin.sdiff (t := {u₀})).isClosed.isOpen_compl.mem_nhds (x := u₀) fun h => h.2 rfl)
    have honly : ∀ w, dist w u₀ < δ → w ∈ Z → w = u₀ := fun w hw hwZ => by
      by_contra hne
      exact hδZ hw ⟨hwZ, hne⟩
    by_cases hZ : u₀ ∈ Z
    swap
    · refine ⟨δ, hδ, fun u hu v hv _ _ hdu hdv => hseg u v hu hv fun w hw hwZ => hZ ?_⟩
      have hw' : dist w u₀ < δ := by
        rw [Real.dist_eq, abs_lt] at hdu hdv ⊢
        rcases mem_uIcc.1 hw with h | h <;> constructor <;> linarith [h.1, h.2]
      exact honly w hw' hwZ ▸ hwZ
    obtain ⟨-, i, a, s₀, t₀, h₀⟩ := hZ
    have hu₀' : u₀ ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨lt_of_le_of_ne hu₀.1 fun h => ?_, lt_of_le_of_ne hu₀.2 fun h => ?_⟩
      · exact hoff u₀ (Or.inl h.symm) i a s₀ t₀ h₀
      · exact hoff u₀ (Or.inr h) i a s₀ t₀ h₀
    have hiso : ∀ᶠ u in 𝓝[≠] u₀, ∀ j b s t, K u j (s, 0) ≠ τ b (t, 0) := by
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds
          (inter_mem (Metric.ball_mem_nhds u₀ hδ) (Icc_mem_nhds hu₀'.1 hu₀'.2)),
        self_mem_nhdsWithin] with u hu hne j b s t h
      exact hne (honly u hu.1 ⟨hu.2, j, b, s, t, h⟩)
    have hacross := exists_isGermJoined_across hτ hK hper (hcores u₀ hu₀) (htrans u₀ hu₀ i a s₀ t₀ h₀)
      (fun j b s t h => by
        obtain ⟨hij, n, hn⟩ := hsep u₀ hu₀ j i b a s s₀ t t₀ h h₀
        exact ⟨hij, n, hn⟩) hiso
    obtain ⟨x, hx, hx0, hxb⟩ := (hacross.and (Ioo_mem_nhdsGT
      (lt_min hδ (lt_min hu₀'.1 (sub_pos.2 hu₀'.2))) : ∀ᶠ x in 𝓝[>] (0 : ℝ), _ ∈ Ioo _ _)).exists
    obtain ⟨hxδ, hx1, hx2⟩ : x < δ ∧ x < u₀ ∧ x < 1 - u₀ :=
      ⟨hxb.trans_le (min_le_left _ _), hxb.trans_le ((min_le_right _ _).trans (min_le_left _ _)),
        hxb.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
    refine ⟨δ, hδ, fun u hu v hv huZ hvZ hdu hdv => ?_⟩
    have hto : ∀ w ∈ Icc (0 : ℝ) 1, w ∉ Z → dist w u₀ < δ →
        IsGermJoined τ (K w) (K (u₀ + x)) := by
      intro w hw hwZ hdw
      rw [Real.dist_eq, abs_lt] at hdw
      have hne : w ≠ u₀ := fun h => hwZ (h ▸ ⟨hu₀, i, a, s₀, t₀, h₀⟩)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine (hseg w (u₀ - x) hw ⟨by linarith, by linarith⟩ fun y hy hyZ => ?_).trans hx
        rcases mem_uIcc.1 hy with h | h
        all_goals
          have hy' := honly y (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [h.1, h.2]) hyZ
          linarith [h.1, h.2]
      · refine hseg w (u₀ + x) hw ⟨by linarith, by linarith⟩ fun y hy hyZ => ?_
        rcases mem_uIcc.1 hy with h | h
        all_goals
          have hy' := honly y (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [h.1, h.2]) hyZ
          linarith [h.1, h.2]
    exact (hto u hu huZ hdu).trans (hto v hv hvZ hdv).symm
  choose! δ hδ hδj using hloc
  obtain ⟨ε, hε, hcov⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    (c := fun u : Icc (0 : ℝ) 1 => ball (u : ℝ) (δ u)) (fun _ => isOpen_ball)
    fun u hu => mem_iUnion.2 ⟨⟨u, hu⟩, mem_ball_self (hδ u hu)⟩
  have hnear : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, u ∉ Z → v ∉ Z → dist u v < ε →
      IsGermJoined τ (K u) (K v) := fun u hu v hv huZ hvZ huv => by
    obtain ⟨w, hw⟩ := hcov v hv
    exact hδj w w.2 u hu v hv huZ hvZ (hw huv) (hw (mem_ball_self hε))
  have hend : ∀ e ∈ ({0, 1} : Set ℝ), e ∉ Z := fun e he ⟨_, j, b, s, t, h⟩ => hoff e he j b s t h
  have hchain : ∀ n : ℕ, ∀ u ∈ Icc (0 : ℝ) 1, u ∉ Z → u ≤ n * (ε / 2) →
      IsGermJoined τ (K 0) (K u) := by
    intro n
    induction n with
    | zero =>
      intro u hu _ hle
      obtain rfl : u = 0 := le_antisymm (by simpa using hle) hu.1
      exact IsGermJoined.refl _
    | succ n ih =>
      intro u hu huZ hle
      rcases le_or_gt u (ε / 2) with hsmall | hbig
      · exact hnear 0 (left_mem_Icc.2 zero_le_one) u hu (hend 0 (Or.inl rfl)) huZ
          (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1])
      · obtain ⟨v, ⟨hv1, hv2⟩, hvZ⟩ := ((Ioo_infinite
          (show max 0 (u - ε) < u - ε / 2 from max_lt (by linarith) (by linarith))).sdiff hfin).nonempty
        rw [max_lt_iff] at hv1
        have hvI : v ∈ Icc (0 : ℝ) 1 := ⟨hv1.1.le, by linarith [hu.2]⟩
        push_cast at hle
        exact (ih v hvI hvZ (by linarith)).trans (hnear v hvI u hu hvZ huZ
          (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith))
  obtain ⟨n, hn⟩ := exists_nat_ge (1 / (ε / 2))
  exact hchain n 1 (right_mem_Icc.2 zero_le_one) (hend 1 (Or.inr rfl))
    (by rwa [div_le_iff₀ (by positivity)] at hn)

/-- Tubed links off fixed circles which are isotopic are joined by isotopies off the circles and
strip crossings. -/
theorem isJoinedOff_of_isotopy (hτ : IsTubes τ) {H : ℝ → Fin m → ℝ × ℂ → N}
    (hH : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 3) ∞
      fun q : ℝ × ℝ × ℂ => H q.1 i q.2)
    (hHt : ∀ u, IsTubes (H u)) (h0 : IsOff τ (H 0)) (h1 : IsOff τ (H 1)) :
    IsJoinedOff τ (H 0) (H 1) := by
  have hoff : ∀ u ∈ ({0, 1} : Set ℝ), ∀ i a s t, H u i (s, 0) ≠ τ a (t, 0) := fun u hu i a s t =>
    by rcases hu with rfl | rfl
       · exact h0 i a (s, 0) t
       · exact h1 i a (s, 0) t
  obtain ⟨K, hK, hKper, hKc, hKoff, hKj, hKt⟩ := exists_family_transverse hτ hH
    (fun u => (hHt u).periodic) (fun u _ => (hHt u).isCores) hoff
  obtain ⟨L, hL, hLper, hLc, hLoff, hLj, hLt, hLfin, hLsep⟩ :=
    exists_family_separated hτ hK hKper hKc hKoff hKt
  have h := ((hKj 0 (Or.inl rfl)).trans (hLj 0 (Or.inl rfl))).trans
    ((isGermJoined_of_finite hτ hL hLper hLc hLoff hLt hLfin hLsep).trans
      ((hKj 1 (Or.inr rfl)).trans (hLj 1 (Or.inr rfl))).symm)
  exact h.isJoinedOff (hHt 0) (hHt 1) h0 h1

section Level

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] {n : ℕ} {g : M → ℝ} {c : ℝ}

/-- Tubes off the cores of fixed tubes which are isotopic in a regular level are joined by the
moves in the level. -/
theorem eqvGen_isLevelMove (hg : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ g)
    (hc : ∀ x, g x = c → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) g x ≠ 0) {K : Fin n → ℝ × ℂ → M}
    {T T' : Fin m → ℝ × ℂ → M} (hK : IsTubeSystem (g ⁻¹' {c}) K)
    (hT : IsTubeSystem (g ⁻¹' {c} \ tubeCores K) T)
    (hT' : IsTubeSystem (g ⁻¹' {c} \ tubeCores K) T')
    (h : AreIsotopicTubes (g ⁻¹' {c}) T T') :
    Relation.EqvGen (IsLevelMove (g ⁻¹' {c}) K) T T' := by
  have hZ := isRegularZeroSet_levelFun hg hc
  let _ := hZ.chartedSpace
  have := hZ.isManifold
  exact eqvGen_isLevelMove_of hZ (fun τ H hτ hH hHt h0 h1 => isJoinedOff_of_isotopy hτ hH hHt h0 h1)
    hK hT hT' h

end Level

end HandleCalculus.Cerf

end
