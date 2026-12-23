/-
A single transverse connection brought to a normalised crossing.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldBridge.Across.Crossing
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldBridge.Across.Scaled
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldBridge.Across.Transition
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldNodes.Transition

/-!
# Normalising a crossing

Boxes turned and shrunk, the fields scaled over a band of values and one factor of one box
linearly changed make a single transverse connection a normalised crossing.  Off the time of the
connection this changes the fields by steps.

## Main results

* `HandleCalculus.Cerf.IsOrderedFamily.exists_isCrossing`: the normalisation.
-/

noncomputable section

open Set Filter Metric Function Canon Canon.FlowHandle
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

open GeneralPosition Rechart

/-- Multiplication by a nonzero complex number, linear over the reals. -/
def mulBy (z : ℂ) (hz : z ≠ 0) : ℂ ≃L[ℝ] ℂ :=
  ContinuousLinearEquiv.smulLeft (Units.mk0 z hz)

/-- It is the product. -/
@[simp]
theorem mulBy_apply {z : ℂ} (hz : z ≠ 0) (x : ℂ) : mulBy z hz x = z * x := rfl

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M] in
/-- A connection does not depend on the speed along its orbit. -/
theorem isConnection_iff_of_timeChange {φ φ' : ℝ → M → M} {cl ck : ℂ × ℂ → M} {e : ℂ}
    (h : ∀ x, ∃ τ : ℝ ≃o ℝ, ∀ s, φ' s x = φ (τ s) x) :
    IsConnection φ' cl ck e ↔ IsConnection φ cl ck e :=
  and_congr_right fun _ =>
    let ⟨_, hτ⟩ := h (cl (0, e))
    tendsto_atTop_iff_of_timeChange hτ

variable [T2Space M] [CompactSpace M] {m : ℕ} {g : M → ℝ} {a b : ℝ} {c : Fin m → ℂ × ℂ → M}

namespace IsOrderedFamily

/-- Two coordinates of the same orbits near the first axis have the same invariants. -/
theorem eventually_invariant_eq {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [TopologicalSpace Q] {W : P → M → EuclideanSpace ℝ (Fin 4)} {ψ : P → ℝ → M → M}
    (F : IsOrderedFamily g a b W ψ c) (k : Fin m) {q₀ : Q} {u : Q → P} {α β : Q → ℂ × ℂ}
    (hα : ContinuousAt α q₀) (hβ : ContinuousAt β q₀) (hα0 : α q₀ ∈ boxDomain)
    (hβ0 : β q₀ ∈ boxDomain) (hα1 : (α q₀).1 ≠ 0) (hβ1 : (β q₀).1 ≠ 0) (hα2 : (α q₀).2 = 0)
    (hβ2 : (β q₀).2 = 0)
    (horb : ∀ᶠ q in 𝓝 q₀, ∃ t, ψ (u q) t (c k (α q)) = c k (β q)) :
    ∀ᶠ q in 𝓝 q₀, ‖(α q).1‖ • (α q).2 = ‖(β q).1‖ • (β q).2 ∧
      ‖(α q).1‖⁻¹ • (α q).1 = ‖(β q).1‖⁻¹ • (β q).1 := by
  obtain ⟨r, hr, hrad⟩ := F.exists_radius_orbit k
  filter_upwards [horb, hα.eventually (isOpen_boxDomain.mem_nhds hα0),
    hβ.eventually (isOpen_boxDomain.mem_nhds hβ0), hα.fst.eventually_ne hα1,
    hβ.fst.eventually_ne hβ1,
    (hα.fst.norm.mul hα.snd.norm).eventually (eventually_lt_nhds (b := r) (by simp [hα2, hr])),
    (hβ.fst.norm.mul hβ.snd.norm).eventually (eventually_lt_nhds (b := r) (by simp [hβ2, hr]))]
    with q ⟨t, ht⟩ h1 h2 h3 h4 h5 h6
  exact hrad (u q) _ h1 _ h2 h3 h4 h5 h6 t ht

/-- A single transverse connection gives a normalised crossing, one step away off its time. -/
theorem exists_isCrossing {W : ℝ → M → EuclideanSpace ℝ (Fin 4)} {ψ : ℝ → ℝ → M → M}
    (F : IsOrderedFamily g a b W ψ c) {u₀ θ₀ : ℝ} {l k : Fin m}
    (h : IsConnection (ψ u₀) (c l) (c k) (Circle.exp θ₀ : ℂ))
    (honly : ∀ l' k' e, IsConnection (ψ u₀) (c l') (c k') e →
      l' = l ∧ k' = k ∧ e = (Circle.exp θ₀ : ℂ))
    (htr : IsTransverseConnection ψ (c l) (c k) (u₀, θ₀)) :
    ∃ W' ψ' c' v v' G, IsCrossing g a b W' ψ' c' u₀ l k v v' G ∧
      ∀ᶠ x in 𝓝[≠] (0 : ℝ), IsFieldStep (W (u₀ + x)) (W' (u₀ + x)) := by
  classical
  have hlk := F.lt_of_isConnection h
  have hne : k ≠ l := fun e => (e ▸ hlk).false
  -- the normal coordinate with unit first part and its derivative
  obtain ⟨t₁, γ₁, hγ₁, hγ₁d, hγ₁2, hγ₁1, hev₁, -⟩ := F.exists_connection_coord h
  obtain ⟨t₂, γ₂, hγ₂, hγ₂d, hγ₂2, hev₂, hbij⟩ := id htr
  have hγ₂1 : (γ₂ (u₀, θ₀)).1 ≠ 0 := fun h0 => by
    have e1 : c k 0 = ψ u₀ t₂ (c l (0, (Circle.exp θ₀ : ℂ))) := by
      rw [← hev₂.self_of_nhds]
      exact congrArg (c k) (Prod.ext h0.symm hγ₂2.symm)
    refine F.not_critical_snd l (e := (Circle.exp θ₀ : ℂ)) (Circle.norm_coe _) ?_
    rw [← (F.isFlow u₀).neg_apply t₂ (c l (0, (Circle.exp θ₀ : ℂ))), ← e1, F.flow_centre]
    exact F.critical k
  set v₀ := (γ₁ (u₀, θ₀)).1
  have hv₀ : v₀ ≠ 0 := norm_ne_zero_iff.1 (by rw [hγ₁1]; exact one_ne_zero)
  set D₀ : ℝ × ℝ →L[ℝ] ℂ :=
    ‖(γ₂ (u₀, θ₀)).1‖ • fderiv ℝ (fun q => (γ₂ q).2) (u₀, θ₀)
  have hz₁ : HasFDerivAt (fun q => ‖(γ₁ q).1‖ • (γ₁ q).2) D₀ (u₀, θ₀) := by
    have h2 := hasFDerivAt_smul_of_eq_zero
      ((hγ₂.fst.norm ℝ hγ₂1).differentiableAt (by simp))
      ((hγ₂.snd.differentiableAt (by simp)).hasFDerivAt) hγ₂2
    refine h2.congr_of_eventuallyEq ?_
    refine (F.eventually_invariant_eq k (u := Prod.fst) hγ₁.continuousAt hγ₂.continuousAt
      hγ₁d hγ₂d hv₀ hγ₂1 hγ₁2 hγ₂2 ?_).mono fun q hq => hq.1
    filter_upwards [hev₁, hev₂] with q h1 h2
    refine ⟨t₂ - t₁, ?_⟩
    rw [h1, h2, ← (F.isFlow q.1).map_add, sub_add_cancel]
  have hbij₀ : Bijective D₀ := by
    have hc : ‖(γ₂ (u₀, θ₀)).1‖ ≠ 0 := norm_ne_zero_iff.2 hγ₂1
    exact ⟨fun x y hxy => hbij.injective (smul_right_injective ℂ hc hxy), fun z => by
      obtain ⟨x, hx⟩ := hbij.surjective (‖(γ₂ (u₀, θ₀)).1‖⁻¹ • z)
      exact ⟨x, by
        show ‖(γ₂ (u₀, θ₀)).1‖ • fderiv ℝ (fun q => (γ₂ q).2) (u₀, θ₀) x = z
        rw [hx, smul_inv_smul₀ hc]⟩⟩
  set d₀ := D₀ (0, 1)
  have hd₀ : d₀ ≠ 0 := fun h0 => by
    have h1 := hbij₀.injective (show D₀ (0, 1) = D₀ 0 by rw [map_zero]; exact h0)
    exact one_ne_zero (congrArg Prod.snd h1)
  set u₂ : ℂ := -Complex.I * (‖d₀‖⁻¹ • d₀)
  have hu₂ : ‖u₂‖ = 1 := by
    simp [u₂, inv_mul_cancel₀ (norm_ne_zero_iff.2 hd₀)]
  have hu₂0 : u₂ ≠ 0 := norm_ne_zero_iff.1 (by rw [hu₂]; exact one_ne_zero)
  have hd₀u : d₀ = ‖d₀‖ • (Complex.I * u₂) := by
    have h1 : Complex.I * u₂ = ‖d₀‖⁻¹ • d₀ := by
      simp only [u₂, Complex.real_smul]
      linear_combination (-((‖d₀‖⁻¹ : ℝ) : ℂ) * d₀) * Complex.I_mul_I
    rw [h1, smul_inv_smul₀ (norm_ne_zero_iff.2 hd₀)]
  -- the band and the size of the boxes
  obtain ⟨w, v, v', w', haw, hwv, hvv, hvw, hwk, hbelow, hreg⟩ := F.exists_gap k
  have hzero : (0 : ℂ × ℂ) ∈ boxDomain := by simp [boxDomain]
  have hout : ∀ i, g (c i 0) ∉ Icc w w' := fun i hi =>
    hreg _ (F.critical i) ⟨hi.1, hi.2.trans_lt hwk⟩
  have hnear : ∀ᶠ z : ℂ × ℂ in 𝓝 0, ∀ i, g (c i z) ∉ Icc w w' := eventually_all.2 fun i =>
    (F.isMorse.1.continuous.continuousAt.comp
      ((F.isFlowBox 0 i).isLocalDiffeomorphAt 0 hzero).contMDiffAt.continuousAt).eventually
      (isClosed_Icc.isOpen_compl.mem_nhds (hout i))
  obtain ⟨δ, hδ, hδg⟩ := Metric.eventually_nhds_iff_ball.1 hnear
  set ε := min 1 (δ / 4)
  have hε : 0 < ε := lt_min one_pos (by linarith)
  have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε.ne'
  -- the turned boxes
  set s₁ : Fin m → ℂ := fun i => if i = k then v₀ else 1
  set s₂ : Fin m → ℂ := fun i =>
    if i = k then u₂ else if i = l then (Circle.exp θ₀ : ℂ) else 1
  have hs₁ : ∀ i, ‖s₁ i‖ = 1 := fun i => by
    by_cases h : i = k <;> simp [s₁, h, v₀, hγ₁1]
  have hs₂ : ∀ i, ‖s₂ i‖ = 1 := fun i => by
    by_cases h : i = k <;> by_cases h' : i = l <;> simp [s₂, h, h', hu₂, hne.symm]
  have hm₁ : ∀ i, (ε : ℂ) * s₁ i ≠ 0 := fun i =>
    mul_ne_zero hεC (norm_ne_zero_iff.1 (by rw [hs₁ i]; exact one_ne_zero))
  have hm₂ : ∀ i, (ε : ℂ) * s₂ i ≠ 0 := fun i =>
    mul_ne_zero hεC (norm_ne_zero_iff.1 (by rw [hs₂ i]; exact one_ne_zero))
  set A₁ : Fin m → ℂ ≃L[ℝ] ℂ := fun i => mulBy _ (hm₁ i)
  set B₁ : Fin m → ℂ ≃L[ℝ] ℂ := fun i => mulBy _ (hm₂ i)
  have hn : ∀ {s z : ℂ}, ‖s‖ = 1 → ‖(ε : ℂ) * s * z‖ = ε * ‖z‖ := fun hs => by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le, hs, mul_one]
  have hA₁ : ∀ i z, ‖A₁ i z‖ = ε * ‖z‖ := fun i z => by rw [mulBy_apply, hn (hs₁ i)]
  have hB₁ : ∀ i z, ‖B₁ i z‖ = ε * ‖z‖ := fun i z => by rw [mulBy_apply, hn (hs₂ i)]
  have hε1 : ∀ z : ℂ, ε * ‖z‖ ≤ ‖z‖ := fun z =>
    mul_le_of_le_one_left (norm_nonneg z) (min_le_left _ _)
  set L₁ : Fin m → (ℂ × ℂ) ≃L[ℝ] (ℂ × ℂ) := fun i => (A₁ i).prodCongr (B₁ i)
  have F₁ := F.precomp L₁
    (fun i p hp => prodCongr_mem_boxDomain (fun z => (hA₁ i z).trans_le (hε1 z))
      (fun z => (hB₁ i z).trans_le (hε1 z)) hp)
    fun i t p => boxFlow_prodCongr _ _ t p
  set c₁ : Fin m → ℂ × ℂ → M := fun i p => c i (L₁ i p)
  have hc₁g : ∀ i, ∀ p ∈ boxDomain, g (c₁ i p) ∉ Icc w w' := fun i p hp => by
    refine hδg (L₁ i p) (mem_ball_zero_iff.2 ?_) i
    have hεδ : ε ≤ δ / 4 := min_le_right _ _
    rw [Prod.norm_def, max_lt_iff]
    simp only [L₁, ContinuousLinearEquiv.prodCongr_apply, hA₁, hB₁]
    exact ⟨by nlinarith [hp.1, norm_nonneg p.1], by nlinarith [hp.2, norm_nonneg p.2]⟩
  have hconn₁ : ∀ {u l' k' e}, IsConnection (ψ u) (c₁ l') (c₁ k') e →
      IsConnection (ψ u) (c l') (c k') (s₂ l' * e) := fun {u l' k' e} he => by
    have h1 := (isConnection_prodCongr_iff (F.isFlow u) (F.isFlowBox u l')
      (fun z => (hB₁ l' z).trans_le (hε1 z)) (L₁ k') he.1).1 he
    rwa [hB₁, he.1, mul_one, mulBy_apply, Complex.real_smul, Complex.ofReal_inv, mul_assoc,
      inv_mul_cancel_left₀ hεC] at h1
  have hs₂l : s₂ l = (Circle.exp θ₀ : ℂ) := by simp [s₂, hne.symm]
  have honly₁ : ∀ {l' k' e}, IsConnection (ψ u₀) (c₁ l') (c₁ k') e →
      l' = l ∧ k' = k ∧ e = 1 := fun {l' k' e} he => by
    obtain ⟨rfl, rfl, he'⟩ := honly _ _ _ (hconn₁ he)
    rw [hs₂l] at he'
    exact ⟨rfl, rfl, mul_left_cancel₀ (Circle.coe_ne_zero _) (he'.trans (mul_one _).symm)⟩
  -- the scaled fields
  obtain ⟨ρ, hρ, hρ0, -, hρK, hρA⟩ := exists_unitField F.isMorse.1 (F.pseudo u₀)
    F.isMorse.finite_setOf_isCriticalPoint (K := Icc v v') isClosed_Icc
    (fun p hp hI => hreg p hp ⟨hwv.le.trans hI.1, hI.2.trans_lt (hvw.trans hwk)⟩)
    (A := Iic w ∪ Ici w') (isClosed_Iic.union isClosed_Ici)
    (Set.disjoint_left.2 fun t ht hI => ht.elim (fun h => (hwv.trans_le hI.1).not_ge h)
      fun h => (hI.2.trans_lt hvw).not_ge h)
  have hρbox : ∀ i, ∀ p ∈ boxDomain, ρ (c₁ i p) = 1 := fun i p hp => by
    refine (hρA _ (.inl ?_)).self_of_nhds
    by_contra hI
    simp only [mem_union, mem_Iic, mem_Ici, not_or, not_le] at hI
    exact hc₁g i p hp ⟨hI.1.le, hI.2.le⟩
  obtain ⟨φ, F₂, hφ⟩ := F₁.exists_scaled (σ := fun u : ℝ => u) contDiff_id (ρ := fun _ => ρ)
    (hρ.comp contMDiff_snd) (fun _ => hρ0)
    (fun p hp => (hρA p (.inr hp)).mono fun x hx _ => hx) fun i p hp _ => hρbox i p hp
  have hconn₂ : ∀ {u l' k' e}, IsConnection (φ u) (c₁ l') (c₁ k') e ↔
      IsConnection (ψ u) (c₁ l') (c₁ k') e := fun {u l' k' e} =>
    isConnection_iff_of_timeChange fun x => let ⟨τ, _, hτ⟩ := hφ u x; ⟨τ, hτ⟩
  -- the orbit out along `exp θ` in the turned box is that out along `exp (θ₀ + θ)`
  have haxis : ∀ u (θ : ℝ), c₁ l (0, (Circle.exp θ : ℂ)) =
      ψ u (Real.log ε) (c l (0, (Circle.exp (θ₀ + θ) : ℂ))) := fun u θ => by
    have hb : boxFlow (Real.log ε) ((0 : ℂ), (Circle.exp (θ₀ + θ) : ℂ)) =
        (0, ε • (Circle.exp (θ₀ + θ) : ℂ)) := by
      rw [boxFlow_apply, smul_zero, Real.exp_log hε]
    have hd : ((0 : ℂ), ε • (Circle.exp (θ₀ + θ) : ℂ)) ∈ boxDomain := by
      refine ⟨by simp, ?_⟩
      show ‖ε • (Circle.exp (θ₀ + θ) : ℂ)‖ < 2
      rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hε.le]
      exact (min_le_left _ _).trans_lt one_lt_two
    rw [(F.isFlowBox u l).flow_eq _ ⟨by simp, by simp⟩ _ (by rw [hb]; exact hd), hb]
    simp only [c₁, L₁, A₁, B₁, ContinuousLinearEquiv.prodCongr_apply, mulBy_apply, mul_zero,
      hs₂l, Complex.real_smul, Circle.exp_add, Circle.coe_mul, mul_assoc]
  have hconn : IsConnection (φ u₀) (c₁ l) (c₁ k) 1 := by
    refine hconn₂.2 ⟨norm_one, ?_⟩
    have h0 := haxis u₀ 0
    rw [Circle.exp_zero, Circle.coe_one, add_zero] at h0
    rw [h0, (tendsto_flow_iff (F.isFlow u₀) _).1]
    exact (show c₁ k 0 = c k 0 by simp [c₁]) ▸ h.2
  -- the coordinate of the new connection
  obtain ⟨t, γ, hγ, hγd, hγ2, hγ1, hev, -⟩ := F₂.exists_connection_coord (θ₀ := 0)
    (l := l) (k := k) (u₀ := u₀) (by simpa using hconn)
  set sh : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, θ₀ + q.2)
  have hsh0 : sh (u₀, 0) = (u₀, θ₀) := by simp [sh]
  have hshc : Continuous sh := continuous_fst.prodMk (continuous_const.add continuous_snd)
  set α : ℝ × ℝ → ℂ × ℂ := fun q => L₁ k (γ q)
  have hα : ∀ q, α q = ((ε : ℂ) * v₀ * (γ q).1, (ε : ℂ) * u₂ * (γ q).2) := fun q => by
    simp [α, L₁, A₁, B₁, s₁, s₂]
  have hαd : α (u₀, 0) ∈ boxDomain := prodCongr_mem_boxDomain
    (fun z => (hA₁ k z).trans_le (hε1 z)) (fun z => (hB₁ k z).trans_le (hε1 z)) hγd
  have hinv := F.eventually_invariant_eq k (u := Prod.fst) (q₀ := (u₀, (0 : ℝ))) (α := α)
    (β := fun q => γ₁ (sh q))
    ((L₁ k).continuous.continuousAt.comp hγ.continuousAt)
    (ContinuousAt.comp (g := γ₁) (by rw [hsh0]; exact hγ₁.continuousAt) hshc.continuousAt)
    hαd (by simp only [hsh0]; exact hγ₁d)
    (by
      rw [hα]
      exact mul_ne_zero (mul_ne_zero hεC hv₀) (norm_ne_zero_iff.1 (by rw [hγ1]; exact one_ne_zero)))
    (by simp only [hsh0]; exact hv₀) (by simp [hα, hγ2]) (by simp only [hsh0]; exact hγ₁2)
    (by
      filter_upwards [hev, (hshc.tendsto' _ _ hsh0).eventually hev₁] with q hq hq₁
      obtain ⟨τ, -, hτ⟩ := hφ q.1 (c₁ l (0, (Circle.exp q.2 : ℂ)))
      refine ⟨t₁ - (τ t + Real.log ε), ?_⟩
      show ψ q.1 _ (c₁ k (γ q)) = c k (γ₁ (sh q))
      rw [hq, hτ, haxis q.1 q.2, hq₁, ← (F.isFlow q.1).map_add, ← (F.isFlow q.1).map_add]
      congr 1
      ring)
  have hγ0 : γ (u₀, 0) = (1, 0) := by
    have e := hinv.self_of_nhds.2
    simp only [hα, hsh0] at e
    rw [show ‖v₀‖ = 1 from hγ₁1, hn hγ₁1, hγ1] at e
    simp only [inv_one, one_smul, mul_one, Complex.real_smul, Complex.ofReal_inv] at e
    rw [← mul_assoc, inv_mul_cancel_left₀ hεC] at e
    exact Prod.ext (mul_left_cancel₀ hv₀ (e.trans (mul_one v₀).symm)) hγ2
  set D : ℝ × ℝ →L[ℝ] ℂ := (ε ^ 2)⁻¹ • ((mulBy u₂ hu₂0).symm : ℂ →L[ℝ] ℂ).comp D₀
  have hz : HasFDerivAt (fun q => (γ q).2) D (u₀, 0) := by
    have hsh : HasFDerivAt sh (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (u₀, (0 : ℝ)) :=
      ((hasFDerivAt_fst).prodMk (hasFDerivAt_snd.const_add θ₀)).congr_fderiv (by ext <;> simp)
    have h1 : HasFDerivAt (fun q => ‖(γ₁ (sh q)).1‖ • (γ₁ (sh q)).2) D₀ (u₀, 0) :=
      ((HasFDerivAt.comp (g := fun q => ‖(γ₁ q).1‖ • (γ₁ q).2) (u₀, (0 : ℝ))
        (by rw [hsh0]; exact hz₁) hsh)).congr_fderiv (ContinuousLinearMap.comp_id _)
    have h2 := ((mulBy u₂ hu₂0).symm : ℂ →L[ℝ] ℂ).hasFDerivAt.comp (u₀, (0 : ℝ)) h1
    have hμ : DifferentiableAt ℝ (fun q => (ε ^ 2 * ‖(γ q).1‖)⁻¹) (u₀, 0) :=
      (((hγ.fst.norm ℝ (norm_ne_zero_iff.1 (by rw [hγ1]; exact one_ne_zero))).differentiableAt
        (by simp)).const_mul _).inv (by rw [hγ1]; positivity)
    refine ((hasFDerivAt_smul_of_eq_zero hμ h2 ?_).congr_fderiv ?_).congr_of_eventuallyEq ?_
    · simp [hsh0, hγ₁2]
    · simp [D, hγ1]
    filter_upwards [hinv, hγ.continuousAt.fst.eventually_ne
      (norm_ne_zero_iff.1 (by rw [hγ1]; exact one_ne_zero))] with q ⟨hq, _⟩ hq1
    simp only [hα] at hq
    rw [hn hγ₁1] at hq
    have hc : ε ^ 2 * ‖(γ q).1‖ ≠ 0 := mul_ne_zero (pow_ne_zero 2 hε.ne') (norm_ne_zero_iff.2 hq1)
    show (γ q).2 = (ε ^ 2 * ‖(γ q).1‖)⁻¹ •
      (mulBy u₂ hu₂0).symm (‖(γ₁ (sh q)).1‖ • (γ₁ (sh q)).2)
    rw [eq_inv_smul_iff₀ hc, ← hq]
    apply (mulBy u₂ hu₂0).injective
    rw [(mulBy u₂ hu₂0).apply_symm_apply, mulBy_apply]
    simp only [Complex.real_smul]
    push_cast
    ring
  set ν := ‖d₀‖ / ε ^ 2
  have hν : 0 < ν := div_pos (norm_pos_iff.2 hd₀) (by positivity)
  have hD01 : D (0, 1) = ν * Complex.I := by
    show (ε ^ 2)⁻¹ • (mulBy u₂ hu₂0).symm d₀ = _
    rw [show (mulBy u₂ hu₂0).symm d₀ = ‖d₀‖ • Complex.I from (mulBy u₂ hu₂0).injective (by
      rw [ContinuousLinearEquiv.apply_symm_apply, mulBy_apply, Complex.real_smul]
      conv_lhs => rw [hd₀u, Complex.real_smul]
      ring)]
    simp only [ν, Complex.real_smul]
    push_cast
    ring
  have hDsurj : Surjective D := fun z => by
    obtain ⟨x, hx⟩ := hbij₀.surjective ((mulBy u₂ hu₂0) (ε ^ 2 • z))
    refine ⟨x, ?_⟩
    show (ε ^ 2)⁻¹ • (mulBy u₂ hu₂0).symm (D₀ x) = z
    rw [hx, ContinuousLinearEquiv.symm_apply_apply, inv_smul_smul₀ (pow_ne_zero 2 hε.ne')]
  have hD10 : (D (1, 0)).re ≠ 0 := fun h0 => by
    obtain ⟨x, hx⟩ := hDsurj 1
    rw [show x = x.1 • (1, 0) + x.2 • (0, 1) by simp, map_add, map_smul, map_smul, hD01] at hx
    simpa [h0] using congrArg Complex.re hx
  -- the transition and the frame of the start
  have horig : φ u₀ t (c₁ l (0, 1)) = c₁ k (1, 0) := by
    rw [← hγ0, hev.self_of_nhds]
    simp
  obtain ⟨G, H, hG0, hH0, hGH, hHθ⟩ := F₂.exists_transition (t := t) horig
  have hG1 := (hGH.self_of_nhds).1.differentiableAt (by simp) |>.hasFDerivAt
  have hH1 := (hGH.self_of_nhds).2.1.differentiableAt (by simp) |>.hasFDerivAt
  set D₁ := fderiv ℝ G 0
  set D₂ := fderiv ℝ H 0
  have hleft : D₂.comp D₁ = ContinuousLinearMap.id ℝ _ :=
    ((HasFDerivAt.comp (g := H) 0 (by rw [hG0]; exact hH1) hG1).congr_of_eventuallyEq
      (hGH.mono fun q hq => hq.2.2.1.symm)).unique (hasFDerivAt_id 0)
  have hinj : Injective D₁ := LeftInverse.injective fun x => DFunLike.congr_fun hleft x
  have hsurj : Surjective D₁ := (LinearMap.injective_iff_surjective (f := D₁.toLinearMap)).1 hinj
  set σ := (D₂ (1, 0)).1
  have hD₂ : D₂ (1, 0) = (σ, ν * Complex.I) := by
    refine Prod.ext rfl ?_
    have hT : HasFDerivAt (fun θ : ℝ => ((θ, 0) : ℝ × ℂ))
        ((ContinuousLinearMap.id ℝ ℝ).prod 0) 0 :=
      (hasFDerivAt_id 0).prodMk (hasFDerivAt_const 0 0)
    have h1 := (hasFDerivAt_snd.comp 0
      (HasFDerivAt.comp (g := H) 0 (by exact hH1) hT)).hasDerivAt
    have hS : HasFDerivAt (fun θ : ℝ => ((u₀, θ) : ℝ × ℝ))
        ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) 0 :=
      (hasFDerivAt_const u₀ 0).prodMk (hasFDerivAt_id 0)
    have h2 := ((hasFDerivAt_smul_of_eq_zero ((hγ.fst.norm ℝ (by rw [hγ0]; simp)).differentiableAt
      (by simp)) hz hγ2).comp 0 hS).hasDerivAt
    have hcont : Tendsto (fun θ : ℝ => ((u₀, θ) : ℝ × ℝ)) (𝓝 0) (𝓝 (u₀, 0)) :=
      (continuous_const.prodMk continuous_id).tendsto' _ _ rfl
    have heq : (fun θ : ℝ => (H (θ, 0)).2) =ᶠ[𝓝 0]
        fun θ => ‖(γ (u₀, θ)).1‖ • (γ (u₀, θ)).2 := by
      filter_upwards [hHθ, hcont.eventually hev,
        hcont.eventually (hγ.continuousAt.eventually (isOpen_boxDomain.mem_nhds hγd))]
        with θ ⟨p, hp, hpf, hH⟩ hθ hθd
      rw [hH, (F₂.isFlowBox u₀ k).injOn hp hθd (hpf.symm.trans hθ.symm)]
      rfl
    have h3 := (h1.congr_of_eventuallyEq heq.symm).unique h2
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, zero_apply, ContinuousLinearMap.coe_snd', hγ1,
      one_smul, hD01] at h3
    exact h3
  have hD₁ : D₁ (σ, ν * Complex.I) = (1, 0) := by
    obtain ⟨x, hx⟩ := hsurj (1, 0)
    have h1 : D₂ (D₁ x) = x := DFunLike.congr_fun hleft x
    rw [hx, hD₂] at h1
    rw [h1, hx]
  set ξ := (D₁ (1, 0)).2
  set η := (D₁ (0, 1)).2
  set κ := ‖ξ‖ + ‖η‖ + 1
  have hκ : 0 < κ := by positivity
  set A₀ : ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun z => κ⁻¹ • (z.re • ξ + z.im • η)
      map_add' := fun x y => by simp only [Complex.add_re, Complex.add_im, add_smul, smul_add]; abel
      map_smul' := fun s x => by
        simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul, RingHom.id_apply, smul_add,
          smul_smul]
        module }
  have hA₀i : Injective A₀ := (injective_iff_map_eq_zero _).2 fun z hz => by
    have h0 : z.re • ξ + z.im • η = 0 :=
      (smul_eq_zero.1 (show κ⁻¹ • (z.re • ξ + z.im • η) = 0 from hz)).resolve_left
        (inv_ne_zero hκ.ne')
    have h1 : D₁ ((z.re, (z.im : ℂ)) - (D₁ (z.re, (z.im : ℂ))).1 • (σ, ν * Complex.I)) = 0 := by
      rw [map_sub, map_smul, hD₁]
      refine Prod.ext (by simp) ?_
      have hdec : ((z.re, (z.im : ℂ)) : ℝ × ℂ) = z.re • (1, 0) + z.im • (0, 1) := by simp
      simp only [Prod.snd_sub, Prod.smul_snd, smul_zero, sub_zero, Prod.snd_zero]
      rw [hdec, map_add, map_smul, map_smul]
      simpa using h0
    obtain ⟨h2, h3⟩ := Prod.mk.inj (sub_eq_zero.1 (hinj (h1.trans (map_zero D₁).symm)))
    have h4 := congrArg Complex.im h3
    simp [hν.ne'] at h4
    simp only [h4, zero_smul] at h2 h3
    exact Complex.ext (by simpa using h2) (by simpa using congrArg Complex.re h3)
  set A : ℂ ≃L[ℝ] ℂ := (LinearEquiv.ofBijective A₀ ⟨hA₀i,
    LinearMap.injective_iff_surjective.1 hA₀i⟩).toContinuousLinearEquiv
  have hA : ∀ z, A z = κ⁻¹ • (z.re • ξ + z.im • η) := fun z => rfl
  have hAn : ∀ z, ‖A z‖ ≤ ‖z‖ := fun z => by
    rw [hA, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hκ.le), inv_mul_le_iff₀ hκ]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    nlinarith [mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm z) (norm_nonneg ξ),
      mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm z) (norm_nonneg η), norm_nonneg z]
  -- the first factor of the start changed
  set A₂ : Fin m → ℂ ≃L[ℝ] ℂ := fun i => if i = l then A else ContinuousLinearEquiv.refl ℝ ℂ
  set L₂ : Fin m → (ℂ × ℂ) ≃L[ℝ] (ℂ × ℂ) := fun i =>
    (A₂ i).prodCongr (ContinuousLinearEquiv.refl ℝ ℂ)
  have hA₂ : ∀ i z, ‖A₂ i z‖ ≤ ‖z‖ := fun i z => by
    by_cases h : i = l <;> simp [A₂, h, hAn]
  have hL₂m : ∀ i, ∀ p ∈ boxDomain, L₂ i p ∈ (boxDomain : Set (ℂ × ℂ)) := fun i p hp =>
    prodCongr_mem_boxDomain (hA₂ i) (fun z => le_rfl) hp
  have F₃ := F₂.precomp L₂ hL₂m fun i t p => boxFlow_prodCongr _ _ t p
  set c₂ : Fin m → ℂ × ℂ → M := fun i p => c₁ i (L₂ i p)
  have hck : c₂ k = c₁ k := funext fun p => by simp [c₂, L₂, A₂, hne]
  have hcl : ∀ e, c₂ l (0, e) = c₁ l (0, e) := fun e => by simp [c₂, L₂, A₂]
  have hcl' : ∀ z e, c₂ l (A.symm z, e) = c₁ l (z, e) := fun z e => by simp [c₂, L₂, A₂]
  refine ⟨_, φ, c₂, v, v', fun q => ((G q).1, A.symm (G q).2),
    { family := F₃
      connection := ⟨norm_one, by rw [hcl, hck]; exact hconn.2⟩
      only := fun l' k' e he => ?_
      lt := haw.trans hwv
      lt' := hvv
      lt_centre := ?_
      below := ?_
      regular := fun p hp hI => hreg p hp ⟨hwv.le.trans hI.1, ?_⟩
      unit := hρK
      boxes := fun i p hp hI => hc₁g i _ (hL₂m i p hp) ⟨hwv.le.trans hI.1, hI.2.trans hvw.le⟩
      coord := ⟨t, γ, D, hγ, hγ0, ?_, hz, hD10, by simp [hD01], by simp [hD01, hν.ne']⟩
      smooth := hGH.mono fun q hq => hq.1.fst.prodMk (A.symm.contDiff.contDiffAt.comp q hq.1.snd)
      map_zero := by simp [hG0]
      orbit := hGH.mono fun q hq => ?_
      frame := ?_ }, ?_⟩
  · have h1 := (isConnection_prodCongr_iff (F₂.isFlow u₀) (F₂.isFlowBox u₀ l')
      (fun z => le_rfl) (L₂ k') he.1).1 he
    simp only [ContinuousLinearEquiv.coe_refl', id_eq, he.1, inv_one, one_smul] at h1
    exact honly₁ (hconn₂.1 h1)
  · show v' < g (c₁ k (L₂ k 0))
    simpa [c₁] using hvw.trans hwk
  · show g (c₁ l (L₂ l 0)) < v
    simpa [c₁] using (hbelow l hlk).trans hwv
  · simpa [c₂, c₁] using hI.2
  · exact hev.mono fun q hq => by rw [hck, hcl]; exact hq
  · obtain ⟨s, hs⟩ := hq.2.2.2
    exact ⟨s, by rw [hck, hcl']; exact hs⟩
  · refine ⟨((ContinuousLinearMap.fst ℝ ℝ ℂ).comp D₁).prod
      ((A.symm : ℂ →L[ℝ] ℂ).comp ((ContinuousLinearMap.snd ℝ ℝ ℂ).comp D₁)), σ, ν, κ,
      (hasFDerivAt_fst.comp 0 hG1).prodMk
        ((A.symm : ℂ →L[ℝ] ℂ).hasFDerivAt.comp 0 (hasFDerivAt_snd.comp 0 hG1)), hν, hκ, ?_, ?_, ?_⟩
    · show A.symm ξ = κ
      rw [A.symm_apply_eq, hA]
      simp [Complex.ofReal_ne_zero.2 hκ.ne']
    · show A.symm η = κ * Complex.I
      rw [A.symm_apply_eq, hA]
      simp [Complex.ofReal_ne_zero.2 hκ.ne']
    · show ((D₁ (σ, ν * Complex.I)).1, A.symm (D₁ (σ, ν * Complex.I)).2) = _
      rw [hD₁]
      simp
  -- off the time of the connection the fields are one step away
  · obtain ⟨r, hr, hiso⟩ := Metric.eventually_nhds_iff_ball.1 (F.eventually_eq_of_transverse htr)
    have hmem := F.eventually_connection_mem (u₀ := u₀) (k₀ := k)
      (fun l' k' e he => (honly l' k' e he).2.1)
      (N := {l} ×ˢ (Circle.exp '' ball θ₀ r))
      ((isOpen_discrete _).prod (isLocalHomeomorph_circleExp.isOpenMap _ isOpen_ball))
      fun l' z hz => by
        obtain ⟨rfl, -, e⟩ := honly _ _ _ hz
        exact ⟨rfl, θ₀, mem_ball_self hr, Subtype.ext e.symm⟩
    have hadd : Tendsto (fun x : ℝ => u₀ + x) (𝓝[≠] 0) (𝓝 u₀) :=
      ((continuous_const.add continuous_id).tendsto' 0 u₀ (add_zero u₀)).mono_left
        nhdsWithin_le_nhds
    filter_upwards [hadd.eventually hmem, hadd.eventually (ball_mem_nhds u₀ hr),
      self_mem_nhdsWithin] with x hx hxr hx0
    have hno : ∀ l' k' e, ¬IsConnection (ψ (u₀ + x)) (c₁ l') (c₁ k') e := fun l' k' e he => by
      have h1 := hconn₁ he
      obtain ⟨rfl, hl', θ, hθ, hθe⟩ := hx l' k' ⟨_, mem_sphere_zero_iff_norm.2 h1.1⟩ h1
      obtain rfl : l' = l := hl'
      have h2 : ((u₀ + x, θ) : ℝ × ℝ) ∈ ball (u₀, θ₀) r := by
        rw [← ball_prod_same]; exact ⟨hxr, hθ⟩
      have hv : (Circle.exp θ : ℂ) = s₂ l' * e := congrArg Subtype.val hθe
      have h3 := hiso _ h2 (by rw [hv]; exact h1)
      exact hx0 (add_eq_left.1 (congrArg Prod.fst h3))
    set S := Real.smoothTransition
    obtain ⟨φ', F', hφ'⟩ := F₁.exists_scaled (σ := fun _ : ℝ => u₀ + x) contDiff_const
      (ρ := fun s y => 1 - S s + S s * ρ y)
      (((contMDiff_const.sub (Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst))).add
        ((Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst).mul
          (hρ.comp contMDiff_snd)))
      (fun s y => by
        rcases (Real.smoothTransition.nonneg s).eq_or_lt with h0 | h0
        · rw [show S s = 0 from h0.symm]; norm_num
        · have : S s ≤ 1 := Real.smoothTransition.le_one s
          nlinarith [mul_pos h0 (hρ0 y)])
      (fun p hp => (hρA p (.inr hp)).mono fun y hy s => by rw [hy]; ring)
      fun i p hp s => by rw [hρbox i p hp]; ring
    have hstep := F'.isFieldStep fun s _ l' k' e he => hno l' k' e
      ((isConnection_iff_of_timeChange fun y =>
        let ⟨τ, _, hτ⟩ := hφ' s y; ⟨τ, hτ⟩).1 he)
    simpa [S, Real.smoothTransition.zero, Real.smoothTransition.one] using hstep

end IsOrderedFamily

end HandleCalculus.Cerf

end
