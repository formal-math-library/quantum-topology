/-
The sign of a linear equation on a punctured surface with small exponential weights.
-/
import Canon.Lemmas.FloerApplications.Taubes.Surface.SquareIndex
import Canon.Lemmas.FloerApplications.Taubes.Systems.AttachedSigns
import Canon.Lemmas.FloerApplications.Taubes.Systems.SlowSystems

/-!
# Small exponential weights

Solutions with small exponential weights are solutions of an equation whose limits are shifted by a
small number. Its sign differs from that of the equation without weights by the signs of the slow
changes between these limits.

## Main result

* `FarFloer.Taubes.AreSurfaceSigns.exists_forall_weightedSystem_eq`: the sign with small weights.
-/

universe u

open Complex EmbeddedContact Filter Function MeasureTheory Set
open FurtherProofs.InstantonKnot
open scoped ContDiff Manifold Topology

namespace FarFloer.Taubes

attribute [local instance] circleBorel borelSpace_circle

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}

namespace SurfaceSystem

/-- The limits of a system to which one system is attached at each of the ends in the list. -/
private theorem limit_attachAll {ℓ : v.Domain → CylinderSystem} {x : v.Domain → ℝ} {p : v.Domain}
    (L : List v.Domain) : ∀ S : SurfaceSystem v, p ∈ L ∨ S.limit p = (ℓ p).limit (σ p) →
      (S.attachAll σ l x (L.map fun p => (p, ℓ p))).limit p = (ℓ p).limit (σ p) := by
  classical
  induction L with
  | nil => exact fun S h => h.resolve_left List.not_mem_nil
  | cons q L h =>
    refine fun S hp => h (S.attach σ l q (x q) (ℓ q)) ?_
    by_cases hpq : p = q
    · rw [← hpq]
      exact .inr (update_self p _ S.limit)
    · exact hp.imp (fun hp => (List.mem_cons.1 hp).resolve_left hpq) fun hp =>
        (update_of_ne hpq _ S.limit).trans hp

/-- If systems without further unknowns and equations are attached, the others stay the same. -/
private theorem border_attachAll {x : v.Domain → ℝ} {L : List (v.Domain × CylinderSystem)}
    (hL : ∀ q ∈ L, q.2.border = ⟨0, 0, Fin.elim0, Fin.elim0⟩) :
    ∀ S : SurfaceSystem v, (S.attachAll σ l x L).border = S.border := by
  induction L with
  | nil => exact fun _ => rfl
  | cons q L h =>
    refine fun S => (h (fun q' hq' => hL q' (List.mem_cons_of_mem q hq')) _).trans ?_
    rw [border_attach, hL q List.mem_cons_self]
    exact congrArg₂ (ValueBorder.mk _ _) (Fin.append_right_nil _ _ rfl)
      (Fin.append_right_nil _ _ rfl)

/-- The term changes little if the terms of the attached systems do. -/
private theorem norm_term_attachAll_sub_le {L : List (v.Domain × CylinderSystem)}
    {x : v.Domain → ℝ} {r : ℝ}
    (hL : ∀ q ∈ L, ∀ y : ℝ × ℝ, ‖q.2.limit (-σ q.1) y.2 - q.2.term y‖ ≤ r) (z : v.Domain) :
    ∀ S : SurfaceSystem v, ‖(S.attachAll σ l x L).term z - S.term z‖ ≤ L.length * r := by
  induction L with
  | nil => exact fun S => by simp [attachAll]
  | cons q L h =>
    intro S
    set S' := S.attach σ l q.1 (x q.1) q.2
    have h2 : ‖S'.term z - S.term z‖ ≤ r := by
      have h3 := hL q List.mem_cons_self
      have hr : 0 ≤ r := (norm_nonneg _).trans (h3 0)
      refine (congrArg norm (add_sub_cancel_left (S.term z) _)).trans_le ?_
      by_cases hz : z ∈ (chartAt ℂ q.1).source
      · rw [indicator_of_mem hz]
        refine ContinuousLinearMap.opNorm_le_bound _ hr fun w => ?_
        refine (norm_mul_le _ _).trans ?_
        rw [norm_conj, norm_endTurn, one_mul]
        exact (ContinuousLinearMap.le_of_opNorm_le _ (h3 _) w.1).trans
          (mul_le_mul_of_nonneg_left (norm_fst_le w) hr)
      · rw [indicator_of_notMem hz, norm_zero]
        exact hr
    rw [List.length_cons, Nat.cast_add_one, add_one_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (S'.term z) _).trans
      (add_le_add (h (fun q' hq' => hL q' (List.mem_cons_of_mem q hq')) S') h2)

end SurfaceSystem

/-- The order of systems without further equations does not matter. -/
private theorem attachSign_eq_one {R : Type*} [LinearOrder R] {r : v.Domain → R}
    {d : (ℝ → ℂ →L[ℝ] ℂ) → ZMod 2} {L : List (v.Domain × CylinderSystem)}
    (hL : ∀ q ∈ L, q.2.border.n = 0) : ∀ (A : v.Domain → ℝ → ℂ →L[ℝ] ℂ) (n : ℕ),
      attachSign σ r d A n L = 1 := by
  induction L with
  | nil => exact fun _ _ => rfl
  | cons q L h =>
    intro A n
    rw [attachSign, hL q List.mem_cons_self, zero_mul, pow_zero, one_mul]
    exact h (fun q' hq' => hL q' (List.mem_cons_of_mem q hq')) _ _

variable [CompactSpace v.Domain] [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] {X : v.Domain → ℂ}
  {hX : IsSurfaceField v σ l X} {G : v.Domain → ℝ}

/-- The product of a function of compact support with small powers of an exponential. -/
private theorem eventually_norm_squareVector_exp_sub_le
    (hG : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ G v.interior) {f : v.Domain → ℂ} (hf : f ∈ surfaceTests v)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ r : ℝ in 𝓝 0,
      ‖squareVector hX (fun z => Real.exp (r * G z) * f z) - squareVector hX f‖ ≤ ε := by
  have h1 : tsupport f ⊆ v.interior := fun z hz hp =>
    notMem_tsupport_iff_eventuallyEq.2 (hf.2 z hp) hz
  obtain ⟨D, hD⟩ := (isClosed_tsupport f).isCompact.exists_bound_of_continuousOn
    (hG.continuousOn.mono h1)
  have h2 (r : ℝ) : (fun z => (Real.exp (r * G z) : ℂ) * f z) ∈ surfaceTests v := by
    refine ⟨?_, fun p hp => (hf.2 p hp).mono fun z hz => by simp [hz]⟩
    exact (Real.contDiff_exp.contMDiff.comp_contMDiffOn (contMDiffOn_const.mul hG)).smul hf.1
  have h3 (r : ℝ) (hr : |r| * D ≤ 1) : ‖squareVector hX (fun z => Real.exp (r * G z) * f z) -
      squareVector hX f‖ ≤ 2 * (|r| * D) * ‖squareVector hX f‖ := by
    have h4 := memLp_of_mem_surfaceTests hX (h2 r)
    have h5 := memLp_of_mem_surfaceTests hX hf
    rw [squareVector, squareVector, dif_pos h4, dif_pos h5]
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [h4.coeFn_toLp, h5.coeFn_toLp, Lp.coeFn_sub (h4.toLp _) (h5.toLp _)]
      with z h6 h7 h8
    rw [h8, Pi.sub_apply, h6, h7, ← sub_one_mul, norm_mul]
    by_cases h9 : f z = 0
    · rw [h9, norm_zero, mul_zero, mul_zero]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have h10 : |r * G z| ≤ |r| * D := (abs_mul _ _).trans_le
      (mul_le_mul_of_nonneg_left (hD z (subset_tsupport f h9)) (abs_nonneg r))
    rw [← ofReal_one, ← ofReal_sub, norm_real]
    exact (Real.abs_exp_sub_one_le (h10.trans hr)).trans (mul_le_mul_of_nonneg_left h10 zero_le_two)
  have h4 : Tendsto (fun r : ℝ => 2 * (|r| * D) * ‖squareVector hX f‖) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have h5 : Tendsto (fun r : ℝ => |r| * D) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  filter_upwards [h4.eventually_le_const hε, h5.eventually_le_const one_pos] with r h6 h7
    using (h3 r h7).trans h6

variable (hX) in
/-- Small weights change the term little. -/
private theorem exists_norm_term_weightedSystem_sub_le (hG : IsHeight v σ (fun _ => -1) G)
    {T : v.Domain → ℂ →L[ℝ] ℂ} {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ} (hT : IsSurfacePotential v σ l T A) :
    ∃ C, ∀ r, 0 ≤ r → ∀ (hr : IsHeight v σ (fun _ => -r) fun z => r * G z) b z,
      ‖(weightedSystem hX hr T A b).term z - -(T z).comp (.fst ℝ ℂ (ℂ × ℂ))‖ ≤ r * C := by
  let D (z : v.Domain) : ℂ := surfaceOperator v X 0 (fun z => (G z : ℂ)) z
  obtain ⟨C₁, hC₁⟩ := hT.exists_norm_le
  obtain ⟨C₂, hC₂⟩ := (hT.add_height hX hG).exists_norm_le
  have hC (z : v.Domain) (w : ℂ) : ‖D z * w‖ ≤ (C₂ + C₁) * ‖w‖ := by
    have h2 : D z * w = (T z w + D z * w) - T z w := by ring
    rw [h2, add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (ContinuousLinearMap.le_of_opNorm_le _ (hC₂ z) w)
      (ContinuousLinearMap.le_of_opNorm_le _ (hC₁ z) w))
  refine ⟨C₂ + C₁, fun r hr hH b z => ?_⟩
  have hC0 : 0 ≤ C₂ + C₁ :=
    add_nonneg ((norm_nonneg _).trans (hC₂ z)) ((norm_nonneg _).trans (hC₁ z))
  have h1 : surfaceOperator v X 0 (fun z => ((r * G z : ℝ) : ℂ)) z = r * D z := by
    have h2 : (fun z => ((r * G z : ℝ) : ℂ)) = r • fun z => (G z : ℂ) := by
      ext z
      simp
    rw [h2]
    exact (congrFun (surfaceOperator_smul (fun z hz => mdifferentiableAt_of_contMDiffOn
      (ofRealCLM.contMDiff.comp_contMDiffOn hG.contMDiffOn) hz) r) z).trans (real_smul ..)
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hr hC0) fun w => ?_
  have h3 : ((weightedSystem hX hH T A b).term z - -(T z).comp (.fst ℝ ℂ (ℂ × ℂ))) w =
      -(r * (D z * w.1)) := by
    simp only [weightedSystem, weightedPotential_eq hX hH hT]
    change -(T z w.1 + surfaceOperator v X 0 (fun z => ((r * G z : ℝ) : ℂ)) z * w.1) -
      -(T z w.1) = _
    rw [h1]
    ring
  rw [h3, norm_neg, norm_mul, norm_real, Real.norm_of_nonneg hr, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((hC z w.1).trans
    (mul_le_mul_of_nonneg_left (norm_fst_le w) hC0)) hr

variable {σ₀ : (ℝ → ℂ →L[ℝ] ℂ) → (ℝ → ℂ →L[ℝ] ℂ) → BorderFunction CylinderSobolev CylinderSquare}
  {d : (ℝ → ℂ →L[ℝ] ℂ) → ZMod 2} {R : Type*} [LinearOrder R] {r : v.Domain → R}
  {ν : SurfaceSystem v → ℤ}

/-- **Small exponential weights** change the sign by the signs of slow changes. -/
theorem AreSurfaceSigns.exists_forall_weightedSystem_eq (hν : AreSurfaceSigns σ₀ d hX r ν)
    (hG : IsHeight v σ (fun _ => -1) G) {T : v.Domain → ℂ →L[ℝ] ℂ} {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ}
    (hT : IsSurfacePotential v σ l T A) {b : ValueBorder v.Domain}
    (hb : ∀ f ∈ range b.unknown ∪ range b.equation, f ∈ surfaceTests v) {δ : ℝ} (hδ : 0 < δ)
    {E : v.Domain → ℝ → ℤ} (hE : ∀ p ∈ v.punctures,
      AreSlowSigns σ₀ (Icc 0 δ) (fun x t => A p t - x • .id ℝ ℂ) (E p)) {κ : ℝ}
    (h : SurfaceSystem.IsRegular ⟨fun z => -(T z).comp (.fst ℝ ℂ (ℂ × ℂ)), A, b⟩ hX κ) :
    ∃ r₀ > 0, ∀ r ∈ Ioo 0 r₀, ∀ (hr : IsHeight v σ (fun _ => -r) fun z => r * G z) (κ' : ℝ),
      (weightedSystem hX hr T A (b.scale fun z => r * G z)).IsRegular hX κ' →
        ν (weightedSystem hX hr T A (b.scale fun z => r * G z)) =
          ν ⟨fun z => -(T z).comp (.fst ℝ ℂ (ℂ × ℂ)), A, b⟩ *
            ∏ p ∈ v.punctures, E p 0 * E p r := by
  obtain ⟨ε, hε, h1⟩ := hν.eq_of_norm_sub_le b.m b.n h.pos
  obtain ⟨C, hC⟩ := exists_norm_term_weightedSystem_sub_le hX hG hT
  -- small weights
  have hu (i : Fin b.m) : ∀ᶠ r : ℝ in 𝓝 0,
      ‖squareVector hX (fun z => Real.exp (-(r * G z)) * b.unknown i z) -
        squareVector hX (b.unknown i)‖ ≤ ε := by
    have h2 := eventually_norm_squareVector_exp_sub_le (hX := hX) hG.contMDiffOn
      (hb _ (.inl ⟨i, rfl⟩)) hε
    simp only [← neg_mul]
    exact (continuous_neg.tendsto' (0 : ℝ) 0 neg_zero).eventually h2
  have h2 : ∀ᶠ r : ℝ in 𝓝 0, (r * (C + v.punctures.card) ≤ ε ∧ r ≤ δ) ∧
      (∀ i, ‖squareVector hX (fun z => Real.exp (-(r * G z)) * b.unknown i z) -
        squareVector hX (b.unknown i)‖ ≤ ε) ∧
      ∀ i, ‖squareVector hX (fun z => Real.exp (r * G z) * b.equation i z) -
        squareVector hX (b.equation i)‖ ≤ ε :=
    (((Continuous.tendsto' (by fun_prop) 0 0 (by simp)).eventually_le_const hε).and
      (eventually_le_nhds hδ)).and ((eventually_all.2 hu).and (eventually_all.2 fun i =>
        eventually_norm_squareVector_exp_sub_le hG.contMDiffOn (hb _ (.inr ⟨i, rfl⟩)) hε))
  obtain ⟨r₀, hr₀, h3⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (nhdsWithin_le_nhds h2)
  refine ⟨r₀, hr₀, fun r hr hH κ' hS => ?_⟩
  obtain ⟨⟨h4, h5⟩, h6, h7⟩ := h3 hr
  have hE0 (p : v.Domain) (hp : p ∈ v.punctures) : E p 0 * E p 0 = 1 ∧ E p r * E p r = 1 :=
    ⟨(hE p hp).1 0 ⟨le_rfl, hδ.le⟩, (hE p hp).1 r ⟨hr.1.le, h5⟩⟩
  -- the systems that are attached
  have h8 (p : v.Domain) (hp : p ∈ v.punctures) : ∃ ℓ : CylinderSystem,
      ℓ.border = ⟨0, 0, Fin.elim0, Fin.elim0⟩ ∧ ℓ.limit (-σ p) = (fun t => A p t - r • .id ℝ ℂ) ∧
      ℓ.limit (σ p) = A p ∧ (∀ y : ℝ × ℝ, ‖ℓ.limit (-σ p) y.2 - ℓ.term y‖ ≤ r) ∧ ℓ.IsRegular ∧
      ℓ.signBy σ₀ = E p 0 * E p r := by
    obtain ⟨c, hc, hslow⟩ := (hE p hp).2
    obtain ⟨ψ, hψ, hψ', hR⟩ := exists_slow hr.1.le hc (σ p)
    have h8 : -σ p ≠ σ p := by
      obtain h | h := Int.units_eq_one_or (σ p) <;> simp [h]
    obtain ⟨h9, h10⟩ := hslow ψ (fun τ => if τ = σ p then 0 else r) hψ
      (fun s => ⟨Icc_subset_Icc_right h5 (hψ' s).1, (hψ' s).2⟩) hR
    refine ⟨_, rfl, ?_, ?_, fun y => ?_, h9, h10.trans ?_⟩
    · simp only [if_neg h8]
    · simp only [if_true]
      exact funext fun t => (congrArg (A p t - ·) (zero_smul ℝ _)).trans (sub_zero _)
    · simp only [if_neg h8, sub_sub_sub_cancel_left]
      have h11 : |ψ y.1 - r| ≤ r :=
        abs_le.2 ⟨by linarith [(hψ' y.1).1.1], by linarith [(hψ' y.1).1.2, hr.1]⟩
      refine ContinuousLinearMap.opNorm_le_bound _ hr.1.le fun w => ?_
      refine (congrArg norm (sub_smul (ψ y.1) r w).symm).trans_le ?_
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right h11 (norm_nonneg w)
    · obtain h | h := Int.units_eq_one_or (σ p)
      · simp [h]
      · simp [h, mul_comm]
  have : Nonempty CylinderSystem := ⟨⟨0, 0, 0, 0, Fin.elim0, Fin.elim0⟩⟩
  choose! ℓ hℓb hℓ₁ hℓ₂ hℓr hℓ hℓσ using h8
  let L := v.punctures.toList.map fun p => (p, ℓ p)
  have hL {P : v.Domain × CylinderSystem → Prop} (h : ∀ p ∈ v.punctures, P (p, ℓ p)) :
      ∀ q ∈ L, P q := fun q hq => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
    exact h p (Finset.mem_toList.1 hp)
  obtain ⟨ε', hε', κ₁, hκ₁, a, h9⟩ := hν.exists_isRegular_attachAll (L := L)
    (by simpa [L, Function.comp_def] using v.punctures.nodup_toList)
    (hL fun p hp => ⟨hp, hℓ p hp⟩) hS.pos
  set S := weightedSystem hX hH T A (b.scale fun z => r * G z)
  have h10 : ∀ᶠ ρ : ℝ in atTop, ∀ p ∈ v.punctures, S.IsClose σ l p ρ ε' :=
    (eventually_all_finset _).2 fun p hp => by
      obtain ⟨ρ₀, hρ₀⟩ := exists_forall_mem_source (σ p) ((hS.hasEndLoops p hp ε' hε').and
        (nhdsWithin_le_nhds ((eventually_all.2 fun i => (hb _ (.inl ⟨i, rfl⟩)).2 p hp).and
          (eventually_all.2 fun i => (hb _ (.inr ⟨i, rfl⟩)).2 p hp))))
      filter_upwards [eventually_gt_atTop ρ₀] with ρ hρ z hz _ hz'
      obtain ⟨h10, h11, h12⟩ := hρ₀ z hz (hρ.trans_le hz')
      exact ⟨h10, fun i => by simp [S, weightedSystem, ValueBorder.scale, h11 i],
        fun i => by simp [S, weightedSystem, ValueBorder.scale, h12 i]⟩
  obtain ⟨ρ, h11, h12⟩ := (h10.and (eventually_ge_atTop a)).exists
  obtain ⟨h13, h14⟩ := h9 S (fun _ => ρ) (fun _ => ρ + a) hS
    (hL fun p hp => ⟨(hℓ₁ p hp).symm, h11 p hp, h12, le_rfl⟩)
  rw [attachSign_eq_one (hL fun p hp => by rw [hℓb p hp]), one_mul] at h14
  set S₁ := S.attachAll σ l (fun _ => ρ + a) L
  have h15 : S₁.border = S.border := SurfaceSystem.border_attachAll (hL fun p hp => hℓb p hp) S
  have h16 (p : v.Domain) (hp : p ∈ v.punctures) : A p = S₁.limit p :=
    ((SurfaceSystem.limit_attachAll v.punctures.toList S (.inl (Finset.mem_toList.2 hp))).trans
      (hℓ₂ p hp)).symm
  have h17 (z : v.Domain) : ‖S₁.term z - -(T z).comp (.fst ℝ ℂ (ℂ × ℂ))‖ ≤ ε := by
    have h17 := SurfaceSystem.norm_term_attachAll_sub_le (σ := σ) (l := l) (x := fun _ => ρ + a)
      (hL fun p hp => hℓr p hp) z S
    refine (norm_sub_le_norm_sub_add_norm_sub _ (S.term z) _).trans
      ((add_le_add h17 (hC r hr.1.le hH _ z)).trans (le_trans (le_of_eq ?_) h4))
    simp only [L, List.length_map, Finset.length_toList]
    ring
  have h18 := h1 A _ S₁.term _ _ _ _ h h13.isBoundedTerm (fun z hz P => h13.norm_le z P hz)
    (fun p hp => by rw [h16 p hp]; exact h13.hasEndLoops p hp) (fun z _ => h17 z) h6 h7
  have h19 := hν.congr_limit h13 h16
  rw [h15] at h19
  have h20 : (L.map fun q => q.2.signBy σ₀).prod = ∏ p ∈ v.punctures, E p 0 * E p r := by
    rw [List.map_map]
    exact (Finset.prod_map_toList _ _).trans (Finset.prod_congr rfl hℓσ)
  have h21 : (∏ p ∈ v.punctures, E p 0 * E p r) * ∏ p ∈ v.punctures, E p 0 * E p r = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun p hp => by
      linear_combination E p r * E p r * (hE0 p hp).1 + (hE0 p hp).2
  have h22 : ν ⟨fun z => -(T z).comp (.fst ℝ ℂ (ℂ × ℂ)), A, b⟩ =
      ν S * ∏ p ∈ v.punctures, E p 0 * E p r := by
    rw [← h20, ← h14, ← h19]
    exact h18.2.symm
  rw [h22, mul_assoc, h21, mul_one]

end FarFloer.Taubes
