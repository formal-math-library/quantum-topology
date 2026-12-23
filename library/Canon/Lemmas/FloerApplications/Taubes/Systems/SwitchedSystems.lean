/-
Linear equations on a punctured surface whose potentials are switched at the necks.
-/
import Canon.Lemmas.FloerApplications.Taubes.Gluing.NeckSwitches
import Canon.Lemmas.FloerApplications.Taubes.Systems.AttachSign
import Canon.Lemmas.FloerApplications.Taubes.Systems.AttachedSigns
import Canon.Lemmas.FloerApplications.Taubes.Systems.LineSigns
import Canon.Lemmas.FloerApplications.Taubes.Systems.Weighted

/-!
# Systems that are switched at the necks

The potential of a linear equation on a punctured surface is made complex linear near the negative
ends, or on all the surface but near the positive ends. Far out the new equation is near the old one
with equations on the cylinder attached to its ends, so its sign is the product of their signs.

## Main definition

* `FarFloer.Taubes.endSystem r A b`: the equation on the cylinder with the limit `A` on one side and
  its complex linear part on the other.

## Main result

* `FarFloer.Taubes.AreNecks.exists_forall_isRegular`: the sign of a switched system.
-/

universe u

open Complex EmbeddedContact Filter Function Manifold Set Topology
open FurtherProofs.InstantonKnot (BorderFunction)
open scoped ComplexConjugate ContDiff Manifold

noncomputable section

namespace FarFloer.Taubes

attribute [local instance] circleBorel borelSpace_circle

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}

namespace SurfaceSystem

variable {x : v.Domain → ℝ} {L : List (v.Domain × CylinderSystem)}

variable (σ l) in
/-- What a system on the cylinder adds to the term, at the distance `x` in the end at `p`. -/
def endTerm (p : v.Domain) (x : ℝ) (ℓ : CylinderSystem) : v.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ :=
  indicator (chartAt ℂ p).source fun z =>
    (conj (endTurn v p (σ p) (l p) z) • (ℓ.limit (-σ p) (endCoordinate v p (σ p) z).im -
      ℓ.term ((endCoordinate v p (σ p) z).re - (σ p : ℤ) * x, (endCoordinate v p (σ p) z).im))).comp
        (.fst ℝ ℂ (ℂ × ℂ))

theorem term_attachAll (z : v.Domain) : ∀ S : SurfaceSystem v,
    (S.attachAll σ l x L).term z =
      S.term z + (L.map fun q => endTerm σ l q.1 (x q.1) q.2 z).sum := by
  induction L with
  | nil => exact fun S => (add_zero _).symm
  | cons q L ih =>
    intro S
    rw [List.map_cons, List.sum_cons, ← add_assoc]
    exact ih _

theorem limit_attachAll_of_notMem {p : v.Domain} (hp : p ∉ L.map Prod.fst) :
    ∀ S : SurfaceSystem v, (S.attachAll σ l x L).limit p = S.limit p := by
  classical
  induction L with
  | nil => exact fun S => rfl
  | cons q L ih =>
    rw [List.map_cons, List.mem_cons, not_or] at hp
    exact fun S => (ih hp.2 _).trans (update_of_ne hp.1 _ _)

theorem limit_attachAll {q : v.Domain × CylinderSystem} (hL : (L.map Prod.fst).Nodup)
    (hq : q ∈ L) : ∀ S : SurfaceSystem v, (S.attachAll σ l x L).limit q.1 = q.2.limit (σ q.1) := by
  classical
  induction L with
  | nil => exact (List.not_mem_nil hq).elim
  | cons q' L ih =>
    rw [List.map_cons, List.nodup_cons] at hL
    rcases List.mem_cons.1 hq with rfl | hq
    · exact fun S => (limit_attachAll_of_notMem hL.1 _).trans (by simp only [attach, update_self])
    · exact fun S => ih hL.2 hq _

theorem border_attachAll : ∀ S : SurfaceSystem v, (S.attachAll σ l x L).border =
    L.foldl (fun b q => b.append (q.2.border.carry σ l q.1 (x q.1))) S.border := by
  induction L with
  | nil => exact fun S => rfl
  | cons q L ih => exact fun S => ih _

end SurfaceSystem

/-- The operator of an end with the potential `A` as a system, if functions are measured after the
product with `exp (r s)`. -/
def endSystem (r : ℝ) (A : ℝ → ℂ →L[ℝ] ℂ) (b : ValueBorder (ℝ × ℝ)) : CylinderSystem :=
  ⟨fun q => switchedPotential A (fun t => complexPart (A t)) q.1 q.2 - r • .id ℝ ℂ,
    fun τ t => (if τ = 1 then A t else complexPart (A t)) - r • .id ℝ ℂ, b⟩

theorem endSystem_limit (r : ℝ) (A : ℝ → ℂ →L[ℝ] ℂ) (b : ValueBorder (ℝ × ℝ)) (τ : ℤˣ) :
    (endSystem r A b).limit τ =
      fun t => partlyComplex (switchValue τ) (A t) - r • .id ℝ ℂ := by
  funext t
  rcases Int.units_eq_one_or τ with rfl | rfl
  · simp [endSystem, switchValue, partlyComplex_zero]
  · simp [endSystem, switchValue, partlyComplex_one]

section Switch

variable [CompactSpace v.Domain] [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain]
  {X : v.Domain → ℂ} {T : v.Domain → ℂ →L[ℝ] ℂ} {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ} {G : v.Domain → ℝ}
  {r : ℝ} (hX : IsSurfaceField v σ l X) (hG : IsHeight v σ (fun _ => -r) G)
  (hT : IsSurfacePotential v σ l T A) {n : ℕ} {e : Fin n → v.Domain} {K : Fin n → Set v.Domain}
  {H : Fin n → v.Domain → ℝ} {R : ℝ} (hN : AreNecks σ l X e K H R) {s : ℤˣ} (hs : ∀ k, σ (e k) = s)

include hN in
omit [CompactSpace v.Domain] [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] in
theorem AreNecks.injective : Injective e := fun j k hjk => by
  obtain ⟨-, hz, h1⟩ := hN.point j (q := (R + 1, 0)) (lt_add_one R)
  obtain ⟨-, -, h2⟩ := hN.point k (q := (R + 1, 0)) (lt_add_one R)
  rw [← hjk] at h2
  exact hN.eq_of_lt hz (h1 ▸ lt_add_one R) (h2 ▸ lt_add_one R)

omit [CompactSpace v.Domain] in
/-- A border is near itself. -/
theorem ValueBorder.isNear_self (b : ValueBorder v.Domain) {ε : ℝ} (hε : 0 ≤ ε) :
    b.IsNear hX ε b :=
  ⟨rfl, rfl, fun i => by rwa [Fin.cast_refl, id, sub_self, norm_zero],
    fun i => by rwa [Fin.cast_refl, id, sub_self, norm_zero]⟩

include hT hN hs in
/-- **Potentials that are switched at the necks** are near the sum of the potentials. -/
private theorem AreNecks.eventually_norm_sub_attachAll_le {B : ℝ → v.Domain → ℝ}
    (hB : AreSwitches v σ (fun p => switchValue (σ p)) e H (switchValue (-s)) atTop
      (fun t _ => t) B)
    (A' A'' : v.Domain → ℝ → ℂ →L[ℝ] ℂ) (b b'' : ValueBorder v.Domain)
    (b' : Fin n → ValueBorder (ℝ × ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∀ z ∈ v.interior,
      ‖(weightedSystem hX hG (fun z => partlyComplex (B t z) (T z)) A' b'').term z -
        ((weightedSystem hX hG (fun z => partlyComplex (switchValue (-s)) (T z)) A'' b).attachAll
          σ l (fun _ => t)
            ((List.finRange n).map fun k => (e k, endSystem r (A (e k)) (b' k)))).term z‖ ≤ ε := by
  obtain ⟨C, hC⟩ := hT.exists_norm_le
  have h0 : IsSwitch v (fun _ => switchValue (-s)) fun _ => switchValue (-s) :=
    ⟨contMDiffOn_const, fun _ _ => .of_forall fun _ => rfl⟩
  have h1 (k : Fin n) : ∃ R', ∀ z ∈ (chartAt ℂ (e k)).source,
      R' < σ (e k) * (endCoordinate v (e k) (σ (e k)) z).re → R < H k z ∧ z ∈ v.interior ∧
        ‖endTurn v (e k) (σ (e k)) (l (e k)) z • T z -
          A (e k) (endCoordinate v (e k) (σ (e k)) z).im‖ ≤ ε / 8 :=
    exists_forall_mem_source (σ (e k)) (((hN.tendsto k).eventually_gt_atTop R).and
      ((eventually_mem_interior (e k)).and ((tendsto_zero_iff_norm_tendsto_zero.1
        (hT.tendsto (e k) (hN.mem k))).eventually_le_const (show 0 < ε / 8 by positivity))))
  choose R' hR' using h1
  have h2 (k : Fin n) {z : v.Domain} (hz : z ∈ v.interior) (hk : R < H k z) :
      z ∈ (chartAt ℂ (e k)).source ∧ H k z = σ (e k) * (endCoordinate v (e k) (σ (e k)) z).re := by
    obtain ⟨h3, h4, -⟩ := hN.far k hz hk
    rw [tubeCoordinate_fst _ (σ (e k))] at h4
    exact ⟨(hN.isTube k).subset h3, h4.symm⟩
  filter_upwards [hB.isSwitch, hB.below (ε / (|C| + 1)) (by positivity), eventually_all.2 fun k =>
    hB.above k (ε / (2 * (|C| + 1))) (by positivity), eventually_all.2 fun k =>
      eventually_gt_atTop (3 * (|R' k| + 1)), eventually_gt_atTop (3 * (|R| + 1))]
    with t hBt h3 h4 h5 h6 z hz
  -- the systems on the cylinder live far out
  have h7 (k : Fin n) (hk : 3 * H k z ≤ 2 * t) :
      SurfaceSystem.endTerm σ l (e k) t (endSystem r (A (e k)) (b' k)) z = 0 := by
    refine indicator_apply_eq_zero.2 fun hzk => ?_
    have h8 : σ (e k) * (endCoordinate v (e k) (σ (e k)) z).re - t ≤ -1 := by
      by_contra! h8
      have h9 := le_abs_self (R' k)
      obtain ⟨h10, -⟩ := hR' k z hzk (by linarith [h5 k, abs_nonneg (R' k)])
      linarith [(h2 k hz h10).2, h5 k, abs_nonneg (R' k)]
    have h9 := smoothTransition_of_le_neg_one (σ (e k)) h8
    have h10 : ((σ (e k) : ℤ) : ℝ) * ((σ (e k) : ℤ) *
        (endCoordinate v (e k) (σ (e k)) z).re - t) =
          (endCoordinate v (e k) (σ (e k)) z).re - (σ (e k) : ℤ) * t := by
      have h11 : ((σ (e k) : ℤ) : ℝ) * (σ (e k) : ℤ) = 1 := by
        rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
      linear_combination (endCoordinate v (e k) (σ (e k)) z).re * h11
    rw [h10] at h9
    rw [endSystem_limit]
    simp only [endSystem, switchedPotential_complexPart, h9, sub_self, smul_zero,
      ContinuousLinearMap.zero_comp]
  rw [SurfaceSystem.term_attachAll, List.map_map]
  change ‖_ - (_ + ((List.finRange n).map fun k =>
    SurfaceSystem.endTerm σ l (e k) t (endSystem r (A (e k)) (b' k)) z).sum)‖ ≤ ε
  rw [← Fin.sum_univ_def]
  simp only [weightedSystem]
  rw [weightedPotential_partlyComplex_apply hX hG hT hBt,
    weightedPotential_partlyComplex_apply hX hG hT h0]
  have h9 (L₁ L₂ D : ℂ →L[ℝ] ℂ) {a : ℝ} (h : ‖L₂ - L₁‖ ≤ a) :
      ‖-(L₁ + D).comp (.fst ℝ ℂ (ℂ × ℂ)) - -(L₂ + D).comp (.fst ℝ ℂ (ℂ × ℂ))‖ ≤ a := by
    have h10 : -(L₁ + D).comp (.fst ℝ ℂ (ℂ × ℂ)) - -(L₂ + D).comp (.fst ℝ ℂ (ℂ × ℂ)) =
        (L₂ - L₁).comp (.fst ℝ ℂ (ℂ × ℂ)) := by
      rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.add_comp, ContinuousLinearMap.sub_comp]
      abel
    rw [h10]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      (ContinuousLinearMap.norm_fst_le ℝ ℂ (ℂ × ℂ))).trans h)
  have hC' : ‖T z‖ ≤ |C| + 1 := (hC z).trans ((le_abs_self C).trans (lt_add_one _).le)
  by_cases h10 : ∀ k, 3 * H k z ≤ 2 * t
  · rw [Finset.sum_eq_zero fun k _ => h7 k (h10 k), add_zero]
    refine h9 _ _ _ ((norm_sub_rev _ _).trans_le ((norm_partlyComplex_sub_le' _ _ _).trans
      ((mul_le_mul (h3 z hz h10) hC' (norm_nonneg _) (by positivity)).trans_eq ?_)))
    field_simp
  · push Not at h10
    obtain ⟨k, hk⟩ := h10
    have hR0 := hN.pos
    rw [abs_of_pos hR0] at h6
    have hRk : R < H k z := by linarith
    obtain ⟨hzk, hzH⟩ := h2 k hz hRk
    rw [Finset.sum_eq_single k (fun j _ hj => h7 j (le_of_not_gt fun h => hj (hN.eq_of_lt hz
      (by linarith) hRk))) fun h => (h (Finset.mem_univ k)).elim]
    have h11 := h4 k z hz (by linarith)
    obtain ⟨-, -, h12⟩ := hR' k z hzk (by linarith [h5 k, le_abs_self (R' k), abs_nonneg (R' k)])
    have h13 : SurfaceSystem.endTerm σ l (e k) t (endSystem r (A (e k)) (b' k)) z = _ :=
      indicator_of_mem hzk _
    rw [h13, endSystem_limit]
    simp only [endSystem, switchedPotential_complexPart, sub_sub_sub_cancel_right, hs k]
    rw [hs k] at h11 h12
    set a := endTurn v (e k) s (l (e k)) z
    set L := A (e k) (endCoordinate v (e k) s z).im
    have hy : |Real.smoothTransition (-((endCoordinate v (e k) s z).re - (s : ℤ) * t))| ≤ 1 := by
      rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
    have hs1 : |switchValue (-s)| ≤ 1 := by
      rcases Int.units_eq_one_or s with rfl | rfl <;> norm_num [switchValue]
    generalize Real.smoothTransition (-((endCoordinate v (e k) s z).re - (s : ℤ) * t)) = y at *
    generalize switchValue (-s) = y' at *
    have ha : conj a * a = 1 := by
      rw [mul_comm, mul_conj, normSq_eq_norm_sq, norm_endTurn, one_pow, ofReal_one]
    generalize ContinuousLinearMap.mul ℝ ℂ _ = D
    refine (congrArg norm ?_).trans_le (h9 (partlyComplex (B t z) (T z) +
      conj a • (partlyComplex y' L - partlyComplex y L)) (partlyComplex y' (T z)) D ?_)
    · simp only [ContinuousLinearMap.add_comp]
      abel
    have h14 : partlyComplex y' (T z) - (partlyComplex (B t z) (T z) +
        conj a • (partlyComplex y' L - partlyComplex y L)) =
          conj a • (partlyComplex y' (a • T z) - partlyComplex y' L -
            (partlyComplex y (a • T z) - partlyComplex y L)) -
              (partlyComplex (B t z) (T z) - partlyComplex y (T z)) := by
      rw [← smul_partlyComplex, ← smul_partlyComplex, smul_sub, smul_sub, smul_sub, smul_sub,
        smul_smul, smul_smul, ha, one_smul, one_smul]
      abel
    rw [h14]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_conj, norm_endTurn, one_mul]
    have h15 {x : ℝ} (hx : |x| ≤ 1) : ‖partlyComplex x (a • T z) - partlyComplex x L‖ ≤ ε / 4 :=
      (norm_partlyComplex_sub_le _ _ _).trans ((mul_le_mul (add_le_add le_rfl hx) h12
        (norm_nonneg _) (by norm_num)).trans_eq (by ring))
    have h16 : ‖partlyComplex (B t z) (T z) - partlyComplex y (T z)‖ ≤ ε / 2 :=
      (norm_partlyComplex_sub_le' _ _ _).trans ((mul_le_mul h11 hC' (norm_nonneg _)
        (by positivity)).trans_eq (by field_simp))
    linarith [norm_sub_le (partlyComplex y' (a • T z) - partlyComplex y' L)
      (partlyComplex y (a • T z) - partlyComplex y L), h15 hs1, h15 hy]

include hT hN hs in
/-- **A system that is switched at the necks** is near the attached systems. -/
theorem AreNecks.eventually_isNear_attachAll {B : ℝ → v.Domain → ℝ}
    (hB : AreSwitches v σ (fun p => switchValue (σ p)) e H (switchValue (-s)) atTop
      (fun t _ => t) B)
    (hes : ∀ p ∈ v.punctures, σ p = s → p ∈ range e) (b : ValueBorder v.Domain)
    (b' : Fin n → ValueBorder (ℝ × ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, ((weightedSystem hX hG (fun z => partlyComplex (switchValue (-s)) (T z))
      (fun p t => partlyComplex (switchValue (-s)) (A p t)) b).attachAll σ l (fun _ => t)
        ((List.finRange n).map fun k => (e k, endSystem r (A (e k)) (b' k)))).IsNear hX ε
          (weightedSystem hX hG (fun z => partlyComplex (B t z) (T z))
            (fun p t => partlyComplex (switchValue (σ p)) (A p t))
              ((List.finRange n).foldl (fun c k => c.append ((b' k).carry σ l (e k) t)) b)) := by
  filter_upwards [hB.isSwitch, hN.eventually_norm_sub_attachAll_le hX hG hT hs hB
    (fun p t => partlyComplex (switchValue (σ p)) (A p t)) (fun p t =>
      partlyComplex (switchValue (-s)) (A p t)) b b b' hε] with t ht h1
  have hTt := hT.partlyComplex ht.contMDiffOn ht.eventually_eq
  refine ⟨isBoundedTerm_weightedSystem hX hG hTt _ _, fun z P _ => ?_,
    hasEndLoops_weightedSystem hX hG hTt _, fun p hp => ?_, fun z hz => h1 z hz, ?_⟩
  · simp only [weightedSystem, neg_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', map_zero, neg_zero, norm_zero]
    positivity
  · have h2 (k : Fin n) : (e k, endSystem r (A (e k)) (b' k)) ∈
        (List.finRange n).map fun k => (e k, endSystem r (A (e k)) (b' k)) :=
      List.mem_map_of_mem (List.mem_finRange k)
    have h3 : (((List.finRange n).map fun k => (e k, endSystem r (A (e k)) (b' k))).map
        Prod.fst).Nodup := by
      rw [List.map_map]
      exact (List.nodup_finRange n).map hN.injective
    by_cases h4 : σ p = s
    · obtain ⟨k, rfl⟩ := hes p hp h4
      exact (endSystem_limit r (A (e k)) (b' k) (σ (e k))).symm.trans
        (SurfaceSystem.limit_attachAll h3 (h2 k) _).symm
    · rw [SurfaceSystem.limit_attachAll_of_notMem fun h => ?_]
      · simp only [weightedSystem]
        rw [Int.units_ne_iff_eq_neg.1 h4]
      · obtain ⟨_, h5, rfl⟩ := List.mem_map.1 h
        obtain ⟨k, -, rfl⟩ := List.mem_map.1 h5
        exact h4 (hs k)
  · rw [SurfaceSystem.border_attachAll, List.foldl_map]
    exact ValueBorder.isNear_self hX _ hε.le

include hT in
/-- Weighted systems with test functions are close to their limits far out in the ends. -/
theorem eventually_isClose_weightedSystem {b : ValueBorder v.Domain}
    (hb : ∀ f ∈ range b.unknown ∪ range b.equation, f ∈ surfaceTests v) {p : v.Domain}
    (hp : p ∈ v.punctures) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ρ in atTop, (weightedSystem hX hG T A b).IsClose σ l p ρ ε := by
  have h1 : ∀ᶠ z in 𝓝[≠] p, ∀ f ∈ range b.unknown ∪ range b.equation, f z = 0 :=
    (eventually_all_finite ((finite_range _).union (finite_range _))).2 fun f hf =>
      nhdsWithin_le_nhds ((hb f hf).2 p hp)
  obtain ⟨R', hR'⟩ := exists_forall_mem_source (σ p)
    ((hasEndLoops_weightedSystem hX hG hT b p hp ε hε).and h1)
  filter_upwards [eventually_gt_atTop R'] with ρ hρ z hz _ hzρ
  obtain ⟨h2, h3⟩ := hR' z hz (hρ.trans_le hzρ)
  exact ⟨h2, fun i => h3 _ (.inl ⟨i, rfl⟩), fun i => h3 _ (.inr ⟨i, rfl⟩)⟩

variable {σ₀ : (ℝ → ℂ →L[ℝ] ℂ) → (ℝ → ℂ →L[ℝ] ℂ) → BorderFunction CylinderSobolev CylinderSquare}
  {d : (ℝ → ℂ →L[ℝ] ℂ) → ZMod 2} (hσ : AreLoopSigns σ₀ d) {O : Type*} [LinearOrder O]
  {rk : v.Domain → O} {ν : SurfaceSystem v → ℤ} (hν : AreSurfaceSigns σ₀ d hX rk ν)

include hT hN hs hσ hν in
/-- **The sign of a system that is switched at the necks.** -/
theorem AreNecks.exists_forall_isRegular {B : ℝ → v.Domain → ℝ}
    (hB : AreSwitches v σ (fun p => switchValue (σ p)) e H (switchValue (-s)) atTop
      (fun t _ => t) B)
    (hes : ∀ p ∈ v.punctures, σ p = s → p ∈ range e) (hrk : StrictMono fun k => rk (e k))
    {b : ValueBorder v.Domain} (hb : ∀ f ∈ range b.unknown ∪ range b.equation, f ∈ surfaceTests v)
    (hbn : s = 1 → Even b.n) {κ : ℝ}
    (h : (weightedSystem hX hG (fun z => partlyComplex (switchValue (-s)) (T z))
      (fun p t => partlyComplex (switchValue (-s)) (A p t)) b).IsRegular hX κ)
    {b' : Fin n → ValueBorder (ℝ × ℝ)} (hb' : ∀ k, (endSystem r (A (e k)) (b' k)).IsRegular) :
    ∃ κ', ∀ᶠ t in atTop,
      let S := weightedSystem hX hG (fun z => partlyComplex (B t z) (T z))
        (fun p t => partlyComplex (switchValue (σ p)) (A p t))
          ((List.finRange n).foldl (fun c k => c.append ((b' k).carry σ l (e k) t)) b)
      S.IsRegular hX κ' ∧ ν S =
        ν (weightedSystem hX hG (fun z => partlyComplex (switchValue (-s)) (T z))
          (fun p t => partlyComplex (switchValue (-s)) (A p t)) b) *
            ∏ k, (endSystem r (A (e k)) (b' k)).signBy σ₀ := by
  set S₀ := weightedSystem hX hG (fun z => partlyComplex (switchValue (-s)) (T z))
    (fun p t => partlyComplex (switchValue (-s)) (A p t)) b
  set L := (List.finRange n).map fun k => (e k, endSystem r (A (e k)) (b' k))
  have hmem {q : v.Domain × CylinderSystem} (hq : q ∈ L) :
      ∃ k, q = (e k, endSystem r (A (e k)) (b' k)) := by
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hq
    exact ⟨k, rfl⟩
  have hL : L.map Prod.fst = (List.finRange n).map e := List.map_map
  have h0 : IsSwitch v (fun _ => switchValue (-s)) fun _ => switchValue (-s) :=
    ⟨contMDiffOn_const, fun _ _ => .of_forall fun _ => rfl⟩
  have hT0 := hT.partlyComplex h0.contMDiffOn h0.eventually_eq
  obtain ⟨ε, hε, κ', hκ', a, h1⟩ := hν.exists_attachAll (L := L) (hL ▸
    (List.nodup_finRange n).map hN.injective) (fun q hq => by
      obtain ⟨k, rfl⟩ := hmem hq
      exact ⟨hN.mem k, hb' k⟩) b.m b.n h.pos
  obtain ⟨ρ, hρ, hρa⟩ := ((eventually_all.2 fun k => eventually_isClose_weightedSystem hX hG hT0 hb
    (hN.mem k) hε).and (eventually_ge_atTop a)).exists
  refine ⟨κ', ?_⟩
  filter_upwards [hN.eventually_isNear_attachAll hX hG hT hs hB hes b b' hε,
    eventually_ge_atTop (ρ + a)] with t h2 h3
  obtain ⟨h4, h5⟩ := h1 S₀ _ (fun _ => ρ) (fun _ => t) h rfl rfl (fun q hq => by
    obtain ⟨k, rfl⟩ := hmem hq
    refine ⟨?_, hρ k, hρa, h3⟩
    rw [endSystem_limit, hs k]
    rfl) h2
  refine ⟨h4, h5.trans ?_⟩
  have h6 {j : v.Domain} (hj : j ∈ v.punctures) (hjs : σ j = s) : j ∈ L.map Prod.fst := by
    obtain ⟨k, rfl⟩ := hes j hj hjs
    rw [hL]
    exact List.mem_map_of_mem (List.mem_finRange k)
  have h7 : attachSign σ rk d S₀.limit b.n L = 1 := by
    refine attachSign_eq_one (s := s) (List.pairwise_map.2 ((List.pairwise_lt_finRange n).imp
      fun h => hrk h)) (fun q hq => ?_) (fun q hq => ?_)
        (fun j hj hjs h => (h (h6 hj hjs)).elim) hbn
    · obtain ⟨k, rfl⟩ := hmem hq
      exact ⟨hN.mem k, hs k⟩
    · obtain ⟨k, rfl⟩ := hmem hq
      have h7 : d ((endSystem r (A (e k)) (b' k)).limit (-1)) = 0 := by
        refine hσ.eq_zero ⟨_, (hb' k).isSymmetricLoop (-1), (hb' k).isNondegeneratePotential (-1)⟩
          fun t z => ?_
        simp only [endSystem, show (-1 : ℤˣ) ≠ 1 by decide, if_false, sub_apply,
          complexPart_commutes, smul_apply, ContinuousLinearMap.id_apply, real_smul]
        ring
      rcases Int.units_eq_one_or s with rfl | rfl
      · rw [if_pos rfl, hσ.natCast_n (hb' k), h7, add_zero, CharTwo.add_self_eq_zero]
      · rw [if_neg (by decide), add_zero, h7]
  rw [h7, one_mul, List.map_map, Fin.prod_univ_def]
  rfl

end Switch

end FarFloer.Taubes
