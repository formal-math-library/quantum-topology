/-
The exchange of two handles is not its own inverse.
-/
import Canon.Lemmas.Covering.GaugeClassesFinite
import Canon.Lemmas.FurtherTheory.HandleSlide.ExchangeClass
import Canon.Lemmas.FurtherTheory.HandleSlide.TurnTransport

/-!
# The exchange of handles is not its own inverse

Two exchanges of the handles of `F_2` in turn move the first handle once round the second.  A path
that runs over the first handle is thereby conjugated by a loop round the second one, so it changes
its value under a path transport in which this loop is not central.

## Main results

* `FurtherTheory.IsHandleExchange.comp_self_ne`: the composite of two exchanges is not the identity.
-/

open CategoryTheory MonoidalCategory FiniteTypeFoundations StatementNotions Set Topology
open scoped unitInterval

noncomputable section

namespace FurtherTheory

namespace HandleTurn

variable {G : Type} [Group G] {a b s : G} {ρ : PathTransport (standardSurface 2) G}

/-- The transport of a path is that of the unit interval for the pulled back path transport. -/
theorem comap_toFun_id {X : Type} [TopologicalSpace X] (ρ : PathTransport X G) {x y : X}
    (γ : Path x y) : (ρ.comap (γ : C(I, X))).toFun .id = ρ.toFun γ :=
  ρ.toFun_congr _ _ fun _ => rfl

/-- A path in the square has potentials on its back and front parts. -/
theorem IsHandleTransport.isPotentialOn (hρ : IsHandleTransport a b s ρ)
    {x y : standardSurface 2} (γ : Path x y) (hγ : ∀ t, (γ t : Space) 2 = 0) (c : Bool) :
    (ρ.comap (γ : C(I, standardSurface 2))).IsPotentialOn
      {t | cond c (-(1 / 12) < (γ t : Space) 1) ((γ t : Space) 1 < 1 / 12)}
      fun t => cond c 1 (frontValue a b (γ t)) := fun t t' δ hδ => by
  have h : ∀ r, (γ (δ r) : Space) 2 < 1 / 8 := fun r => (hγ _).trans_lt (by norm_num)
  cases c
  · exact hρ.2.1 (δ.map γ.continuous) fun r => ⟨h r, hδ r⟩
  · exact hρ.1 (δ.map γ.continuous) fun r => ⟨h r, hδ r⟩

/-- Paths in the square on the same heights, with the same potentials, have the same transport. -/
theorem IsHandleTransport.toFun_eq (hρ : IsHandleTransport a b s ρ) {x y x' y' : standardSurface 2}
    (γ : Path x y) (γ' : Path x' y') (hγ : ∀ t, (γ t : Space) 2 = 0)
    (hγ' : ∀ t, (γ' t : Space) 2 = 0) (h : ∀ t, (γ' t : Space) 1 = (γ t : Space) 1)
    (h' : ∀ t, frontValue a b (γ' t) = frontValue a b (γ t)) : ρ.toFun γ' = ρ.toFun γ := by
  rw [← comap_toFun_id ρ γ, ← comap_toFun_id ρ γ']
  refine congrArg (fun ω : PathTransport I G => ω.toFun .id)
    (PathTransport.eq_of_forall_isPotentialOn (fun c => ?_) (fun t => ?_)
      (hρ.isPotentialOn γ' hγ') ?_)
  · have hc : Continuous fun t => (γ' t : Space) 1 := by fun_prop
    cases c
    exacts [isOpen_lt hc continuous_const, isOpen_lt continuous_const hc]
  · rcases lt_or_ge ((γ' t : Space) 1) (1 / 12) with h | h
    exacts [⟨false, h⟩, ⟨true, (by norm_num : -(1 / 12 : ℝ) < 1 / 12).trans_le h⟩]
  · simpa only [h, h'] using hρ.isPotentialOn γ hγ

theorem clamp_cases {r : ℝ} (hr : 0 ≤ r) (x : ℝ) :
    max (-r) (min x r) = x ∨ |max (-r) (min x r)| = r := by
  rcases le_total x r with h | h
  · rw [min_eq_left h]
    rcases le_total (-r) x with h' | h'
    · exact Or.inl (max_eq_right h')
    · exact Or.inr (by rw [max_eq_left h', abs_neg, abs_of_nonneg hr])
  · exact Or.inr (by rw [min_eq_right h, max_eq_right (by linarith), abs_of_nonneg hr])

/-- The point of the square at the place `w`, measured from the middle of the second handle; places
far away are moved towards the handle. -/
def nearHandle (w : ℝ × ℝ) : Space :=
  handlePoint (1 : Fin 2) (max (-(3 / 8)) (min w.1 (3 / 8))) (max (-1) (min w.2 1)) 0

theorem handleCoord_nearHandle (w : ℝ × ℝ) :
    handleCoord 2 1 (nearHandle w) = max (-(3 / 8)) (min w.1 (3 / 8)) := by
  rw [nearHandle, handleCoord_handlePoint, sub_self, add_zero]

/-- Outside the feet of the second handle the point lies in `F_2`. -/
theorem nearHandle_mem {w : ℝ × ℝ} (hw : (1 / 12) ^ 2 ≤ (|w.1| - 1 / 4) ^ 2 + w.2 ^ 2) :
    nearHandle w ∈ standardSurface 2 := by
  have h1 : |max (-(3 / 8)) (min w.1 (3 / 8))| ≤ 3 / 8 :=
    abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
  have h2 : |nearHandle w 1| ≤ 1 :=
    abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
  refine ⟨abs_handlePoint_zero_le _ (h1.trans (by norm_num)) _ _, h2, le_rfl, Or.inl ⟨rfl, ?_⟩⟩
  intro i
  fin_cases i
  · exact (lt_coreDistSq_of_ne (i := 1) (by decide)
      ((congrArg abs (handleCoord_nearHandle w)).trans_lt (h1.trans_lt (by norm_num)))).le
  · show _ ≤ (√(handleCoord 2 1 (nearHandle w) ^ 2 + 0 ^ 2) - 1 / 4) ^ 2 +
      (max (-1) (min w.2 1)) ^ 2
    rw [handleCoord_nearHandle, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]
    rcases clamp_cases (by norm_num : (0 : ℝ) ≤ 3 / 8) w.1 with h | h
    · rcases clamp_cases zero_le_one w.2 with h' | h'
      · rwa [h, h']
      · rw [← sq_abs (max (-1) _), h']
        nlinarith [sq_nonneg (|max (-(3 / 8)) (min w.1 (3 / 8))| - 1 / 4)]
    · rw [h]
      nlinarith [sq_nonneg (max (-1) (min w.2 1))]

/-- The potential in the square depends on the place along the first axis. -/
theorem frontValue_of_eq_zero {q : Space} (h : q 2 = 0) : frontValue a b q =
    if |handleCoord 2 1 q| ≤ 1 / 4 then a
    else if handleCoord 2 1 q ≤ 0 then 1 else a * b⁻¹ * a⁻¹ * b := by
  rw [frontValue, axisDist, h, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]
  simp only [sub_nonpos]

theorem frontValue_nearHandle (w : ℝ × ℝ) : frontValue a b (nearHandle w) =
    if |w.1| ≤ 1 / 4 then a else if w.1 ≤ 0 then 1 else a * b⁻¹ * a⁻¹ * b := by
  rw [frontValue_of_eq_zero rfl, handleCoord_nearHandle]
  have h1 : |max (-(3 / 8)) (min w.1 (3 / 8))| ≤ 1 / 4 ↔ |w.1| ≤ 1 / 4 := by
    simp only [abs_le, max_le_iff, min_le_iff, le_max_iff, le_min_iff]
    norm_num
  have h2 : max (-(3 / 8)) (min w.1 (3 / 8)) ≤ 0 ↔ w.1 ≤ 0 := by
    simp only [max_le_iff, min_le_iff]
    norm_num
  simp only [h1, h2]

/-- The place of the point `p` of the square, measured from a handle at the place `x`. -/
def relPlace (x p : ℝ × ℝ) : ℝ × ℝ :=
  (3 / 2 * (p.1 + 1) - (x.1 + 1), p.2 - x.2)

/-- The points of the square stay outside the feet of the second handle while the handles move. -/
theorem le_relPlace {P : Fin 2 → ℝ × ℝ} {f : ℝ × ℝ → ℝ × ℝ} (hf : MovesHandles P f)
    {q : Space} (hq : q ∈ standardSurface 2) (h0 : q 2 = 0) :
    (1 / 12) ^ 2 ≤ (|(relPlace (P 1) (f (q 0, q 1))).1| - 1 / 4) ^ 2 +
      (relPlace (P 1) (f (q 0, q 1))).2 ^ 2 := by
  by_contra! h
  set w := relPlace (P 1) (f (q 0, q 1)) with hw
  have h1 := abs_lt_of_sq_lt_sq' (a := |w.1| - 1 / 4) (b := 1 / 12) (by nlinarith [sq_nonneg w.2])
    (by norm_num)
  have h2 := abs_lt_of_sq_lt_sq (a := w.2) (b := 1 / 12) (by nlinarith [sq_nonneg (|w.1| - 1 / 4)])
    (by norm_num)
  obtain ⟨p, hp⟩ : ∃ p, p = f (q 0, q 1) - footShift (1 : Fin 2) (P 1) := ⟨_, rfl⟩
  have e1 : handleCoord 2 1 !₂[p.1, p.2, 0] = w.1 := by
    simp [handleCoord, footShift, hw, relPlace, hp]
    ring
  have e2 : p.2 = w.2 := by
    rw [hp]
    rfl
  have e3 := hf.2.2 1 p ⟨by rw [e1]; linarith, by rw [e2]; linarith⟩
  rw [hp, sub_add_cancel, ← hp] at e3
  have e4 := hf.1.1 e3
  rw [e4] at e1 e2
  have e5 := le_coreDistSq hq 1
  have e6 : handleCoord 2 1 q = w.1 := e1
  rw [coreDistSq, h0, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs, e6,
    show q 1 = w.2 from e2] at e5
  exact e5.not_gt h

/-- A path in the square behind the second handle has trivial transport. -/
theorem IsHandleTransport.toFun_eq_one (hρ : IsHandleTransport a b s ρ) {x y : standardSurface 2}
    (γ : Path x y) (h : ∀ t, (γ t : Space) 2 = 0 ∧ 0 ≤ (γ t : Space) 1) : ρ.toFun γ = 1 :=
  (hρ.1 γ fun t => ⟨(h t).1.trans_lt (by norm_num), by linarith [(h t).2]⟩).trans (by simp)

/-- A path in the square which passes in front of the second handle from the left to the right, and
then behind it, has the transport of the loop round the handle. -/
theorem IsHandleTransport.toFun_turn (hρ : IsHandleTransport a b s ρ) {x y : standardSurface 2}
    (γ : Path x y) (h : ∀ t, (γ t : Space) 2 = 0) (m : I) (hf : ∀ t ≤ m, (γ t : Space) 1 ≤ 0)
    (hb : ∀ t, m ≤ t → 0 ≤ (γ t : Space) 1) (hx : frontValue a b x = 1) :
    ρ.toFun γ = frontValue a b (γ m) := by
  have hsub : ∀ t₀ t₁ : I, t₀ ≤ t₁ → ∀ r, ∃ t ∈ Icc t₀ t₁, γ t = γ.subpath t₀ t₁ r :=
    fun t₀ t₁ h r => (Path.range_subpath_of_le γ t₀ t₁ h).subset (mem_range_self r)
  have e := ρ.map_subpath_mul γ 0 m 1
  rw [Path.subpath_zero_one, ρ.map_cast, hρ.toFun_eq_one (γ.subpath m 1) fun r => by
    obtain ⟨t, ht, e⟩ := hsub m 1 le_top r
    exact e ▸ ⟨h t, hb t ht.1⟩, hρ.2.1 (γ.subpath 0 m) fun r => by
    obtain ⟨t, ht, e⟩ := hsub 0 m bot_le r
    exact e ▸ ⟨(h t).trans_lt (by norm_num), (hf t ht.2).trans_lt (by norm_num)⟩] at e
  simp only [← e, γ.source, hx, inv_one, one_mul, mul_one]

/-- Moving a point of the square towards the second handle keeps its height and its potential. -/
theorem nearHandle_relPlace {q : Space} (hq : q ∈ standardSurface 2) (h0 : q 2 = 0) :
    nearHandle (relPlace (1, 0) (q 0, q 1)) 1 = q 1 ∧
      frontValue a b (nearHandle (relPlace (1, 0) (q 0, q 1))) = frontValue a b q := by
  constructor
  · show max (-1) (min (q 1 - 0) 1) = q 1
    have := abs_le.1 hq.2.1
    rw [sub_zero, min_eq_left this.2, max_eq_right this.1]
  · have e : (relPlace (1, 0) (q 0, q 1)).1 = handleCoord 2 1 q := by
      simp only [relPlace, handleCoord, Fin.val_one]
      push_cast
      ring
    rw [frontValue_nearHandle, frontValue_of_eq_zero h0, e]

variable {P : I → Fin 2 → ℝ × ℝ} {φ : standardSurface 2 ≃ₜ standardSurface 2}

/-- **The transport of the image of a path in the square** under a slide of the handles which ends
where it began is that of the path, corrected by the tracks of its ends, measured from the second
handle. -/
theorem IsHandleTransport.toFun_map (hρ : IsHandleTransport a b s ρ)
    {Φ : C(I × (ℝ × ℝ), ℝ × ℝ)} (hΦ : ∀ τ, MovesHandles (P τ) fun p => Φ (τ, p))
    (hP : Continuous P) (h0 : ∀ p, Φ (0, p) = p)
    (hφ : ∀ q : standardSurface 2, (φ q : Space) = onSurface (fun p => Φ (1, p)) q)
    (hP0 : P 0 1 = (1, 0)) (hP1 : P 1 1 = (1, 0))
    {x y : standardSurface 2} (γ : Path x y) (hγ : ∀ t, (γ t : Space) 2 = 0) {g g' : G}
    (hx : ∀ ⦃x' y' : standardSurface 2⦄ (δ : Path x' y'), (∀ τ, (δ τ : Space) =
      nearHandle (relPlace (P τ 1) (Φ (τ, (x : Space) 0, (x : Space) 1)))) → ρ.toFun δ = g)
    (hy : ∀ ⦃x' y' : standardSurface 2⦄ (δ : Path x' y'), (∀ τ, (δ τ : Space) =
      nearHandle (relPlace (P τ 1) (Φ (τ, (y : Space) 0, (y : Space) 1)))) → ρ.toFun δ = g') :
    ρ.toFun (γ.map φ.continuous) = g⁻¹ * ρ.toFun γ * g' := by
  let F : C(I × I, standardSurface 2) := ⟨fun z =>
    ⟨nearHandle (relPlace (P z.1 1) (Φ (z.1, (γ z.2 : Space) 0, (γ z.2 : Space) 1))),
      nearHandle_mem (le_relPlace (hΦ z.1) (γ z.2).2 (hγ z.2))⟩, by
    refine Continuous.subtype_mk ?_ _
    have hP' : Continuous fun z : I × I => P z.1 1 :=
      (continuous_apply 1).comp (hP.comp continuous_fst)
    unfold nearHandle relPlace handlePoint
    fun_prop⟩
  let H : ContinuousMap.Homotopy (F.comp ⟨Prod.mk (0 : I), by fun_prop⟩)
    (F.comp ⟨Prod.mk (1 : I), by fun_prop⟩) := ⟨F, fun _ => rfl, fun _ => rfl⟩
  have key := congrArg (fun ω : PathTransport I G => ω.toFun .id) (ρ.comap_eq_gauge_of_homotopy H)
  have e0 : ∀ t, F (0, t) = nearHandle (relPlace (1, 0) ((γ t : Space) 0, (γ t : Space) 1)) :=
    fun t => by
    show nearHandle (relPlace (P 0 1) (Φ (0, _))) = _
    rw [hP0, h0]
  have e1 : ∀ t, F (1, t) =
      nearHandle (relPlace (1, 0) ((φ (γ t) : Space) 0, (φ (γ t) : Space) 1)) := fun t => by
    show nearHandle (relPlace (P 1 1) (Φ (1, _))) = _
    rw [hP1, hφ]
    rfl
  have hz : ∀ t, (φ (γ t) : Space) 2 = 0 := fun t => by
    rw [hφ]
    exact hγ t
  have k0 := hρ.toFun_eq γ (Path.id.map (F.comp ⟨Prod.mk (0 : I), by fun_prop⟩).continuous) hγ
    (fun _ => rfl) (fun t => (congrArg (fun q : Space => q 1) (e0 t)).trans
      (nearHandle_relPlace (a := a) (b := b) (γ t).2 (hγ t)).1)
    fun t => (congrArg (frontValue a b) (e0 t)).trans (nearHandle_relPlace (γ t).2 (hγ t)).2
  have k1 := hρ.toFun_eq (γ.map φ.continuous)
    (Path.id.map (F.comp ⟨Prod.mk (1 : I), by fun_prop⟩).continuous) hz
    (fun _ => rfl) (fun t => (congrArg (fun q : Space => q 1) (e1 t)).trans
      (nearHandle_relPlace (a := a) (b := b) (φ (γ t)).2 (hz t)).1)
    fun t => (congrArg (frontValue a b) (e1 t)).trans (nearHandle_relPlace (φ (γ t)).2 (hz t)).2
  rw [← k0, ← k1]
  simp only [PathTransport.gauge_toFun] at key
  rw [hx (H.evalAt 0) fun τ => ?_, hy (H.evalAt 1) fun τ => ?_] at key
  · exact key
  · show nearHandle (relPlace (P τ 1) (Φ (τ, (γ 1 : Space) 0, (γ 1 : Space) 1))) = _
    rw [γ.target]
  · show nearHandle (relPlace (P τ 1) (Φ (τ, (γ 0 : Space) 0, (γ 0 : Space) 1))) = _
    rw [γ.source]

/-- The places of the handles of `F_2` in two exchanges in turn. -/
def turnPlaces : I → Fin 2 → ℝ × ℝ :=
  joinPlaces (.swap 0 1) (exchangePlaces 2 0 1 1) (exchangePlaces 2 0 1 1)

theorem exchangePlaces_two (τ : I) :
    exchangePlaces 2 0 1 1 τ 0 = (partTime 1 τ, -((partTime 0 τ - partTime 2 τ) / 2)) ∧
      exchangePlaces 2 0 1 1 τ 1 = (1 - partTime 1 τ, 0) := by
  simp [exchangePlaces, exchangeAt]

theorem exchangePlaces_two_one : exchangePlaces 2 0 1 1 1 = rowPlaces (.swap 0 1) :=
  (exchangePlaces_one (n := 2) (a := 0) (s := 1) (t := 1) le_rfl).trans
    (congrArg rowPlaces (Equiv.ext fun i => by fin_cases i <;> rfl))

theorem turnPlaces_of_le {τ : I} (h : (τ : ℝ) ≤ 1 / 2) :
    (turnPlaces τ 0).2 ≤ 0 ∧ (turnPlaces τ 1).2 = 0 := by
  have e := partTime_anti (show 0 ≤ 2 by norm_num) (projIcc 0 1 zero_le_one (2 * τ))
  simp only [turnPlaces, joinPlaces, if_pos h, exchangePlaces_two]
  exact ⟨by linarith, trivial⟩

theorem turnPlaces_of_lt {τ : I} (h : 1 / 2 < (τ : ℝ)) :
    (turnPlaces τ 0).2 = 0 ∧ (turnPlaces τ 1).2 ≤ 0 := by
  have e := partTime_anti (show 0 ≤ 2 by norm_num) (projIcc 0 1 zero_le_one (2 * τ - 1))
  simp only [turnPlaces, joinPlaces, if_neg h.not_ge, Equiv.swap_apply_left, Equiv.swap_apply_right,
    exchangePlaces_two]
  exact ⟨trivial, by linarith⟩

theorem turnPlaces_one : turnPlaces 1 = rowPlaces (Equiv.refl _) := by
  rw [turnPlaces, joinPlaces_one, exchangePlaces_two_one]
  funext i
  simp [rowPlaces]

theorem turnPlaces_half (τ : I) (h : (τ : ℝ) = 1 / 2) : turnPlaces τ = rowPlaces (.swap 0 1) := by
  funext i
  rw [turnPlaces, joinPlaces, if_pos h.le, h, ← exchangePlaces_two_one]
  norm_num

variable {ξ : ℝ}

theorem handlePoint_mem_of_abs_eq (hξ : |ξ| = 1 / 3) (t : I) :
    handlePoint (0 : Fin 2) ξ t 0 ∈ standardSurface 2 := by
  refine ⟨abs_handlePoint_zero_le _ (hξ.trans_le (by norm_num)) _ _,
    abs_le.2 ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans t.2.1, t.2.2⟩, le_rfl, Or.inl ⟨rfl, fun i => ?_⟩⟩
  have e : handleCoord 2 0 (handlePoint (0 : Fin 2) ξ t 0) = ξ := by
    rw [handleCoord_handlePoint, sub_self, add_zero]
  fin_cases i
  · show _ ≤ (√(handleCoord 2 0 (handlePoint (0 : Fin 2) ξ t 0) ^ 2 + 0 ^ 2) - 1 / 4) ^ 2 +
      (t : ℝ) ^ 2
    rw [e, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs, hξ]
    nlinarith [sq_nonneg (t : ℝ)]
  · exact (lt_coreDistSq_of_ne (i := 0) (by decide) (by rw [e, hξ]; norm_num)).le

/-- The path in the square from a foot of the first handle to the back edge. -/
def backPath (hξ : |ξ| = 1 / 3) :
    Path (⟨_, handlePoint_mem_of_abs_eq hξ 0⟩ : standardSurface 2)
      ⟨_, handlePoint_mem_of_abs_eq hξ 1⟩ where
  toFun t := ⟨_, handlePoint_mem_of_abs_eq hξ t⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    unfold handlePoint
    fun_prop
  source' := rfl
  target' := rfl

/-- **Two exchanges move the paths from the feet of the first handle round the second one.** -/
theorem IsHandleTransport.toFun_backPath (hρ : IsHandleTransport a b s ρ)
    (h : SlidesAlong turnPlaces φ) (hξ : |ξ| = 1 / 3) :
    ρ.toFun ((backPath hξ).map φ.continuous) = (a * b⁻¹ * a⁻¹ * b)⁻¹ := by
  obtain ⟨hP, hP0⟩ := h.continuous
  obtain ⟨Φ, hΦ, h0, hφ⟩ := h
  have hm : ∀ τ, ∀ p ∈ footRegion 2 0, Φ (τ, p) = p + footShift 0 (turnPlaces τ 0) :=
    fun τ => (hΦ τ).2.2 0
  have ho : ∀ τ p, 1 ≤ ‖p‖ → Φ (τ, p) = p := fun τ => (hΦ τ).2.1
  have hξ' := abs_le.1 hξ.le
  rw [hρ.toFun_map hΦ hP h0 hφ (by rw [hP0]; simp [rowPlaces]) (by
    rw [turnPlaces_one]; simp [rowPlaces]) (backPath hξ) (fun _ => rfl) (g := a * b⁻¹ * a⁻¹ * b)
    (g' := 1) ?_ ?_, hρ.toFun_eq_one (backPath hξ) fun t => ⟨rfl, t.2.1⟩, mul_one, mul_one]
  · intro x' y' δ hδ
    have e : ∀ τ, δ τ = nearHandle (ξ + (turnPlaces τ 0).1 - (turnPlaces τ 1).1,
        (turnPlaces τ 0).2 - (turnPlaces τ 1).2) := fun τ => by
      rw [hδ, hm]
      · refine congrArg nearHandle (Prod.ext ?_ ?_)
        · simp [relPlace, footShift, handlePoint]
          ring
        · simp [relPlace, footShift, handlePoint]
      · refine ⟨(congrArg abs ((handleCoord_handlePoint 0 0 ξ 0 0).trans ?_)).trans_le
          (hξ.trans_le (by norm_num)), abs_zero.trans_le (by norm_num)⟩
        rw [sub_self, add_zero]
    have hy : ∀ τ, (δ τ : Space) 1 = max (-1) (min ((turnPlaces τ 0).2 - (turnPlaces τ 1).2) 1) :=
      fun τ => congrArg (fun q : Space => q 1) (e τ)
    have hx : frontValue a b x' = 1 := by
      rw [← δ.source, e, frontValue_nearHandle, hP0]
      simp only [rowPlaces, Equiv.refl_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero,
        Nat.cast_one]
      rw [if_neg, if_pos (by linarith)]
      exact fun h => by linarith [(abs_le.1 h).1]
    refine (hρ.toFun_turn δ (fun τ => by rw [e]; rfl) ⟨1 / 2, by norm_num, by norm_num⟩
      (fun τ hτ => ?_) (fun τ hτ => ?_) hx).trans ?_
    · obtain ⟨h0, h1⟩ := turnPlaces_of_le hτ
      rw [hy, h1, sub_zero]
      exact max_le (by norm_num) ((min_le_left _ _).trans h0)
    · rw [hy]
      refine le_max_of_le_right (le_min ?_ zero_le_one)
      rcases eq_or_lt_of_le (show 1 / 2 ≤ (τ : ℝ) from hτ) with h | h
      · simp [turnPlaces_half _ h.symm, rowPlaces]
      · linarith [turnPlaces_of_lt h]
    · rw [e, frontValue_nearHandle, turnPlaces_half _ rfl]
      simp only [rowPlaces, Equiv.swap_apply_left, Equiv.swap_apply_right, Fin.val_zero,
        Fin.val_one, Nat.cast_zero, Nat.cast_one]
      rw [if_neg, if_neg (by linarith)]
      exact fun h => by linarith [(abs_le.1 h).2]
  · refine fun x' y' δ hδ => hρ.toFun_eq_one δ fun τ => ?_
    rw [hδ, ho _ _ (le_max_of_le_right ?_)]
    · refine ⟨rfl, le_max_of_le_right (le_min ?_ zero_le_one)⟩
      show 0 ≤ 1 - (turnPlaces τ 1).2
      rcases le_or_gt (τ : ℝ) (1 / 2) with h | h
      · linarith [(turnPlaces_of_le h).2]
      · linarith [(turnPlaces_of_lt h).2]
    · exact abs_one.ge

theorem abs_third : |(1 / 3 : ℝ)| = 1 / 3 :=
  abs_of_pos (by norm_num)

theorem abs_neg_third : |(-(1 / 3) : ℝ)| = 1 / 3 :=
  (abs_neg _).trans abs_third

/-- The path over the first handle from its left to its right foot. -/
def archPath : Path (⟨_, handlePoint_mem_of_abs_eq abs_neg_third 0⟩ : standardSurface 2)
    ⟨_, handlePoint_mem_of_abs_eq abs_third 0⟩ where
  toFun t := ⟨_, parallelPoint_mem (0 : Fin 2) (Real.pi * (1 - t))⟩
  continuous_toFun := ((continuous_parallelPoint 0).comp (by fun_prop)).subtype_mk _
  source' := Subtype.ext (by simp [parallelPoint, neg_div])
  target' := Subtype.ext (by simp [parallelPoint])

theorem sin_nonneg_of_unitInterval (t : I) : 0 ≤ Real.sin (Real.pi * (1 - t)) :=
  Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le (sub_nonneg.2 t.2.2))
    (mul_le_of_le_one_right Real.pi_pos.le (by linarith [t.2.1]))

theorem archPath_one (t : I) : (archPath t : Space) 1 = 0 :=
  min_eq_left (div_nonneg (sin_nonneg_of_unitInterval t) (by norm_num))

theorem handleCoord_archPath (t : I) :
    handleCoord 2 0 (archPath t) = Real.cos (Real.pi * (1 - t)) / 3 :=
  (handleCoord_handlePoint 0 0 _ _ _).trans (by rw [sub_self, add_zero])

theorem IsHandleTransport.toFun_archPath (hρ : IsHandleTransport a b s ρ) :
    ρ.toFun archPath = s⁻¹ := by
  rw [hρ.2.2 archPath fun t =>
    ⟨?_, (by norm_num : -(1 / 12 : ℝ) < 0).trans_eq (archPath_one t).symm⟩]
  · simp only [handleValue, handleCoord_handlePoint]
    norm_num
  · rcases (sin_nonneg_of_unitInterval t).eq_or_lt with h | h
    · refine Or.inr fun i hi => ?_
      have e := Real.sin_sq_add_cos_sq (Real.pi * (1 - t))
      have e0 := handleCoord_archPath t
      have e1 := handleCoord_two (archPath t)
      rw [← h] at e
      fin_cases i
      · nlinarith [show handleCoord 2 0 (archPath t) = 0 from hi]
      · nlinarith [show handleCoord 2 1 (archPath t) = 0 from hi]
    · exact Or.inl (lt_max_of_lt_right (div_pos h (by norm_num)))

/-- Two exchanges bring the first handle back. -/
theorem map_archPath (h : SlidesAlong turnPlaces φ) (t : I) :
    φ (archPath t) = archPath t := by
  obtain ⟨Φ, hΦ, -, hφ⟩ := h
  refine Subtype.ext ((hφ _).trans (onSurface_eq_self (((hΦ 1).2.2 0 _ ⟨?_, ?_⟩).trans ?_)))
  · refine (congrArg abs (handleCoord_archPath t)).trans_le ?_
    rw [abs_div]
    norm_num
    linarith [Real.abs_cos_le_one (Real.pi * (1 - t))]
  · exact (congrArg abs (archPath_one t)).trans_le (by norm_num)
  · rw [turnPlaces_one, rowPlaces, Equiv.refl_apply, footShift_self, add_zero]

/-- A map that is homotopic to the identity, with the ends of a path fixed, keeps its transport. -/
theorem toFun_map_of_homotopy {X : Type} [TopologicalSpace X] (ρ : PathTransport X G) {f : C(X, X)}
    (H : (ContinuousMap.id X).Homotopy f) {x y : X} (hx : ∀ t, H (t, x) = x)
    (hy : ∀ t, H (t, y) = y) (γ : Path x y) : ρ.toFun (γ.map f.continuous) = ρ.toFun γ := by
  have e : ∀ z, (∀ t, H (t, z) = z) → ρ.toFun (H.evalAt z) = 1 := fun z hz =>
    (ρ.toFun_congr _ (Path.refl z) hz).trans (ρ.map_refl z)
  have key := congrArg (fun ω : PathTransport X G => ω.toFun γ) (ρ.comap_eq_gauge_of_homotopy H)
  simp only [PathTransport.gauge_toFun] at key
  rw [e x hx, e y hy, inv_one, one_mul, mul_one] at key
  exact key

/-- **Two exchanges are not homotopic to the identity.** -/
theorem not_equivalent_refl (h : SlidesAlong turnPlaces φ) :
    ¬ (Cobordism.mappingCylinder φ.symm h.fixesRim.symm).Equivalent
      (Cobordism.mappingCylinder (Homeomorph.refl _) FixesRim.refl) := fun he => by
  obtain ⟨H, h0, h1, hr⟩ := he.exists_homotopy
  obtain ⟨ρ, hρ⟩ := exists_isHandleTransport (G := Equiv.Perm (Fin 3)) (.swap 0 1) (.swap 1 2)
    (.swap 0 1)
  let F : (ContinuousMap.id _).Homotopy (φ : C(standardSurface 2, standardSurface 2)) :=
    ⟨⟨fun z => H (z.1, φ z.2), by fun_prop⟩, fun x => (h0 _).trans (φ.symm_apply_apply x),
      fun x => h1 _⟩
  have hF : ∀ {ξ : ℝ} (hξ : |ξ| = 1 / 3) (t : I), F (t, ⟨_, handlePoint_mem_of_abs_eq hξ 1⟩) =
      ⟨_, handlePoint_mem_of_abs_eq hξ 1⟩ := fun {ξ} hξ t => by
    have hrim : max |handlePoint (0 : Fin 2) ξ (1 : I) 0 0|
        |handlePoint (0 : Fin 2) ξ (1 : I) 0 1| = 1 :=
      (max_eq_right ((abs_handlePoint_zero_le _ (hξ.trans_le (by norm_num)) _ _).trans
        abs_one.ge)).trans abs_one
    exact (congrArg (fun x => H (t, x)) (h.fixesRim _ hrim)).trans (hr t _ hrim)
  have key := toFun_map_of_homotopy ρ F (hF abs_neg_third) (hF abs_third)
    ((backPath abs_neg_third).symm.trans (archPath.trans (backPath abs_third)))
  have harch : ρ.toFun (archPath.map φ.continuous) = (.swap 0 1)⁻¹ :=
    (ρ.toFun_congr _ _ (map_archPath h)).trans hρ.toFun_archPath
  have hback : ∀ {ξ : ℝ} (hξ : |ξ| = 1 / 3), ρ.toFun (backPath hξ) = 1 := fun hξ =>
    hρ.toFun_eq_one _ fun t => ⟨rfl, t.2.1⟩
  simp only [Path.map_trans, ← Path.map_symm, ρ.map_trans, ρ.toFun_symm, harch, hback,
    hρ.toFun_backPath h, hρ.toFun_archPath] at key
  exact absurd key (by decide)

end HandleTurn

open RelativeCobordismCat

theorem IsExchange.comp_self_ne {c : of 2 ⟶ of 2} (h : IsExchange 2 0 1 1 c) : c ≫ c ≠ 𝟙 _ := by
  obtain ⟨φ, h, rfl⟩ := h
  have k := CobordismClass.comp_mk
    (Cobordism.isComposite_mappingCylinder h.fixesRim.symm h.fixesRim.symm)
  have k' : CobordismClass.mk (Cobordism.mappingCylinder (.refl _) FixesRim.refl) = 𝟙 (of 2) :=
    Quot.sound Cobordism.equivalent_mappingCylinder_refl
  exact fun e => HandleTurn.not_equivalent_refl (h.trans h HandleTurn.exchangePlaces_two_one)
    (Cobordism.equivalent_of_mk_eq (k.symm.trans (e.trans k'.symm)))

/-- **The exchange of two handles is not its own inverse**: the braiding of relative cobordisms is
not a symmetry. -/
theorem IsHandleExchange.comp_self_ne {c : of 1 ⊗ of 1 ⟶ of 1 ⊗ of 1}
    (h : IsHandleExchange (of 1) (of 1) c) : c ≫ c ≠ 𝟙 _ := by
  obtain ⟨d, hd, rfl⟩ := h
  rw [eqToHom_refl, Category.comp_id]
  exact IsExchange.comp_self_ne hd

end FurtherTheory

end
