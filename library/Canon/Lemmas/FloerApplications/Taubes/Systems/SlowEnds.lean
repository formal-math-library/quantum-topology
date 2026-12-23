/-
Linear equations on a punctured surface whose limits change slowly far out on the ends.
-/
import Canon.Lemmas.FloerApplications.Taubes.Systems.AttachedSigns
import Canon.Lemmas.FloerApplications.Taubes.Systems.EndSigns

/-!
# Slow changes at the ends of a punctured surface

The signs of regular linear equations on a punctured surface do not change along paths with fixed
limits. If the limits change, slowly and far out on the ends, then the sign is multiplied by the
signs of these changes.

## Main definition

* `FarFloer.Taubes.IsSlowChange σ l A N φ R B B' D`: the terms `D` join `B`, whose limits change
  slowly, with `B'`.

## Main results

* `FarFloer.Taubes.AreSurfaceSigns.eq_of_path`: paths with fixed limits.
* `FarFloer.Taubes.AreSurfaceSigns.exists_slow`: slow changes of the limits.
-/

universe u

open Complex EmbeddedContact Filter Function Manifold Set
open FurtherProofs.InstantonKnot
open scoped ComplexConjugate ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

attribute [local instance] circleBorel borelSpace_circle

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}

/-- Without further unknowns and equations nothing is appended. -/
theorem ValueBorder.append_eq_left {D : Type*} (b : ValueBorder D) {c : ValueBorder D}
    (hm : c.m = 0) (hn : c.n = 0) : b.append c = b := by
  obtain ⟨m, n, f, g⟩ := c
  obtain rfl : m = 0 := hm
  obtain rfl : n = 0 := hn
  exact congrArg₂ (ValueBorder.mk b.m b.n) (Fin.append_right_nil _ _ rfl)
    (Fin.append_right_nil _ _ rfl)

/-- The terms `D x` with the limits `A p N` join the term `B` with the term `B'`, where `B` is
changed from the distance `R` on: there `D 0` runs through the loops `A p (φ s)`. -/
structure IsSlowChange (σ : v.Domain → ℤˣ) (l : v.Domain → ℤ)
    (A : v.Domain → ℝ → ℝ → ℂ →L[ℝ] ℂ) (N : ℝ) (φ : ℝ → ℝ) (R : ℝ)
    (B B' : v.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ) (D : ℝ → v.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ) : Prop where
  exists_forall_norm_sub_le (ε : ℝ) : 0 < ε → ∃ δ > 0, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
    |x - y| < δ → ∀ z ∈ v.interior, ‖D x z - D y z‖ ≤ ε
  isBoundedTerm (x : ℝ) : x ∈ Icc (0 : ℝ) 1 → IsBoundedTerm v (D x)
  norm_le (x : ℝ) (z : v.Domain) (P : ℂ × ℂ) : x ∈ Icc (0 : ℝ) 1 → z ∈ v.interior →
    ‖D x z (0, P)‖ ≤ 1 / 4 * ‖P‖
  hasEndLoops (x : ℝ) : x ∈ Icc (0 : ℝ) 1 → HasEndLoops σ l (fun p => A p N) (D x)
  one_eq (z : v.Domain) : z ∈ v.interior → D 1 z = B' z
  zero_eq (z : v.Domain) : z ∈ v.interior → (∀ p ∈ v.punctures, z ∈ (chartAt ℂ p).source →
    (σ p : ℤ) * (endCoordinate v p (σ p) z).re ≤ R) → D 0 z = B z
  mul_zero_eq (p z : v.Domain) (q : ℂ × ℂ × ℂ) : p ∈ v.punctures → z ∈ v.interior →
    z ∈ (chartAt ℂ p).source → R < (σ p : ℤ) * (endCoordinate v p (σ p) z).re →
      endTurn v p (σ p) (l p) z * D 0 z q = endTurn v p (σ p) (l p) z * B z q +
        A p 0 (endCoordinate v p (σ p) z).im q.1 -
          A p (φ ((σ p : ℤ) * (endCoordinate v p (σ p) z).re - R))
            (endCoordinate v p (σ p) z).im q.1

/-- The change of the term if a system is attached to an end. -/
private def endTerm (σ : v.Domain → ℤˣ) (l : v.Domain → ℤ) (x : ℝ) (ℓ : v.Domain → CylinderSystem)
    (p z : v.Domain) : ℂ × ℂ × ℂ →L[ℝ] ℂ :=
  let ζ := endCoordinate v p (σ p) z
  indicator (chartAt ℂ p).source (fun _ => (conj (endTurn v p (σ p) (l p) z) •
    ((ℓ p).limit (-σ p) ζ.im - (ℓ p).term (ζ.re - (σ p : ℤ) * x, ζ.im))).comp
      (.fst ℝ ℂ (ℂ × ℂ))) z

/-- Systems without further unknowns and equations are attached to several ends. -/
private theorem attachAll_eq {ℓ : v.Domain → CylinderSystem}
    (hℓ : ∀ p, (ℓ p).border.m = 0 ∧ (ℓ p).border.n = 0) (x : ℝ) {L : List v.Domain} (hL : L.Nodup) :
    ∀ S : SurfaceSystem v, let S' := S.attachAll σ l (fun _ => x) (L.map fun p => (p, ℓ p))
      S'.border = S.border ∧ (∀ p ∈ L, S'.limit p = (ℓ p).limit (σ p)) ∧
        (∀ p ∉ L, S'.limit p = S.limit p) ∧
          ∀ z, S'.term z = S.term z + (L.map fun p => endTerm σ l x ℓ p z).sum := by
  classical
  induction L with
  | nil => exact fun S => ⟨rfl, by simp, fun _ _ => rfl, fun z => (add_zero _).symm⟩
  | cons q L ih =>
    intro S S'
    obtain ⟨hq, hL⟩ := List.nodup_cons.1 hL
    obtain ⟨h1, h2, h3, h4⟩ := ih hL (S.attach σ l q x (ℓ q))
    have h5 (p) (hp : p ≠ q) : (S.attach σ l q x (ℓ q)).limit p = S.limit p := update_of_ne hp _ _
    have h6 : (S.attach σ l q x (ℓ q)).limit q = (ℓ q).limit (σ q) := update_self q _ S.limit
    refine ⟨h1.trans (S.border.append_eq_left (hℓ q).1 (hℓ q).2), fun p hp => ?_, fun p hp => ?_,
      fun z => (h4 z).trans ?_⟩
    · obtain rfl | hp := List.mem_cons.1 hp
      · exact (h3 p hq).trans h6
      · exact h2 p hp
    · rw [List.mem_cons, not_or] at hp
      exact (h3 p hp.2).trans (h5 p hp.1)
    · rw [List.map_cons, List.sum_cons, ← add_assoc]
      rfl

/-- Without further unknowns and equations the order of the ends does not matter. -/
private theorem attachSign_eq_one {R : Type*} [LinearOrder R] (r : v.Domain → R)
    (d : (ℝ → ℂ →L[ℝ] ℂ) → ZMod 2) {ℓ : v.Domain → CylinderSystem}
    (hℓ : ∀ p, (ℓ p).border.m = 0 ∧ (ℓ p).border.n = 0) (L : List v.Domain) :
    ∀ (A : v.Domain → ℝ → ℂ →L[ℝ] ℂ) (n : ℕ),
      attachSign σ r d A n (L.map fun p => (p, ℓ p)) = 1 := by
  induction L with
  | nil => exact fun _ _ => rfl
  | cons q L ih =>
    intro A n
    rw [List.map_cons, attachSign, ih, (hℓ q).2, zero_mul, pow_zero, mul_one]

/-- A slow change between the loops `A 0` and `A N`. -/
private def slowSystem (s : ℤˣ) (N : ℝ) (φ : ℝ → ℝ) (A : ℝ → ℝ → ℂ →L[ℝ] ℂ) : CylinderSystem :=
  ⟨fun q => A (φ ((s : ℤ) * q.1)) q.2, fun τ => A (if τ = s then N else 0), 0, 0, Fin.elim0,
    Fin.elim0⟩

/-- The values of a slow function. -/
theorem mem_Icc_of_deriv_nonneg {φ : ℝ → ℝ} {N : ℝ} (hφ : ContDiff ℝ ∞ φ) (h0 : ∀ x ≤ 0, φ x = 0)
    (hN : ∀ᶠ x in atTop, φ x = N) (h1 : ∀ x, 0 ≤ deriv φ x) (x : ℝ) : φ x ∈ Icc 0 N := by
  have h2 : Monotone φ := monotone_of_deriv_nonneg (hφ.differentiable (by simp)) h1
  refine ⟨(h0 (min x 0) (min_le_right _ _)).symm.trans_le (h2 (min_le_left _ _)), ?_⟩
  obtain ⟨y, hy, hxy⟩ := (hN.and (eventually_ge_atTop x)).exists
  exact (h2 hxy).trans_eq hy

variable {σ₀ : (ℝ → ℂ →L[ℝ] ℂ) → (ℝ → ℂ →L[ℝ] ℂ) → BorderFunction CylinderSobolev CylinderSquare}
  {d : (ℝ → ℂ →L[ℝ] ℂ) → ZMod 2}

/-- The signs of slow changes. -/
private theorem exists_isRegular_slowSystem {N : ℝ} {A : ℝ → ℝ → ℂ →L[ℝ] ℂ} {E : ℝ → ℤ}
    (hE : AreSlowSigns σ₀ (Icc 0 N) A E) : ∃ c > 0, ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ →
      (∀ x ≤ 0, φ x = 0) → (∀ᶠ x in atTop, φ x = N) → (∀ x, 0 ≤ deriv φ x ∧ deriv φ x ≤ c) →
        ∀ s, (slowSystem s N φ A).IsRegular ∧ (slowSystem s N φ A).signBy σ₀ = E 0 * E N := by
  obtain ⟨-, c, hc, h⟩ := hE
  refine ⟨c, hc, fun φ hφ h0 hN hd s => ?_⟩
  obtain ⟨R, hR⟩ := eventually_atTop.1 hN
  have h1 (x : ℝ) : HasDerivAt (fun x => φ ((s : ℤ) * x)) (deriv φ ((s : ℤ) * x) * (s : ℤ)) x :=
    ((hφ.differentiable (by simp) _).hasDerivAt.comp x
      ((hasDerivAt_id x).const_mul ((s : ℤ) : ℝ))).congr_deriv (by simp)
  have h2 (x : ℝ) : ‖deriv (fun x => φ ((s : ℤ) * x)) x‖ ≤ c := by
    have h2 : ‖((s : ℤ) : ℝ)‖ = 1 := by
      obtain rfl | rfl := Int.units_eq_one_or s <;> simp
    rw [(h1 x).deriv, norm_mul, h2, mul_one, Real.norm_of_nonneg (hd _).1]
    exact (hd _).2
  have h3 (τ : ℤˣ) (x : ℝ) (hx : max R 0 ≤ (τ : ℤ) * x) :
      φ ((s : ℤ) * x) = if τ = s then N else 0 := by
    obtain h4 | h4 := eq_or_ne τ s
    · subst h4
      rw [if_pos rfl]
      exact hR _ ((le_max_left _ _).trans hx)
    · rw [if_neg h4]
      refine h0 _ ?_
      obtain rfl := Int.units_ne_iff_eq_neg.1 h4
      have h5 := (le_max_right _ _).trans hx
      push_cast at h5
      linarith
  obtain ⟨h4, h5⟩ := h (fun x => φ ((s : ℤ) * x)) (fun τ => if τ = s then N else 0)
    (hφ.comp (contDiff_const.mul contDiff_id))
    (fun x => ⟨mem_Icc_of_deriv_nonneg hφ h0 hN (fun x => (hd x).1) _, h2 x⟩) ⟨_, h3⟩
  refine ⟨h4, h5.trans ?_⟩
  obtain rfl | rfl := Int.units_eq_one_or s
  · simp [mul_comm]
  · simp

/-- The change of the term for slow changes. -/
private theorem endTerm_slowSystem {N R : ℝ} {φ : ℝ → ℝ} {A : v.Domain → ℝ → ℝ → ℂ →L[ℝ] ℂ}
    {p z : v.Domain} (hz : z ∈ (chartAt ℂ p).source) :
    endTerm σ l R (fun p => slowSystem (σ p) N φ (A p)) p z =
      (conj (endTurn v p (σ p) (l p) z) • (A p 0 (endCoordinate v p (σ p) z).im -
        A p (φ ((σ p : ℤ) * (endCoordinate v p (σ p) z).re - R))
          (endCoordinate v p (σ p) z).im)).comp (.fst ℝ ℂ (ℂ × ℂ)) := by
  have h1 : -σ p ≠ σ p := by
    obtain h1 | h1 := Int.units_eq_one_or (σ p) <;> rw [h1] <;> decide
  have h2 (x : ℝ) : ((σ p : ℤ) : ℝ) * (x - (σ p : ℤ) * R) = (σ p : ℤ) * x - R := by
    obtain h1 | h1 := Int.units_eq_one_or (σ p) <;> simp only [h1] <;> push_cast <;> ring
  rw [endTerm, indicator_of_mem hz]
  simp only [slowSystem, if_neg h1, h2]

variable [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] {Y : v.Domain → ℂ}
  {hY : IsSurfaceField v σ l Y} {O : Type*} [LinearOrder O] {r : v.Domain → O}
  {ν : SurfaceSystem v → ℤ}

/-- The term matters off the punctures only, and the limits at the punctures. -/
theorem AreSurfaceSigns.congr_term (h : AreSurfaceSigns σ₀ d hY r ν) {S : SurfaceSystem v} {κ : ℝ}
    (hS : S.IsRegular hY κ) {B : v.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ}
    (hB : ∀ z ∈ v.interior, B z = S.term z) {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ}
    (hA : ∀ p ∈ v.punctures, A p = S.limit p) :
    ∃ κ', SurfaceSystem.IsRegular ⟨B, A, S.border⟩ hY κ' ∧ ν ⟨B, A, S.border⟩ = ν S := by
  obtain ⟨ε, hε, h1⟩ := h.eq_of_norm_sub_le S.border.m S.border.n hS.pos
  have h2 {W : Type} [NormedAddCommGroup W] (w : W) : ‖w - w‖ ≤ ε := by
    rw [sub_self, norm_zero]
    exact hε.le
  obtain ⟨h3, h4⟩ := h1 S.limit S.term B _ S.border.unknown _ S.border.equation hS
    ⟨hS.isBoundedTerm.continuousOn.congr hB, hS.isBoundedTerm.exists_norm_le.imp fun C hC z hz => by
      rw [hB z hz]
      exact hC z hz⟩ (fun z hz P => by
        rw [hB z hz]
        exact hS.norm_le z P hz)
    (hS.hasEndLoops.congr fun p _ => (eventually_mem_interior p).mono hB)
    (fun z hz => by
      rw [hB z hz]
      exact h2 _) (fun i => h2 _) fun i => h2 _
  exact ⟨_, h3.congr_limit hA, (h.congr_limit h3 hA).trans h4⟩

/-- **The signs of regular equations** do not change along paths with fixed limits. -/
theorem AreSurfaceSigns.eq_of_path (h : AreSurfaceSigns σ₀ d hY r ν)
    {D : ℝ → v.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ} {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ} {b : ValueBorder v.Domain}
    (hD : ∀ ε > 0, ∃ δ > 0, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |x - y| < δ →
      ∀ z ∈ v.interior, ‖D x z - D y z‖ ≤ ε)
    (hr : ∀ x ∈ Icc (0 : ℝ) 1, ∃ κ, SurfaceSystem.IsRegular ⟨D x, A, b⟩ hY κ) :
    ν ⟨D 0, A, b⟩ = ν ⟨D 1, A, b⟩ := by
  have h1 : IsLocallyConstant fun x : Icc (0 : ℝ) 1 => ν ⟨D x, A, b⟩ := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
    obtain ⟨κ, hx⟩ := hr x x.2
    obtain ⟨ε, hε, h1⟩ := h.eq_of_norm_sub_le b.m b.n hx.pos
    obtain ⟨δ, hδ, h2⟩ := hD ε hε
    filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
    obtain ⟨κ', hy'⟩ := hr y y.2
    have h3 {W : Type} [NormedAddCommGroup W] (w : W) : ‖w - w‖ ≤ ε := by
      rw [sub_self, norm_zero]
      exact hε.le
    exact (h1 A (D x) (D y) _ b.unknown _ b.equation hx hy'.isBoundedTerm
      (fun z hz P => hy'.norm_le z P hz) hy'.hasEndLoops (h2 y y.2 x x.2 hy) (fun i => h3 _)
      fun i => h3 _).2
  exact h1.apply_eq_of_isPreconnected isPreconnected_univ
    (x := ⟨0, left_mem_Icc.2 zero_le_one⟩) (y := ⟨1, right_mem_Icc.2 zero_le_one⟩) trivial trivial

/-- **The limits of a regular equation change slowly,** far out on the ends. Its sign is multiplied
by the signs of these changes. -/
theorem AreSurfaceSigns.exists_slow (h : AreSurfaceSigns σ₀ d hY r ν) {N : ℝ}
    {A : v.Domain → ℝ → ℝ → ℂ →L[ℝ] ℂ} {E : v.Domain → ℝ → ℤ}
    (hE : ∀ p ∈ v.punctures, AreSlowSigns σ₀ (Icc 0 N) (A p) (E p)) :
    ∃ c > 0, ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → (∀ x ≤ 0, φ x = 0) → (∀ᶠ x in atTop, φ x = N) →
      (∀ x, 0 ≤ deriv φ x ∧ deriv φ x ≤ c) → ∀ {S : SurfaceSystem v} {κ : ℝ}, S.IsRegular hY κ →
      (∀ p ∈ v.punctures, S.limit p = A p 0) → (∀ p ∈ v.punctures, ∀ᶠ z in 𝓝[≠] p,
        (∀ i, S.border.unknown i z = 0) ∧ ∀ i, S.border.equation i z = 0) →
      ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ {B' D}, IsSlowChange σ l A N φ R S.term B' D →
        (∀ x ∈ Icc (0 : ℝ) 1, ∃ κ, SurfaceSystem.IsRegular ⟨D x, fun p => A p N, S.border⟩ hY κ) →
        ∀ {A'}, (∀ p ∈ v.punctures, A' p = A p N) →
          ∃ κ', SurfaceSystem.IsRegular ⟨B', A', S.border⟩ hY κ' ∧
            ν ⟨B', A', S.border⟩ = ν S * ∏ p ∈ v.punctures, E p 0 * E p N := by
  choose! c₁ hc₁ h1 using fun p hp => exists_isRegular_slowSystem (hE p hp)
  obtain ⟨c, hc, hc0⟩ : ∃ c : ℝ, (∀ p ∈ v.punctures, c ≤ c₁ p) ∧ 0 < c :=
    (((Finset.eventually_all v.punctures).2 fun p hp =>
      Filter.mem_of_superset (Ioc_mem_nhdsGT (hc₁ p hp)) fun c hc => hc.2).and
        self_mem_nhdsWithin).exists
  refine ⟨c, hc0, fun φ hφ hφ0 hφN hφc {S κ} hS hSA hSb => ?_⟩
  let ℓ (p : v.Domain) : CylinderSystem := slowSystem (σ p) N φ (A p)
  have h2 (p) (hp : p ∈ v.punctures) :=
    h1 p hp φ hφ hφ0 hφN (fun x => ⟨(hφc x).1, (hφc x).2.trans (hc p hp)⟩) (σ p)
  obtain ⟨ε, hε, κ', hκ', a, h3⟩ := h.exists_attachAll
    (L := v.punctures.toList.map fun p => (p, ℓ p)) (by
      simpa [comp_def] using v.punctures.nodup_toList)
    (fun q hq => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
      exact ⟨Finset.mem_toList.1 hp, (h2 p (Finset.mem_toList.1 hp)).1⟩)
    S.border.m S.border.n hS.pos
  -- the system is close to its limits far out
  have h4 (p) (hp : p ∈ v.punctures) : ∃ ρ, ∀ z ∈ (chartAt ℂ p).source,
      ρ < (σ p : ℤ) * (endCoordinate v p (σ p) z).re → _ :=
    exists_forall_mem_source (σ p) ((hS.hasEndLoops p hp ε hε).and (hSb p hp))
  choose! ρ₁ h4 using h4
  -- the ends are disjoint
  have h5 (p q : v.Domain) (hpq : p ≠ q) := exists_re_endCoordinate_le hpq (σ p) (σ q)
  choose! b h5 using h5
  obtain ⟨ρ, hρ, hρa⟩ : ∃ ρ : ℝ, (∀ p ∈ v.punctures, ρ₁ p < ρ) ∧ a ≤ ρ :=
    (((Finset.eventually_all v.punctures).2 fun p _ => eventually_gt_atTop (ρ₁ p)).and
      (eventually_ge_atTop a)).exists
  obtain ⟨R₀, hR₀, hR₀ρ⟩ : ∃ R₀ : ℝ, (∀ p ∈ v.punctures, ∀ q ∈ v.punctures, b p q ≤ R₀) ∧
      ρ + a ≤ R₀ :=
    (((Finset.eventually_all v.punctures).2 fun p _ => (Finset.eventually_all v.punctures).2
      fun q _ => eventually_ge_atTop (b p q)).and (eventually_ge_atTop (ρ + a))).exists
  refine ⟨R₀, fun R hR {B' D} hD hDr {A'} hA' => ?_⟩
  have hI : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨h6, h7, -, h8⟩ := attachAll_eq (σ := σ) (l := l) (ℓ := ℓ) (fun p => ⟨rfl, rfl⟩) R
    v.punctures.nodup_toList S
  have hσ (p : v.Domain) : -σ p ≠ σ p := by
    obtain h1 | h1 := Int.units_eq_one_or (σ p) <;> rw [h1] <;> decide
  have h0 (p z : v.Domain) (hz : z ∈ (chartAt ℂ p).source →
      (σ p : ℤ) * (endCoordinate v p (σ p) z).re ≤ R) : endTerm σ l R ℓ p z = 0 := by
    by_cases hzp : z ∈ (chartAt ℂ p).source
    · rw [endTerm_slowSystem hzp, hφ0 _ (sub_nonpos.2 (hz hzp)), sub_self, smul_zero,
        ContinuousLinearMap.zero_comp]
    · rw [endTerm, indicator_of_notMem hzp]
  have h9 (z : v.Domain) (hz : z ∈ v.interior) :
      D 0 z = (S.attachAll σ l (fun _ => R) (v.punctures.toList.map fun p => (p, ℓ p))).term z := by
    rw [h8, Finset.sum_map_toList]
    by_cases h9 : ∃ p ∈ v.punctures, z ∈ (chartAt ℂ p).source ∧
        R < (σ p : ℤ) * (endCoordinate v p (σ p) z).re
    · obtain ⟨p, hp, hzp, hpR⟩ := h9
      rw [Finset.sum_eq_single_of_mem p hp fun q hq hqp => h0 q z fun hzq =>
        (h5 p q hqp.symm z hzp ((hR₀ p hp q hq).trans (hR.trans hpR.le)) hzq).trans
          ((hR₀ p hp q hq).trans hR), endTerm_slowSystem hzp]
      refine ContinuousLinearMap.ext fun w => ?_
      have h10 := hD.mul_zero_eq p z w hp hz hzp hpR
      have h11 : conj (endTurn v p (σ p) (l p) z) * endTurn v p (σ p) (l p) z = 1 := by
        rw [conj_mul', norm_endTurn, ofReal_one, one_pow]
      simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply, sub_apply, smul_eq_mul,
        ContinuousLinearMap.coe_fst']
      linear_combination conj (endTurn v p (σ p) (l p) z) * h10 + (S.term z w - D 0 z w) * h11
    · have h10 (p) (hp : p ∈ v.punctures) (hzp : z ∈ (chartAt ℂ p).source) :
          (σ p : ℤ) * (endCoordinate v p (σ p) z).re ≤ R := not_lt.1 fun h10 => h9 ⟨p, hp, hzp, h10⟩
      rw [hD.zero_eq z hz h10, Finset.sum_eq_zero fun p hp => h0 p z (h10 p hp), add_zero]
  obtain ⟨-, h11⟩ := h3 S ⟨D 0, fun p => A p N, S.border⟩ (fun _ => ρ) (fun _ => R) hS rfl rfl
    (fun q hq => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
      rw [Finset.mem_toList] at hp
      exact ⟨(hSA p hp).trans (congrArg (A p) (if_neg (hσ p)).symm),
        fun z hz _ hzρ => h4 p hp z hz ((hρ p hp).trans_le hzρ), hρa, hR₀ρ.trans hR⟩)
    { isBoundedTerm := hD.isBoundedTerm 0 hI
      norm_le := fun z P hz => hD.norm_le 0 z P hI hz
      hasEndLoops := hD.hasEndLoops 0 hI
      limit_eq := fun p hp =>
        ((h7 p (Finset.mem_toList.2 hp)).trans (congrArg (A p) (if_pos rfl))).symm
      norm_sub_le := fun z hz => by
        rw [← h9 z hz, sub_self, norm_zero]
        exact hε.le
      border := by
        rw [h6]
        exact ⟨rfl, rfl, fun i => (congrArg norm (sub_self _)).trans_le (norm_zero.trans_le hε.le),
          fun i => (congrArg norm (sub_self _)).trans_le (norm_zero.trans_le hε.le)⟩ }
  obtain ⟨κ₁, h12⟩ := hDr 1 (right_mem_Icc.2 zero_le_one)
  obtain ⟨κ₂, h13, h14⟩ := h.congr_term h12 (fun z hz => (hD.one_eq z hz).symm) hA'
  refine ⟨κ₂, h13, h14.trans ((h.eq_of_path hD.exists_forall_norm_sub_le hDr).symm.trans
    (h11.trans ?_))⟩
  rw [attachSign_eq_one r d (fun p => ⟨rfl, rfl⟩), one_mul, List.map_map, ← Finset.prod_map_toList]
  refine congrArg (fun x : List ℤ => ν S * x.prod) (List.map_congr_left fun p hp => ?_)
  exact (h2 p (Finset.mem_toList.1 hp)).2

end FarFloer.Taubes
