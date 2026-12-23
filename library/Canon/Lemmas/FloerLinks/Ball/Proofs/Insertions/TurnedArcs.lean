/-
The descending arcs of the link at the start of a levelled turn.
-/
import Canon.FoamCategories.Ball.Proofs.Insertions.LevelledTurn
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.RadialExists

/-!
# The arcs of a levelled turn

At the start of a levelled turn the link is in general position, and over every disc between the
inner and the outer radius its arcs descend.  Over the disc through which the legs pass in their
slots the ends of the arcs, with the two ends of each arc next to each other, do not interlace.

## Main results

* `Canon.Link.DescendingArcs.IsLevelledTurn.isGeneric_startLink`;
* `Canon.Link.DescendingArcs.IsLevelledTurn.nonempty_innerArcs`;
* `Canon.Link.DescendingArcs.IsLevelledTurn.exists_slotArcs`, `exists_outerArcs`.
-/

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace Canon.Link.DescendingArcs

variable {L : Link} {c : ℝ × ℝ} {r r₁ r₂ R : ℝ} {m : ℕ} {A : L.DescendingArcs c r₂ m}
  {a b : Fin m → ℝ} {p : Fin m × Bool → ℕ} {V : Fin L.numComponents → ℝ → ℝ}
  {φ : Fin m × Bool → ℝ} {μ : ℝ → ℝ}
  {G : Fin L.numComponents → ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}

namespace IsLevelledTurn

variable (h : A.IsLevelledTurn R V μ G)

/-- The turn keeps the distances from the centre. -/
theorem sqDist_startLink (i : Fin L.numComponents) (s : ℝ) :
    h.startLink.sqDist c i s = L.sqDist c i s := by
  show ((h.startLink.shadow i s).1 - c.1) ^ 2 + ((h.startLink.shadow i s).2 - c.2) ^ 2 = _
  rw [h.shadow_startLink]
  exact sqDist_turnAbout c _ _

/-- The turn keeps the radial speeds. -/
theorem radialSpeed_startLink (hV : ∀ i, ContDiff ℝ ∞ (V i)) (i : Fin L.numComponents) (s : ℝ) :
    h.startLink.radialSpeed c i s = L.radialSpeed c i s := by
  show ((h.startLink.shadow i s).1 - c.1) * (deriv (h.startLink.shadow i) s).1 +
    ((h.startLink.shadow i s).2 - c.2) * (deriv (h.startLink.shadow i) s).2 = _
  rw [h.shadow_startLink]
  exact radial_deriv_turnAbout ((hV i).differentiable (by simp) s)
    ((L.contDiff_shadow_infty i).differentiable (by simp) s)

include h in
/-- Where the distance is not between the radii nothing moves nearby. -/
theorem eventually_shadow_eq (hT : A.IsTwist a b r r₁ R p V φ) (i : Fin L.numComponents) {t : ℝ}
    (ht : L.sqDist c i t ∉ Icc (r ^ 2) (R ^ 2)) :
    h.startLink.shadow i =ᶠ[𝓝 t] L.shadow i := by
  filter_upwards [(L.continuous_sqDist c i).continuousAt.preimage_mem_nhds
    (isClosed_Icc.isOpen_compl.mem_nhds ht)] with s hs
  rw [h.shadow_startLink, turnedShadow, hT.eq_zero i s fun h' => hs (Ioo_subset_Icc_self h'),
    turnAbout_zero]

/-- **The link at the start is in general position.** -/
theorem isGeneric_startLink (hC : A.IsCore r a b) (hT : A.IsTwist a b r r₁ R p V φ)
    (hL : L.IsGeneric) : h.startLink.IsGeneric where
  immersed i t := by
    by_cases hmid : L.sqDist c i t ∈ Icc (r ^ 2) (R ^ 2)
    · intro h0
      have hle : L.sqDist c i t ≤ r₂ ^ 2 :=
        hmid.2.trans (pow_le_pow_left₀ (hC.pos.le.trans (hT.lt₁.le.trans hT.lt.le)) hT.lt₂.le 2)
      obtain ⟨j, rfl, k, hk⟩ := A.cover i t hle
      have hout : t + k ∉ Ioo (a j) (b j) := fun h' => by
        have h1 : L.sqDist c (A.comp j) (t + k) < r ^ 2 := (hC.mem_iff j _ hk).2 h'
        simp only [sqDist, L.shadow_add_int] at h1
        exact hmid.1.not_gt h1
      have hne : L.radialSpeed c (A.comp j) (t + k) ≠ 0 := by
        rcases not_and_or.1 hout with h' | h'
        · exact (hC.speed_neg j _ ⟨hk.1, not_lt.1 h'⟩).ne
        · exact (hC.speed_pos j _ ⟨not_lt.1 h', hk.2⟩).ne'
      rw [← h.radialSpeed_startLink hT.contDiff] at hne
      refine hne ?_
      have hper : deriv (h.startLink.shadow (A.comp j)) (t + k) =
          deriv (h.startLink.shadow (A.comp j)) t := by
        rw [← deriv_comp_add_const]
        exact congrArg (deriv · t) (funext fun s => h.startLink.shadow_add_int _ s k)
      rw [h0] at hper
      simp [radialSpeed, hper]
    · rw [(h.eventually_shadow_eq hT i hmid).deriv_eq]
      exact hL.immersed i t
  double u v w hu hv hw he he' := by
    have eqs : ∀ x y : Fin L.numComponents × ℝ,
        h.startLink.shadow x.1 x.2 = h.startLink.shadow y.1 y.2 →
        L.turnedShadow c V x.1 x.2 = L.turnedShadow c V y.1 y.2 := fun x y e => by
      rwa [h.shadow_startLink, h.shadow_startLink] at e
    have same : ∀ {x y : Fin L.numComponents × ℝ}, x.2 ∈ Ico (0 : ℝ) 1 → y.2 ∈ Ico (0 : ℝ) 1 →
        SameParam x y → x = y := fun {x y} hx hy ⟨h1, k, hk⟩ => by
      have hk0 : k = 0 := Int.abs_lt_one_iff.1 <| by
        exact_mod_cast (abs_lt.2 ⟨by linarith [hx.2, hy.1], by linarith [hx.1, hy.2]⟩ :
          |(k : ℝ)| < 1)
      rw [hk0, Int.cast_zero, add_zero] at hk
      exact Prod.ext h1 hk.symm
    exact (hT.sameParam_or u v w (eqs u v he) (eqs u w he')).imp (same hu hv)
      (Or.imp (same hu hw) (same hv hw))
  transverse u v hu hv hne he := by
    obtain ⟨i, s⟩ := u
    obtain ⟨i', s'⟩ := v
    have e1 := h.shadow_startLink i
    have e2 := h.shadow_startLink i'
    show Link.planeCross (deriv (h.startLink.shadow i) s) (deriv (h.startLink.shadow i') s') ≠ 0
    rw [e1, e2]
    replace he : L.turnedShadow c V i s = L.turnedShadow c V i' s' :=
      (congrFun e1 s).symm.trans (he.trans (congrFun e2 s'))
    refine hT.transverse (i, s) (i', s') (fun hs => hne ?_) he
    obtain ⟨h1, k, hk⟩ := hs
    have hk0 : k = 0 := Int.abs_lt_one_iff.1 <| by
      exact_mod_cast (abs_lt.2 ⟨by linarith [hu.2, hv.1],
          ((le_add_of_nonneg_left hu.1).trans_eq hk.symm).trans_lt hv.2⟩ :
        |(k : ℝ)| < 1)
    rw [hk0, Int.cast_zero, add_zero] at hk
    exact Prod.ext h1 hk.symm

/-- Over a disc between the radii the arcs of the start descend, if their ends there have
different shadows. -/
theorem exists_arcsOver (hC : A.IsCore r a b) (hT : A.IsTwist a b r r₁ R p V φ) {ρ : ℝ}
    (hρ : ρ ∈ Icc r R) {lo' hi' : Fin m → ℝ} (hlo : ∀ j, lo' j ∈ Icc (A.lo j) (a j))
    (hhi : ∀ j, hi' j ∈ Icc (b j) (A.hi j))
    (hDlo : ∀ j, L.sqDist c (A.comp j) (lo' j) = ρ ^ 2)
    (hDhi : ∀ j, L.sqDist c (A.comp j) (hi' j) = ρ ^ 2)
    (hrim : ∀ j j', ∀ s ∈ ({lo' j, hi' j} : Set ℝ), ∀ u ∈ ({lo' j', hi' j'} : Set ℝ),
      L.turnedShadow c V (A.comp j) s = L.turnedShadow c V (A.comp j') u → j = j' ∧ s = u) :
    ∃ A₁ : h.startLink.DescendingArcs c ρ m,
      A₁.comp = A.comp ∧ A₁.lo = lo' ∧ A₁.hi = hi' ∧ A₁.dir = A.dir := by
  have hρ0 : 0 < ρ := hC.pos.trans_le hρ.1
  have hρR : ρ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hρ0.le hρ.2 2
  have hρ₂ : ρ ^ 2 ≤ r₂ ^ 2 := pow_le_pow_left₀ hρ0.le (hρ.2.trans hT.lt₂.le) 2
  have hrρ : r ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ hC.pos.le hρ.1 2
  have hanti : ∀ j, StrictAntiOn (L.sqDist c (A.comp j)) (Icc (A.lo j) (a j)) := fun j => by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (L.continuous_sqDist c _).continuousOn
      fun s hs => ?_
    rw [interior_Icc] at hs
    rw [(L.hasDerivAt_sqDist_self c _ s).deriv]
    linarith [hC.speed_neg j s (Ioo_subset_Icc_self hs)]
  have hmono : ∀ j, StrictMonoOn (L.sqDist c (A.comp j)) (Icc (b j) (A.hi j)) := fun j => by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (L.continuous_sqDist c _).continuousOn
      fun s hs => ?_
    rw [interior_Icc] at hs
    rw [(L.hasDerivAt_sqDist_self c _ s).deriv]
    exact mul_pos zero_lt_two (hC.speed_pos j s (Ioo_subset_Icc_self hs))
  have key : ∀ j, ∀ s ∈ Icc (A.lo j) (A.hi j),
      (L.sqDist c (A.comp j) s ≤ ρ ^ 2 ↔ s ∈ Icc (lo' j) (hi' j)) ∧
      (L.sqDist c (A.comp j) s < ρ ^ 2 ↔ s ∈ Ioo (lo' j) (hi' j)) := by
    intro j s hs
    have hab := hC.lt_b j
    rcases le_or_gt s (a j) with h1 | h1
    · rw [← hDlo j, (hanti j).le_iff_ge ⟨hs.1, h1⟩ (hlo j), (hanti j).lt_iff_gt ⟨hs.1, h1⟩ (hlo j)]
      exact ⟨⟨fun h' => ⟨h', (h1.trans hab.le).trans (hhi j).1⟩, fun h' => h'.1⟩,
        ⟨fun h' => ⟨h', by linarith [(hhi j).1]⟩, fun h' => h'.1⟩⟩
    rcases le_or_gt (b j) s with h2 | h2
    · rw [← hDhi j, (hmono j).le_iff_le ⟨h2, hs.2⟩ (hhi j), (hmono j).lt_iff_lt ⟨h2, hs.2⟩ (hhi j)]
      exact ⟨⟨fun h' => ⟨(hlo j).2.trans h1.le, h'⟩, fun h' => h'.2⟩,
        ⟨fun h' => ⟨(hlo j).2.trans_lt h1, h'⟩, fun h' => h'.2⟩⟩
    · have h3 : L.sqDist c (A.comp j) s < r ^ 2 := (hC.mem_iff j s hs).2 ⟨h1, h2⟩
      exact ⟨iff_of_true (h3.le.trans hrρ) ⟨(hlo j).2.trans h1.le, by linarith [(hhi j).1]⟩,
        iff_of_true (h3.trans_le hrρ) ⟨(hlo j).2.trans_lt h1, h2.trans_le (hhi j).1⟩⟩
  have hsub : ∀ j, ∀ s ∈ Icc (lo' j) (hi' j), s ∈ Icc (A.lo j) (A.hi j) := fun j s hs =>
    ⟨(hlo j).1.trans hs.1, hs.2.trans (hhi j).2⟩
  have hlt : ∀ j, lo' j < hi' j := fun j => ((hlo j).2.trans_lt (hC.lt_b j)).trans_le (hhi j).1
  refine ⟨{ comp := A.comp, lo := lo', hi := hi', dir := A.dir, dir_eq := A.dir_eq,
            radius_pos := hρ0, lo_lt := hlt,
            hi_lt := fun j => by linarith [(hlo j).1, (hhi j).2, A.hi_lt j],
            cover := fun i s hs => ?_, inj := fun j j' s hs u hu he => ?_,
            mem_open := fun j s hs => ?_,
            sqDist_lo := fun j => (h.sqDist_startLink _ _).trans (hDlo j),
            sqDist_hi := fun j => (h.sqDist_startLink _ _).trans (hDhi j),
            speed_lo := fun j => by
              rw [h.radialSpeed_startLink hT.contDiff]; exact hC.speed_neg j _ (hlo j),
            speed_hi := fun j => by
              rw [h.radialSpeed_startLink hT.contDiff]; exact hC.speed_pos j _ (hhi j),
            rim_injective := fun j j' s hs u hu he => hrim j j' s hs u hu (by
              simpa only [h.shadow_startLink] using he),
            later_higher := fun j j' s hs u hu hord _ => h.higher j j' s (hsub j s hs)
              (((key j s (hsub j s hs)).1.2 hs).trans hρR) u (hsub j' u hu)
              (((key j' u (hsub j' u hu)).1.2 hu).trans hρR) hord,
            steady := fun j s hs => Or.inr (h.climbing j s (hsub j s hs)
              (((key j s (hsub j s hs)).1.2 hs).trans hρR)) }, rfl, rfl, rfl, rfl⟩
  · have hs' : L.sqDist c i s ≤ ρ ^ 2 := (h.sqDist_startLink i s).ge.trans hs
    obtain ⟨j, rfl, k, hk⟩ := A.cover i s (hs'.trans hρ₂)
    refine ⟨j, rfl, k, (key j _ hk).1.1 ?_⟩
    simp only [sqDist, L.shadow_add_int]
    exact hs'
  · obtain ⟨hi, k, rfl⟩ := h.eq_imp _ _ 0 s u he
    refine A.inj j j' s (hsub j s hs) _ (hsub j' _ hu) ?_
    have hp := ((L.periodic (A.comp j')).int_mul k) s
    rw [mul_one] at hp
    rw [hp, hi]
  · show h.startLink.sqDist c (A.comp j) s < ρ ^ 2
    rw [h.sqDist_startLink]
    exact ((key j s (hsub j s (Ioo_subset_Icc_self hs))).2).2 hs

include h in
/-- **Over the inner disc the arcs of the start descend.** -/
theorem nonempty_innerArcs (hC : A.IsCore r a b) (hT : A.IsTwist a b r r₁ R p V φ) :
    Nonempty (h.startLink.DescendingArcs c r m) := by
  have hrest : ∀ j, ∀ s ∈ ({a j, b j} : Set ℝ), L.turnedShadow c V (A.comp j) s =
      L.shadow (A.comp j) s ∧ s ∈ Icc (A.lo j) (A.hi j) ∧ s ∉ Ioo (a j) (b j) := by
    rintro j s (rfl | rfl)
    · exact ⟨by
          rw [turnedShadow, hT.eq_zero _ _ fun h' => h'.1.ne' (hC.sqDist_a j), turnAbout_zero],
        ⟨(hC.lo_lt j).le, (hC.lt_b j).le.trans (hC.b_lt j).le⟩, fun h' => lt_irrefl _ h'.1⟩
    · exact ⟨by
          rw [turnedShadow, hT.eq_zero _ _ fun h' => h'.1.ne' (hC.sqDist_b j), turnAbout_zero],
        ⟨(hC.lo_lt j).le.trans (hC.lt_b j).le, (hC.b_lt j).le⟩, fun h' => lt_irrefl _ h'.2⟩
  obtain ⟨A₁, -⟩ := h.exists_arcsOver hC hT ⟨le_rfl, hT.lt₁.le.trans hT.lt.le⟩
    (fun j => ⟨(hC.lo_lt j).le, le_rfl⟩) (fun j => ⟨le_rfl, (hC.b_lt j).le⟩) hC.sqDist_a
    hC.sqDist_b fun j j' s hs u hu he => by
      obtain ⟨e1, m1, n1⟩ := hrest j s hs
      obtain ⟨e2, m2, -⟩ := hrest j' u hu
      exact hC.simple j j' s m1 u m2 (e1.symm.trans (he.trans e2)) n1
  exact ⟨A₁⟩

/-- **Over the disc of the slots the arcs of the start descend**, and their ends are listed round
its rim in the order of the slots. -/
theorem exists_slotArcs (hC : A.IsCore r a b) {k : ℕ} (σ : Fin k ≃ Fin m × Bool)
    (hT : A.IsTwist a b r r₁ R (fun x => (σ.symm x : ℕ)) V φ) :
    ∃ A₁ : h.startLink.DescendingArcs c r₁ m, A₁.comp = A.comp ∧ A₁.dir = A.dir ∧
      (∀ j, A₁.lo j ∈ Ioo (A.lo j) (a j) ∧ A₁.hi j ∈ Ioo (b j) (A.hi j)) ∧
      h.startLink.IsRimList c r₁ fun i =>
        (h.startLink.curve (A₁.comp (σ i).1) (A₁.endParam (σ i)), (σ i).2) := by
  have hr1 : r ^ 2 < r₁ ^ 2 := pow_lt_pow_left₀ hT.lt₁ hC.pos.le two_ne_zero
  have hr10 : 0 < r₁ := hC.pos.trans hT.lt₁
  have hr12 : r₁ ^ 2 < r₂ ^ 2 := pow_lt_pow_left₀ (hT.lt.trans hT.lt₂) hr10.le two_ne_zero
  choose lo' hlo' hDlo using fun j => intermediate_value_Ioo' (hC.lo_lt j).le
    (L.continuous_sqDist c (A.comp j)).continuousOn
    (show r₁ ^ 2 ∈ Ioo (L.sqDist c (A.comp j) (a j)) (L.sqDist c (A.comp j) (A.lo j)) by
      rw [hC.sqDist_a, A.sqDist_lo]; exact ⟨hr1, hr12⟩)
  choose hi' hhi' hDhi using fun j => intermediate_value_Ioo (hC.b_lt j).le
    (L.continuous_sqDist c (A.comp j)).continuousOn
    (show r₁ ^ 2 ∈ Ioo (L.sqDist c (A.comp j) (b j)) (L.sqDist c (A.comp j) (A.hi j)) by
      rw [hC.sqDist_b, A.sqDist_hi]; exact ⟨hr1, hr12⟩)
  -- the leg of each end is in its slot
  have hend : ∀ j, ∀ s ∈ ({lo' j, hi' j} : Set ℝ), ∃ β : Bool,
      (s = if β then hi' j else lo' j) ∧
      L.turnedShadow c V (A.comp j) s = circlePlanePoint c r₁ (φ (j, β)) := by
    rintro j s (rfl | rfl)
    · exact ⟨false, rfl, hT.slot (j, false) _ (Ioo_subset_Icc_self (hlo' j)) (hDlo j)⟩
    · exact ⟨true, rfl, hT.slot (j, true) _ (Ioo_subset_Icc_self (hhi' j)) (hDhi j)⟩
  obtain ⟨A₁, hcomp, hA₁lo, hA₁hi, hA₁dir⟩ := h.exists_arcsOver hC hT ⟨hT.lt₁.le, hT.lt.le⟩
    (fun j => Ioo_subset_Icc_self (hlo' j)) (fun j => Ioo_subset_Icc_self (hhi' j)) hDlo hDhi
    fun j j' s hs u hu he => by
      obtain ⟨β, rfl, e1⟩ := hend j s hs
      obtain ⟨β', rfl, e2⟩ := hend j' u hu
      have hφ : φ (j, β) = φ (j', β') := (circlePlanePoint_inj hr10 hr10
        (e1.symm.trans (he.trans e2))
        (abs_lt.2 ⟨by linarith [hT.span (j, β) (j', β')],
          sub_lt_iff_lt_add'.2 (hT.span (j', β') (j, β))⟩)).2
      have hp : (σ.symm (j, β) : ℕ) = σ.symm (j', β') :=
        le_antisymm (not_lt.1 fun h' => ((hT.slot_lt_iff _ _).2 h').ne' hφ)
          (not_lt.1 fun h' => ((hT.slot_lt_iff _ _).2 h').ne hφ)
      obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ σ.symm.injective (Fin.ext hp)
      exact ⟨rfl, rfl⟩
  have hpos : ∀ x : Fin m × Bool, A₁.endParam x = if x.2 then hi' x.1 else lo' x.1 := fun x => by
    rw [endParam, hA₁hi, hA₁lo]
  have hflag : ∀ x : Fin m × Bool,
      h.startLink.radialSpeed c (A₁.comp x.1) (A₁.endParam x) ≠ 0 ∧
        (x.2 = true ↔ 0 < h.startLink.radialSpeed c (A₁.comp x.1) (A₁.endParam x)) := by
    rintro ⟨j, _ | _⟩
    · have := A₁.speed_lo j
      simp [endParam, this.ne, this.le]
    · have := A₁.speed_hi j
      simp [endParam, this.ne', this]
  refine ⟨A₁, hcomp, hA₁dir, fun j => ⟨hA₁lo ▸ hlo' j, hA₁hi ▸ hhi' j⟩,
    fun i => ⟨_, _, rfl, hflag (σ i)⟩, fun i s hs => ?_, fun i => φ (σ i), fun i i' hii => ?_,
    fun i i' => hT.span _ _, fun i => ?_⟩
  · obtain ⟨j, rfl, k, hk⟩ := A₁.cover i s hs.le
    have hcurve : h.startLink.curve (A₁.comp j) (s + k) = h.startLink.curve (A₁.comp j) s := by
      simpa using ((h.startLink.periodic (A₁.comp j)).int_mul k) s
    have hout : s + k ∉ Ioo (A₁.lo j) (A₁.hi j) := fun h' => by
      have h1 : h.startLink.sqDist c (A₁.comp j) (s + k) < r₁ ^ 2 := A₁.mem_open j _ h'
      rw [Link.sqDist, h.startLink.shadow_add_int] at h1
      exact h1.ne hs
    rcases not_and_or.1 hout with h' | h'
    · refine ⟨σ.symm (j, false), ?_⟩
      rw [← hcurve, le_antisymm (not_lt.1 h') hk.1]
      simp [endParam]
    · refine ⟨σ.symm (j, true), ?_⟩
      rw [← hcurve, le_antisymm hk.2 (not_lt.1 h')]
      simp [endParam]
  · refine (hT.slot_lt_iff _ _).2 ?_
    simpa only [σ.symm_apply_apply, Fin.val_fin_lt] using hii
  · show h.startLink.shadow (A₁.comp (σ i).1) (A₁.endParam (σ i)) = _
    rw [hpos, hcomp, h.shadow_startLink]
    show _ = circlePlanePoint c r₁ (φ (σ i))
    generalize σ i = x
    obtain ⟨j, β⟩ := x
    cases β
    · exact hT.slot (j, false) _ (Ioo_subset_Icc_self (hlo' j)) (hDlo j)
    · exact hT.slot (j, true) _ (Ioo_subset_Icc_self (hhi' j)) (hDhi j)

/-- **With the two ends of each arc in neighbouring slots, the ends over the disc of the slots do
not interlace.** -/
theorem exists_outerArcs (hC : A.IsCore r a b)
    (hT : A.IsTwist a b r r₁ R (fun x => 2 * (x.1 : ℕ) + x.2.toNat) V φ) :
    ∃ (A₁ : h.startLink.DescendingArcs c r₁ m) (k : ℕ) (e : Fin k → PictureEnd)
      (σ : Fin k ≃ Fin m × Bool), h.startLink.IsRimList c r₁ e ∧
      (∀ i, e i = (h.startLink.curve (A₁.comp (σ i).1) (A₁.endParam (σ i)), (σ i).2)) ∧
      IsUnlinked fun x => ((σ.symm x : ℕ) : ℝ) := by
  set σ : Fin (m * 2) ≃ Fin m × Bool :=
    finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finTwoEquiv) with hσ
  have hrank : ∀ x, (σ.symm x : ℕ) = 2 * (x.1 : ℕ) + x.2.toNat := by
    rintro ⟨j, β⟩
    cases β
    · simp [hσ, finProdFinEquiv, finTwoEquiv]
    · simp [hσ, finProdFinEquiv, finTwoEquiv]
      omega
  rw [show (fun x : Fin m × Bool => 2 * (x.1 : ℕ) + x.2.toNat) = fun x => (σ.symm x : ℕ) from
    funext fun x => (hrank x).symm] at hT
  obtain ⟨A₁, -, -, -, he⟩ := h.exists_slotArcs hC σ hT
  refine ⟨A₁, m * 2, _, σ, he, fun i => rfl, fun j j' hne => ?_⟩
  simp only [hrank, Bool.toNat_false, Bool.toNat_true, mem_uIcc, add_zero, Nat.cast_le]
  have := Fin.val_ne_of_ne hne
  omega

end IsLevelledTurn

end Canon.Link.DescendingArcs

end
