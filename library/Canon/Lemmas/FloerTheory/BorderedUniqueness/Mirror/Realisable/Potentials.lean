/-
What potentials off the β-circles say about a code.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Mirror.Realisable.BetaCount
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Mirror.Realisable.Regions

/-!
# Fluxes and potentials

Suppose that a cocycle with potentials on some of the curves has one off them.  A flux across the
arcs of the other curves with no sum along either side of these curves is completed along them to
a jump with potentials there, so it is the difference of the potential on the regions.  A unit
jump across a curve without crossings has no potential off them, since on both of its sides is the
region of the base point.  So every other curve has a crossing.

## Main results

* `FloerTheory.BorderedUniqueness.exists_completion`: fluxes completed along the β-circles.
* `FloerTheory.BorderedUniqueness.IsCodePicture.exists_faceFunction`: fluxes are differences.
* `FloerTheory.BorderedUniqueness.IsCodePicture.exists_own_of_notMem`: crossings on the other curves.
-/

noncomputable section

open Finset Function BorderedFloer HeegaardFloer BorderedFloer.CodeGluing FloerAnalysis

namespace FloerTheory.BorderedUniqueness

variable {m : ℕ} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}

/-- The sum along a period of a function is that of its shift. -/
theorem sum_range_iterate_succ {α : Type*} {σ : α → α} {n : ℕ} (hn : ∀ x, σ^[n] x = x)
    (g : α → ℚ) (x : α) :
    ∑ i ∈ range n, g (σ^[i + 1] x) = ∑ i ∈ range n, g (σ^[i] x) := by
  have h := sum_range_succ' (fun i => g (σ^[i] x)) n
  rw [sum_range_succ, hn, iterate_zero_apply] at h
  linarith

variable (hee : ∀ d, edge (edge d) = d)
  (hA : ∀ d, IsAlphaEnd p₀ d → IsAlphaEnd p₀ (edge d))

include hee hA in
/-- **A flux without sums along the sides of the β-circles completes to a jump with potentials on
them**: numbers in the quarters and on the radii, jumping by half the flux at each side, and a
symmetric choice on the β-arcs. -/
theorem exists_completion {z : Fin m × ZMod 4 → ℚ}
    (hz : z ∈ arcFunctions edge {d | IsAlphaEnd p₀ d})
    (hflux : ∀ w ∈ betaNodes p₀ edge, ∑ d, z d * w d = 0) :
    ∃ (A Q R W : Fin m × ZMod 4 → ℚ) (M : Fin m → ℚ),
      (∀ d, IsAlphaEnd p₀ d → A d = z d / 2) ∧
      (∀ d, Q d - R d = A d ∧ Q (d.1, d.2 - 1) - R d = A (edge d)) ∧
      ∀ d, ¬IsAlphaEnd p₀ d → W (edge d) = W d ∧ M d.1 - R d = W d := by
  classical
  set σ := straightTurn edge
  have hbij : Bijective σ := Finite.injective_iff_bijective.1 (straightTurn_injective hee)
  obtain ⟨n, hn0, hn⟩ : ∃ n, 0 < n ∧ ∀ x, σ^[n] x = x := by
    refine ⟨orderOf (Equiv.ofBijective σ hbij), orderOf_pos _, fun x => ?_⟩
    have := congrFun (congrArg DFunLike.coe (pow_orderOf_eq_one (Equiv.ofBijective σ hbij))) x
    rwa [Equiv.Perm.coe_pow] at this
  have hne : ∀ {y}, ¬IsAlphaEnd p₀ y → ¬IsAlphaEnd p₀ (edge y) := fun {y} hy h =>
    hy (hee y ▸ hA _ h)
  have hback : ∀ y, σ (edge (σ y)) = edge y := fun y => by
    simp [σ, straightTurn, hee, add_assoc, show (2 : ZMod 4) + 2 = 0 from rfl]
  -- the flux into the side of a β-circle
  set h : Fin m × ZMod 4 → ℚ := fun x =>
    if IsAlphaEnd p₀ x then 0 else -z ((σ x).1, (σ x).2 - 1) with hh
  have hsum : ∀ x, ∑ i ∈ range n, h (σ^[i] x) = 0 := by
    intro x
    by_cases hx : IsAlphaEnd p₀ x
    · refine sum_eq_zero fun i hi => if_pos ?_
      clear hi
      induction i with
      | zero => exact hx
      | succ i ih => rw [iterate_succ_apply']; exact (isAlphaEnd_straightTurn hee hA).2 ih
    have horb : ∀ i, ¬IsAlphaEnd p₀ (σ^[i] x) := fun i => by
      induction i with
      | zero => exact hx
      | succ i ih =>
        rw [iterate_succ_apply']
        exact fun e => ih ((isAlphaEnd_straightTurn hee hA).1 e)
    set f : Fin m × ZMod 4 → ℚ := fun u => ∑ i ∈ range n, if σ^[i] x = u then 1 else 0 with hf
    have hfσ : ∀ u, f (σ u) = f u := fun u => by
      rw [hf]
      simp only []
      rw [← sum_range_iterate_succ hn (fun y => if y = σ u then (1 : ℚ) else 0) x]
      exact sum_congr rfl fun i _ => by
        simp only [iterate_succ_apply', hbij.injective.eq_iff]
    set w : Fin m × ZMod 4 → ℚ := fun y =>
      if IsAlphaEnd p₀ y then f (y.1, y.2 + 1) else f (edge y) with hw
    have hp₀ : ∀ j, f (p₀, j) = 0 := fun j => sum_eq_zero fun i _ => if_neg fun e =>
      horb i (Or.inl (congrArg Prod.fst e))
    have hwmem : w ∈ betaNodes p₀ edge := by
      refine ⟨fun y hy => ?_, fun j => ?_, fun d hd hdA => ?_⟩
      · have hy' := fun e => hy ((isAlphaEnd_straightTurn hee hA).1 e)
        simp only [w, if_neg hy, if_neg (show ¬IsAlphaEnd p₀ (straightTurn edge y) from hy')]
        rw [show straightTurn edge y = σ y from rfl, ← hfσ, hback]
      · simp only [w, if_pos (show IsAlphaEnd p₀ (p₀, j) from Or.inl rfl),
          if_pos (show IsAlphaEnd p₀ (p₀, (0 : ZMod 4)) from Or.inl rfl), hp₀]
      · have hd' := (not_isAlphaEnd_of_mem hd hdA).1
        simp only [w, if_pos hdA, if_neg hd']
        rw [← hfσ (edge (d.1, d.2 - 1))]
        congr 1
        simp only [σ, straightTurn, hee]
        exact Prod.ext rfl ((show ∀ j : ZMod 4, j + 1 = j - 1 + 2 by decide) _)
    have hzw : ∀ d, z d * w d = z d * f (d.1, d.2 + 1) := fun d => by
      by_cases hd : IsAlphaEnd p₀ d
      · simp only [w, if_pos hd]
      · simp [(hz d).2 hd]
    have := hflux w hwmem
    simp only [hzw, f, mul_sum, mul_ite, mul_one, mul_zero] at this
    rw [Finset.sum_comm] at this
    rw [sum_congr rfl fun i _ => show h (σ^[i] x) = -z ((σ^[i + 1] x).1, (σ^[i + 1] x).2 - 1) by
      simp only [h, if_neg (horb i), iterate_succ_apply'],
      sum_range_iterate_succ hn (fun y => -z (y.1, y.2 - 1)), sum_neg_distrib, neg_eq_zero]
    refine Eq.trans (sum_congr rfl fun i _ => ?_) this
    rw [sum_eq_single_of_mem ((σ^[i] x).1, (σ^[i] x).2 - 1) (mem_univ _) fun d _ hd =>
      if_neg fun e => hd (by rw [e]; simp)]
    simp
  -- an integral of the flux along the circle
  set G : Fin m × ZMod 4 → ℚ := fun x => (∑ i ∈ range n, (i : ℚ) * h (σ^[i] x)) / n with hG
  have hG' : ∀ x, G (σ x) - G x = h x := fun x => by
    have e := sum_range_succ' (fun i => (i : ℚ) * h (σ^[i] x)) n
    simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, sum_add_distrib, Nat.cast_zero,
      zero_mul, add_zero] at e
    rw [sum_range_succ, hn, sum_range_iterate_succ hn h, hsum, add_zero] at e
    simp only [G, ← iterate_succ_apply σ, Nat.succ_eq_add_one, ← e]
    field_simp
    ring
  have hE : ∀ (p : Fin m) (j : ZMod 4), ¬IsAlphaEnd p₀ (p, j) →
      G (p, j) - G (edge (p, j + 2)) = -z (p, j - 1) := fun p j hj => by
    have e : σ (edge (p, j + 2)) = (p, j) := by
      simp [σ, straightTurn, hee, add_assoc, show (2 : ZMod 4) + 2 = 0 from rfl]
    have hx : ¬IsAlphaEnd p₀ (edge (p, j + 2)) :=
      hne fun h => hj ((isAlphaEnd_add_two (d := (p, j))).1 h)
    have h1 := hG' (edge (p, j + 2))
    rw [e] at h1
    rw [h1, hh]
    simp only [if_neg hx, e]
  set Z : Fin m × ZMod 4 → ℚ := fun d => if IsAlphaEnd p₀ d then z d else G d - G (edge d)
  have hZe : ∀ d, Z (edge d) = -Z d := fun d => by
    by_cases hd : IsAlphaEnd p₀ d
    · simp only [Z, if_pos hd, if_pos (hA d hd), (hz d).1]
    · simp only [Z, if_neg hd, if_neg (hne hd), hee]
      ring
  have hkey : ∀ p, Z (p, 0) + Z (p, 1) + Z (p, 2) + Z (p, 3) = 0 ∧ (p ≠ p₀ →
      Z (p, 0) = z (p, 0) ∧ Z (p, 2) = z (p, 2) ∧
      Z (p, 1) = G (p, 1) - G (edge (p, 1)) ∧ Z (p, 3) = G (p, 3) - G (edge (p, 3)) ∧
      G (p, 1) - G (edge (p, 3)) = -z (p, 0) ∧ G (p, 3) - G (edge (p, 1)) = -z (p, 2)) := by
    intro p
    have hcase : p ≠ p₀ → Z (p, 0) = z (p, 0) ∧ Z (p, 2) = z (p, 2) ∧
        Z (p, 1) = G (p, 1) - G (edge (p, 1)) ∧ Z (p, 3) = G (p, 3) - G (edge (p, 3)) ∧
        G (p, 1) - G (edge (p, 3)) = -z (p, 0) ∧ G (p, 3) - G (edge (p, 1)) = -z (p, 2) := by
      intro hp
      have h1 : ¬IsAlphaEnd p₀ (p, (1 : ZMod 4)) := by simp [IsAlphaEnd, hp]; decide
      have h3 : ¬IsAlphaEnd p₀ (p, (3 : ZMod 4)) := by simp [IsAlphaEnd, hp]; decide
      exact ⟨if_pos (Or.inr (Or.inl rfl)), if_pos (Or.inr (Or.inr rfl)), if_neg h1, if_neg h3,
        hE p 1 h1, hE p 3 h3⟩
    refine ⟨?_, hcase⟩
    by_cases hp : p = p₀
    · subst hp
      have hw : (fun d : Fin m × ZMod 4 => if d.1 = p then (1 : ℚ) else 0) ∈
          betaNodes p edge := by
        refine ⟨fun y hy => ?_, fun j => by simp, fun d hd _ => by simp [hd]⟩
        have hy' := fun e => hy ((isAlphaEnd_straightTurn hee hA).1 e)
        simp [show y.1 ≠ p from fun e => hy (Or.inl e),
          show (straightTurn edge y).1 ≠ p from fun e => hy' (Or.inl e)]
      have := hflux _ hw
      simp only [mul_ite, mul_one, mul_zero] at this
      rw [Fintype.sum_prod_type, sum_eq_single_of_mem p (mem_univ _) fun q _ hq =>
        sum_eq_zero fun j _ => if_neg hq] at this
      simp only [if_true] at this
      simp only [Z, if_pos (show IsAlphaEnd p (p, _) from Or.inl rfl)]
      rw [show (univ : Finset (ZMod 4)) = {0, 1, 2, 3} by decide, sum_insert (by decide),
        sum_insert (by decide), sum_insert (by decide), sum_singleton] at this
      linarith
    · obtain ⟨e0, e2, e1, e3, E1, E3⟩ := hcase hp
      linarith
  set Q : Fin m × ZMod 4 → ℚ := fun d =>
    if d.2 = 0 then 0 else if d.2 = 1 then Z (d.1, 1)
    else if d.2 = 2 then Z (d.1, 1) + Z (d.1, 2) else Z (d.1, 1) + Z (d.1, 2) + Z (d.1, 3)
  refine ⟨fun d => Z d / 2, Q, fun d => Q d - Z d / 2, fun d => (G d + G (edge d)) / 2,
    fun p => Q (p, 1) - Z (p, 1) / 2 + (G (p, 1) + G (edge (p, 1))) / 2,
    fun d hd => by simp [Z, hd], fun ⟨p, j⟩ => ⟨by simp, ?_⟩, fun ⟨p, j⟩ hd => ⟨?_, ?_⟩⟩
  · obtain ⟨h0, -⟩ := hkey p
    simp only [hZe]
    rcases Manifold3.quarter_cases j with rfl | rfl | rfl | rfl <;>
      simp [Q, show (0 : ZMod 4) - 1 = 3 by decide,
        show (2 : ZMod 4) - 1 = 1 by decide, show (3 : ZMod 4) - 1 = 2 by decide,
        (by decide : (3 : ZMod 4) ≠ 0 ∧ (3 : ZMod 4) ≠ 1 ∧ (3 : ZMod 4) ≠ 2 ∧
          (2 : ZMod 4) ≠ 0 ∧ (2 : ZMod 4) ≠ 1 ∧ (1 : ZMod 4) ≠ 0)] <;>
      linarith
  · simp only [hee]
    ring
  · have hp : p ≠ p₀ := fun e => hd (Or.inl e)
    obtain ⟨e0, e2, e1, e3, E1, E3⟩ := (hkey p).2 hp
    rcases Manifold3.quarter_cases j with rfl | rfl | rfl | rfl
    · exact absurd (Or.inr (Or.inl rfl)) hd
    · ring
    · exact absurd (Or.inr (Or.inr rfl)) hd
    · simp [Q, (by decide : (3 : ZMod 4) ≠ 0 ∧ (3 : ZMod 4) ≠ 1 ∧ (3 : ZMod 4) ≠ 2 ∧
          (1 : ZMod 4) ≠ 0)]
      linarith

namespace IsCodePicture

open Set Filter Topology

variable {S : Type*} [TopologicalSpace S] {κ : Type*} {K : κ → Circle → S}
  {own : Fin m × ZMod 4 → κ} {pt : Fin m → S} {c : Fin m → OpenPartialHomeomorph S ℂ}
  {strip : Fin m × ZMod 4 → ℝ → ℝ → S} {side : S → OpenPartialHomeomorph S ℂ}
  [T2Space S] [Finite κ] (h : IsCodePicture K own edge pt c strip side) {s : Set κ}
include h

omit [T2Space S] [Finite κ] in
/-- A potential off some curves of a cocycle of a jump is constant on each region. -/
theorem potential_eq_of_mem {J : Jump m S} {u : S → Multiplicative ℚ}
    (hu : ∀ x ∈ (⋃ k ∈ s, range (K k))ᶜ, ∀ᶠ y in 𝓝[(⋃ k ∈ s, range (K k))ᶜ] x,
      u x = J.cocycle K edge pt c strip side x y * u y)
    {d : Fin m × ZMod 4} {x y : S} (hx : x ∈ cornerRegion K c d) (hy : y ∈ cornerRegion K c d) :
    u y = u x := by
  have hsub : cornerRegion K c d ⊆ (⋃ k ∈ s, range (K k))ᶜ := fun z hz hzs =>
    connectedComponentIn_subset _ _ hz
      (mem_iUnion.2 ((mem_iUnion₂.1 hzs).imp fun k hk => hk.2))
  refine eq_of_eventually_eq isPreconnected_connectedComponentIn (fun z hz => ?_) hx hy
  refine ((hu z (hsub hz)).filter_mono (nhdsWithin_mono _ hsub)).mono fun w hw => ?_
  rw [hw, Jump.cocycle, J.germ_of_notMem h (connectedComponentIn_subset _ _ hz), ofAdd_zero,
    one_mul]

variable (hkill : ∀ J : Jump m S, J.IsConsistent edge pt K →
  (∀ k ∈ s, Killed (J.cocycle K edge pt c strip side) (range (K k))) →
    Killed (J.cocycle K edge pt c strip side) (⋃ k ∈ s, range (K k))ᶜ)
include hkill

/-- **Fluxes without sums are differences of functions on the regions.** -/
theorem exists_faceFunction (hA : ∀ d, IsAlphaEnd p₀ d → IsAlphaEnd p₀ (edge d))
    (hs : ∀ d, own d ∈ s ↔ ¬IsAlphaEnd p₀ d) {d₀ : Fin m × ZMod 4} {z : Fin m × ZMod 4 → ℚ}
    (hz : z ∈ arcFunctions edge {d | IsAlphaEnd p₀ d})
    (hflux : ∀ w ∈ betaNodes p₀ edge, ∑ d, z d * w d = 0) :
    ∃ v ∈ faceFunctions edge,
      (∀ d, cornerRegion K c d = cornerRegion K c d₀ → v d = 0) ∧
        arcDiff edge {d | IsAlphaEnd p₀ d} v = z := by
  obtain ⟨A, Q, R, W, M, hA2, hQR, hW⟩ := exists_completion h.edge_edge hA hz hflux
  let J : Jump m S := { arc := A, corner := Q, ray := R, upper := 0, lower := 0 }
  have hJ : J.IsConsistent edge pt K :=
    ⟨hQR, fun _ _ => Eventually.of_forall fun _ => ⟨rfl, rfl⟩⟩
  obtain ⟨u, hu⟩ := hkill J hJ fun k hk =>
    J.killed_range h M W fun d hd => hW d ((hs d).1 (hd ▸ hk))
  set mid : Fin m × ZMod 4 → S := fun d =>
    (c d.1).symm ((1 + Complex.I) / 4 * Complex.I ^ d.2.val)
  set v : Fin m × ZMod 4 → ℚ := fun d =>
    Multiplicative.toAdd (u (mid d₀)) - Multiplicative.toAdd (u (mid d))
  have hsame : ∀ {d e}, cornerRegion K c e = cornerRegion K c d → v e = v d := fun {d e} he => by
    have heq : u (mid e) = u (mid d) :=
      h.potential_eq_of_mem hu (middle_mem_cornerRegion h d) (he ▸ middle_mem_cornerRegion h e)
    simp only [v, heq]
  refine ⟨v, fun d => hsame (h.cornerRegion_faceNext d),
    fun d hd => (hsame hd).trans (sub_self _), funext fun d => ?_⟩
  by_cases hd : IsAlphaEnd p₀ d
  swap
  · rw [arcDiff_of_notMem v (show d ∉ {d | IsAlphaEnd p₀ d} from hd), (hz d).2 hd]
  rw [arcDiff_of_mem v (show d ∈ {d | IsAlphaEnd p₀ d} from hd)]
  obtain ⟨x, hx⟩ : (arcSet strip d).Nonempty := ⟨_, 1 / 2, by norm_num, rfl⟩
  obtain ⟨hxk, hxp⟩ := h.arcSet_subset d hx
  have hxI : x ∈ curvePoints K \ range pt := ⟨mem_iUnion.2 ⟨_, hxk⟩, hxp⟩
  have hxs : x ∈ (⋃ k ∈ s, range (K k))ᶜ := fun hm => by
    obtain ⟨k, hk, hxk'⟩ := mem_iUnion₂.1 hm
    exact hxp (h.inter_subset k (own d) (fun e => (hs d).1 (e ▸ hk) hd) ⟨hxk', hxk⟩)
  have hside : ∀ up : Prop, ∃ e a, (((up ↔ IsUpperStrip strip side d) → e = d ∧ a = A d) ∧
      (¬(up ↔ IsUpperStrip strip side d) → e = edge d ∧ a = A (edge d))) ∧
      Multiplicative.toAdd (u x) = a + Multiplicative.toAdd (u (mid e)) := by
    intro up
    obtain ⟨y, ⟨-, hyΓ, hyup⟩, hreg, hy⟩ := ((h.frequently_side hxI up).and_eventually
      ((h.eventually_region d hx).and (eventually_nhdsWithin_iff.1 (hu x hxs)))).exists
    obtain ⟨-, h1, h2⟩ := hreg hyΓ
    have hg := J.germ_arc h hx hyΓ
    have hval := congrArg Multiplicative.toAdd (hy fun hm => hyΓ
      (mem_iUnion.2 ((mem_iUnion₂.1 hm).imp fun k hk => hk.2)))
    simp only [Jump.cocycle, toAdd_mul, toAdd_ofAdd] at hval
    rw [hyup] at h1 h2 hg
    by_cases hb : (up ↔ IsUpperStrip strip side d)
    · refine ⟨d, A d, ⟨fun _ => ⟨rfl, rfl⟩, fun h' => absurd hb h'⟩, ?_⟩
      rw [hval, hg.1 hb, h.potential_eq_of_mem hu (middle_mem_cornerRegion h d) (h1 hb)]
    · refine ⟨edge d, A (edge d), ⟨fun h' => absurd h' hb, fun _ => ⟨rfl, rfl⟩⟩, ?_⟩
      rw [hval, hg.2 hb, h.potential_eq_of_mem hu (middle_mem_cornerRegion h (edge d)) (h2 hb)]
  obtain ⟨e₁, a₁, ⟨hc₁, -⟩, e1⟩ := hside (IsUpperStrip strip side d)
  obtain ⟨e₂, a₂, ⟨-, hc₂⟩, e2⟩ := hside (¬IsUpperStrip strip side d)
  obtain ⟨rfl, rfl⟩ := hc₁ Iff.rfl
  obtain ⟨rfl, rfl⟩ := hc₂ (by tauto)
  rw [hA2 _ hd] at e1
  rw [hA2 _ (hA _ hd), (hz _).1] at e2
  simp only [v]
  linarith

variable [CompactSpace S] [LocallyConnectedSpace S]

/-- **A curve off the chosen ones has a crossing.** -/
theorem exists_own_of_notMem {d₀ : Fin m × ZMod 4}
    (hreg : ∀ y ∉ curvePoints K, y ∈ cornerRegion K c d₀ ∨
      ∃ d, y ∈ cornerRegion K c d ∧ Nonempty (cornerRegion K c d ≃ₜ Metric.ball (0 : ℂ) 1))
    {k : κ} (hk : k ∉ s) : ∃ d, own d = k := by
  classical
  by_contra hno
  simp only [not_exists] at hno
  have hdisj : ∀ k', k' ≠ k → Disjoint (range (K k)) (range (K k')) := fun k' hne =>
    Set.disjoint_left.2 fun x hx hx' => by
      obtain ⟨p, rfl⟩ := h.inter_subset k' k hne ⟨hx', hx⟩
      obtain ⟨j, hj⟩ := h.exists_own p k hx
      exact hno _ hj
  let J : Jump m S :=
    { arc := 0, corner := 0, ray := 0,
      upper := fun x => if x ∈ range (K k) then 1 else 0, lower := 0 }
  have hclk : IsClosed (range (K k)) := (isCompact_range (h.isEmbedding k).continuous).isClosed
  have hrest : IsClosed (⋃ k' ∈ {k' | k' ≠ k}, range (K k')) :=
    (Set.toFinite _).isClosed_biUnion fun k' _ =>
      (isCompact_range (h.isEmbedding k').continuous).isClosed
  have hJ : J.IsConsistent edge pt K := by
    refine ⟨fun d => ⟨sub_self _, sub_self _⟩, fun y hy => ?_⟩
    by_cases hyk : y ∈ range (K k)
    · have hout : y ∉ ⋃ k' ∈ {k' | k' ≠ k}, range (K k') := fun hm => by
        obtain ⟨k', hne, hy'⟩ := mem_iUnion₂.1 hm
        exact Set.disjoint_left.1 (hdisj k' hne) hyk hy'
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (hrest.isOpen_compl.mem_nhds hout)] with x hx hxo
      obtain ⟨k', hx'⟩ := mem_iUnion.1 hx
      have hek : k' = k := by_contra fun hne => hxo (mem_iUnion₂.2 ⟨k', hne, hx'⟩)
      subst hek
      simp [J, hyk, hx']
    · filter_upwards [nhdsWithin_le_nhds (hclk.isOpen_compl.mem_nhds hyk)] with x hx
      simp [J, hyk, show x ∉ range (K k) from hx]
  obtain ⟨u, hu⟩ := hkill J hJ fun k' _ =>
    J.killed_range h (fun _ => 0) (fun _ => 0) fun d _ => ⟨rfl, sub_self _⟩
  obtain ⟨x, hx⟩ := range_nonempty (K k)
  have hxI : x ∈ curvePoints K \ range pt := ⟨mem_iUnion.2 ⟨k, hx⟩, fun ⟨p, hp⟩ =>
    (h.exists_own p k (hp ▸ hx)).elim fun j hj => hno _ hj⟩
  have hxarc : ¬∃ d, x ∈ arcSet strip d := fun ⟨d, hd⟩ => Set.disjoint_left.1
    (hdisj (own d) (hno d)) hx (h.arcSet_subset d hd).1
  have hxs : x ∈ (⋃ k ∈ s, range (K k))ᶜ := fun hm => by
    obtain ⟨k', hk', hx'⟩ := mem_iUnion₂.1 hm
    exact Set.disjoint_left.1 (hdisj k' fun e => hk (e ▸ hk')) hx hx'
  have hside : ∀ up : Prop, Multiplicative.toAdd (u x) = (if up then (1 : ℚ) else 0) +
      Multiplicative.toAdd (u ((c d₀.1).symm ((1 + Complex.I) / 4 * Complex.I ^ d₀.2.val))) := by
    intro up
    obtain ⟨y, ⟨-, hyΓ, hyup⟩, hbase, hy⟩ := ((h.frequently_side hxI up).and_eventually
      ((h.eventually_base hreg hxI hxarc).and (eventually_nhdsWithin_iff.1 (hu x hxs)))).exists
    have hval := congrArg Multiplicative.toAdd (hy fun hm => hyΓ
      (mem_iUnion.2 ((mem_iUnion₂.1 hm).imp fun k hk => hk.2)))
    simp only [Jump.cocycle, toAdd_mul, toAdd_ofAdd] at hval
    rw [hval, J.germ_of_side hxI hyΓ, Jump.sideValue, dif_neg hxarc, propext hyup,
      h.potential_eq_of_mem hu (middle_mem_cornerRegion h d₀) (hbase hyΓ)]
    by_cases hu : up <;> simp [hu, J, hx]
  have h1 := hside True
  have h2 := hside False
  simp only [if_true, if_false] at h1 h2
  linarith

end IsCodePicture

end FloerTheory.BorderedUniqueness

end
