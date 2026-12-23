/-
The code after a band in a window of a knot.
-/
import Canon.Knot.BallSurface.HaydenSundberg
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.FurtherNotions.HaydenSundberg.BandCrossings

/-!
# The code of a knot after a band

Let the code of the knot `J` be placed on the projection of a knot with two antiparallel strands in
a window, the darts at parameters between the one strand and its return.  If the arcs of the code
after a band move lead to the next dart on the same side of the other strand, round the turn if
there is none, this code is placed on the projection of the top of the band, at the same points.

## Main results

* `FurtherNotions.HaydenSundberg.exists_isMarking_bandPD`.
-/

open scoped Manifold ContDiff
open Diagram FarFloer.HaydenSundberg TopologicalFour.BallSurfaces Knot.HaydenSundberg Set

noncomputable section

namespace FurtherNotions.HaydenSundberg

variable {c z α β v w : ℝ} {e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}

/-- A knot with two antiparallel strands in a window, as a link. -/
theorem isBandWindow_of_isBandPair (hL : IsBandPair L c α β v w) : IsBandWindow L c where
  c_pos := hL.c_pos
  c_lt := hL.c_lt
  window := hL.window
  mem x h1 h2 h0 := hL.mem_carrier h1 h2 h0
  velocity i θ h0 h1 := by
    obtain rfl := Subsingleton.elim i 0
    exact hL.exists_deriv_eq h0 h1

/-- The top of a band on a knot, as the top of a band on a link. -/
theorem isWindowTop_of_isBandTop {m : ℕ}
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (hK : IsBandTop L c K) : IsWindowTop L c K where
  mem_carrier := hK.mem_carrier
  outside k s i θ h ho := by
    obtain rfl := Subsingleton.elim i 0
    exact hK.outside k s θ h ho
  inside := hK.inside

/-- At a parameter of a crossing of a diagram with one component some dart is placed. -/
theorem exists_dart_of_mem_crossings {P : PD} {o : P.Orientation} {D : PlaneDiagram 1}
    {par : P.Dart → ℝ} (hm : P.IsMarking o D (fun _ => 0) par) {u : ℝ}
    (hu : D 0 u ∈ D.crossings) : ∃ (d : P.Dart) (k : ℤ), u = par d + k * (2 * Real.pi) := by
  obtain ⟨c, -, hc⟩ := hm.bijOn.surjOn hu
  simp only at hc
  have hne := hm.not_sameParam c
  rcases D.no_triple (hm.apply_eq c).symm hc with h | h | h
  · exact absurd h.symm hne
  · obtain ⟨-, k, hk⟩ := h
    exact ⟨(c, 0), -k, by push_cast; linarith⟩
  · obtain ⟨-, k, hk⟩ := h
    exact ⟨(c, 1), -k, by push_cast; linarith⟩

/-- **The code after a band.** -/
theorem exists_isMarking_bandPD (i : Fin 2) (hL : IsBandPair L c α β v w) {D : PlaneDiagram 1}
    (hD : D.IsProjectionOf (placedLink e z L)) {par T : Fin 17 × ZMod 4 → ℝ}
    (hm : knotPD.IsMarking knotCode.2 D (fun _ => 0) par)
    (hT : ∀ d, ∃ k : ℤ, T d = par d + k * (2 * Real.pi))
    (hopp : ∀ d, T (d.1, d.2 + 2) = T d)
    (hmem : ∀ d, T d ∈ Ioo (α + 3 / 4 / v) (β - 3 / 4 / w) ∨
      T d ∈ Ioo (β + 3 / 4 / w) (α + 2 * Real.pi - 3 / 4 / v))
    (hlow : ∃ d, T d < β) (hhigh : ∃ d, β < T d)
    (hnext : ∀ d, knotOut d.1 d.2 = true → (T d < β ↔ T (bandArcs i d) < β) ∧
      ((T d < T (bandArcs i d) ∧ ∀ d', ¬ (T d < T d' ∧ T d' < T (bandArcs i d))) ∨
        (T (bandArcs i d) ≤ T d ∧ ∀ d', (T d' < β ↔ T d < β) →
          T d' ≤ T d ∧ T (bandArcs i d) ≤ T d'))) :
    ∃ (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2)
      (D' : PlaneDiagram 2) (comp' : Fin 17 × ZMod 4 → Fin 2) (par' : Fin 17 × ZMod 4 → ℝ),
      IsWindowTop L c K ∧ D'.IsProjectionOf (placedLink e z K) ∧
        (bandPD i).IsMarking (bandCode i).2 D' comp' par' ∧
        (∀ d, D' (comp' d) (par' d) = D 0 (par d)) ∧
        ∀ d, ∃ a : ℝ, 0 < a ∧ deriv (D' (comp' d)) (par' d) = a • deriv (D 0) (par d) := by
  have hπ := Real.pi_pos
  have hW := isBandWindow_of_isBandPair hL
  obtain ⟨K, ρ, hK, hρ, hρd, hρ0, hρ0', hρ1, hρ1', harc, hturn⟩ := hL.exists_isBandTop
  have hKW := isWindowTop_of_isBandTop hK
  have hmono : ∀ k, StrictMono (ρ k) := fun k => strictMono_of_deriv_pos (hρd k)
  obtain ⟨D', hD'⟩ := (exists_isProjectionOf_placedLink_iff e z K).2
    (hKW.exists_isProjectionOf hW ((exists_isProjectionOf_placedLink_iff e z L).1 ⟨D, hD⟩))
  have hcr : D'.crossings = D.crossings := crossings_eq_of_isWindowTop hW hKW hD hD'
  have hv3 : 0 < 3 / 4 / v := div_pos (by norm_num) hL.v_pos
  have hw3 : 0 < 3 / 4 / w := div_pos (by norm_num) hL.w_pos
  have hv6 : 0 < 3 / 2 / v := div_pos (by norm_num) hL.v_pos
  have hw6 : 0 < 3 / 2 / w := div_pos (by norm_num) hL.w_pos
  have hαβ : α < β := by linarith [hL.first_lt]
  have hβα : β < α + 2 * Real.pi := by linarith [hL.second_lt]
  -- the side of a dart and its parameter there
  let side : Fin 17 × ZMod 4 → Fin 2 := fun d => if T d < β then 1 else 0
  have hpar : ∀ d, ∃ s ∈ Ioo (Real.pi / 2) (3 * Real.pi / 2), ρ (side d) s = T d := by
    intro d
    have hle : Real.pi / 2 ≤ 3 * Real.pi / 2 := by linarith
    have hc := (hρ (side d)).continuous.continuousOn (s := Icc (Real.pi / 2) (3 * Real.pi / 2))
    have := intermediate_value_Ioo hle hc
    by_cases h : T d < β
    · have hs : side d = 1 := if_pos h
      rw [hs] at this ⊢
      rw [hρ1, hρ1'] at this
      exact this ((hmem d).resolve_right fun h' => by linarith [h'.1])
    · have hs : side d = 0 := if_neg h
      rw [hs] at this ⊢
      rw [hρ0, hρ0'] at this
      exact this ((hmem d).resolve_left fun h' => h (by linarith [h'.2]))
  choose par' hpar' hρT using hpar
  have hpt : ∀ d, K (side d) (par' d) = L 0 (T d) := fun d => by
    rw [harc _ _ (Ioo_subset_Icc_self (hpar' d)), hρT]
  have hDT : ∀ d, D 0 (T d) = D 0 (par d) := fun d => by
    obtain ⟨k, hk⟩ := hT d
    rw [← (D.periodic 0).sub_int_mul_eq k, hk, add_sub_cancel_right]
  have hLT : ∀ d, placedLink e z L 0 (T d) = placedLink e z L 0 (par d) := fun d => by
    obtain ⟨k, hk⟩ := hT d
    rw [← ((placedLink e z L).periodic 0).sub_int_mul_eq k, hk, add_sub_cancel_right]
  have harcD : ∀ k, ∀ s ∈ Icc (Real.pi / 2) (3 * Real.pi / 2), D' k s = D 0 (ρ k s) :=
    fun k s hs => by
      rw [apply_eq_of_isProjectionOf_placedLink hD', apply_eq_of_isProjectionOf_placedLink hD,
        harc k s hs]
  have hpoint : ∀ d, D' (side d) (par' d) = D 0 (par d) := fun d => by
    rw [harcD _ _ (Ioo_subset_Icc_self (hpar' d)), hρT, hDT]
  have hheight : ∀ d, placedLink e z K (side d) (par' d) = placedLink e z L 0 (par d) := fun d => by
    rw [← hLT, placedLink_apply, placedLink_apply, hpt]
  have hderiv : ∀ d, ∃ a : ℝ, 0 < a ∧
      deriv (D' (side d)) (par' d) = a • deriv (D 0) (par d) := fun d => by
    obtain ⟨k, hk⟩ := hT d
    refine ⟨deriv (ρ (side d)) (par' d), hρd _ _, ?_⟩
    have hev : D' (side d) =ᶠ[nhds (par' d)] D 0 ∘ ρ (side d) := by
      filter_upwards [Ioo_mem_nhds (hpar' d).1 (hpar' d).2] with s hs
      exact harcD _ s (Ioo_subset_Icc_self hs)
    rw [hev.deriv_eq, ((((D.contDiff 0).differentiable (by simp)) _).hasDerivAt.scomp (par' d)
      (((hρ _).differentiable (by simp)) _).hasDerivAt).deriv, hρT]
    congr 1
    have hper : Function.Periodic (deriv (D 0)) (2 * Real.pi) := fun t => by
      rw [← deriv_comp_add_const]
      congr 1
      funext s
      exact D.periodic 0 s
    rw [← hper.sub_int_mul_eq k, hk, add_sub_cancel_right]
  have hne : ∀ c : Fin 17, ¬ SameParam (side (c, 0)) (side (c, 1)) (par' (c, 0)) (par' (c, 1)) := by
    intro c hs
    have h0 : placedLink e z K (side (c, 0)) (par' (c, 0)) =
        placedLink e z K (side (c, 1)) (par' (c, 1)) := by
      obtain ⟨h1, k, hk⟩ := hs
      rw [h1, ← ((placedLink e z K).periodic _).sub_int_mul_eq k, ← hk, sub_sub_cancel]
    rw [hheight, hheight] at h0
    exact hm.not_sameParam c ((placedLink e z L).injective h0)
  have h1 : ∀ d : Fin 17 × ZMod 4, side (d.1, d.2 + 2) = side d ∧ par' (d.1, d.2 + 2) = par' d := by
    intro d
    have hs : side (d.1, d.2 + 2) = side d := by simp only [side, hopp d]
    refine ⟨hs, (hmono (side d)).injective ?_⟩
    rw [hρT, ← hopp d, ← hρT (d.1, d.2 + 2), hs]
  have h2 : ∀ c : Fin 17, D' (side (c, 0)) (par' (c, 0)) = D' (side (c, 1)) (par' (c, 1)) := by
    intro c
    rw [hpoint, hpoint]
    exact hm.apply_eq c
  have h3 : ∀ c : Fin 17, D.IsOver 0 (par (c, 1)) ↔ D'.IsOver (side (c, 1)) (par' (c, 1)) := by
    intro c
    rw [hD'.2 _ _ _ _ (h2 c).symm fun h => hne c h.symm, hheight, hheight]
    exact hD.2 _ _ _ _ (hm.apply_eq c).symm fun h => hm.not_sameParam c h.symm
  have h4 : ∀ c : Fin 17, 0 < planeDet (deriv (D 0) (par (c, 0))) (deriv (D 0) (par (c, 1))) ↔
      0 < planeDet (deriv (D' (side (c, 0))) (par' (c, 0)))
        (deriv (D' (side (c, 1))) (par' (c, 1))) := by
    intro c
    obtain ⟨a, ha, had⟩ := hderiv (c, 0)
    obtain ⟨b, hb, hbd⟩ := hderiv (c, 1)
    rw [had, hbd]
    have : planeDet (a • deriv (D 0) (par (c, 0))) (b • deriv (D 0) (par (c, 1))) =
        a * b * planeDet (deriv (D 0) (par (c, 0))) (deriv (D 0) (par (c, 1))) := by
      simp only [planeDet, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [this, mul_pos_iff_of_pos_left (mul_pos ha hb)]
  have h5 : BijOn (fun c : Fin 17 => D' (side (c, 0)) (par' (c, 0))) univ D'.crossings := by
    rw [hcr]
    exact hm.bijOn.congr fun c _ => (hpoint (c, 0)).symm
  -- a crossing met at a parameter between the two turns is that of a dart
  have hdart : ∀ k, ∀ s ∈ Ioo (Real.pi / 2) (3 * Real.pi / 2), D' k s ∈ D'.crossings →
      ∃ d, T d = ρ k s ∧ (T d < β ↔ k = 1) := by
    intro k s hs hcs
    have hk : (k = 1 ∧ ρ k s ∈ Ioo (α + 3 / 4 / v) (β - 3 / 4 / w)) ∨
        (k = 0 ∧ ρ k s ∈ Ioo (β + 3 / 4 / w) (α + 2 * Real.pi - 3 / 4 / v)) := by
      have hlt := hmono k hs.1
      have hlt' := hmono k hs.2
      fin_cases k
      · exact .inr ⟨rfl, by rw [← hρ0, ← hρ0']; exact ⟨hlt, hlt'⟩⟩
      · exact .inl ⟨rfl, by rw [← hρ1, ← hρ1']; exact ⟨hlt, hlt'⟩⟩
    rw [hcr, harcD k s (Ioo_subset_Icc_self hs)] at hcs
    obtain ⟨d, l, hl⟩ := exists_dart_of_mem_crossings hm hcs
    obtain ⟨l', hl'⟩ := hT d
    have hρα : α < ρ k s ∧ ρ k s < α + 2 * Real.pi := by
      rcases hk with ⟨-, h⟩ | ⟨-, h⟩ <;> constructor <;> linarith [h.1, h.2]
    have hTα : α < T d ∧ T d < α + 2 * Real.pi := by
      rcases hmem d with h | h <;> constructor <;> linarith [h.1, h.2]
    have hll : l = l' := by
      have h : ((l - l' : ℤ) : ℝ) * (2 * Real.pi) = ρ k s - T d := by
        push_cast
        linarith
      have h1 : ((l - l' : ℤ) : ℝ) < 1 := by
        by_contra! h1
        nlinarith
      have h2 : (-1 : ℝ) < ((l - l' : ℤ) : ℝ) := by
        by_contra! h2
        nlinarith
      have h1' : l - l' < 1 := by exact_mod_cast h1
      have h2' : -1 < l - l' := by exact_mod_cast h2
      omega
    have hTs : T d = ρ k s := by rw [hl', hl, hll]
    refine ⟨d, hTs, ?_⟩
    rw [hTs]
    rcases hk with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact iff_of_true (by linarith [h.2]) rfl
    · exact iff_of_false (by linarith [h.1]) (by decide)
  have hside : ∀ d k, (T d < β ↔ k = 1) → side d = k := by
    intro d k h
    by_cases hd : T d < β
    · rw [h.1 hd]
      exact if_pos hd
    · have hk : k ≠ 1 := fun hk => hd (h.2 hk)
      have : side d = 0 := if_neg hd
      omega
  have hsideT : ∀ d, (T d < β ↔ side d = 1) := by
    intro d
    by_cases hd : T d < β
    · exact iff_of_true hd (if_pos hd)
    · have : side d = 0 := if_neg hd
      exact iff_of_false hd (by rw [this]; decide)
  have h6 : ∀ d : Fin 17 × ZMod 4, knotOut d.1 d.2 = true → ∃ δ > 0,
      SameParam (side (bandArcs i d)) (side d) (par' (bandArcs i d)) (par' d + δ) ∧
        ∀ θ ∈ Ioo 0 δ, D' (side d) (par' d + θ) ∉ D'.crossings := by
    intro d hd
    obtain ⟨hsd, hrun⟩ := hnext d hd
    have hs : side (bandArcs i d) = side d := hside _ _ (hsd.symm.trans (hsideT d))
    have hρ' : ρ (side d) (par' (bandArcs i d)) = T (bandArcs i d) := by rw [← hs, hρT]
    rcases hrun with ⟨hlt, hno⟩ | ⟨-, hall⟩
    · have hpos : par' d < par' (bandArcs i d) := by
        rwa [← (hmono (side d)).lt_iff_lt, hρT, hρ']
      refine ⟨par' (bandArcs i d) - par' d, sub_pos.2 hpos, ⟨hs, 0, by simp⟩, fun θ hθ hc => ?_⟩
      have hθ2 : par' d + θ < par' (bandArcs i d) := by linarith [hθ.2]
      obtain ⟨d', hd', -⟩ := hdart (side d) (par' d + θ)
        ⟨by linarith [(hpar' d).1, hθ.1], by linarith [(hpar' (bandArcs i d)).2]⟩ hc
      refine hno d' ⟨?_, ?_⟩
      · rw [hd', ← hρT d]
        exact hmono _ (by linarith [hθ.1])
      · rw [hd', ← hρ']
        exact hmono _ hθ2
    · refine ⟨par' (bandArcs i d) + 2 * Real.pi - par' d, by
        linarith [(hpar' d).2, (hpar' (bandArcs i d)).1], ⟨hs, -1, by push_cast; ring⟩,
        fun θ hθ hc => ?_⟩
      by_cases h3 : par' d + θ < 3 * Real.pi / 2
      · obtain ⟨d', hd', hk⟩ := hdart (side d) (par' d + θ)
          ⟨by linarith [(hpar' d).1, hθ.1], h3⟩ hc
        have := (hall d' (hk.trans (hsideT d).symm)).1
        rw [hd', ← hρT d, (hmono (side d)).le_iff_le] at this
        linarith [hθ.1]
      · have hper : D' (side d) (par' d + θ) = D' (side d) (par' d + θ - 2 * Real.pi) :=
          ((D'.periodic (side d)).sub_eq _).symm
        rw [hper] at hc
        by_cases h5 : par' d + θ - 2 * Real.pi ≤ Real.pi / 2
        · obtain ⟨-, hw0, hw1⟩ := hturn (side d) (par' d + θ - 2 * Real.pi) ⟨by linarith, h5⟩
          rw [hcr, apply_eq_of_isProjectionOf_placedLink hD'] at hc
          exact notMem_crossings_of_window hW hD (hw0.trans hL.c_lt.le)
            (hw1.trans (by norm_num)) hc
        · obtain ⟨d', hd', hk⟩ := hdart (side d) (par' d + θ - 2 * Real.pi)
            ⟨by linarith, by linarith [(hpar' (bandArcs i d)).2, hθ.2]⟩ hc
          have := (hall d' (hk.trans (hsideT d).symm)).2
          rw [hd', ← hρ', (hmono (side d)).le_iff_le] at this
          linarith [hθ.2]
  have h7 : 0 = Nat.card {k // ∀ t, D' k t ∉ D'.crossings} := by
    have hin : ∀ d, D' (side d) (par' d) ∈ D'.crossings := fun d => by
      rw [hcr, hpoint]
      exact hm.mem_crossings d
    have : IsEmpty {k // ∀ t, D' k t ∉ D'.crossings} := by
      refine ⟨fun k => ?_⟩
      obtain ⟨k, hk⟩ := k
      fin_cases k
      · obtain ⟨d, hd⟩ := hhigh
        have : side d = 0 := if_neg hd.le.not_gt
        exact hk (par' d) (by simpa [this] using hin d)
      · obtain ⟨d, hd⟩ := hlow
        have : side d = 1 := if_pos hd
        exact hk (par' d) (by simpa [this] using hin d)
    exact Nat.card_of_isEmpty.symm
  exact ⟨K, D', side, par', hKW, hD', ⟨h1, fun c => ⟨h2 c, hne c⟩,
    fun c => (hm.oddOver_iff c).trans (h3 c), fun c => (hm.out_eq_iff c).trans (h4 c), h5, h6, h7⟩,
    hpoint, hderiv⟩

end FurtherNotions.HaydenSundberg

end
