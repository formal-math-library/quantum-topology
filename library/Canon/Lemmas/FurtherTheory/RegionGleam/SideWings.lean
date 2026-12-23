/-
The part of a model beside one graph is connected near the edge of the sheet.
-/
import Canon.Lemmas.FurtherTheory.RegionGleam.SideTransition
import Mathlib.Topology.Connected.PathConnected

/-!
# Wings

At an edge point of the sheet the points of the model off one of the two graphs form, near the
point, a connected set: they are joined to the other graph vertically and on it diagonally
backwards.  So a function of pushed points that is determined up to constants on this set has the
same value at the pushes of all line fields.

## Main results

* `FurtherTheory.RegionGleam.exists_joined_inModel`: the connectedness.
-/

noncomputable section

open Set Metric Filter Topology

namespace FurtherTheory.RegionGleam

open HandleCalculus HandleCalculus.LineField

/-- On the model the height is at most the depth below the sheet. -/
theorem InModel.abs_le {κ : Fin 3} {q : Fin 4 → ℝ} (h : InModel κ q) :
    |q 2| ≤ -sideFun κ (planeCoord q) := by
  obtain ⟨-, e | ⟨rfl, h01, e⟩⟩ := h
  · exact (show |q 2| = -sideFun κ (planeCoord q) from e).le
  · have e' : |q 2| ≤ -2 * q 0 := e
    have h0 : q 0 ≤ 0 := by linarith [abs_nonneg (q 2)]
    have : sideFun 2 (planeCoord q) = 2 * q 0 := by
      simp [sideFun, planeCoord, ← (show q 0 = q 1 from h01), min_eq_right h0]
    linarith

/-- A point of a graph has a nonzero side coordinate of the other sign off the sheet. -/
theorem sideCoord_graphPoint_ne {κ : Fin 3} {σ : ℝ} (hσ : σ ≠ 0) {u : ℂ} (hu : sideFun κ u < 0) :
    sideCoord κ σ (graphPoint κ (-σ) u) ≠ 0 := fun e => by
  have h : -σ * sideFun κ u = σ * sideFun κ u := (sideCoord_eq_zero_iff.1 e).1
  have : σ * sideFun κ u = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  exacts [hσ h, hu.ne h]

/-- **Wings are connected.**  Near an edge point `u₀` of the sheet any two points of the model off
the graph of sign `σ` are joined there within the given neighbourhood. -/
theorem exists_joined_inModel {κ : Fin 3} {σ : ℝ} (hσ : |σ| = 1) {u₀ : ℂ}
    (hu₀ : sideFun κ u₀ = 0) (hn : u₀ ∉ sheetCore κ) {U : Set (Fin 4 → ℝ)}
    (hU : U ∈ 𝓝 (sheetPoint u₀)) :
    ∃ V ∈ 𝓝 (sheetPoint u₀), ∀ q ∈ V, ∀ q' ∈ V, InModel κ q → sideCoord κ σ q ≠ 0 →
      InModel κ q' → sideCoord κ σ q' ≠ 0 →
        JoinedIn {x | x ∈ U ∧ InModel κ x ∧ sideCoord κ σ x ≠ 0} q q' := by
  have hσ2 : σ * σ = 1 := by nlinarith [abs_mul_abs_self σ, hσ]
  have hσ0 : σ ≠ 0 := fun e => by simp [e] at hσ
  obtain ⟨R, hR, hRU⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨r, hr, hrφ⟩ := Metric.eventually_nhds_iff.1
    ((continuous_sideFun κ).abs.continuousAt.eventually_lt_const
      (show |sideFun κ u₀| < R by simpa [hu₀] using hR))
  set ρ := min r R
  have hρ : 0 < ρ := lt_min hr hR
  set S := {x : Fin 4 → ℝ | x ∈ U ∧ InModel κ x ∧ sideCoord κ σ x ≠ 0}
  have hmemU : ∀ x : Fin 4 → ℝ, InModel κ x → planeCoord x ∈ ball u₀ ρ → x ∈ U := fun x hx hu => by
    rw [mem_ball_iff_norm] at hu
    have h0 := (Complex.abs_re_le_norm (planeCoord x - u₀)).trans_lt hu
    have h1 := (Complex.abs_im_le_norm (planeCoord x - u₀)).trans_lt hu
    have h2 : |x 2| < R := hx.abs_le.trans_lt <| (neg_le_abs _).trans_lt <| hrφ <| by
      rw [dist_eq_norm]; exact hu.trans_le (min_le_left _ _)
    refine hRU (mem_ball_iff_norm.2 ((pi_norm_lt_iff hR).2 fun i => ?_))
    fin_cases i
    · simpa [sheetPoint, planeCoord] using h0.trans_le (min_le_right r R)
    · simpa [sheetPoint, planeCoord] using h1.trans_le (min_le_right r R)
    · simpa [sheetPoint] using h2
    · simpa [sheetPoint, hx.1] using hR
  set t := ρ / 3
  have ht : 0 < t := by positivity
  set u₁ := u₀ - (⟨t, t⟩ : ℂ)
  have hu₁ : u₁ ∈ ball u₀ ρ := by
    rw [mem_ball_iff_norm, sub_sub_cancel_left, norm_neg]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    simp [abs_of_pos ht, t]; linarith
  suffices h : ∀ q, planeCoord q ∈ ball u₀ (ρ / 6) → InModel κ q → sideCoord κ σ q ≠ 0 →
      JoinedIn S q (graphPoint κ (-σ) u₁) from
    ⟨planeCoord ⁻¹' ball u₀ (ρ / 6), continuous_planeCoord.continuousAt.preimage_mem_nhds
      (by rw [planeCoord_sheetPoint]; exact ball_mem_nhds _ (by positivity)),
      fun q hq q' hq' h1 h2 h3 h4 => (h q hq h1 h2).trans (h q' hq' h3 h4).symm⟩
  intro q hq hm hne
  set u := planeCoord q
  have huρ : u ∈ ball u₀ ρ := ball_subset_ball (by linarith) hq
  have hφ : sideFun κ u < 0 := (sideFun_nonpos κ u).lt_of_ne fun e => hne <| by
    obtain ⟨h2, h3, -⟩ := hm.inSheet e
    exact sideCoord_eq_zero_iff.2 ⟨by rw [h2, show sideFun κ (planeCoord q) = 0 from e]; simp, h3⟩
  -- vertically to the other graph
  let c : ℝ → Fin 4 → ℝ := fun τ => ![q 0, q 1, (1 - τ) * q 2 + τ * (-σ * sideFun κ u), 0]
  have hc : Continuous c := continuous_pi fun i => by fin_cases i <;> simp [c] <;> fun_prop
  have hc0 : c 0 = q := by ext i; fin_cases i <;> simp [c, hm.1]
  have hc1 : c 1 = graphPoint κ (-σ) u := by
    ext i; fin_cases i <;> simp [c, graphPoint, u, planeCoord]
  have hlow : sideFun κ u < σ * q 2 := by
    have h1 : -|q 2| ≤ σ * q 2 := by
      have := neg_abs_le (σ * q 2); rwa [abs_mul, hσ, one_mul] at this
    refine (show sideFun κ u ≤ σ * q 2 by linarith [hm.abs_le]).lt_of_ne fun e => hne ?_
    refine sideCoord_eq_zero_iff.2 ⟨?_, hm.1⟩
    rw [show sideFun κ (planeCoord q) = σ * q 2 from e, ← mul_assoc, hσ2, one_mul]
  have hvert : ∀ τ ∈ Icc (0 : ℝ) 1, c τ ∈ S := by
    rintro τ ⟨h0, h1⟩
    have hmodel : InModel κ (c τ) := by
      refine ⟨rfl, ?_⟩
      rcases hm.2 with e | ⟨rfl, h01, e⟩
      · have e' : |q 2| = -sideFun κ u := e
        have hq2 : q 2 = -σ * sideFun κ u := by
          rcases abs_choice (q 2) with a | a <;>
            rcases abs_eq (zero_le_one (α := ℝ)) |>.1 hσ with rfl | rfl <;> linarith
        left
        show |(1 - τ) * q 2 + τ * (-σ * sideFun κ u)| = -sideFun κ u
        rw [← e', hq2]; ring_nf
      · refine Or.inr ⟨rfl, h01, ?_⟩
        have e' : |q 2| ≤ -2 * q 0 := e
        have hφ' : |(-σ * sideFun 2 u)| ≤ -2 * q 0 := by
          have : sideFun 2 u = 2 * q 0 := by
            have h0' : q 0 ≤ 0 := by linarith [abs_nonneg (q 2)]
            simp [u, sideFun, planeCoord, ← (show q 0 = q 1 from h01), min_eq_right h0']
          rw [abs_mul, abs_neg, hσ, one_mul, this, abs_of_nonpos (by linarith [abs_nonneg (q 2)])]
          linarith
        have h1' : 0 ≤ 1 - τ := by linarith
        show |(1 - τ) * q 2 + τ * (-σ * sideFun 2 u)| ≤ -2 * q 0
        calc _ ≤ |(1 - τ) * q 2| + |τ * (-σ * sideFun 2 u)| := abs_add_le _ _
          _ ≤ (1 - τ) * (-2 * q 0) + τ * (-2 * q 0) := by
            rw [abs_mul, abs_mul, abs_of_nonneg h1', abs_of_nonneg h0]
            gcongr
          _ = _ := by ring
    refine ⟨hmemU _ hmodel huρ, hmodel, fun e => ?_⟩
    have e2 : (1 - τ) * q 2 + τ * (-σ * sideFun κ u) = σ * sideFun κ u :=
      (sideCoord_eq_zero_iff.1 e).1
    have := congrArg (σ * ·) e2
    simp only [mul_add, mul_left_comm σ _ (q 2), mul_left_comm σ τ,
      mul_neg, hσ2, ← mul_assoc σ σ, one_mul, neg_mul] at this
    rcases eq_or_lt_of_le h1 with rfl | h1'
    · linarith
    · nlinarith
  -- along the other graph
  let d : ℝ → Fin 4 → ℝ := fun τ => graphPoint κ (-σ) ((1 - τ) • u + τ • u₁)
  have hd : Continuous d := (continuous_graphPoint κ (-σ)).comp (by fun_prop)
  have hgraph : ∀ τ ∈ Icc (0 : ℝ) 1, d τ ∈ S := by
    rintro τ ⟨h0, h1⟩
    set v := (1 - τ) • u + τ • u₁
    have hv : v ∈ ball u₀ ρ := convex_ball u₀ ρ huρ hu₁ (by linarith) h0 (by ring)
    have hmodel : InModel κ (d τ) :=
      ⟨rfl, spacePart_graphPoint_mem κ (by rw [abs_neg]; exact hσ) v⟩
    refine ⟨hmemU _ hmodel (show planeCoord (d τ) ∈ ball u₀ ρ from hv), hmodel,
      sideCoord_graphPoint_ne hσ0 ?_⟩
    have hq' := mem_ball_iff_norm.1 hq
    have k0 := abs_lt.1 ((Complex.abs_re_le_norm (u - u₀)).trans_lt hq')
    have htρ : t = ρ / 3 := rfl
    have k1 := abs_lt.1 ((Complex.abs_im_le_norm (u - u₀)).trans_lt hq')
    simp only [Complex.sub_re, Complex.sub_im] at k0 k1
    refine (sideFun_nonpos κ v).lt_of_ne fun e => hn ?_
    have hvre : v.re = (1 - τ) * u.re + τ * (u₀.re - t) := by simp [v, u₁]
    have hvim : v.im = (1 - τ) * u.im + τ * (u₀.im - t) := by simp [v, u₁]
    rcases (sideFun_eq_zero_iff κ v).1 e with e | ⟨e, h2⟩ | ⟨e, h2, h3⟩
    · exact Or.inl e
    · subst e
      exfalso
      have hu' : u.re < 0 := not_le.1 fun h' =>
        hφ.ne ((sideFun_eq_zero_iff _ _).2 (.inr (.inl ⟨rfl, h'⟩)))
      rcases eq_or_lt_of_le h1 with rfl | h1' <;> nlinarith
    · subst e
      exfalso
      have hu' : u.re < 0 ∨ u.im < 0 := by
        by_contra hcon
        push Not at hcon
        exact hφ.ne ((sideFun_eq_zero_iff _ _).2 (.inr (.inr ⟨rfl, hcon⟩)))
      rcases hu' with hu' | hu' <;> rcases eq_or_lt_of_le h1 with rfl | h1' <;> nlinarith
  refine (JoinedIn.ofLine (F := S) hc.continuousOn hc0 hc1 (image_subset_iff.2 hvert)).trans
    (JoinedIn.ofLine (F := S) hd.continuousOn ?_ ?_ (image_subset_iff.2 hgraph))
  · simp [d]
  · simp [d]

end FurtherTheory.RegionGleam

end
