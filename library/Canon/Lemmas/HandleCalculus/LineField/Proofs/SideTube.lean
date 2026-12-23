/-
The turning of side coordinates in two patches along a common sheet.
-/
import Canon.Lemmas.HandleCalculus.LineField.Proofs.SideTransition
import Canon.Lemmas.HandleCalculus.LineField.PuncturedTube

/-!
# Side tubes

Where a change of side patches carries a graph of the first onto a graph of the second, near a
convex compact part of the plane the turning of the second side coordinate along any path is that
of the first times the sign of the map of the sheet, up to the difference at the ends of one
function.  The sign is read off at one point of the core, where the side coordinates are the
normal ones.

## Main definitions

* `HandleCalculus.LineField.shearPoint`: the point with given plane and side coordinates.

## Main results

* `HandleCalculus.LineField.exists_sideTube`: the comparison of the turnings.
-/

noncomputable section

open Set Metric Filter Topology Geometry Geometry.SimplicialComplex
open scoped Real

namespace HandleCalculus.LineField

/-- The point over `p.1` with side coordinate `p.2` for the sign `σ`. -/
def shearPoint (κ : Fin 3) (σ : ℝ) (p : ℂ × ℂ) : Fin 4 → ℝ :=
  ![p.1.re, p.1.im, p.2.re + σ * sideFun κ p.1, p.2.im]

/-- The sheared coordinates give back the point. -/
theorem shearPoint_coords (κ : Fin 3) (σ : ℝ) (q : Fin 4 → ℝ) :
    shearPoint κ σ (planeCoord q, sideCoord κ σ q) = q := by
  ext i
  fin_cases i <;> simp [shearPoint, planeCoord, sideCoord]

/-- The side coordinate of a sheared point. -/
@[simp]
theorem sideCoord_shearPoint (κ : Fin 3) (σ : ℝ) (p : ℂ × ℂ) :
    sideCoord κ σ (shearPoint κ σ p) = p.2 :=
  Complex.ext (by simp [sideCoord, shearPoint, planeCoord]) rfl

/-- The plane point of a sheared point. -/
@[simp]
theorem planeCoord_shearPoint (κ : Fin 3) (σ : ℝ) (p : ℂ × ℂ) :
    planeCoord (shearPoint κ σ p) = p.1 := rfl

/-- Sheared points depend continuously on the coordinates. -/
theorem continuous_shearPoint (κ : Fin 3) (σ : ℝ) : Continuous (shearPoint κ σ) := by
  have h := (continuous_sideFun κ).comp (continuous_fst (X := ℂ) (Y := ℂ))
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [shearPoint] <;> fun_prop

/-- Over the core the side coordinates are the normal one. -/
theorem sideCoord_eq_normalCoord {κ : Fin 3} {q : Fin 4 → ℝ} (h : planeCoord q ∈ sheetCore κ)
    (σ : ℝ) : sideCoord κ σ q = normalCoord q := by
  rw [sideCoord, sideFun_eq_zero_of_mem_sheetCore h]
  simp [normalCoord]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {W : SimplicialComplex ℝ E} {ω : W.Orientation 4} {X : Set E}
  {g g' : (Fin 4 → ℝ) → E} {κ κ' : Fin 3} {O O' : Set E}

/-- **The turning of side coordinates.**  If on the open set `U` the second side coordinate
vanishes only with the first, then over a convex compact part of the plane it turns, along every
path near the graph, as often as the first times the sign of the map `a` of the sheet, up to the
difference of one function at the ends. -/
theorem exists_sideTube (h : IsSidePatch ω X g κ O) (h' : IsSidePatch ω X g' κ' O') {σ τ : ℝ}
    {U : Set (Fin 4 → ℝ)} (hU : IsOpen U) (hUs : U ⊆ overlap g O O')
    (hzero : ∀ q ∈ U, sideCoord κ' τ (sideTransition g g' q) = 0 → sideCoord κ σ q = 0)
    {K : Set ℂ} (hK : IsCompact K) (hKc : Convex ℝ K) (hKU : ∀ u ∈ K, graphPoint κ σ u ∈ U)
    {u₀ : ℂ} (hu₀ : u₀ ∈ interior K) (hcore : u₀ ∈ sheetCore κ) (a : ℂ →ᵃ[ℝ] ℂ)
    (ha : LinearMap.det a.linear ≠ 0) (hcore' : a u₀ ∈ sheetCore κ')
    (hplane : ∀ᶠ u in 𝓝 u₀, sideTransition g g' (sheetPoint u) = sheetPoint (a u)) :
    ∃ r > 0, ∃ Λ : (Fin 4 → ℝ) → ℝ,
      (∀ q, planeCoord q ∈ K → sideCoord κ σ q ∈ ball (0 : ℂ) r \ {0} →
        q ∈ U ∧ sideCoord κ' τ (sideTransition g g' q) ≠ 0) ∧
      ∀ γ : unitInterval → Fin 4 → ℝ, Continuous γ →
        (∀ t, planeCoord (γ t) ∈ K ∧ sideCoord κ σ (γ t) ∈ ball (0 : ℂ) r \ {0}) →
          (Complex.logChange fun t => sideCoord κ' τ (sideTransition g g' (γ t))).im =
            (if 0 < LinearMap.det a.linear then 1 else -1 : ℝ) *
              (Complex.logChange fun t => sideCoord κ σ (γ t)).im + (Λ (γ 1) - Λ (γ 0)) := by
  set H := sideTransition g g'
  have hS := continuous_shearPoint κ σ
  have hS0 : ∀ u, shearPoint κ σ (u, 0) = graphPoint κ σ u := fun u => by
    simp [shearPoint, graphPoint]
  obtain ⟨Y, Z, -, hZ, hKY, hZ0, hYZ⟩ := generalized_tube_lemma hK
    (isCompact_singleton (x := (0 : ℂ))) (hU.preimage hS) (by
      rintro ⟨u, w⟩ ⟨hu, rfl : w = 0⟩
      show shearPoint κ σ (u, 0) ∈ U
      exact hS0 u ▸ hKU u hu)
  obtain ⟨r, hr, hrZ⟩ := Metric.isOpen_iff.1 hZ 0 (hZ0 rfl)
  let T : Set (ℂ × ℂ) := K ×ˢ (ball 0 r \ {0})
  have hTU : MapsTo (shearPoint κ σ) T U := fun p hp => hYZ ⟨hKY hp.1, hrZ hp.2.1⟩
  let F : ℂ × ℂ → ℂ := fun p => sideCoord κ' τ (H (shearPoint κ σ p))
  have hF0 : ∀ p ∈ T, F p ≠ 0 := fun p hp e =>
    hp.2.2 (sideCoord_shearPoint κ σ p ▸ hzero _ (hTU hp) e)
  obtain ⟨m, l, hl, hlF⟩ := Complex.exists_zpow_mul_exp hKc hr (F := F)
    ((continuous_sideCoord κ' τ).comp_continuousOn ((h.continuousOn_transition h').comp
      hS.continuousOn fun p hp => hUs (hTU hp))) hF0
  -- the exponent, at a point of the core
  have hm : (m : ℂ) = if 0 < LinearMap.det a.linear then 1 else -1 := by
    have hu₀U : sheetPoint u₀ ∈ U := by
      rw [← IsSidePatch.graphPoint_eq_sheetPoint (sideFun_eq_zero_of_mem_sheetCore hcore) σ]
      exact hKU _ (interior_subset hu₀)
    have hH0 : H (sheetPoint u₀) = sheetPoint (a u₀) := hplane.self_of_nhds
    obtain ⟨U₀, hU₀sub, hU₀, hu₀₀⟩ := _root_.mem_nhds_iff.1
      (((hU.eventually_mem hu₀U).and (((continuous_planeCoord.tendsto' _ u₀
        (planeCoord_sheetPoint u₀)).eventually (hplane.and
          ((isOpen_sheetCore κ).eventually_mem hcore))).and
            (h.eventually_comp h' (hUs hu₀U) (p := fun x => planeCoord x ∈ sheetCore κ')
              (((isOpen_sheetCore κ').preimage continuous_planeCoord).eventually_mem
                (show planeCoord (H (sheetPoint u₀)) ∈ _ by simpa [hH0] using hcore'))))))
    obtain ⟨ρ, hρ, hρU⟩ := Metric.mem_nhds_iff.1 (inter_mem (mem_interior_iff_mem_nhds.1 hu₀)
      (continuous_sheetPoint.continuousAt.preimage_mem_nhds (hU₀.mem_nhds hu₀₀)))
    set P := closedBall u₀ (ρ / 2)
    have hPb : P ⊆ ball u₀ ρ := closedBall_subset_ball (half_lt_self hρ)
    have hsym : ∀ p : ℂ × ℂ, sheetCoord.symm p = ![p.1.re, p.1.im, p.2.re, p.2.im] :=
      fun _ => rfl
    obtain ⟨r', hr', l', hl', htr⟩ := exists_normalCoord_transition h.isPositive h'.isPositive hU₀
      (fun q hq => mem_cube_of_mem_overlap (hUs (hU₀sub hq).1))
      (fun q hq => h'.inter_subset_image ⟨(hUs (hU₀sub hq).1).2.2,
        h.image_subset (mem_image_of_mem g (mem_cube_of_mem_overlap (hUs (hU₀sub hq).1)))⟩)
      a ha (fun q hq hn => by
        have e : q = sheetPoint (planeCoord q) := by
          have h2 : q 2 = 0 := congrArg Complex.re hn
          have h3 : q 3 = 0 := congrArg Complex.im hn
          ext i; fin_cases i <;> simp [sheetPoint, planeCoord, h2, h3]
        show sheetCoord (H q) = (a (planeCoord q), 0)
        rw [e, (hU₀sub hq).2.1.1, planeCoord_sheetPoint]
        exact Prod.ext rfl (Complex.ext rfl rfl))
      (isCompact_closedBall u₀ (ρ / 2)) (convex_closedBall u₀ (ρ / 2))
      ⟨u₀, ball_subset_interior_closedBall (mem_ball_self (half_pos hρ))⟩
      fun u hu => by rw [hsym]; exact (hρU (hPb hu)).2
    set s := min r r' / 2
    have hs : 0 < s := half_pos (lt_min hr hr')
    have hsr : s < r ∧ s < r' := lt_min_iff.1 (half_lt_self (lt_min hr hr'))
    let c : unitInterval → ℂ := fun t => (s : ℂ) * Complex.exp (2 * π * Complex.I * t)
    have hc : Continuous c := by fun_prop
    have hc0 : ∀ t, c t ≠ 0 := fun t =>
      mul_ne_zero (Complex.ofReal_ne_zero.2 hs.ne') (Complex.exp_ne_zero _)
    have hcn : ∀ t, ‖c t‖ = s := fun t => by
      simp [c, Complex.norm_exp, abs_of_pos hs]
    have hmemT : ∀ t, (u₀, c t) ∈ T := fun t => ⟨interior_subset hu₀,
      by rw [mem_ball_zero_iff, hcn]; exact hsr.1, hc0 t⟩
    have hmemP : ∀ t, (u₀, c t) ∈ P ×ˢ (ball (0 : ℂ) r' \ {0}) := fun t =>
      ⟨mem_closedBall_self (half_pos hρ).le,
        by rw [mem_ball_zero_iff, hcn]; exact hsr.2, hc0 t⟩
    have e1 := Complex.logChange_zpow_mul_exp (S := T) (fun p hp => hp.2.2) hl hlF
      (γ := fun t => (u₀, c t)) (continuous_const.prodMk hc) hmemT
    have e2 := Complex.logChange_zpow_mul_exp (S := P ×ˢ (ball (0 : ℂ) r' \ {0}))
      (fun p hp => hp.2.2) hl' (F := fun p => normalCoord (H (sheetCoord.symm p)))
      (fun p hp => (htr p hp).2) (γ := fun t => (u₀, c t)) (continuous_const.prodMk hc) hmemP
    have hsame : (fun t => F (u₀, c t)) =
        fun t => normalCoord (H (sheetCoord.symm (u₀, c t))) := funext fun t => by
      have he : shearPoint κ σ (u₀, c t) = sheetCoord.symm (u₀, c t) := by
        rw [hsym, shearPoint, sideFun_eq_zero_of_mem_sheetCore hcore]; simp
      show sideCoord κ' τ (H (shearPoint κ σ (u₀, c t))) = _
      rw [he, sideCoord_eq_normalCoord]
      exact (hU₀sub (htr _ (hmemP t)).1).2.2
    have hone : Complex.logChange c = 2 * π * Complex.I := by
      rw [Complex.logChange_const_mul (Complex.ofReal_ne_zero.2 hs.ne') (by fun_prop)
        fun t => Complex.exp_ne_zero _, Complex.logChange_exp_two_pi]
    have hloop : c 1 = c 0 := by simp [c, Complex.exp_two_pi_mul_I]
    rw [hsame, e2, hone, hloop, sub_self, add_zero, sub_self, add_zero] at e1
    have := mul_right_cancel₀ Complex.two_pi_I_ne_zero e1
    rw [← this]
    split_ifs <;> simp
  -- the comparison
  refine ⟨r, hr, fun q => (l (planeCoord q, sideCoord κ σ q)).im, fun q hq1 hq2 => ?_,
    fun γ hγ hmem => ?_⟩
  · have := hF0 _ (show (planeCoord q, sideCoord κ σ q) ∈ T from ⟨hq1, hq2⟩)
    exact ⟨shearPoint_coords κ σ q ▸ hTU ⟨hq1, hq2⟩, by simpa [F, shearPoint_coords] using this⟩
  · have e := Complex.logChange_zpow_mul_exp (S := T) (fun p hp => hp.2.2) hl hlF
      (γ := fun t => (planeCoord (γ t), sideCoord κ σ (γ t)))
      ((continuous_planeCoord.comp hγ).prodMk ((continuous_sideCoord κ σ).comp hγ)) hmem
    simp only [F, shearPoint_coords] at e
    rw [e, Complex.add_im, Complex.sub_im, hm]
    split_ifs <;> simp

end HandleCalculus.LineField

end
