/-
A sheet is turned to an angle of the level on the cylinder of a handle, its rim kept off the band.
-/
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.FilledChildren
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.StraightCap
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.EndTurn

/-!
# Turning a sheet to an angle of the level

A sheet is minus one on the annulus to which a handle is attached, but for a narrow band about the
filled suture, where it climbs with the suture function.  Then it is turned, without a change of its
rim off the band, until near the annulus it is a straight angle of the scaled level.

## Main results

* `FurtherTheorems.ZeroSurgery.exists_straightTurn`
-/

noncomputable section

open Set Filter Function Topology Metric Canon Canon.Sutured
open scoped Manifold ContDiff Real

namespace FurtherTheorems.ZeroSurgery

/-- Two continuous angles of one function on a connected set differ by a constant. -/
private theorem sub_eq_sub_of_circleExp_eq {s : Set ℝ} (hs : IsPreconnected s) {f g : ℝ → ℝ}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s)
    (h : ∀ t ∈ s, Circle.exp (f t) = Circle.exp (g t)) {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) :
    f a - g a = f b - g b := by
  have hF : ContinuousOn (fun t => f t - g t) s := hf.sub hg
  have key : ∀ x ∈ s, ∀ y ∈ s, ¬ f x - g x < f y - g y := by
    intro x hx y hy hlt
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (h x hx)
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (h y hy)
    have hlt' : (m : ℝ) * (2 * π) < n * (2 * π) := by linarith
    have hmn : m < n := by exact_mod_cast lt_of_mul_lt_mul_right hlt' Real.two_pi_pos.le
    have hmn' : (m : ℝ) + 1 ≤ n := by exact_mod_cast hmn
    have hle := mul_le_mul_of_nonneg_right hmn' Real.two_pi_pos.le
    have hv : (m : ℝ) * (2 * π) + π ∈ Icc (f x - g x) (f y - g y) :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    obtain ⟨t, ht, htv⟩ := hs.intermediate_value hx hy hF hv
    change f t - g t = _ at htv
    obtain ⟨j, hj⟩ := Circle.exp_eq_exp.1 (h t ht)
    have h2 : (2 : ℝ) * j = 2 * m + 1 := mul_right_cancel₀ Real.pi_ne_zero (by linarith)
    have h3 : 2 * j = 2 * m + 1 := by exact_mod_cast h2
    omega
  exact le_antisymm (not_lt.1 (key b hb a ha)) (not_lt.1 (key a ha b hb))

variable {N M : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {ι : N → M} {P : Piece N} {φ : N → ℂ} {x : N} {e : ℂ × ℝ → M}
  {E : OpenPartialHomeomorph (ℂ × ℝ) N}

/-- The points of the cylinder with small suture function are joined to the suture in the band. -/
private theorem mem_band (hE : IsCollarChart ι P x e E) (hx : x ∈ P.filled) {η r : ℝ}
    (hη : η ∈ Ioc (0 : ℝ) 1)
    (hSt : ∀ w ∈ sphere (0 : ℂ) 1, ∀ t ∈ Icc (-η) η, 0 < fderiv ℝ (P.sign ∘ E) (w, t) (0, 1))
    {w : ℂ} (hw : ‖w‖ = 1) {t : ℝ} (ht : t ∈ Icc (-η) η) (hr : |P.sign (E (w, t))| ≤ r) :
    E (w, t) ∈ connectedComponentIn {z ∈ P.edge | |P.sign z| ≤ r} x := by
  have hsrc {t : ℝ} (ht : t ∈ Icc (-η) η) : (w, t) ∈ E.source :=
    hE.mem_source_of_norm_eq_one hw ⟨by linarith [ht.1, hη.2], by linarith [ht.2, hη.2]⟩
  have h0 : (0 : ℝ) ∈ Icc (-η) η := ⟨by linarith [hη.1], hη.1.le⟩
  have hsign0 : P.sign (E (w, 0)) = 0 := (hE.sign _ (hsrc h0) hw).2.2 rfl
  have hsub : uIcc 0 t ⊆ Icc (-η) η := uIcc_subset_Icc h0 ht
  have hcE : ContinuousOn (fun s : ℝ => E (w, s)) (Icc (-η) η) :=
    E.continuousOn.comp (Continuous.prodMk_right w).continuousOn fun s hs => hsrc hs
  have hmono : StrictMonoOn (fun s : ℝ => P.sign (E (w, s))) (Icc (-η) η) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (P.continuous_sign.comp_continuousOn hcE) fun s hs => ?_
    have hs' := interior_subset hs
    have hd : DifferentiableAt ℝ (P.sign ∘ E) (w, s) :=
      (contMDiffAt_iff_contDiffAt.1 ((P.contMDiff_sign _).comp (w, s)
        (hE.contMDiffOn.contMDiffAt (E.open_source.mem_nhds (hsrc hs'))))).differentiableAt
          (by simp)
    have hl : HasDerivAt (fun s : ℝ => P.sign (E (w, s)))
        (fderiv ℝ (P.sign ∘ E) (w, s) (0, 1)) s :=
      hd.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_const s w).prodMk (hasDerivAt_id' s))
    rw [hl.deriv]
    exact hSt w (mem_sphere_zero_iff_norm.2 hw) s hs'
  have hJ : (fun s : ℝ => E (w, s)) '' uIcc 0 t ⊆ {z ∈ P.edge | |P.sign z| ≤ r} := by
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨(hE.mem_edge _ (hsrc (hsub hs))).2 hw, le_trans ?_ hr⟩
    have := abs_sub_left_of_mem_uIcc ((hmono.monotoneOn.mono hsub).image_uIcc_subset
      (mem_image_of_mem _ hs))
    simpa [hsign0] using this
  have hfill : E (w, 0) ∈ connectedComponentIn P.filled x :=
    hE.circle ▸ mem_image_of_mem E ⟨mem_sphere_zero_iff_norm.2 hw, rfl⟩
  have hxf : E (w, 0) ∈ connectedComponentIn {z ∈ P.edge | |P.sign z| ≤ r} x :=
    isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hx)
      (fun y hy => by
        obtain ⟨hye, hys⟩ := P.filled_subset (connectedComponentIn_subset _ _ hy)
        exact ⟨hye, by rw [hys, abs_zero]; exact (abs_nonneg _).trans hr⟩) hfill
  rw [connectedComponentIn_eq hxf]
  exact (isPreconnected_uIcc.image _ (hcE.mono hsub)).subset_connectedComponentIn
    ⟨0, left_mem_uIcc, rfl⟩ hJ ⟨t, right_mem_uIcc, rfl⟩

variable [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N]

/-- A sheet that climbs with the suture function in a narrow band about a filled suture, and is
minus one on the cylinder of a handle off the band, is turned in the band to a straight angle of the
scaled level.  If there are levels then the angle ends at odd multiples of `π`. -/
private theorem exists_bandTurn (hE : IsCollarChart ι P x e E) (hx : x ∈ P.filled)
    (hφ : P.IsSheet φ) {η r : ℝ} (hη : η ∈ Ioc (0 : ℝ) 1)
    (hSt : ∀ w ∈ sphere (0 : ℂ) 1, ∀ t ∈ Icc (-η) η, 0 < fderiv ℝ (P.sign ∘ E) (w, t) (0, 1))
    (hr : r ∈ Ioc (0 : ℝ) 1)
    (hrη : ∀ w ∈ sphere (0 : ℂ) 1, r < |P.sign (E (w, η))| ∧ r < |P.sign (E (w, -η))|)
    {θ : ℝ → ℝ} {k : ℕ} (hmono : MonotoneOn θ (Icc (-r) r)) (hcont : ContinuousOn θ (Icc (-r) r))
    (hθl : θ (-r) = π) (hθr : θ r = π + 2 * π * k)
    (heq : ∀ y ∈ connectedComponentIn {z ∈ P.edge | |P.sign z| ≤ r} x,
      φ y = Circle.exp (θ (P.sign y)))
    (hout : ∀ w : ℂ, ‖w‖ = 1 → ∀ t ∈ Icc (-1 : ℝ) 1,
      E (w, t) ∉ connectedComponentIn {z ∈ P.edge | |P.sign z| ≤ r} x → φ (E (w, t)) = -1)
    {l₁ : ℝ} (hl₁ : 0 < l₁) :
    ∃ l ∈ Ioc 0 l₁, ∃ (θ₂ : ℝ → ℝ) (D : N → ℝ) (ρ : ℝ), 0 < ρ ∧ IsStraightAngle θ₂ ∧
      θ₂ (-(1 / 2)) ∈ Ioo 0 (2 * π) ∧ θ₂ (1 / 2) - 2 * π * k ∈ Ioo 0 (2 * π) ∧
      (k ≠ 0 → θ₂ (-(1 / 2)) = π ∧ θ₂ (1 / 2) = π + 2 * π * k) ∧ Continuous D ∧
      P.IsMovedSheet φ P (fun y => φ y * (Circle.exp (D y) : ℂ)) ∧
      P.IsMovedSheet (fun y => φ y * (Circle.exp (D y) : ℂ)) P φ ∧
      (∀ p ∈ E.source, 1 ≤ ‖p.1‖ → ‖p.1‖ ^ 2 ≤ 1 + ρ → |p.2| ≤ l →
        φ (E p) * (Circle.exp (D (E p)) : ℂ) = Circle.exp (θ₂ (p.2 / l))) ∧
      (∀ y ∈ P.edge, y ∉ connectedComponentIn {z ∈ P.edge | |P.sign z| ≤ r} x → D =ᶠ[𝓝 y] 0) ∧
      (∀ y ∈ connectedComponentIn {z ∈ P.edge | |P.sign z| ≤ r} x,
        φ y * (Circle.exp (D y) : ℂ) = 1 → y ∈ E '' (sphere 0 1 ×ˢ Ioo (-(l / 2)) (l / 2))) ∧
      E '' (sphere 0 1 ×ˢ Icc (-(2 * l)) (2 * l)) ⊆
        connectedComponentIn {z ∈ P.edge | |P.sign z| ≤ r} x := by
  set C := connectedComponentIn {z ∈ P.edge | |P.sign z| ≤ r} x
  have hπ := Real.pi_pos
  have hexpπ (n : ℕ) : Circle.exp (π + 2 * π * n) = Circle.exp π :=
    Circle.exp_eq_exp.2 ⟨n, by push_cast; ring⟩
  have hπI : π ∈ Ioo 0 (2 * π) := ⟨hπ, by linarith⟩
  have hexp1 : (Circle.exp π : ℂ) = -1 := by rw [Circle.coe_exp, Complex.exp_pi_mul_I]
  obtain ⟨θf, hθf, lam₀, hlam₀, hturn⟩ := hE.exists_levelTurn hx hφ hη hSt hr hrη hmono hcont
    (hθl ▸ exp_ne_one_of_mem_Ioo hπI) (hθr ▸ hexpπ k ▸ exp_ne_one_of_mem_Ioo hπI) heq
  set l := min l₁ (min lam₀ (1 / 2))
  have hl : 0 < l := lt_min hl₁ (lt_min hlam₀ (by norm_num))
  have hl1 : l ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨D₁, K, ρ₁, hρ₁, hD₁, hD₁0, hK, hKE, hDK, hsheet, hst, hKC, hBC, hCE, hCB⟩ :=
    hturn l ⟨hl, (min_le_right _ _).trans (min_le_left _ _)⟩
  set φ₁ : N → ℂ := fun y => φ y * (Circle.exp (D₁ (1, y)) : ℂ)
  have hφ₁ : P.IsSheet φ₁ := hsheet 1 (by norm_num)
  have hηI {t : ℝ} (ht : t ∈ Icc (-η) η) : t ∈ Icc (-1 : ℝ) 1 :=
    ⟨by linarith [ht.1, hη.2], by linarith [ht.2, hη.2]⟩
  have hsrc {w : ℂ} (hw : ‖w‖ = 1) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : (w, t) ∈ E.source :=
    hE.mem_source_of_norm_eq_one hw ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hedge {w : ℂ} (hw : ‖w‖ = 1) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : E (w, t) ∈ P.edge :=
    (hE.mem_edge _ (hsrc hw ht)).2 hw
  have hD₁C {y : N} (hy : y ∈ P.edge) (hyC : y ∉ C) : D₁ (1, y) = 0 :=
    hDK 1 y fun h => hyC (hKC y h hy)
  have hne₁ {w : ℂ} (hw : ‖w‖ = 1) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) (hlt : l / 2 ≤ |t|) :
      φ₁ (E (w, t)) ≠ 1 := fun h => by
    by_cases hC : E (w, t) ∈ C
    · obtain ⟨p, ⟨hp₁, hp₂⟩, hp⟩ := hCB _ hC h
      have hps : p ∈ E.source := hE.mem_source_of_norm_eq_one (mem_sphere_zero_iff_norm.1 hp₁)
        ⟨by linarith [hp₂.1], by linarith [hp₂.2]⟩
      have := E.injOn hps (hsrc hw ht) hp
      rw [this] at hp₂
      exact (abs_lt.2 hp₂).not_ge hlt
    · simp only [φ₁, hD₁C (hedge hw ht) hC, hout w hw t ht hC, Circle.exp_zero, Circle.coe_one,
        mul_one] at h
      norm_num at h
  -- a lift along one line of the cylinder
  have h1 : ‖(1 : ℂ)‖ = 1 := norm_one
  have h1s : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
  set g : ℝ → ℝ := fun t => θ (max (-r) (min r (P.sign (E (1, t))))) + D₁ (1, E (1, t))
  have hcE : ContinuousOn (fun t : ℝ => E (1, t)) (Icc (-η) η) :=
    E.continuousOn.comp (Continuous.prodMk_right (1 : ℂ)).continuousOn fun t ht => hsrc h1 (hηI ht)
  have hg : ContinuousOn g (Icc (-η) η) := by
    refine (hcont.comp (continuousOn_const.sup (continuousOn_const.inf
      (P.continuous_sign.comp_continuousOn hcE))) fun t _ => ⟨le_max_left _ _, max_le ?_ ?_⟩).add
        (hD₁.continuous.comp_continuousOn (continuousOn_const.prodMk hcE))
    · linarith [hr.1]
    · exact min_le_left _ _
  have hgφ (t : ℝ) (ht : t ∈ Icc (-η) η) : (Circle.exp (g t) : ℂ) = φ₁ (E (1, t)) := by
    simp only [g, φ₁, Circle.exp_add, Circle.coe_mul]
    congr 1
    by_cases hS : |P.sign (E (1, t))| ≤ r
    · rw [heq _ (mem_band hE hx hη hSt h1 ht hS), min_eq_right (abs_le.1 hS).2,
        max_eq_right (abs_le.1 hS).1]
    · rw [hout 1 h1 t (hηI ht) fun h => hS (connectedComponentIn_subset _ _ h).2, ← hexp1]
      obtain h | h := lt_abs.1 (not_le.1 hS)
      · rw [min_eq_left h.le, max_eq_right (by linarith [hr.1]), hθr, hexpπ]
      · rw [min_eq_right (by linarith [hr.1]), max_eq_left (by linarith), hθl]
  have hηη : η ∈ Icc (-η) η := ⟨by linarith [hη.1], le_rfl⟩
  have hηη' : -η ∈ Icc (-η) η := ⟨le_rfl, by linarith [hη.1]⟩
  have hgr : g η = π + 2 * π * k := by
    have hS : r < P.sign (E (1, η)) := by
      rw [← abs_of_pos (((hE.sign _ (hsrc h1 (hηI hηη)) h1).1).2 hη.1)]
      exact (hrη 1 h1s).1
    simp only [g]
    rw [min_eq_left hS.le, max_eq_right (by linarith [hr.1]), hθr, hD₁C (hedge h1 (hηI hηη))
      fun h => (connectedComponentIn_subset _ _ h).2.not_gt ((le_abs_self _).trans_lt' hS),
        add_zero]
  have hgl : g (-η) = π := by
    have hS : P.sign (E (1, -η)) < -r := by
      refine lt_neg.1 ((lt_abs.1 (hrη 1 h1s).2).resolve_left fun h => ?_)
      linarith [((hE.sign _ (hsrc h1 (hηI hηη')) h1).1).1 (hr.1.trans h), hη.1]
    simp only [g]
    rw [min_eq_right (by linarith [hr.1]), max_eq_left hS.le, hθl, hD₁C (hedge h1 (hηI hηη'))
      fun h => (connectedComponentIn_subset _ _ h).2.not_gt
        ((neg_le_abs _).trans_lt' (by linarith)), add_zero]
  have hlη : 2 * l < η := not_le.1 fun h => (connectedComponentIn_subset _ _
    (hBC ⟨(1, η), ⟨h1s, by linarith [hη.1], h⟩, rfl⟩)).2.not_gt (hrη 1 h1s).1
  have hsub : Icc (-(2 * l)) (2 * l) ⊆ Icc (-η) η := Icc_subset_Icc (by linarith) hlη.le
  have h0I : (0 : ℝ) ∈ Icc (-(2 * l)) (2 * l) := ⟨by linarith, by linarith⟩
  have hexp (t : ℝ) (ht : t ∈ Icc (-(2 * l)) (2 * l)) :
      Circle.exp (g t) = Circle.exp (θf (t / l)) :=
    Subtype.ext <| (hgφ t (hsub ht)).trans <|
      hst (1, t) (hsrc h1 (hηI (hsub ht))) h1.ge (by simp [hρ₁.le]) (abs_le.2 ht)
  have hshift (t : ℝ) (ht : t ∈ Icc (-(2 * l)) (2 * l)) :
      g t - θf (t / l) = g 0 - θf (0 / l) :=
    sub_eq_sub_of_circleExp_eq (f := g) (g := fun t => θf (t / l)) isPreconnected_Icc (hg.mono hsub)
      (hθf.contDiff.continuous.comp (continuous_id.div_const l)).continuousOn hexp ht h0I
  have hc := hexp 0 h0I
  rw [zero_div] at hshift hc
  set c := g 0 - θf 0
  replace hc : Circle.exp c = 1 := by rw [Circle.exp_sub, hc, div_self']
  set θ₂ : ℝ → ℝ := fun t => θf t + c
  have hθ₂f (t : ℝ) : Circle.exp (θ₂ t) = Circle.exp (θf t) := by
    rw [Circle.exp_add, hc, mul_one]
  have hθ₂ : IsStraightAngle θ₂ :=
    ⟨hθf.contDiff.add contDiff_const, fun t ht => by
      simpa only [θ₂, deriv_add_const] using hθf.deriv_pos t ht,
      fun t ht => congrArg (· + c) (hθf.eq_of_le t ht),
      fun t ht => congrArg (· + c) (hθf.eq_of_ge t ht), by
        simpa only [hθ₂f] using hθf.ne_one⟩
  have hge (t : ℝ) (ht : t ∈ Icc (-(2 * l)) (2 * l)) : θ₂ (t / l) = g t := by
    simp only [θ₂]
    linarith [hshift t ht]
  -- the values at the ends of the middle
  have hlvl {t : ℝ} (ht : t ∈ Icc (-η) η) (hlt : l / 2 ≤ |t|) (n : ℤ) : g t ≠ n * (2 * π) :=
    fun h => hne₁ h1 (hηI ht) hlt <| by
      rw [← hgφ t ht, Circle.coe_eq_one, Circle.exp_eq_one]
      exact ⟨n, h⟩
  have hend {s t : ℝ} (hst : uIcc s t ⊆ Icc (-η) η) (hl : ∀ u ∈ uIcc s t, l / 2 ≤ |u|) (n : ℤ)
      (ht : g t = π + 2 * π * n) : g s - 2 * π * n ∈ Ioo 0 (2 * π) := by
    have hno (m : ℤ) : (m * (2 * π) : ℝ) ∉ uIcc (g s) (g t) := fun h => by
      obtain ⟨u, hu, h⟩ := intermediate_value_uIcc (hg.mono hst) h
      exact hlvl (hst hu) (hl u hu) m h
    constructor
    · by_contra! h
      exact hno n (mem_uIcc.2 (.inl ⟨by linarith, by rw [ht]; linarith⟩))
    · by_contra! h
      exact hno (n + 1) (mem_uIcc.2 (.inr ⟨by rw [ht]; push_cast; linarith,
        by push_cast; linarith⟩))
  have hr2 : θ₂ (1 / 2) - 2 * π * k ∈ Ioo 0 (2 * π) := by
    have h2 : θ₂ (1 / 2) = g (l / 2) := by
      rw [← hge (l / 2) ⟨by linarith, by linarith⟩, div_right_comm, div_self hl.ne']
    have := hend (s := l / 2) (t := η) (by
      rw [uIcc_of_le (by linarith)]
      exact Icc_subset_Icc (by linarith) le_rfl) (fun u hu => by
        rw [uIcc_of_le (by linarith)] at hu
        exact hu.1.trans (le_abs_self u)) k (by rw [hgr]; push_cast; rfl)
    rw [h2]
    exact_mod_cast this
  have hl2 : θ₂ (-(1 / 2)) ∈ Ioo 0 (2 * π) := by
    have h2 : θ₂ (-(1 / 2)) = g (-(l / 2)) := by
      rw [← hge (-(l / 2)) ⟨by linarith, by linarith⟩, neg_div, div_right_comm, div_self hl.ne']
    have := hend (s := -(l / 2)) (t := -η) (by
      rw [uIcc_of_ge (by linarith)]
      exact Icc_subset_Icc le_rfl (by linarith)) (fun u hu => by
        rw [uIcc_of_ge (by linarith)] at hu
        exact (neg_le_abs u).trans' (by linarith [hu.2])) 0 (by rw [hgl]; simp)
    rw [h2]
    simpa using this
  have hmv := isMovedSheet_turn hφ hD₁ hD₁0 hsheet
  have hst₂ (p) (hp : p ∈ E.source) (h1 : 1 ≤ ‖p.1‖) (h2 : ‖p.1‖ ^ 2 ≤ 1 + ρ₁)
      (h3 : |p.2| ≤ 2 * l) : φ₁ (E p) = Circle.exp (θ₂ (p.2 / l)) := by
    rw [hθ₂f]
    exact hst p hp h1 h2 h3
  have hD₁E {y : N} (hy : y ∈ P.edge) (hyC : y ∉ C) : (fun z => D₁ (1, z)) =ᶠ[𝓝 y] 0 := by
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun h => hyC (hKC y h hy)] with z hz
      using hDK 1 z hz
  have hl0 : l ∈ Ioc 0 l₁ := ⟨hl, min_le_left _ _⟩
  have hDc : Continuous fun y => D₁ (1, y) := hD₁.continuous.comp (Continuous.prodMk_right (1 : ℝ))
  by_cases hk : k = 0
  · exact ⟨l, hl0, θ₂, fun y => D₁ (1, y), ρ₁, hρ₁, hθ₂, hl2, hr2, fun h => (h hk).elim, hDc, hmv.1,
      hmv.2, fun p hp h1 h2 h3 => hst₂ p hp h1 h2 (by linarith), fun y hy hyC => hD₁E hy hyC, hCB,
      hBC⟩
  -- with levels the ends are moved
  obtain ⟨θ₃, D₀, ρ₃, hθ₃, h3l, h3r, hρ₃, hD₀, hD₀E, hD₀s, hst₃, hone₀⟩ :=
    exists_endTurn hE hφ₁ hθ₂ ⟨hl, by linarith⟩ hρ₁ hst₂ hk hl2 hr2
  have hmv₀ := isMovedSheet_turn hφ₁ (D := fun q => q.1 * D₀ q.2)
    (contMDiff_fst.mul (hD₀.comp contMDiff_snd)) (fun y => zero_mul _) hD₀s
  have hfun : (fun y => φ₁ y * (Circle.exp (D₀ y) : ℂ)) =
      fun y => φ y * (Circle.exp (D₁ (1, y) + D₀ y) : ℂ) :=
    funext fun y => by simp only [φ₁, Circle.exp_add, Circle.coe_mul, mul_assoc]
  simp only [one_mul, hfun] at hmv₀
  refine ⟨l, hl0, θ₃, fun y => D₁ (1, y) + D₀ y, ρ₃, hρ₃, hθ₃, h3l ▸ hπI, by
    rw [h3r, add_sub_cancel_right]; exact hπI, fun _ => ⟨h3l, h3r⟩, hDc.add hD₀.continuous,
    hmv.1.trans hmv₀.1, hmv₀.2.trans hmv.2, fun p hp h1 h2 h3 => ?_, fun y hy hyC => ?_,
    fun y hy h => hCB y hy (hone₀ y (connectedComponentIn_subset _ _ hy).1.ge
      ((congrFun hfun y).trans h)), hBC⟩
  · exact (congrFun hfun (E p)).symm.trans (hst₃ p hp h1 h2 h3)
  · have hyE : y ∉ E '' (E.source ∩ univ ×ˢ Ioo (-(2 * l)) (2 * l)) := by
      rintro ⟨p, ⟨hp, -, hp₂⟩, rfl⟩
      exact hyC (hBC ⟨p, ⟨mem_sphere_zero_iff_norm.2 ((hE.mem_edge p hp).1 hy),
        Ioo_subset_Icc_self hp₂⟩, rfl⟩)
    filter_upwards [hD₁E hy hyC, hD₀E y hyE] with z hz hz'
    rw [hz, hz', Pi.zero_apply, add_zero]

/-- A sheet that is minus one on the cylinder of a handle off a narrow band, in which it climbs with
the suture function, is turned to a straight angle of the scaled level near the cylinder.  On the
edge the turn is zero off the band and the cylinder, and no point there crosses the level. -/
theorem exists_straightTurn (hE : IsCollarChart ι P x e E) (hx : x ∈ P.filled)
    (hφ : P.IsSheet φ) {η r : ℝ} (hη : η ∈ Ioc (0 : ℝ) 1)
    (hSt : ∀ w ∈ sphere (0 : ℂ) 1, ∀ t ∈ Icc (-η) η, 0 < fderiv ℝ (P.sign ∘ E) (w, t) (0, 1))
    (hr : r ∈ Ioc (0 : ℝ) 1)
    (hrη : ∀ w ∈ sphere (0 : ℂ) 1, r < |P.sign (E (w, η))| ∧ r < |P.sign (E (w, -η))|)
    {θ : ℝ → ℝ} {k : ℕ} (hmono : MonotoneOn θ (Icc (-r) r)) (hcont : ContinuousOn θ (Icc (-r) r))
    (hθl : θ (-r) = π) (hθr : θ r = π + 2 * π * k)
    (heq : ∀ y ∈ connectedComponentIn {z ∈ P.edge | |P.sign z| ≤ r} x,
      φ y = Circle.exp (θ (P.sign y))) {a b a' b' : ℝ} (ha : a ∈ Ioo (-2 : ℝ) (-1))
    (hb : b ∈ Ioo (1 : ℝ) 2) (ha' : a' ∈ Ioo a (-1)) (hb' : b' ∈ Ioo 1 b)
    (hout : ∀ w : ℂ, ‖w‖ = 1 → ∀ t ∈ Icc a b,
      E (w, t) ∉ connectedComponentIn {z ∈ P.edge | |P.sign z| ≤ r} x → φ (E (w, t)) = -1)
    {l₁ : ℝ} (hl₁ : 0 < l₁) :
    ∃ l ∈ Ioc 0 l₁, ∃ (θ₂ : ℝ → ℝ) (D : N → ℝ) (ρ : ℝ), 0 < ρ ∧ IsStraightAngle θ₂ ∧
      θ₂ (-(1 / 2)) ∈ Ioo 0 (2 * π) ∧ θ₂ (1 / 2) - 2 * π * k ∈ Ioo 0 (2 * π) ∧
      (k ≠ 0 → θ₂ (-(1 / 2)) = π ∧ θ₂ (1 / 2) = π + 2 * π * k) ∧ Continuous D ∧
      P.IsMovedSheet φ P (fun y => φ y * (Circle.exp (D y) : ℂ)) ∧
      P.IsMovedSheet (fun y => φ y * (Circle.exp (D y) : ℂ)) P φ ∧
      (∀ p ∈ E.source, 1 ≤ ‖p.1‖ → ‖p.1‖ ^ 2 ≤ 1 + ρ → p.2 ∈ Icc a' b' →
        φ (E p) * (Circle.exp (D (E p)) : ℂ) = Circle.exp (θ₂ (p.2 / l))) ∧
      (∀ y ∈ P.edge, y ∉ connectedComponentIn {z ∈ P.edge | |P.sign z| ≤ r} x →
        k ≠ 0 ∨ y ∉ E '' (E.source ∩ univ ×ˢ Ioo a b) → D y = 0) ∧
      (∀ w : ℂ, ‖w‖ = 1 → ∀ t ∈ Icc a b,
        E (w, t) ∉ connectedComponentIn {z ∈ P.edge | |P.sign z| ≤ r} x →
          π + D (E (w, t)) ∈ Ioo 0 (2 * π)) ∧
      (∀ w : ℂ, ‖w‖ = 1 → ∀ t ∈ Icc a b, l / 2 ≤ |t| →
        φ (E (w, t)) * (Circle.exp (D (E (w, t))) : ℂ) ≠ 1) ∧
      (∀ y ∈ P.edge, y ∉ connectedComponentIn {z ∈ P.edge | |P.sign z| ≤ r} x →
        φ y * (Circle.exp (D y) : ℂ) = 1 →
          (fun z => φ z * (Circle.exp (D z) : ℂ)) =ᶠ[𝓝 y] φ) ∧
      (∀ y ∈ connectedComponentIn {z ∈ P.edge | |P.sign z| ≤ r} x,
        φ y * (Circle.exp (D y) : ℂ) = 1 → y ∈ E '' (sphere 0 1 ×ˢ Ioo (-(l / 2)) (l / 2))) ∧
      E '' (sphere 0 1 ×ˢ Icc (-(2 * l)) (2 * l)) ⊆
        connectedComponentIn {z ∈ P.edge | |P.sign z| ≤ r} x := by
  set C := connectedComponentIn {z ∈ P.edge | |P.sign z| ≤ r} x
  have hπ := Real.pi_pos
  have hπI : π ∈ Ioo 0 (2 * π) := ⟨hπ, by linarith⟩
  have hexp1 : (Circle.exp π : ℂ) = -1 := by rw [Circle.coe_exp, Complex.exp_pi_mul_I]
  obtain ⟨l, ⟨hl, hll⟩, θ₂, D₁, ρ₁, hρ₁, hθ₂, hl2, hr2, hend, hD₁, hmv₁, hmv₁', hst, hD₁E, hCB,
      hBC⟩ := exists_bandTurn hE hx hφ hη hSt hr hrη hmono hcont hθl hθr heq (fun w hw t ht =>
      hout w hw t ⟨ha.2.le.trans ht.1, ht.2.trans hb.1.le⟩) (lt_min hl₁ one_pos)
  have hl1 : l ≤ 1 := hll.trans (min_le_right _ _)
  set φ₁ : N → ℂ := fun y => φ y * (Circle.exp (D₁ y) : ℂ)
  have hφ₁ : P.IsSheet φ₁ := hmv₁.isSheet
  have hsrc {w : ℂ} (hw : ‖w‖ = 1) {t : ℝ} (ht : t ∈ Icc a b) : (w, t) ∈ E.source :=
    hE.mem_source_of_norm_eq_one hw ⟨ha.1.trans_le ht.1, ht.2.trans_lt hb.2⟩
  have hedge {w : ℂ} (hw : ‖w‖ = 1) {t : ℝ} (ht : t ∈ Icc a b) : E (w, t) ∈ P.edge :=
    (hE.mem_edge _ (hsrc hw ht)).2 hw
  have hD₁C {y : N} (hy : y ∈ P.edge) (hyC : y ∉ C) : D₁ y = 0 := (hD₁E y hy hyC).self_of_nhds
  have hφC {w : ℂ} (hw : ‖w‖ = 1) {t : ℝ} (ht : t ∈ Icc a b) (hC : E (w, t) ∉ C) :
      φ₁ (E (w, t)) = -1 := by
    simp only [φ₁, hD₁C (hedge hw ht) hC, hout w hw t ht hC, Circle.exp_zero, Circle.coe_one,
      mul_one]
  have hne₁ {w : ℂ} (hw : ‖w‖ = 1) {t : ℝ} (ht : t ∈ Icc a b) (hlt : l / 2 ≤ |t|) :
      φ₁ (E (w, t)) ≠ 1 := fun h => by
    by_cases hC : E (w, t) ∈ C
    · obtain ⟨p, ⟨hp₁, hp₂⟩, hp⟩ := hCB _ hC h
      have hps : p ∈ E.source := hE.mem_source_of_norm_eq_one (mem_sphere_zero_iff_norm.1 hp₁)
        ⟨by linarith [hp₂.1], by linarith [hp₂.2]⟩
      have := E.injOn hps (hsrc hw ht) hp
      rw [this] at hp₂
      exact (abs_lt.2 hp₂).not_ge hlt
    · rw [hφC hw ht hC] at h
      norm_num at h
  -- the values on the cylinder off the middle are made constant
  set Z : Set ℂ := {z | 1 ≤ ‖z‖ ∧ ‖z‖ ^ 2 ≤ 1 + min ρ₁ 1}
  have hZ2 {z : ℂ} (hz : z ∈ Z) : ‖z‖ < 2 := by nlinarith [hz.1, hz.2, min_le_right ρ₁ 1]
  have hZc : IsCompact Z := (isCompact_closedBall (0 : ℂ) 2).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le (f := fun z : ℂ => ‖z‖ ^ 2) (by fun_prop) continuous_const))
        fun z hz => mem_closedBall_zero_iff.2 (hZ2 hz).le
  have hZs {I : Set ℝ} (hI : I ⊆ Icc a b) : Z ×ˢ I ⊆ E.source := fun p hp =>
    hE.mem_source p ⟨mem_ball_zero_iff.2 (hZ2 hp.1), ha.1.trans_le (hI hp.2).1,
      (hI hp.2).2.trans_lt hb.2⟩ hp.1.1
  have hZI {I : Set ℝ} (hI : I ⊆ Icc a b) (hIc : IsClosed I) : IsCompact (E '' (Z ×ˢ I)) :=
    (hZc.prod (isCompact_Icc.of_isClosed_subset hIc hI)).image_of_continuousOn
      (E.continuousOn.mono (hZs hI))
  have hSZ : sphere (0 : ℂ) 1 ⊆ Z := fun w hw => by
    rw [mem_sphere_zero_iff_norm] at hw
    exact ⟨hw.ge, by simp [hw, hρ₁.le]⟩
  have hup : Icc (l / 2) b ⊆ Icc a b := Icc_subset_Icc (by linarith [ha.2]) le_rfl
  have hlo : Icc a (-(l / 2)) ⊆ Icc a b := Icc_subset_Icc le_rfl (by linarith [hb.1])
  have hmid : Icc (-(l / 2)) (l / 2) ⊆ Icc a b :=
    Icc_subset_Icc (by linarith [ha.2]) (by linarith [hb.1])
  obtain ⟨χ, hχ0, hχ1, hχI⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡 3)
    (n := (⊤ : ℕ∞)) (hZI hlo isClosed_Icc).isClosed (hZI hup isClosed_Icc).isClosed (by
      refine disjoint_left.2 ?_
      rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, hqp⟩
      have := E.injOn (hZs hup hq) (hZs hlo hp) hqp
      linarith [hp.2.2, hq.2.1, congrArg Prod.snd this])
  set aN : N → ℝ := fun y => (1 - χ y) * θ₂ (-(1 / 2)) + χ y * (θ₂ (1 / 2) - 2 * π * k)
  have haNs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ aN :=
    ((contMDiff_const.sub χ.contMDiff).mul contMDiff_const).add (χ.contMDiff.mul contMDiff_const)
  have haN (y : N) : aN y ∈ Ioo 0 (2 * π) :=
    convex_Ioo 0 (2 * π) hl2 hr2 (sub_nonneg.2 (hχI y).2) (hχI y).1 (sub_add_cancel _ _)
  have hIo : Icc a' (-(3 * l / 5)) ∪ Icc (3 * l / 5) b' ⊆ Icc a b :=
    union_subset (Icc_subset_Icc ha'.1.le (by linarith [hb.1]))
      (Icc_subset_Icc (by linarith [ha.2]) hb'.2.le)
  set S := E '' (sphere 0 1 ×ˢ (Icc a' (-(3 * l / 5)) ∪ Icc (3 * l / 5) b'))
  have hSs : sphere (0 : ℂ) 1 ×ˢ (Icc a' (-(3 * l / 5)) ∪ Icc (3 * l / 5) b') ⊆ E.source :=
    (prod_mono_left hSZ).trans (hZs hIo)
  have hSc : IsCompact S := ((isCompact_sphere _ _).prod
    (isCompact_Icc.union isCompact_Icc)).image_of_continuousOn (E.continuousOn.mono hSs)
  have habs {t : ℝ} (ht : t ∈ Icc a' (-(3 * l / 5)) ∪ Icc (3 * l / 5) b') : 3 * l / 5 ≤ |t| :=
    ht.elim (fun h => (neg_le_abs t).trans' (by linarith [h.2]))
      fun h => (le_abs_self t).trans' h.1
  set O : Set N := E '' (E.source ∩ univ ×ˢ Ioo a b)
  have hO : IsOpen O := E.isOpen_image_of_subset_source
    (E.open_source.inter (isOpen_univ.prod isOpen_Ioo)) inter_subset_left
  set F := E '' (Z ×ˢ Icc (-(l / 2)) (l / 2)) ∪ P.edge \ O
  have hFc : IsClosed F := (hZI hmid isClosed_Icc).isClosed.union
    ((isClosed_eq P.continuous_height continuous_const).sdiff hO)
  obtain ⟨D₂, hD₂, hD₂F, hD₂S, hD₂a, hD₂1, hD₂I, hD₂s⟩ := exists_turn_eq hφ₁ hSc (by
      rintro _ ⟨p, hp, rfl⟩
      exact (hE.mem_side p (hSs hp)).2 (mem_sphere_zero_iff_norm.1 hp.1).ge) (by
      rintro _ ⟨p, hp, rfl⟩
      exact hne₁ (mem_sphere_zero_iff_norm.1 hp.1) (hIo hp.2) ((habs hp.2).trans' (by linarith)))
    hFc (by
      refine disjoint_left.2 ?_
      rintro _ ⟨p, hp, rfl⟩ (⟨q, hq, hqp⟩ | h)
      · rw [E.injOn (hZs hmid hq) (hSs hp) hqp] at hq
        linarith [habs hp.2, abs_le.2 hq.2]
      · exact h.2 ⟨p, ⟨hSs hp, mem_univ _, hp.2.elim (fun h => ⟨ha'.1.trans_le h.1,
          by linarith [h.2, hb.1]⟩) fun h => ⟨by linarith [h.1, ha.2], h.2.trans_lt hb'.2⟩⟩, rfl⟩)
    haNs haN
  obtain ⟨ρ₂, hρ₂, hD₂S⟩ : ∃ ρ₂ ∈ Ioo (0 : ℝ) 1, ∀ p ∈ E.source, |‖p.1‖ ^ 2 - 1| ≤ ρ₂ →
      p.2 ∈ Icc a' (-(3 * l / 5)) ∪ Icc (3 * l / 5) b' → E p ∈ P.side →
        φ₁ (E p) * (Circle.exp (D₂ (E p)) : ℂ) = Circle.exp (aN (E p)) := by
    obtain ⟨W, hW, hSW, hWD⟩ := eventually_nhdsSet_iff_exists.1 hD₂S
    obtain ⟨u, v, hu, -, hsu, htv, huv⟩ := generalized_tube_lemma (isCompact_sphere (0 : ℂ) 1)
      (isCompact_Icc.union isCompact_Icc) (E.continuousOn.isOpen_inter_preimage E.open_source hW)
      fun p hp => ⟨hSs hp, hSW (mem_image_of_mem E hp)⟩
    obtain ⟨ρ₂, hρ₂, hρu⟩ := exists_norm_sq_margin hu hsu
    exact ⟨ρ₂, hρ₂, fun p _ hp₁ hp₂ => hWD _ (huv (a := p) ⟨hρu _ hp₁, htv hp₂⟩).2⟩
  have hfun : (fun y => φ₁ y * (Circle.exp (D₂ y) : ℂ)) =
      fun y => φ y * (Circle.exp (D₁ y + D₂ y) : ℂ) :=
    funext fun y => by simp only [φ₁, Circle.exp_add, Circle.coe_mul, mul_assoc]
  have hfun' (y : N) : φ y * (Circle.exp (D₁ y + D₂ y) : ℂ) =
      φ₁ y * (Circle.exp (D₂ y) : ℂ) := (congrFun hfun y).symm
  have hmv₂ := isMovedSheet_turn hφ₁ (D := fun q => q.1 * D₂ q.2)
    (contMDiff_fst.mul (hD₂.comp contMDiff_snd)) (fun y => zero_mul _) hD₂s
  simp only [one_mul, hfun] at hmv₂
  have hone {y : N} (hy : y ∈ P.side) (h : φ₁ y * (Circle.exp (D₂ y) : ℂ) = 1) : φ₁ y = 1 := by
    by_contra hne
    obtain ⟨b, hb, hb'⟩ := exists_exp_eq (hφ₁.norm_eq_one y hy) hne
    rw [hb', ← Circle.coe_mul, ← Circle.exp_add, Circle.coe_eq_one] at h
    exact exp_ne_one_of_mem_Ioo (hD₂I y b hb hb') h
  refine ⟨l, ⟨hl, hll.trans (min_le_left _ _)⟩, θ₂, fun y => D₁ y + D₂ y, min (min ρ₁ 1) ρ₂,
    lt_min (lt_min hρ₁ one_pos) hρ₂.1, hθ₂, hl2, hr2, hend, hD₁.add hD₂.continuous,
    hmv₁.trans hmv₂.1, hmv₂.2.trans hmv₁', ?_, ?_, ?_, ?_, ?_, ?_, hBC⟩
  · intro p hp h1p h2p h3p
    have hpZ : p.1 ∈ Z := ⟨h1p, h2p.trans (by linarith [min_le_left (min ρ₁ 1) ρ₂])⟩
    have hpI : p.2 ∈ Icc a b := ⟨ha'.1.le.trans h3p.1, h3p.2.trans hb'.2.le⟩
    have hin (h : |p.2| ≤ l) : φ₁ (E p) = Circle.exp (θ₂ (p.2 / l)) :=
      hst p hp h1p (hpZ.2.trans (by linarith [min_le_left ρ₁ 1])) h
    rw [hfun']
    obtain h | h := le_or_gt |p.2| (l / 2)
    · rw [hD₂F _ (.inl ⟨p, ⟨hpZ, abs_le.1 h⟩, rfl⟩), Circle.exp_zero, Circle.coe_one, mul_one,
        hin (by linarith)]
    have hconst : Circle.exp (θ₂ (p.2 / l)) = Circle.exp (aN (E p)) := by
      obtain h | h := lt_abs.1 h
      · rw [hθ₂.eq_of_ge _ (by rw [le_div_iff₀ hl]; linarith)]
        simp only [aN, hχ1 ⟨p, ⟨hpZ, h.le, hpI.2⟩, rfl⟩, Pi.one_apply, sub_self, zero_mul, zero_add,
          one_mul]
        exact Circle.exp_eq_exp.2 ⟨k, by push_cast; ring⟩
      · rw [hθ₂.eq_of_le _ (by rw [div_le_iff₀ hl]; linarith)]
        simp only [aN, hχ0 ⟨p, ⟨hpZ, hpI.1, by linarith⟩, rfl⟩, Pi.zero_apply, sub_zero, zero_mul,
          add_zero, one_mul]
    obtain h' | h' := lt_or_ge |p.2| (3 * l / 5)
    · have := hin (by linarith)
      rw [hD₂a _ (this.trans (by rw [hconst])), Circle.exp_zero, Circle.coe_one, mul_one, this]
    · rw [hconst]
      refine hD₂S p hp (by rw [abs_of_nonneg (by nlinarith)]; linarith [min_le_right (min ρ₁ 1) ρ₂])
        ?_ ((hE.mem_side p hp).2 h1p)
      obtain h | h := le_abs.1 h'
      exacts [.inr ⟨h, h3p.2⟩, .inl ⟨h3p.1, by linarith⟩]
  · intro y hy hyC hyO
    simp only [hD₁C hy hyC, zero_add]
    by_cases h : y ∈ O
    · obtain ⟨p, ⟨hp, -, hp₂⟩, rfl⟩ := h
      obtain ⟨h₁, h₂⟩ := hend (hyO.resolve_right fun h => h ⟨p, ⟨hp, trivial, hp₂⟩, rfl⟩)
      refine hD₂a _ ?_
      simp only [aN, h₁, h₂, add_sub_cancel_right, ← add_mul, sub_add_cancel, one_mul, hexp1]
      exact hφC ((hE.mem_edge p hp).1 hy) (Ioo_subset_Icc_self hp₂) hyC
    · exact hD₂F y (.inr ⟨hy, h⟩)
  · intro w hw t ht hC
    have h := hD₁C (hedge hw ht) hC
    simp only [h, zero_add]
    exact hD₂I _ π hπI ((hφC hw ht hC).trans hexp1.symm)
  · exact fun w hw t ht hlt h => hne₁ hw ht hlt (hone (hedge hw ht).ge (hfun' _ ▸ h))
  · intro y hy hyC h
    filter_upwards [hD₂1 y (hone hy.ge (hfun' y ▸ h)), hD₁E y hy hyC] with z hz hz'
    rw [hz, hz', Pi.zero_apply, add_zero, Circle.exp_zero, Circle.coe_one, mul_one]
  · exact fun y hy h => hCB y hy (hone (connectedComponentIn_subset _ _ hy).1.ge (hfun' y ▸ h))

end FurtherTheorems.ZeroSurgery

end
