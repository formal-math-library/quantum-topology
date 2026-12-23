/-
Motions of the plane that follow the projection of a moving link in general position.
-/
import Canon.FoamCategories.Lasagna.DrawnLink
import Canon.Lemmas.Diagram.FamilyIsotopy

/-!
# Motions of the plane that follow a moving projection

A smooth family of links with regular projection at all times of an interval has its projection
carried along by homeomorphisms of the plane that depend continuously on the time and start at the
identity, up to continuously varying changes of the parameters.  Near one time this is isotopy
extension for curves with transversal double points; the interval is cut into such pieces.

## Main results

* `FloerLinks.PlanarStep.exists_planeMotion`: the motion.
* `FloerLinks.PlanarStep.draws_motion`: what draws the first link draws all, moved along.
-/

noncomputable section

open Set Function Topology Diagram
open scoped ContDiff Manifold NNReal

namespace FloerLinks.PlanarStep

/-- The Euclidean plane as a product of two lines. -/
def planeHomeo : EuclideanSpace ℝ (Fin 2) ≃ₜ ℝ × ℝ where
  toFun x := (x 0, x 1)
  invFun p := !₂[p.1, p.2]
  left_inv x := by
    ext i
    fin_cases i <;> simp
  right_inv p := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The two vertical projections agree. -/
theorem planeHomeo_vertProj (x : EuclideanSpace ℝ (Fin 3)) :
    planeHomeo (vertProj x) = FoamCat.planeProj x := by
  simp [planeHomeo, vertProj, FoamCat.planeProj]

variable {n : ℕ}

/-- The plane follows the projection of the moving link from the time `a` up to the time `b`. -/
def HasMotion (F : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (a b : ℝ) : Prop :=
  ∃ (G : ℝ → EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2))
    (φ : ℝ → Fin n → ℝ → ℝ),
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => G p.1 p.2) ∧ (∀ x, G a x = x) ∧
    (∀ t i, IsCircleReparam (φ t i)) ∧ (∀ i, Continuous fun q : ℝ × ℝ => φ q.1 i q.2) ∧
    (∀ i s, φ a i s = s) ∧
    ∀ t ∈ Icc a b, ∀ i s, G t (vertProj (F a i s)) = vertProj (F t i (φ t i s))

variable {F : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

/-- Motions are carried out one after the other. -/
theorem HasMotion.trans {a b c : ℝ} (hab : a ≤ b) (h : HasMotion F a b)
    (h' : HasMotion F b c) : HasMotion F a c := by
  obtain ⟨G, φ, hG, hG0, hφ, hφc, hφ0, hGF⟩ := h
  obtain ⟨G', φ', hG', hG'0, hφ', hφ'c, hφ'0, hG'F⟩ := h'
  refine ⟨fun t => (G (min t b)).trans (G' (max t b)),
    fun t i s => φ' (max t b) i (φ (min t b) i s), ?_, fun x => ?_,
    fun t i => (hφ' _ i).comp (hφ _ i), fun i => ?_, fun i s => ?_, fun t ht i s => ?_⟩
  · show Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 2) =>
      G' (max p.1 b) (G (min p.1 b) p.2)
    exact hG'.comp ((continuous_fst.max continuous_const).prodMk
      (hG.comp ((continuous_fst.min continuous_const).prodMk continuous_snd)))
  · show G' (max a b) (G (min a b) x) = x
    rw [max_eq_right hab, min_eq_left hab, hG0, hG'0]
  · exact (hφ'c i).comp ((continuous_fst.max continuous_const).prodMk
      ((hφc i).comp ((continuous_fst.min continuous_const).prodMk continuous_snd)))
  · show φ' (max a b) i (φ (min a b) i s) = s
    rw [max_eq_right hab, min_eq_left hab, hφ0, hφ'0]
  · show G' (max t b) (G (min t b) (vertProj (F a i s))) =
      vertProj (F t i (φ' (max t b) i (φ (min t b) i s)))
    rcases le_total t b with htb | htb
    · rw [max_eq_right htb, min_eq_left htb, hG'0, hGF t ⟨ht.1, htb⟩, hφ'0]
    · rw [max_eq_left htb, min_eq_right htb, hGF b ⟨hab, le_rfl⟩, hG'F t ⟨htb, ht.2⟩]

/-- Near a time at which the changed parameters keep the double points the plane follows the
projection with those parameters. -/
theorem exists_homeomorph_following (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 i p.2)
    {D : PlaneDiagram n} {u₀ δ : ℝ} (hD : D.IsProjectionOf (F u₀)) (hδ : 0 < δ)
    {Φ : ℝ → Fin n → ℝ → ℝ} (hΦ0 : ∀ i s, Φ u₀ i s = s)
    (hΦper : ∀ u, |u - u₀| < δ → ∀ i s, Φ u i (s + 2 * Real.pi) = Φ u i s + 2 * Real.pi)
    (hΦconst : ∀ u, |u - u₀| < δ → ∀ i j s t, vertProj (F u₀ i s) = vertProj (F u₀ j t) →
      vertProj (F u i (Φ u i s)) = vertProj (F u j (Φ u j t)))
    (hΦsm : ∀ u, |u - u₀| < δ → ∀ i t,
      ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => Φ q.1 i q.2) (u, t)) :
    ∃ η, 0 < η ∧ η < δ ∧ ∃ h : ℝ → EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2),
      Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => h p.1 p.2) ∧
      ∀ u i s, |u - u₀| ≤ η → h u (vertProj (F u₀ i s)) = vertProj (F u i (Φ u i s)) := by
  classical
  set γ : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 2) := fun u i t => vertProj (F u i t) with hγdef
  have hγ : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => γ q.1 i q.2 := fun i =>
    contDiff_vertProj.comp (hF i)
  have hγper : ∀ u i, Periodic (γ u i) (2 * Real.pi) := fun u i t =>
    congrArg vertProj ((F u).periodic i t)
  have hγD : ∀ i, γ u₀ i = D i := fun i => funext fun t => (hD.1 i t).symm
  -- the times near `u₀`, parametrized by all real numbers
  set c : ℝ → ℝ := fun v => u₀ + δ / 2 * Real.sin v with hcdef
  have hc : ∀ v, |c v - u₀| < δ := fun v => by
    simp only [hcdef, add_sub_cancel_left, abs_mul, abs_of_pos (half_pos hδ)]
    calc δ / 2 * |Real.sin v| ≤ δ / 2 * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_one v) (by linarith)
      _ < δ := by linarith
  have hcsm : ContDiff ℝ ∞ c := contDiff_const.add (contDiff_const.mul Real.contDiff_sin)
  have hΦc : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => Φ (c q.1) i q.2 := fun i =>
    contDiff_iff_contDiffAt.2 fun q =>
      (hΦsm (c q.1) (hc q.1) i q.2).comp (f := fun q : ℝ × ℝ => (c q.1, q.2)) q
        ((hcsm.comp contDiff_fst).prodMk contDiff_snd).contDiffAt
  obtain ⟨Γ, hΓ, hΓγ⟩ := exists_contDiff_extension_of_crossings (γ := γ u₀)
    (fun i => (hγ i).comp (contDiff_const.prodMk contDiff_id)) (hγper u₀)
    (fun i t => by rw [hγD]; exact D.deriv_ne_zero i t)
    (fun i j s t h hne => by
      rw [hγD i, hγD j] at h ⊢
      exact D.transversal h hne)
    (fun i j k s t r h h' => by
      rw [hγD] at h h'
      rw [hγD] at h h'
      exact D.no_triple h h')
    (P := ℝ) (Φ := fun v i s => γ (c v) i (Φ (c v) i s))
    (fun i => (hγ i).comp ((hcsm.comp contDiff_fst).prodMk (hΦc i)))
    (fun v i s => by
      show γ (c v) i (Φ (c v) i (s + 2 * Real.pi)) = γ (c v) i (Φ (c v) i s)
      rw [hΦper _ (hc v) i s]
      exact hγper (c v) i _)
    (fun v i j s t h => hΦconst _ (hc v) i j s t h)
  -- the displacement, cut off
  obtain ⟨R₀, hR₀⟩ := (Knot.isCompact_iUnion_range_of_periodic
    (fun i => ((hγ i).comp (contDiff_const.prodMk contDiff_id)).continuous)
    (hγper u₀)).isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) :=
    ⟨max R₀ 1, max R₀ 1 + 1, lt_of_lt_of_le one_pos (le_max_right _ _), lt_add_one _⟩
  let H : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun p =>
    χ p.2 • (Γ p - Γ (0, p.2))
  have hH : ContDiff ℝ ∞ H :=
    (χ.contDiff.comp contDiff_snd).smul (hΓ.sub (hΓ.comp (contDiff_const.prodMk contDiff_snd)))
  obtain ⟨δ', hδ', hLip⟩ := SmoothPerturbation.exists_forall_lipschitzWith hH
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) χ.rOut) (fun u x hx => by
      have h1 : χ x = 0 :=
        χ.zero_of_le_dist (le_of_lt (not_le.mp fun h => hx (Metric.mem_closedBall.mpr h)))
      simp [H, h1]) (u₀ := 0) (fun x => by simp [H]) (c := 1 / 2) (by norm_num)
  -- the parameter of a time
  set v : ℝ → ℝ := fun u => Real.arcsin ((u - u₀) / (δ / 2)) with hvdef
  have hv : Continuous v := Real.continuous_arcsin.comp (by fun_prop)
  obtain ⟨η₁, hη₁, hvη⟩ := Metric.continuousAt_iff.1 (hv.continuousAt (x := u₀)) δ' hδ'
  refine ⟨min (η₁ / 2) (δ / 2), lt_min (half_pos hη₁) (half_pos hδ),
    (min_le_right _ _).trans_lt (half_lt_self hδ), ?_⟩
  set η := min (η₁ / 2) (δ / 2) with hηdef
  have hη : 0 ≤ η := le_min (half_pos hη₁).le (half_pos hδ).le
  let cl : ℝ → ℝ := fun u => max (u₀ - η) (min (u₀ + η) u)
  have hcl : ∀ u, |cl u - u₀| ≤ η := fun u => abs_le.2
    ⟨by linarith [le_max_left (u₀ - η) (min (u₀ + η) u)],
      sub_le_iff_le_add'.2 (max_le (by linarith) (min_le_left _ _))⟩
  have hclc : Continuous cl := continuous_const.max (continuous_const.min continuous_id)
  have hclid : ∀ u, |u - u₀| ≤ η → cl u = u := fun u hu => by
    obtain ⟨h1, h2⟩ := abs_le.1 hu
    show max (u₀ - η) (min (u₀ + η) u) = u
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  have hvcl : ∀ u, |v (cl u) - 0| < δ' := fun u => by
    have h0 : v u₀ = 0 := by simp [hvdef]
    rw [← Real.dist_eq, ← h0]
    refine hvη ?_
    rw [Real.dist_eq]
    linarith [hcl u, min_le_left (η₁ / 2) (δ / 2)]
  have hcv : ∀ u, |u - u₀| ≤ η → c (v u) = u := fun u hu => by
    have hd : 0 < δ / 2 := half_pos hδ
    have h1 : |(u - u₀) / (δ / 2)| ≤ 1 := by
      rw [abs_div, abs_of_pos hd, div_le_one hd]
      linarith [min_le_right (η₁ / 2) (δ / 2)]
    simp only [hcdef, hvdef]
    rw [Real.sin_arcsin (abs_le.1 h1).1 (abs_le.1 h1).2, mul_div_cancel₀ _ hd.ne',
      add_sub_cancel]
  have hhalf : (1 / 2 : ℝ≥0) < 1 := by norm_num
  let h : ℝ → EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) := fun u =>
    LipschitzPerturbation.homeomorph (fun x => H (v (cl u), x)) (hLip _ (hvcl u)) hhalf
  have hh : ∀ u i s, |u - u₀| ≤ η → h u (γ u₀ i s) = γ u i (Φ u i s) := by
    intro u i s hu
    have h1 : χ (γ u₀ i s) = 1 := χ.one_of_mem_closedBall
      (Metric.closedBall_subset_closedBall (le_max_left _ _)
        (hR₀ (mem_iUnion.mpr ⟨i, mem_range_self s⟩)))
    show γ u₀ i s + χ (γ u₀ i s) • (Γ (v (cl u), γ u₀ i s) - Γ (0, γ u₀ i s)) = _
    have h0 : c 0 = u₀ := by simp [hcdef]
    rw [h1, one_smul, hΓγ, hΓγ, hclid u hu, hcv u hu, h0, hΦ0]
    abel
  have hhc : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 2) => h p.1 p.2 := by
    show Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 2) => p.2 + H (v (cl p.1), p.2)
    exact continuous_snd.add (hH.continuous.comp
      (((hv.comp hclc).comp continuous_fst).prodMk continuous_snd))
  exact ⟨h, hhc, hh⟩

/-- Near every time the plane follows the projection. -/
theorem exists_forall_hasMotion (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 i p.2)
    {D : ℝ → PlaneDiagram n} (hD : ∀ u, (D u).IsProjectionOf (F u)) (u₀ : ℝ) :
    ∃ η > 0, ∀ a b, |a - u₀| ≤ η → |b - u₀| ≤ η → HasMotion F a b := by
  classical
  set γ : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 2) := fun u i t => vertProj (F u i t) with hγdef
  have hγ : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => γ q.1 i q.2 := fun i =>
    contDiff_vertProj.comp (hF i)
  have hγper : ∀ u i, Periodic (γ u i) (2 * Real.pi) := fun u i t =>
    congrArg vertProj ((F u).periodic i t)
  have hγD : ∀ u i, γ u i = D u i := fun u i => funext fun t => ((hD u).1 i t).symm
  obtain ⟨δ, hδ, Φ, hΦ0, hΦrep, hΦconst, hΦsm⟩ := exists_reparam_family (T := univ) hγ hγper
    (Reidemeister.isGeneric_of_isProjectionOf (hD u₀)) fun u _ i j s t h hne => by
      rw [hγD u i, hγD u j] at h ⊢
      exact (D u).transversal h hne
  obtain ⟨η, hη, hηδ, h, hhc, hh⟩ := exists_homeomorph_following hF (hD u₀) hδ hΦ0
    (fun u hu i => (hΦrep u hu i).2.1) (fun u hu i j s t => (hΦconst u hu i j s t).2)
    fun u hu => hΦsm u (mem_univ _) hu
  refine ⟨η, hη, ?_⟩
  replace hh : ∀ u i s, |u - u₀| ≤ η → h u (γ u₀ i s) = γ u i (Φ u i s) := hh
  let cl : ℝ → ℝ := fun u => max (u₀ - η) (min (u₀ + η) u)
  have hclc : Continuous cl := continuous_const.max (continuous_const.min continuous_id)
  have hclid : ∀ u, |u - u₀| ≤ η → cl u = u := fun u hu => by
    obtain ⟨h1, h2⟩ := abs_le.1 hu
    show max (u₀ - η) (min (u₀ + η) u) = u
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  have hclδ : ∀ u, |cl u - u₀| < δ := fun u => by
    refine lt_of_le_of_lt (abs_le.2 ⟨?_, ?_⟩) hηδ
    · linarith [le_max_left (u₀ - η) (min (u₀ + η) u)]
    · exact sub_le_iff_le_add'.2 (max_le (by linarith) (min_le_left _ _))
  have hΦj : ∀ i, Continuous fun q : ℝ × ℝ => Φ (cl q.1) i q.2 := fun i =>
    continuous_iff_continuousAt.2 fun q =>
      ((hΦsm (cl q.1) (mem_univ _) (hclδ q.1) i q.2).continuousAt).comp
        (x := q) (f := fun q : ℝ × ℝ => (cl q.1, q.2))
        ((hclc.comp continuous_fst).prodMk continuous_snd).continuousAt
  intro a b ha hb
  refine ⟨fun t => (h a).symm.trans (h t),
    fun t i s => Φ (cl t) i (invFun (Φ (cl a) i) s), ?_, fun x => (h a).apply_symm_apply x,
    fun t i => (hΦrep _ (hclδ t) i).comp (hΦrep _ (hclδ a) i).invFun, fun i => ?_,
    fun i s => (hΦrep _ (hclδ a) i).apply_invFun s, fun t ht i s => ?_⟩
  · show Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 2) => h p.1 ((h a).symm p.2)
    exact hhc.comp (continuous_fst.prodMk ((h a).symm.continuous.comp continuous_snd))
  · exact (hΦj i).comp (continuous_fst.prodMk
      ((hΦrep _ (hclδ a) i).invFun.1.continuous.comp continuous_snd))
  · have htu : |t - u₀| ≤ η := abs_le.2
      ⟨by linarith [ht.1, (abs_le.1 ha).1], by linarith [ht.2, (abs_le.1 hb).2]⟩
    obtain ⟨r, rfl⟩ := (hΦrep a (by rw [← hclid a ha]; exact hclδ a) i).surjective s
    show h t ((h a).symm (γ a i (Φ a i r))) =
      γ t i (Φ (cl t) i (invFun (Φ (cl a) i) (Φ a i r)))
    rw [hclid a ha, hclid t htu, ← hh a i r ha, Homeomorph.symm_apply_apply, hh t i r htu]
    congr 2
    exact ((hΦrep a (by rw [← hclid a ha]; exact hclδ a) i).strictMono.injective
      ((hΦrep a (by rw [← hclid a ha]; exact hclδ a) i).apply_invFun _)).symm

/-- The plane follows a projection that is regular at all times. -/
theorem hasMotion (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 i p.2)
    {D : ℝ → PlaneDiagram n} (hD : ∀ u, (D u).IsProjectionOf (F u)) {a b : ℝ} (hab : a ≤ b) :
    HasMotion F a b := by
  choose η hη hloc using exists_forall_hasMotion hF hD
  obtain ⟨t, ht0, hmono, ⟨m, hm⟩, hsub⟩ := exists_monotone_Icc_subset_open_cover_Icc hab
    (c := fun u => Metric.ball u (η u)) (fun _ => Metric.isOpen_ball)
    (fun x _ => mem_iUnion.2 ⟨x, Metric.mem_ball_self (hη x)⟩)
  have hstep : ∀ i, HasMotion F (t i) (t (i + 1)) := by
    intro i
    obtain ⟨u, hu⟩ := hsub i
    refine hloc u _ _ ?_ ?_ <;> rw [← Real.dist_eq] <;> refine (Metric.mem_ball.1 (hu ?_)).le
    exacts [⟨le_rfl, hmono i.le_succ⟩, ⟨hmono i.le_succ, le_rfl⟩]
  have key : ∀ i, HasMotion F a (t i) := by
    intro i
    induction i with
    | zero =>
      rw [ht0]
      exact hloc a _ _ (by simp [(hη a).le]) (by simp [(hη a).le])
    | succ i ih =>
      exact ih.trans (t i).2.1 (hstep i)
  simpa [hm m le_rfl] using key m

/-- A moving link with regular projection at the times of the unit interval has its projection
carried along by homeomorphisms of the plane. -/
theorem exists_planeMotion (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 i p.2)
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, ∃ D : PlaneDiagram n, D.IsProjectionOf (F t)) :
    ∃ (G : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (φ : ℝ → Fin n → ℝ → ℝ),
      Continuous (fun p : ℝ × (ℝ × ℝ) => G p.1 p.2) ∧ (∀ x, G 0 x = x) ∧
      (∀ t i, IsCircleReparam (φ t i)) ∧ (∀ i, Continuous fun q : ℝ × ℝ => φ q.1 i q.2) ∧
      (∀ i s, φ 0 i s = s) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ i s, G t (FoamCat.planeProj (F 0 i s)) =
        FoamCat.planeProj (F t i (φ t i s)) := by
  set τ : ℝ → ℝ := fun v => (1 - Real.cos v) / 2 with hτdef
  have hτ : ∀ v, τ v ∈ Icc (0 : ℝ) 1 := fun v =>
    ⟨by simp only [hτdef]; linarith [Real.cos_le_one v],
      by simp only [hτdef]; linarith [Real.neg_one_le_cos v]⟩
  have hτs : ContDiff ℝ ∞ τ := (contDiff_const.sub Real.contDiff_cos).div_const _
  choose D hD using fun v => hreg (τ v) (hτ v)
  obtain ⟨G, φ, hG, hG0, hφ, hφc, hφ0, hGF⟩ := hasMotion (F := fun v => F (τ v))
    (fun i => (hF i).comp ((hτs.comp contDiff_fst).prodMk contDiff_snd)) hD
    Real.pi_pos.le
  set v : ℝ → ℝ := fun t => Real.arccos (1 - 2 * t) with hvdef
  have hv : Continuous v := Real.continuous_arccos.comp (by fun_prop)
  have hv0 : v 0 = 0 := by simp [hvdef]
  have hτv : ∀ t ∈ Icc (0 : ℝ) 1, τ (v t) = t := fun t ht => by
    simp only [hτdef, hvdef]
    rw [Real.cos_arccos (by linarith [ht.2]) (by linarith [ht.1])]
    ring
  have hτ0 : τ 0 = 0 := by simp [hτdef]
  refine ⟨fun t => planeHomeo.symm.trans ((G (v t)).trans planeHomeo), fun t => φ (v t), ?_,
    fun x => ?_, fun t i => hφ _ i,
    fun i => (hφc i).comp ((hv.comp continuous_fst).prodMk continuous_snd),
    fun i s => by show φ (v 0) i s = s; rw [hv0, hφ0], fun t ht i s => ?_⟩
  · show Continuous fun p : ℝ × (ℝ × ℝ) => planeHomeo (G (v p.1) (planeHomeo.symm p.2))
    exact planeHomeo.continuous.comp (hG.comp ((hv.comp continuous_fst).prodMk
      (planeHomeo.symm.continuous.comp continuous_snd)))
  · show planeHomeo (G (v 0) (planeHomeo.symm x)) = x
    rw [hv0, hG0, Homeomorph.apply_symm_apply]
  · show planeHomeo (G (v t) (planeHomeo.symm _)) = _
    have h := hGF (v t) ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩ i s
    simp only [hτv t ht, hτ0] at h
    rw [← planeHomeo_vertProj, Homeomorph.symm_apply_apply, h, planeHomeo_vertProj]

/-- A drawing of the first link, moved along, draws all links of the motion. -/
theorem draws_motion {D : GlFoam.DrawnDiagram} {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hD : FoamCat.Draws D (F 0) h)
    (hF : ∀ i, Continuous fun p : ℝ × ℝ => F p.1 i p.2)
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, ∃ P : PlaneDiagram n, P.IsProjectionOf (F t))
    {G : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hG : Continuous fun p : ℝ × (ℝ × ℝ) => G p.1 p.2)
    (hG0 : ∀ x, G 0 x = x) {φ : ℝ → Fin n → ℝ → ℝ} (hφ : ∀ t i, IsCircleReparam (φ t i))
    (hφc : ∀ i, Continuous fun q : ℝ × ℝ => φ q.1 i q.2) (hφ0 : ∀ i s, φ 0 i s = s)
    (hGF : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i s, G t (FoamCat.planeProj (F 0 i s)) =
      FoamCat.planeProj (F t i (φ t i s)))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : FoamCat.Draws D (F t) (h.trans (G t)) := by
  obtain ⟨⟨ψ, hψ⟩, -, comp, u, hu, hjoin, hall, hcross⟩ := hD
  have htransfer : ∀ {τ : ℝ} {i j : Fin n} {s r : ℝ}, F 0 i s = F 0 j r →
      F τ i (φ τ i s) = F τ j (φ τ j r) := by
    intro τ i j s r he
    obtain ⟨rfl, k, hk⟩ := (F 0).injective he
    rw [show s = r + k * (2 * Real.pi) by linarith, (hφ τ i).add_int_mul]
    exact ((F τ).periodic i).int_mul k _
  refine ⟨⟨⟨fun s => (ψ.toFun s).trans (G (s * t)), ?_, fun x => ?_⟩, fun x => ?_⟩, hreg t ht,
    comp, fun e s => φ t (comp e) (u e s), fun e => ⟨?_, ?_, fun s hs => ?_⟩,
    fun e e' he => htransfer (hjoin e e' he), fun i θ => ?_, fun c s hs s' hs' he => ?_⟩
  · show Continuous fun p : ℝ × (ℝ × ℝ) => G (p.1 * t) (ψ.toFun p.1 p.2)
    have h1 : Continuous fun p : ℝ × (ℝ × ℝ) => ψ.toFun p.1 p.2 := ψ.2.1
    exact hG.comp ((continuous_fst.mul continuous_const).prodMk h1)
  · show G (0 * t) (ψ.toFun 0 x) = x
    rw [zero_mul, hG0]
    exact ψ.2.2 x
  · show G (1 * t) (ψ.toFun 1 x) = G t (h x)
    rw [one_mul, hψ]
  · exact (hφ t (comp e)).1.continuous.comp_continuousOn (hu e).1
  · exact (hφ t (comp e)).strictMono.comp_strictMonoOn (hu e).2.1
  · show _ = G t (h _)
    rw [← (hu e).2.2 s hs, hGF t ht]
  · obtain ⟨r, rfl⟩ := (hφ t i).surjective θ
    obtain ⟨e, s, hs, he⟩ := hall i r
    exact ⟨e, s, hs, htransfer he⟩
  · set io := comp (D.overEdge c)
    set iu := comp (D.underEdge c)
    set so := u (D.overEdge c) s
    set su := u (D.underEdge c) s'
    have h0 := hcross c s hs s' hs' he
    let g : ℝ → ℝ := fun τ => F τ io (φ τ io so) 2 - F τ iu (φ τ iu su) 2
    have hgc : ∀ i r, Continuous fun τ => F τ i (φ τ i r) 2 := fun i r =>
      (EuclideanSpace.proj (2 : Fin 3)).continuous.comp ((hF i).comp (continuous_id.prodMk
        ((hφc i).comp (continuous_id.prodMk continuous_const))))
    have hg : Continuous g := (hgc io so).sub (hgc iu su)
    have hne : ∀ τ ∈ Icc (0 : ℝ) 1, g τ ≠ 0 := by
      intro τ hτ hz
      have hp : FoamCat.planeProj (F τ io (φ τ io so)) =
          FoamCat.planeProj (F τ iu (φ τ iu su)) := by
        rw [← hGF τ hτ, ← hGF τ hτ, (hu _).2.2 s hs, (hu _).2.2 s' hs', he]
      have heq : F τ io (φ τ io so) = F τ iu (φ τ iu su) := by
        ext l
        fin_cases l
        · exact congrArg Prod.fst hp
        · exact congrArg Prod.snd hp
        · exact sub_eq_zero.1 hz
      obtain ⟨hio, k, hk⟩ := (F τ).injective heq
      have hsame : F 0 io so = F 0 iu su := by
        rw [← hio] at hk ⊢
        rw [(hφ τ io).strictMono.injective (a₁ := so) (a₂ := su + k * (2 * Real.pi)) (by
          rw [(hφ τ io).add_int_mul]; linarith)]
        exact ((F 0).periodic io).int_mul k su
      exact h0.ne' (congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) hsame)
    have hg0 : 0 < g 0 := by
      simp only [g, hφ0]
      linarith
    show F t iu (φ t iu su) 2 < F t io (φ t io so) 2
    by_contra hle
    push Not at hle
    obtain ⟨τ, hτ, hz⟩ := intermediate_value_Icc' ht.1 hg.continuousOn
      ⟨show g t ≤ 0 by simp only [g]; linarith, hg0.le⟩
    exact hne τ ⟨hτ.1, hτ.2.trans ht.2⟩ hz

end FloerLinks.PlanarStep

end
