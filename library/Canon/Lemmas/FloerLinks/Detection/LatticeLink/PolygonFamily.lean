/-
Lemmas only: the class of several disjoint polygons is constant along families.
-/
import Canon.Lemmas.Diagram.PolygonComponents
import Canon.Lemmas.Knot.Mollify
import Canon.Lemmas.FloerLinks.Detection.NearClass.Reparam
import Canon.Lemmas.Knot.PolygonFamily

/-!
# The classes of families of disjoint polygons

The theory of one simple polygon in `Canon.Lemmas.Knot.PolygonFamily`, for finitely many disjoint
ones: they have a class, the class is one isotopy class, it does not change while the vertices
move continuously and the polygons stay simple and disjoint, and a straight motion to a smooth
link keeps it.

## Main results

* `FloerLinks.Detection.LatticeLink.isotopic_of_nearIso`: the class is one isotopy class.
* `FloerLinks.Detection.LatticeLink.nearIso_iff_of_continuousOn`: families keep the class.
* `FloerLinks.Detection.LatticeLink.nearIso_of_segment_link`: straight motions to links.
-/

open scoped Manifold ContDiff RealInnerProductSpace

open Set Diagram Knot

namespace FloerLinks.Detection.LatticeLink

variable {l : ℕ} {m : Fin l → ℕ} {v : (i : Fin l) → Fin (m i + 1) → EuclideanSpace ℝ (Fin 3)}

/-- Some link is near disjoint simple polygons, at any scale and distance. -/
theorem exists_isNear (hv : InjOn (polygonPoint v) (univ ×ˢ Ico (0 : ℝ) 1)) {ρ ε : ℝ}
    (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) l,
      IsNear (fun i => polygonLoop (v i)) ρ ε L := by
  obtain ⟨δ, hδ, hloc⟩ := exists_locDir_polygonLoop hv
  exact Link.exists_isNear (fun i => continuous_polygonLoop (v i))
    (fun i => polygonLoop_periodic (v i)) hδ (polygonLoop_injective hv) hloc hρ hε

/-- Disjoint simple polygons have a class. -/
theorem exists_nearIso (hv : InjOn (polygonPoint v) (univ ×ˢ Ico (0 : ℝ) 1)) :
    ∃ L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) l,
      NearIso (fun i => polygonLoop (v i)) L := by
  obtain ⟨ρ, hρ, ε, hε, H⟩ := PD.exists_forall_isotopic_of_isNear_polygonLoop hv
  obtain ⟨L, hL⟩ := exists_isNear hv hρ hε
  exact ⟨L, ρ, hρ, ε, hε, fun L' hL' => H L' L hL' hL⟩

/-- The links in the class of disjoint simple polygons are isotopic. -/
theorem isotopic_of_nearIso (hv : InjOn (polygonPoint v) (univ ×ˢ Ico (0 : ℝ) 1))
    {L L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) l}
    (h : NearIso (fun i => polygonLoop (v i)) L) (h' : NearIso (fun i => polygonLoop (v i)) L') :
    L.IsotopicB L' := by
  obtain ⟨ρ, hρ, ε, hε, H⟩ := h
  obtain ⟨ρ', hρ', ε', hε', H'⟩ := h'
  obtain ⟨M, hM⟩ := exists_isNear hv (lt_min hρ hρ') (lt_min hε hε')
  exact (H M (hM.mono (min_le_left _ _) (min_le_left _ _))).symm.trans
    (H' M (hM.mono (min_le_right _ _) (min_le_right _ _)))

/-- The class of disjoint simple polygons is the class of all nearby ones. -/
theorem exists_forall_nearIso (hv : InjOn (polygonPoint v) (univ ×ˢ Ico (0 : ℝ) 1)) :
    ∃ η > 0, ∀ u : (i : Fin l) → Fin (m i + 1) → EuclideanSpace ℝ (Fin 3),
      (∀ i, ‖u i - v i‖ ≤ η) →
      ∀ L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) l,
        NearIso (fun i => polygonLoop (v i)) L → NearIso (fun i => polygonLoop (u i)) L := by
  choose δ hδ η hη hcommon using fun i =>
    exists_common_monoRate (injOn_polygonPath_of_injOn hv i)
  obtain ⟨δ₀, hδ₀, hδle⟩ := exists_pos_forall_le_of_finite δ hδ
  obtain ⟨η₀, hη₀, hηle⟩ := exists_pos_forall_le_of_finite η hη
  obtain ⟨c, hc, hfar⟩ := exists_farSep (K := Unit) (fun _ i => polygonLoop (v i))
    (fun i => (continuous_polygonLoop (v i)).comp continuous_snd)
    (fun _ i => polygonLoop_periodic (v i)) (fun _ => polygonLoop_injective hv) hδ₀
  refine ⟨min η₀ (c / 3), lt_min hη₀ (by positivity), fun u hu L hL => ?_⟩
  have hcomb : ∀ (a : ℝ) i, (fun t => (1 - a) • polygonLoop (v i) t + a • polygonLoop (u i) t) =
      polygonLoop ((1 - a) • v i + a • u i) := by
    intro a i
    funext t
    simp only [polygonLoop, polygonRun, polygonPath, AffineMap.lineMap_apply_module, Pi.add_apply,
      Pi.smul_apply]
    module
  have hd : ∀ a ∈ Icc (0 : ℝ) 1, ∀ i, ‖(1 - a) • v i + a • u i - v i‖ ≤ min η₀ (c / 3) := by
    intro a ha i
    rw [show (1 - a) • v i + a • u i - v i = a • (u i - v i) by module, norm_smul,
      Real.norm_of_nonneg ha.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha.2).trans (hu i)
  have hloc : ∀ a ∈ Icc (0 : ℝ) 1, ∀ i,
      LocDir (polygonLoop ((1 - a) • v i + a • u i)) δ₀ := by
    intro a ha i s
    obtain ⟨w, μ, hμ, -, h⟩ :=
      hcommon i _ ((hd a ha i).trans ((min_le_left _ _).trans (hηle i))) s
    exact ⟨w, μ, hμ, h.mono le_rfl (by linarith [hδle i])⟩
  refine NearIso.of_segment (fun i => continuous_polygonLoop (v i))
    (fun i => continuous_polygonLoop (u i)) (fun i => polygonLoop_periodic (v i))
    (fun i => polygonLoop_periodic (u i)) hδ₀ (fun a ha => ?_) (fun a ha i => ?_) hL
  · refine eq_of_farSep_of_close (hfar ())
      (g := fun i t => (1 - a) • polygonLoop (v i) t + a • polygonLoop (u i) t)
      (fun i => ?_) (fun i t => ?_) (fun i s t hst ht => ?_)
    · rw [hcomb]
      exact polygonLoop_periodic _
    · rw [congrFun (hcomb a i) t, ← polygonLoop_sub]
      exact lt_of_le_of_lt
        ((norm_polygonLoop_le _ _).trans ((hd a ha i).trans (min_le_right _ _))) (by linarith)
    · obtain ⟨w, μ, hμ, h⟩ := hloc a ha i s
      simp only [congrFun (hcomb a i)]
      exact h.ne hμ le_rfl hst ht
  · rw [hcomb]
    exact hloc a ha i

/-- **Families of disjoint simple polygons keep the class.** -/
theorem nearIso_iff_of_continuousOn
    {v : ℝ → (i : Fin l) → Fin (m i + 1) → EuclideanSpace ℝ (Fin 3)}
    (hc : ∀ i, ContinuousOn (fun s => v s i) (Icc 0 1))
    (hv : ∀ s ∈ Icc (0 : ℝ) 1, InjOn (polygonPoint (v s)) (univ ×ˢ Ico (0 : ℝ) 1))
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) l} :
    NearIso (fun i => polygonLoop (v 0 i)) L ↔ NearIso (fun i => polygonLoop (v 1 i)) L := by
  refine isPreconnected_Icc.induction₂'
    (fun a b => ∀ L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) l,
      NearIso (fun i => polygonLoop (v a i)) L ↔ NearIso (fun i => polygonLoop (v b i)) L)
    ?_ ?_ (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) L
  · intro a ha
    obtain ⟨η, hη, h⟩ := exists_forall_nearIso (hv a ha)
    filter_upwards [Filter.eventually_all.2 fun i =>
      hc i a ha (Metric.closedBall_mem_nhds (v a i) hη), self_mem_nhdsWithin] with b hb hb'
    have hclose : ∀ i, ‖v b i - v a i‖ ≤ η := fun i => by
      have := hb i
      rwa [Metric.mem_closedBall, dist_eq_norm] at this
    have key : ∀ L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) l,
        NearIso (fun i => polygonLoop (v a i)) L ↔ NearIso (fun i => polygonLoop (v b i)) L := by
      refine fun L => ⟨h _ hclose L, fun hL => ?_⟩
      obtain ⟨M, hM⟩ := exists_nearIso (hv a ha)
      exact hM.isotopic (isotopic_of_nearIso (hv b hb') (h _ hclose M hM) hL)
    exact ⟨key, fun L => (key L).symm⟩
  · intro a b c _ _ _ h₁ h₂ L
    exact (h₁ L).trans (h₂ L)

/-- **A straight motion to a link keeps the class.**  The segments from the polygons to a link
consist of injective curves, and near every parameter one direction serves both. -/
theorem nearIso_of_segment_link
    {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) l}
    (hinj : ∀ a ∈ Icc (0 : ℝ) 1, ∀ i j s t,
      (1 - a) • polygonLoop (v i) s + a • K i s = (1 - a) • polygonLoop (v j) t + a • K j t →
        i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hdir : ∀ i x, ∃ w : EuclideanSpace ℝ (Fin 3), ∃ μ > 0, ∃ r > 0,
      MonoRate (polygonLoop (v i)) w μ (x - r) (x + r) ∧ 0 < ⟪deriv (K i) x, w⟫) :
    NearIso (fun i => polygonLoop (v i)) K := by
  have hwin : ∀ i, ∃ δ > 0, ∀ lo, ∃ w : EuclideanSpace ℝ (Fin 3), ∃ μ > 0,
      MonoRate (polygonLoop (v i)) w μ lo (lo + δ) ∧
        ∀ τ ∈ Icc lo (lo + δ), 0 < ⟪deriv (K i) τ, w⟫ := by
    intro i
    have hcd : Continuous (deriv (K i)) := (K.contDiff i).continuous_deriv (by simp)
    have hpd : Function.Periodic (deriv (K i)) (2 * Real.pi) := fun x => by
      rw [← deriv_comp_add_const (K i) (2 * Real.pi) x]
      exact congrArg (deriv · x) (funext fun y => K.periodic i y)
    choose w μ hμ r hr hmono hK using hdir i
    obtain ⟨δ', hδ', hleb⟩ := lebesgue_number_lemma_of_metric
      (s := Icc (0 : ℝ) (2 * Real.pi))
      (c := fun x => Metric.ball x (r x) ∩ {y | 0 < ⟪deriv (K i) y, w x⟫}) isCompact_Icc
      (fun x => Metric.isOpen_ball.inter
        (isOpen_lt continuous_const (hcd.inner continuous_const)))
      (fun x _ => mem_iUnion.2 ⟨x, Metric.mem_ball_self (hr x), hK x⟩)
    refine ⟨δ' / 2, half_pos hδ', fun lo => ?_⟩
    set z := toIcoDiv Real.two_pi_pos 0 lo
    have hlo : lo - z * (2 * Real.pi) ∈ Icc (0 : ℝ) (2 * Real.pi) := by
      have := toIcoMod_mem_Ico Real.two_pi_pos 0 lo
      rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul, zero_add] at this
      exact Ico_subset_Icc_self this
    obtain ⟨x, hx⟩ := hleb _ hlo
    have hsub : ∀ y ∈ Icc lo (lo + δ' / 2), |y - z * (2 * Real.pi) - x| < r x ∧
        0 < ⟪deriv (K i) y, w x⟫ := by
      intro y hy
      obtain ⟨h₁, h₂⟩ := hx (show y - z * (2 * Real.pi) ∈
        Metric.ball (lo - z * (2 * Real.pi)) δ' by
          rw [Metric.mem_ball, Real.dist_eq, sub_sub_sub_cancel_right, abs_lt]
          constructor <;> linarith [hy.1, hy.2])
      rw [Metric.mem_ball, Real.dist_eq] at h₁
      exact ⟨h₁, by rwa [mem_ofPred_eq, hpd.sub_int_mul_eq z] at h₂⟩
    refine ⟨w x, μ x, hμ x, fun a b ha hab hb => ?_, fun τ hτ => (hsub τ hτ).2⟩
    have ha' := abs_lt.1 (hsub a ⟨ha, hab.trans hb⟩).1
    have hb' := abs_lt.1 (hsub b ⟨ha.trans hab, hb⟩).1
    have h := hmono x (a - z * (2 * Real.pi)) (b - z * (2 * Real.pi))
      (by linarith) (by linarith) (by linarith)
    rw [(polygonLoop_periodic (v i)).sub_int_mul_eq z,
      (polygonLoop_periodic (v i)).sub_int_mul_eq z, sub_sub_sub_cancel_right] at h
    exact h
  choose δ hδ hwin using hwin
  obtain ⟨δ₀, hδ₀, hδle⟩ := exists_pos_forall_le_of_finite δ hδ
  have hd : ∀ i, Differentiable ℝ (K i) := fun i => (K.contDiff i).differentiable (by simp)
  refine NearIso.of_segment (fun i => (K.contDiff i).continuous)
    (fun i => continuous_polygonLoop (v i)) (fun i => K.periodic i)
    (fun i => polygonLoop_periodic (v i)) hδ₀ (fun a ha i j s t h => ?_) (fun a ha i s => ?_)
    K.nearIso_self
  · exact hinj (1 - a) ⟨by linarith [ha.2], by linarith [ha.1]⟩ i j s t (by
      rw [sub_sub_cancel, add_comm, h, add_comm])
  · obtain ⟨w, μ, hμ, hmono, hK⟩ := hwin i s
    obtain ⟨τ₀, hτ₀, hmin⟩ := (isCompact_Icc (a := s) (b := s + δ₀)).exists_isMinOn
      (nonempty_Icc.2 (by linarith))
      (f := fun τ => ⟪deriv (K i) τ, w⟫)
      (((K.contDiff i).continuous_deriv (by simp)).inner continuous_const).continuousOn
    have hm : 0 < ⟪deriv (K i) τ₀, w⟫ := hK τ₀ ⟨hτ₀.1, hτ₀.2.trans (by linarith [hδle i])⟩
    have hKrate : MonoRate (K i) w ⟪deriv (K i) τ₀, w⟫ s (s + δ₀) :=
      monoRate_of_le_inner_deriv (hd i) fun τ hτ => hmin hτ
    refine ⟨w, min ⟪deriv (K i) τ₀, w⟫ μ, lt_min hm hμ, fun p q hp hpq hq => ?_⟩
    have h₁ := (mul_le_mul_of_nonneg_right (min_le_left _ μ) (sub_nonneg.2 hpq)).trans
      (hKrate p q hp hpq hq)
    have h₂ := (mul_le_mul_of_nonneg_right (min_le_right ⟪deriv (K i) τ₀, w⟫ _)
      (sub_nonneg.2 hpq)).trans (hmono p q hp hpq (hq.trans (by linarith [hδle i])))
    rw [show (1 - a) • K i q + a • polygonLoop (v i) q -
        ((1 - a) • K i p + a • polygonLoop (v i) p) =
      (1 - a) • (K i q - K i p) + a • (polygonLoop (v i) q - polygonLoop (v i) p) by module,
      inner_add_left, real_inner_smul_left, real_inner_smul_left]
    linarith [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.2 ha.2),
      mul_le_mul_of_nonneg_left h₂ ha.1]

end FloerLinks.Detection.LatticeLink
