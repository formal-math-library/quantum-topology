/-
Motions of the plane that follow a moving projection parameter by parameter.
-/
import Canon.Lemmas.FloerLinks.PlanarStep.Motion

/-!
# Motions that leave what rests in place

A smooth family of links with regular projection whose double points are at the same parameters at
all times has its projection carried along by homeomorphisms of the plane that take each point of
the first projection to the point of the same parameter.  So they fix what rests and draw all the
links with the first diagram.

## Main results

* `FloerLinks.PlanarStep.exists_followingMotion`: the motion.
* `FloerLinks.PlanarStep.draws_followingMotion`: the first diagram draws all links.
-/

noncomputable section

open Set Function Topology Diagram
open scoped ContDiff Manifold

namespace FloerLinks.PlanarStep

variable {n : ℕ} {F : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

/-- **A projection with its double points at fixed parameters is followed parameter by
parameter**; what rests stays in place. -/
theorem exists_followingMotion (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 i p.2)
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, ∃ D : PlaneDiagram n, D.IsProjectionOf (F t))
    (hdouble : ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, ∀ i j s s',
      FoamCat.planeProj (F t i s) = FoamCat.planeProj (F t j s') →
      FoamCat.planeProj (F t' i s) = FoamCat.planeProj (F t' j s')) :
    ∃ G : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ), Continuous (fun p : ℝ × (ℝ × ℝ) => G p.1 p.2) ∧
      (∀ x, G 0 x = x) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ i s,
        G t (FoamCat.planeProj (F 0 i s)) = FoamCat.planeProj (F t i s) := by
  set τ : ℝ → ℝ := fun v => (1 - Real.cos v) / 2 with hτdef
  have hτ : ∀ v, τ v ∈ Icc (0 : ℝ) 1 := fun v =>
    ⟨by simp only [hτdef]; exact div_nonneg (sub_nonneg.2 (Real.cos_le_one v)) zero_le_two,
      by simp only [hτdef]; linarith [Real.neg_one_le_cos v]⟩
  have hτs : ContDiff ℝ ∞ τ := (contDiff_const.sub Real.contDiff_cos).div_const _
  have hFτ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F (τ p.1) i p.2 := fun i =>
    (hF i).comp ((hτs.comp contDiff_fst).prodMk contDiff_snd)
  choose D hD using fun v => hreg (τ v) (hτ v)
  -- near each time, with the parameters kept
  have hloc : ∀ v, ∃ η, 0 < η ∧ ∃ h : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ),
      Continuous (fun p : ℝ × (ℝ × ℝ) => h p.1 p.2) ∧
      ∀ u i s, |u - v| ≤ η → h u (FoamCat.planeProj (F (τ v) i s)) =
        FoamCat.planeProj (F (τ u) i s) := fun v => by
    obtain ⟨η, hη, -, h, hhc, hh⟩ := exists_homeomorph_following (F := fun u => F (τ u)) hFτ
      (hD v) one_pos (Φ := fun _ _ s => s) (fun _ _ => rfl) (fun _ _ _ _ => rfl)
      (fun u _ i j s t e => planeHomeo.injective (by
        rw [planeHomeo_vertProj, planeHomeo_vertProj]
        refine hdouble _ (hτ v) _ (hτ u) i j s t ?_
        rw [← planeHomeo_vertProj, ← planeHomeo_vertProj, e]))
      fun _ _ _ _ => contDiffAt_snd
    refine ⟨η, hη, fun u => planeHomeo.symm.trans ((h u).trans planeHomeo),
      planeHomeo.continuous.comp (hhc.comp (continuous_fst.prodMk
        (planeHomeo.symm.continuous.comp continuous_snd))), fun u i s hu => ?_⟩
    show planeHomeo (h u (planeHomeo.symm _)) = _
    rw [← planeHomeo_vertProj, Homeomorph.symm_apply_apply, hh u i s hu, planeHomeo_vertProj]
  choose η hη h hhc hh using hloc
  -- carried out one after the other
  let P : ℝ → Prop := fun b => ∃ G : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ),
    Continuous (fun p : ℝ × (ℝ × ℝ) => G p.1 p.2) ∧ (∀ x, G 0 x = x) ∧
    ∀ v ∈ Icc 0 b, ∀ i s,
      G v (FoamCat.planeProj (F (τ 0) i s)) = FoamCat.planeProj (F (τ v) i s)
  have hext : ∀ {u a b : ℝ}, 0 ≤ a → P a → |a - u| ≤ η u → |b - u| ≤ η u → P b := by
    rintro u a b ha ⟨G, hG, hG0, hGF⟩ hau hbu
    refine ⟨fun v => (G (min v a)).trans ((h u a).symm.trans (h u (max v a))), ?_, fun x => ?_,
      fun v hv i s => ?_⟩
    · show Continuous fun p : ℝ × (ℝ × ℝ) =>
        h u (max p.1 a) ((h u a).symm (G (min p.1 a) p.2))
      exact (hhc u).comp ((continuous_fst.max continuous_const).prodMk
        ((h u a).symm.continuous.comp
          (hG.comp ((continuous_fst.min continuous_const).prodMk continuous_snd))))
    · show h u (max 0 a) ((h u a).symm (G (min 0 a) x)) = x
      rw [max_eq_right ha, min_eq_left ha, hG0, Homeomorph.apply_symm_apply]
    · show h u (max v a) ((h u a).symm (G (min v a) _)) = _
      rcases le_total v a with hva | hva
      · rw [max_eq_right hva, min_eq_left hva, Homeomorph.apply_symm_apply, hGF v ⟨hv.1, hva⟩]
      · have hvu : |v - u| ≤ η u := abs_le.2
          ⟨(abs_le.1 hau).1.trans (sub_le_sub hva le_rfl), (sub_le_sub hv.2 le_rfl).trans
              (abs_le.1 hbu).2⟩
        rw [max_eq_left hva, min_eq_right hva, hGF a ⟨ha, le_rfl⟩, ← hh u a i s hau,
          Homeomorph.symm_apply_apply, hh u v i s hvu]
  obtain ⟨t, ht0, hmono, ⟨m, hm⟩, hsub⟩ := exists_monotone_Icc_subset_open_cover_Icc
    Real.pi_pos.le (c := fun u => Metric.ball u (η u)) (fun _ => Metric.isOpen_ball)
    (fun x _ => mem_iUnion.2 ⟨x, Metric.mem_ball_self (hη x)⟩)
  have key : ∀ i, P (t i) := fun i => by
    induction i with
    | zero =>
      refine ⟨fun _ => Homeomorph.refl _, continuous_snd, fun _ => rfl, fun v hv i s => ?_⟩
      obtain rfl : v = 0 := le_antisymm (hv.2.trans_eq ht0) hv.1
      rfl
    | succ i ih =>
      obtain ⟨u, hu⟩ := hsub i
      refine hext (u := u) (t i).2.1 ih ?_ ?_ <;> rw [← Real.dist_eq] <;>
        refine (Metric.mem_ball.1 (hu ?_)).le
      exacts [⟨le_rfl, hmono i.le_succ⟩, ⟨hmono i.le_succ, le_rfl⟩]
  obtain ⟨G, hG, hG0, hGF⟩ : P Real.pi := hm m le_rfl ▸ key m
  set v : ℝ → ℝ := fun u => Real.arccos (1 - 2 * u) with hvdef
  have hv : Continuous v := Real.continuous_arccos.comp (by fun_prop)
  refine ⟨fun u => G (v u), hG.comp ((hv.comp continuous_fst).prodMk continuous_snd),
    fun x => ?_, fun u hu i s => ?_⟩
  · show G (v 0) x = x
    simp [hvdef, hG0]
  · have h := hGF (v u) ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩ i s
    have hτv : τ (v u) = u := by
      simp only [hτdef, hvdef]
      rw [Real.cos_arccos (by linarith [hu.2]) (sub_le_self _ (mul_nonneg zero_le_two hu.1))]
      ring
    rwa [hτv, show τ 0 = 0 by simp [hτdef]] at h

/-- A drawing of the first link, moved by a motion that keeps the parameters, draws all links. -/
theorem draws_followingMotion {D : GlFoam.DrawnDiagram} {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hD : FoamCat.Draws D (F 0) h) (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 i p.2)
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, ∃ P : PlaneDiagram n, P.IsProjectionOf (F t))
    {G : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hG : Continuous fun p : ℝ × (ℝ × ℝ) => G p.1 p.2)
    (hG0 : ∀ x, G 0 x = x)
    (hGF : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i s,
      G t (FoamCat.planeProj (F 0 i s)) = FoamCat.planeProj (F t i s))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : FoamCat.Draws D (F t) (h.trans (G t)) :=
  draws_motion hD (fun i => (hF i).continuous) hreg hG hG0 (φ := fun _ _ s => s)
    (fun _ _ => ⟨contDiff_id, fun _ => rfl, fun _ => by simp⟩) (fun _ => continuous_snd)
    (fun _ _ => rfl) hGF ht

end FloerLinks.PlanarStep

end
