/-
Double points and their orders followed along runs with regular projection.
-/
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Proofs.TwinRun
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Switch.Draws

/-!
# Following double points along regular runs

Along a run with regular projection every parameter moves so that double points stay double points
and keep the order of their heights, also in every family with the same shadow.  So families that
order their double points alike at one time of the run do so at every time.

## Main results

* `KhovanovStudies.LasagnaBraid.exists_follow`: the moving parameters.
* `KhovanovStudies.LasagnaBraid.sameOrder_of_regular`: **orders that agree go on agreeing.**
-/

noncomputable section

open GlFoam FoamCat FoamCat.DrawingCode Knot Set
open Diagram (SameParam)
open FloerLinks FurtherProofs.LasagnaBraid
open scoped Manifold ContDiff

namespace KhovanovStudies.LasagnaBraid

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {n : ℕ} {Q R : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {x y : ℝ}

/-- A family of links is jointly smooth. -/
theorem contDiff_of_isLinkFamily (hQ : Link.IsLinkFamily Q) (i : Fin n) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => Q p.1 i p.2 := by
  have h := hQ i
  rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff] at h

/-- Points of a link at different heights have different parameters. -/
theorem not_sameParam_of_height_lt (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) {i j : Fin n}
    {s t : ℝ} (h : L i s 2 < L j t 2) : ¬ SameParam i j s t := by
  rintro ⟨rfl, k, hk⟩
  rw [show s = t + k * (2 * Real.pi) by linarith, (L.periodic i).int_mul] at h
  exact lt_irrefl _ h

/-- **The parameters follow a regular run**: along them projections that are equal stay equal and
different parameters stay different. -/
theorem exists_follow (hQ : Link.IsLinkFamily Q)
    (hreg : ∀ u ∈ Icc x y, ∃ D : Diagram.PlaneDiagram n, D.IsProjectionOf (Q u)) :
    ∃ φ : ℝ → Fin n → ℝ → ℝ, (∀ i, Continuous fun q : ℝ × ℝ => φ q.1 i q.2) ∧
      (∀ u i, Function.Surjective (φ u i)) ∧
      (∀ u ∈ Icc x y, ∀ v ∈ Icc x y, ∀ i s j t,
        planeProj (Q u i (φ u i s)) = planeProj (Q u j (φ u j t)) →
          planeProj (Q v i (φ v i s)) = planeProj (Q v j (φ v j t))) ∧
      ∀ u v i j s t, ¬ SameParam i j (φ u i s) (φ u j t) →
        ¬ SameParam i j (φ v i s) (φ v j t) := by
  let w : ℝ → ℝ := fun r => x + r * (y - x)
  -- the inverse of `w`, constant when the interval is a point
  let r : ℝ → ℝ := fun u => (u - x) / (y - x)
  have hr : ∀ u ∈ Icc x y, r u ∈ Icc (0 : ℝ) 1 ∧ w (r u) = u := fun u hu => by
    refine ⟨⟨div_nonneg (by linarith [hu.1]) (by linarith [hu.1, hu.2]),
      div_le_one_of_le₀ (by linarith [hu.2]) (by linarith [hu.1, hu.2])⟩, ?_⟩
    rcases eq_or_ne y x with h | h
    · subst h
      simp [w, le_antisymm hu.2 hu.1]
    · simp [w, r, div_mul_cancel₀ _ (sub_ne_zero.2 h)]
  have hw : ∀ v ∈ Icc (0 : ℝ) 1, x ≤ y → w v ∈ Icc x y := fun v hv hxy => by
    constructor <;> nlinarith [hv.1, hv.2]
  rcases lt_or_ge y x with hxy | hxy
  · refine ⟨fun _ _ s => s, fun i => continuous_snd, fun _ _ => Function.surjective_id, ?_,
      fun _ _ _ _ _ _ h => h⟩
    intro u hu
    exact absurd (hu.1.trans hu.2) hxy.not_ge
  have hwc : ContDiff ℝ ∞ w := contDiff_const.add (contDiff_id.mul contDiff_const)
  obtain ⟨G, φ, -, -, hφ, hφc, -, hGF⟩ := PlanarStep.exists_planeMotion
    (F := fun r => Q (w r)) (fun i => contDiff_of_isLinkFamily (hQ.comp hwc) i)
    fun v hv => hreg _ (hw v hv hxy)
  refine ⟨fun u => φ (r u), fun i => (hφc i).comp
    (((continuous_fst.sub continuous_const).div_const (y - x)).prodMk continuous_snd),
    fun u i => (hφ (r u) i).surjective, ?_, ?_⟩
  · intro u hu v hv i s j t h
    obtain ⟨hu', eu⟩ := hr u hu
    obtain ⟨hv', ev⟩ := hr v hv
    have h₁ := hGF _ hu' i s
    have h₂ := hGF _ hu' j t
    have h₃ := hGF _ hv' i s
    have h₄ := hGF _ hv' j t
    rw [eu] at h₁ h₂
    rw [ev] at h₃ h₄
    rw [← h₁, ← h₂] at h
    rw [← h₃, ← h₄, (G (r u)).injective h]
  · intro u v i j s t hne hs
    beta_reduce at hne hs ⊢
    obtain ⟨rfl, k, hk⟩ := hs
    refine hne ⟨rfl, k, ?_⟩
    have e : s = t + k * (2 * Real.pi) :=
      (hφ (r v) i).strictMono.injective (by rw [(hφ (r v) i).add_int_mul]; linarith)
    rw [e, (hφ (r u) i).add_int_mul]
    ring

/-- **Orders are kept** along the followed parameters, in every family with the shadow of the
run. -/
theorem height_lt_of_follow (hR : Link.IsLinkFamily R)
    (hshadow : ∀ u ∈ Icc x y, ∀ i θ, planeProj (R u i θ) = planeProj (Q u i θ))
    {φ : ℝ → Fin n → ℝ → ℝ} (hc : ∀ i, Continuous fun q : ℝ × ℝ => φ q.1 i q.2)
    (hproj : ∀ u ∈ Icc x y, ∀ v ∈ Icc x y, ∀ i s j t,
      planeProj (Q u i (φ u i s)) = planeProj (Q u j (φ u j t)) →
        planeProj (Q v i (φ v i s)) = planeProj (Q v j (φ v j t)))
    (hne : ∀ u v i j s t, ¬ SameParam i j (φ u i s) (φ u j t) →
      ¬ SameParam i j (φ v i s) (φ v j t))
    {u v : ℝ} (hu : u ∈ Icc x y) (hv : v ∈ Icc x y) {i j : Fin n} {s t : ℝ}
    (h : planeProj (Q u i (φ u i s)) = planeProj (Q u j (φ u j t)))
    (hlt : R u i (φ u i s) 2 < R u j (φ u j t) 2) :
    R v i (φ v i s) 2 < R v j (φ v j t) 2 := by
  have hcont : ∀ l a, Continuous fun w => R w l (φ w l a) 2 := fun l a =>
    (PiLp.continuous_apply 2 _ (2 : Fin 3)).comp ((contDiff_of_isLinkFamily hR l).continuous.comp
      (continuous_id.prodMk ((hc l).comp (continuous_id.prodMk continuous_const))))
  have hns := not_sameParam_of_height_lt _ hlt
  exact sub_pos.1 ((pos_iff_pos_of_ne_zero
    (f := fun w => R w j (φ w j t) 2 - R w i (φ w i s) 2)
    ((hcont j t).sub (hcont i s)).continuousOn
    (fun w hw e => height_ne (R w)
      (by rw [hshadow w hw, hshadow w hw, hproj u hu w hw i s j t h]) (hne u w i j s t hns)
      (sub_eq_zero.1 e).symm) hu hv).1 (sub_pos.2 hlt))

/-- **Orders that agree go on agreeing** along a run with regular projection. -/
theorem sameOrder_of_regular (hQ : Link.IsLinkFamily Q) (hR : Link.IsLinkFamily R)
    (hreg : ∀ u ∈ Icc x y, ∃ D : Diagram.PlaneDiagram n, D.IsProjectionOf (Q u))
    (hshadow : ∀ u ∈ Icc x y, ∀ i θ, planeProj (R u i θ) = planeProj (Q u i θ)) {u₀ : ℝ}
    (hu₀ : u₀ ∈ Icc x y)
    (h : ∀ i s j t, planeProj (Q u₀ i s) = planeProj (Q u₀ j t) → Q u₀ i s 2 < Q u₀ j t 2 →
      R u₀ i s 2 < R u₀ j t 2) {u : ℝ} (hu : u ∈ Icc x y) (i : Fin n) (s : ℝ) (j : Fin n)
    (t : ℝ) (hst : planeProj (Q u i s) = planeProj (Q u j t)) (hlt : Q u i s 2 < Q u j t 2) :
    R u i s 2 < R u j t 2 := by
  obtain ⟨φ, hc, hs, hproj, hne⟩ := exists_follow hQ hreg
  obtain ⟨s, rfl⟩ := hs u i s
  obtain ⟨t, rfl⟩ := hs u j t
  have h₀ := hproj u hu u₀ hu₀ _ _ _ _ hst
  exact height_lt_of_follow hR hshadow hc hproj hne hu₀ hu h₀
    (h _ _ _ _ h₀ (height_lt_of_follow hQ (fun _ _ _ _ => rfl) hc hproj hne hu hu₀ hst hlt))

end KhovanovStudies.LasagnaBraid

end
