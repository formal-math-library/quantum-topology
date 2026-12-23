/-
Maps of the sphere to the circle that wind around two of a number of discs.
-/
import Canon.Lemmas.GaugeAnalysis.Closure.Discs
import Canon.Lemmas.FurtherProofs.PropertyP.Flipped.Proofs.RootParity
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Topology.CircleMapExtension

/-!
# Maps of the sphere that wind around two discs

Let disjoint discs be given on the sphere.  For any two of them there is a map of the sphere less
their centres to the circle which winds around these two and no other one: in the plane which is
left when the centre of one disc is removed, it is the direction from the centre of the other.

## Main results

* `FurtherProofs.PropertyP.exists_map_of_discs`
-/

noncomputable section

open Set Function Topology Metric GaugeAnalysis.Closure

namespace FurtherProofs.PropertyP

/-- A map to the circle which is the identity on a loop has no square root there. -/
private theorem not_hasRootOn_of_loop {S : Type*} [TopologicalSpace S] {a : S → Circle} {K : Set S}
    (c : C(Circle, S)) (hc : ∀ u, c u ∈ K) (ha : ∀ u, a (c u) = u) : ¬ HasRootOn a K := by
  rintro ⟨s, hs, h⟩
  let b : C(Circle, Circle) := ⟨s ∘ c, hs.comp_continuous c.continuous hc⟩
  have h1 := Circle.degree_zpow_mul_zpow b b 1 1
  have h2 : (⟨fun z => b z ^ (1 : ℤ) * b z ^ (1 : ℤ), by fun_prop⟩ : C(Circle, Circle)) =
      ContinuousMap.id Circle := ContinuousMap.ext fun u => by
    simpa [b, sq, ha] using h _ (hc u)
  rw [h2, Circle.degree_id] at h1
  omega

/-- A map of the punctured plane to the circle has a square root if it has one on a circle about
the puncture. -/
private theorem hasRootOn_compl_zero {g : ℂ → Circle} (hg : ContinuousOn g {0}ᶜ) {r : ℝ}
    (hr : 0 < r) (h : HasRootOn g (sphere 0 r)) : HasRootOn g {0}ᶜ := by
  classical
  obtain ⟨s, hs, hsq⟩ := h
  have hA : ∀ w : ({0}ᶜ : Set ℂ), 0 < ‖(w : ℂ)‖ := fun w => norm_pos_iff.2 w.2
  have hA' : ∀ w : ({0}ᶜ : Set ℂ), ‖(w : ℂ)‖ ≠ 0 := fun w => (hA w).ne'
  have hc : Continuous fun x : unitInterval × ({0}ᶜ : Set ℂ) =>
      (((1 - x.1 : ℝ) * (r / ‖(x.2 : ℂ)‖) + x.1 : ℝ) : ℂ) * x.2 := by
    have h1 : Continuous fun x : unitInterval × ({0}ᶜ : Set ℂ) => r / ‖(x.2 : ℂ)‖ :=
      continuous_const.div (by fun_prop) fun x => hA' x.2
    fun_prop
  let H : C(unitInterval × ({0}ᶜ : Set ℂ), Circle) :=
    ⟨fun x => g ((((1 - x.1 : ℝ) * (r / ‖(x.2 : ℂ)‖) + x.1 : ℝ) : ℂ) * x.2),
      hg.comp_continuous hc fun x => by
        refine mul_ne_zero (Complex.ofReal_ne_zero.2 (ne_of_gt ?_)) x.2.2
        have h1 := div_pos hr (hA x.2)
        rcases x.1.2.1.eq_or_lt with h2 | h2
        · rw [← h2]
          simpa using h1
        · exact add_pos_of_nonneg_of_pos
            (mul_nonneg (sub_nonneg.2 x.1.2.2) h1.le) h2⟩
  have hf : ∀ w : ({0}ᶜ : Set ℂ), ((r / ‖(w : ℂ)‖ : ℝ) : ℂ) * w ∈ sphere (0 : ℂ) r := fun w => by
    rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg
      (div_pos hr (hA w)).le, div_mul_cancel₀ _ (hA' w)]
  let f : C(({0}ᶜ : Set ℂ), Circle) := ⟨fun w => s (((r / ‖(w : ℂ)‖ : ℝ) : ℂ) * w),
    hs.comp_continuous (by
      have h1 : Continuous fun x : ({0}ᶜ : Set ℂ) => r / ‖(x : ℂ)‖ :=
        continuous_const.div (by fun_prop) hA'
      fun_prop) hf⟩
  have h0 : ∀ w, H (0, w) = f w ^ ((2 : ℕ) : ℤ) := fun w => by
    rw [zpow_natCast]
    refine Eq.trans ?_ (hsq _ (hf w)).symm
    simp [H]
  have cov := Circle.isCoveringMap_zpow_natCast two_pos
  let L := cov.liftHomotopy H f h0
  have hL : ∀ w, L (1, w) ^ 2 = g w := fun w => by
    have h1 := congrFun (cov.liftHomotopy_lifts H f h0) (1, w)
    rw [← zpow_natCast]
    refine h1.trans ?_
    simp [H]
  refine ⟨fun w => if hw : w ∈ ({0}ᶜ : Set ℂ) then L (1, ⟨w, hw⟩) else 1,
    continuousOn_iff_continuous_domRestrict.2 ?_, fun w hw => ?_⟩
  · refine (L.continuous.comp (Continuous.prodMk_right (1 : unitInterval))).congr fun w => ?_
    rw [domRestrict_apply, dif_pos w.2]
    rfl
  · exact (congrArg (· ^ 2) (dif_pos hw)).trans (hL ⟨w, hw⟩)

/-- A map of the plane to the circle has a square root. -/
private theorem hasRootOn_univ {g : ℂ → Circle} (hg : Continuous g) : HasRootOn g univ := by
  obtain ⟨t, ht⟩ := Circle.exp_surjective (g 0)
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (⟨g, hg⟩ : C(ℂ, Circle)) 0 t ht
  refine ⟨fun w => Circle.exp (F w / 2), by fun_prop, fun w _ => ?_⟩
  rw [← Circle.exp_nsmul, nsmul_eq_mul]
  refine (congrArg _ ?_).trans (congrFun hF w)
  push_cast
  ring

/-- The sphere less a point is a plane. -/
theorem exists_chart (p : Surface.standard 0) :
    ∃ e : OpenPartialHomeomorph (Surface.standard 0) ℂ, e.source = {p}ᶜ ∧ e.target = univ := by
  have hfin : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  let h : Surface.standard 0 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    Homeomorph.setCongr Surface.standard_zero_eq_sphere
  refine ⟨(h.toOpenPartialHomeomorph.trans (stereographic' 2 (h p))).transHomeomorph
    Complex.orthonormalBasisOneI.repr.symm.toHomeomorph, ?_, by simp⟩
  ext x
  simp

/-- **Maps that wind around two discs.**  For any two of a number of disjoint discs on the sphere
there is a map to the circle, continuous away from the centres of the two, which has no square root
just on the circles in these two. -/
theorem exists_map_of_discs {n : ℕ} (d : Discs 0 n) {k k₀ : Fin n} (hk : k ≠ k₀) :
    ∃ a : Surface.standard 0 → ℂ, ContinuousOn a {d.disc k 0, d.disc k₀ 0}ᶜ ∧ (∀ x, ‖a x‖ = 1) ∧
      ∀ i r, 0 < r → (HasRootOn a (d.disc i '' sphere 0 r) ↔ i ≠ k ∧ i ≠ k₀) := by
  obtain ⟨e, hes, het⟩ := exists_chart (d.disc k₀ 0)
  set p := d.disc k 0
  have hp : p ∈ e.source := hes ▸ fun h => hk (d.eq_of_disc_eq h).1
  let a : Surface.standard 0 → Circle := fun x => Jordan.dir (e x - e p)
  have ha : ContinuousOn a {p, d.disc k₀ 0}ᶜ := by
    refine Jordan.continuousOn_dir.comp
      ((e.continuousOn.mono fun x hx => ?_).sub continuousOn_const) fun x hx => ?_
    · rw [hes]
      exact fun h => hx (.inr h)
    · refine sub_ne_zero.2 fun h => hx (.inl (e.injOn ?_ hp h))
      rw [hes]
      exact fun h => hx (.inr h)
  have hsymm : Continuous e.symm := continuousOn_univ.1 (het ▸ e.continuousOn_symm)
  have hmem : ∀ z, e.symm z ∈ e.source := fun z => e.map_target (het ▸ mem_univ z)
  have hinv : ∀ z, e (e.symm z) = z := fun z => e.right_inv (het ▸ mem_univ z)
  -- round circles in the plane that lie in the two discs
  have hloop : ∀ i, i = k ∨ i = k₀ → ∃ ρ : ℝ, 0 < ρ ∧ ∀ u : Circle,
      e.symm (e p + ρ * u) ∈ range (d.disc i) := by
    rintro i (rfl | rfl)
    · have h1 : e.symm ⁻¹' range (d.disc i) ∈ 𝓝 (e p) :=
        ((d.isOpenEmbedding i).isOpen_range.preimage hsymm).mem_nhds (by
          rw [mem_preimage, e.left_inv hp]
          exact mem_range_self _)
      obtain ⟨ρ, hρ, h2⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h1
      exact ⟨ρ, hρ, fun u => h2 (sphere_subset_closedBall (Circle.add_mul_mem_sphere hρ.le u))⟩
    · have : CompactSpace (Surface.standard 0) := (isOfType_standard 0).compactSpace
      have h1 : IsCompact (e '' (range (d.disc i))ᶜ) :=
        (d.isOpenEmbedding i).isOpen_range.isClosed_compl.isCompact.image_of_continuousOn
          (e.continuousOn.mono (hes ▸ compl_subset_compl.2
            (singleton_subset_iff.2 (mem_range_self _))))
      obtain ⟨ρ, hρ⟩ := h1.isBounded.subset_closedBall (e p)
      refine ⟨|ρ| + 1, by positivity, fun u => by_contra fun h => ?_⟩
      have h2 := hρ (mem_image_of_mem e h)
      rw [hinv, mem_closedBall, mem_sphere.1 (Circle.add_mul_mem_sphere (by positivity) u)] at h2
      linarith [le_abs_self ρ]
  refine ⟨fun x => a x, continuous_subtype_val.comp_continuousOn ha, fun x => Circle.norm_coe _,
    fun i r hr => ?_⟩
  rw [← hasRootOn_comp_iff (d.isOpenEmbedding i).isEmbedding]
  refine Iff.trans (hasRootOn_coe_iff (α := a ∘ d.disc i)) ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hi
    have hi' : i = k ∨ i = k₀ := by tauto
    obtain ⟨ρ, hρ, h1⟩ := hloop i hi'
    have h2 := hasRootOn_compl_zero (ha.comp (d.isOpenEmbedding i).continuous.continuousOn
      fun w hw h => hw (h.elim (fun h => (d.eq_of_disc_eq h).2)
        fun h => (d.eq_of_disc_eq h).2)) hr h
    have h3 := (hasRootOn_comp_iff (d.isOpenEmbedding i).isEmbedding (a := fun x => (a x : ℂ))).1
      ((hasRootOn_coe_iff (α := a ∘ d.disc i)).2 h2)
    refine not_hasRootOn_of_loop ⟨fun u : Circle => e.symm (e p + ρ * u), hsymm.comp (by fun_prop)⟩
      (fun u => ?_) (fun u => ?_) (hasRootOn_coe_iff.1 h3)
    · obtain ⟨w, hw⟩ := h1 u
      refine ⟨w, fun h0 => ?_, hw⟩
      obtain rfl : w = 0 := h0
      rcases hi' with rfl | rfl
      · have h4 := congrArg e hw
        rw [hinv] at h4
        exact mul_ne_zero (Complex.ofReal_ne_zero.2 hρ.ne') u.coe_ne_zero (left_eq_add.1 h4)
      · exact (hes ▸ hmem _ : e.symm (e p + ρ * u) ∈ ({d.disc i 0}ᶜ : Set _)) hw.symm
    · show Jordan.dir (e (e.symm (e p + ρ * u)) - e p) = u
      rw [hinv, add_sub_cancel_left, Jordan.dir_ofReal_mul hρ]
  · refine (hasRootOn_univ (ha.comp_continuous (d.isOpenEmbedding i).continuous
      fun w hw => ?_)).imp fun s hs => ⟨hs.1.mono (subset_univ _), fun x _ => hs.2 x trivial⟩
    exact hw.elim (fun h1 => h.1 (d.eq_of_disc_eq h1).1) fun h1 => h.2 (d.eq_of_disc_eq h1).1

end FurtherProofs.PropertyP

end
