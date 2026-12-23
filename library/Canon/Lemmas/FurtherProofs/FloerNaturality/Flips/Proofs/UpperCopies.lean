/-
Circles on the upper face of a lens over the boundary of a side.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.Bounds
import Canon.Lemmas.FurtherProofs.FloerNaturality.Bumps.Proofs.BallGauges
import Canon.Lemmas.FurtherProofs.FloerNaturality.Bumps.Proofs.SideExtension
import Canon.Lemmas.FurtherProofs.FloerNaturality.Flips.Proofs.LensBoundary

/-!
# Circles on the upper face of a lens

A circle of the boundary of a side that dies outside the side has a copy on the upper face of the
lens, and this copy dies above the lens: everything outside the side is pushed up there by the flow.
So a local cocycle that extends over the part above the lens has a potential on the copy.

## Main results

* `FurtherProofs.FloerNaturality.killed_of_bounds`: circles that die in a set;
* `FurtherProofs.FloerNaturality.SideReading.Lens.killed_of_extendsOff`: copies of circles.
-/

noncomputable section

open CategoryTheory Set Filter Function Canon FloerAnalysis IsLocalCocycle
  FurtherTheory.FloerNaturality
open scoped Manifold ContDiff Topology

universe u v

namespace FurtherProofs.FloerNaturality

open BasedSurface

/-- A circle that dies in a set kills the local cocycles of the set. -/
theorem killed_of_bounds {F : BasedSurface} {M : Type*} [TopologicalSpace M] {i : C(F, M)}
    {A : Set M} {hA : ∀ x, i x ∈ A} {γ : SimpleClosedCurve (𝓡 2) F}
    (h : (dyingLoops i hA).Bounds γ) {G : Type} [Group G] {φ : M → M → G} (hφ : IsCocycleOn φ A) :
    Killed (fun x y => φ (i x) (i y)) γ.range := by
  have hφi : IsLocalCocycle fun x y => φ (i x) (i y) := hφ.isLocalCocycle_comp i.continuous hA
  have hker : dyingLoops i hA ≤ (hφi.holonomy F.point).ker := fun l hl => by
    obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective l
    have h1 := holonomy_map hφ (f := fun x => (⟨i x, hA x⟩ : A)) (by fun_prop) p
    exact h1.symm.trans ((congrArg _ hl).trans (map_one _))
  obtain ⟨C⟩ := γ.nonempty_cutAndCap
  obtain ⟨u, hu⟩ := exists_potential_band hφi (h.mono hker) C.isAnnularBand_band C.band_core
  refine ⟨u, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact nhdsWithin_le_nhds (hu _ ⟨_, C.band_core t⟩)

variable {X : BasedThreeManifold} {C : Type u} [Category.{v} C] {S : SideFunctor X C}
  {T : BendTheory C} {V : BasedSide X}

namespace SideReading.Lens

variable {R : SideReading S T} (L : R.Lens V)

/-- **Copies on the upper face.** Let a local cocycle of the boundary of the lens extend over the
part off the lens without a set below the surface. It has a potential on the copy on the upper face
of each circle that dies outside the side. -/
theorem killed_of_extendsOff {N : Set X.carrier} (hN : ∀ x ∈ N, x ≠ X.basepoint → L.time x < 0)
    {G : Type} [Group G] {ψ : R.surface L.side → R.surface L.side → G} (h : R.ExtendsOff N L.side ψ)
    {γ : SimpleClosedCurve (𝓡 2) (R.surface V)} (hγ : ∀ t, 0 < L.height (γ t))
    (hB : (T.upper (R.pair V)).Bounds γ) {γ' : SimpleClosedCurve (𝓡 2) (R.surface L.side)}
    (hγ' : ∀ t, R.incl L.side (γ' t) = L.flow (2 + 2 * L.height (γ t)) (R.incl V (γ t))) :
    Killed ψ γ'.range := by
  obtain ⟨φ, u, hφ, hu⟩ := h
  have hΦ := L.isCollared.isFlowOf
  have hT := L.contMDiff_time.continuous
  have hw : L.time X.basepoint = 0 := R.incl_point V ▸ L.time_incl _
  have hN' : ∀ {y}, 0 < L.time y → y ∉ N := fun {y} h0 hy =>
    (hN y hy (by rintro rfl; exact h0.ne' hw)).not_gt h0
  have hI : Icc (0 : ℝ) 4 ⊆ Icc (-16) 16 := Icc_subset_Icc (by norm_num) (by norm_num)
  have h2 : ∀ t, 2 + 2 * L.height (γ t) ∈ Icc (0 : ℝ) 4 := fun t =>
    ⟨by linarith [hγ t], by linarith [(L.isLensHeight.mem_Icc (γ t)).2]⟩
  -- everything outside the side is pushed up
  let P : X.carrier → X.carrier := fun y => L.flow (max 0 (4 - L.time y)) y
  have hPc : Continuous P :=
    hΦ.continuous.comp ((continuous_const.max (continuous_const.sub hT)).prodMk continuous_id)
  have hP : ∀ {t}, t ∈ Icc (0 : ℝ) 4 → ∀ x, P (L.flow t (R.incl V x)) = L.flow 4 (R.incl V x) := by
    intro t ht x
    simp only [P]
    rw [L.time_flow (hI ht), max_eq_right (by linarith [ht.2]), ← hΦ.map_add, sub_add_cancel]
  have hPV : MapsTo P V.carrierᶜ (closure L.side.carrier \ N) := fun y hy => by
    have h4 : 4 ≤ L.time (P y) := by
      have h0 : 0 ≤ L.time y := not_lt.1 fun h => hy (L.carrier_eq.ge h)
      rcases le_total 4 (L.time y) with h | h
      · simp only [P]
        rwa [max_eq_left (by linarith), hΦ.map_zero]
      · rw [← L.flow_foot (hI ⟨h0, h⟩), hP ⟨h0, h⟩, L.time_flow (hI ⟨by norm_num, le_rfl⟩)]
    refine ⟨subset_closure (by_contra fun hn => ?_), hN' (by linarith)⟩
    obtain ⟨x, t, ht, h0, hx⟩ := L.compl_side.le hn
    rw [← hx, L.time_flow (Icc_subset_Icc (by norm_num) (by norm_num) ht)] at h4
    exact (L.mem_Ioo_of_nonneg h0).2.not_ge h4
  have hVc : ∀ x, R.incl V x ∈ V.carrierᶜ := fun x hx =>
    (L.time_incl x).not_lt (L.carrier_eq.le hx)
  obtain ⟨m, hm⟩ := killed_of_bounds (hA := hVc) (R.upper_pair V hVc ▸ hB)
    (hφ.comap hPc.continuousOn hPV)
  -- the way from the upper face
  let H : ℝ × R.surface L.side → X.carrier := fun q =>
    L.flow (q.1 * (4 - L.time (R.incl L.side q.2))) (R.incl L.side q.2)
  have hi : Continuous fun q : ℝ × R.surface L.side => R.incl L.side q.2 := by fun_prop
  have hH : Continuous H := hΦ.continuous.comp
    ((continuous_fst.mul (continuous_const.sub (hT.comp hi))).prodMk hi)
  have hHt : ∀ τ t, H (τ, γ' t) = L.flow (τ * (4 - (2 + 2 * L.height (γ t))) +
      (2 + 2 * L.height (γ t))) (R.incl V (γ t)) := fun τ t => by
    simp only [H]
    rw [hγ', L.time_flow (hI (h2 t))]
    exact (hΦ.map_add _ _ _).symm
  have hHA : MapsTo H (Icc 0 1 ×ˢ γ'.range) (closure L.side.carrier \ N) := by
    rintro ⟨τ, _⟩ ⟨hτ, t, rfl⟩
    have h3 := h2 t
    set s := 2 + 2 * L.height (γ t)
    have hs : 0 < s := by linarith [hγ t]
    have h4 : 0 ≤ τ * (4 - s) := mul_nonneg hτ.1 (sub_nonneg.2 h3.2)
    have h5 : τ * (4 - s) + s ∈ Icc (-16 : ℝ) 16 := by
      constructor <;> nlinarith [hτ.2, h3.2]
    refine ⟨?_, hN' ?_⟩
    · rcases h4.eq_or_lt with h0 | h0
      · rw [hHt, ← h0, zero_add, ← hγ']
        exact R.incl_mem_closure _
      · refine subset_closure (by_contra fun hn => ?_)
        obtain ⟨x, r, hr, hr0, hx⟩ := L.compl_side.le hn
        rw [hHt, L.flow_eq_flow_iff (Icc_subset_Icc (by norm_num) (by norm_num) hr) h5] at hx
        obtain ⟨rfl, rfl⟩ := hx
        have := (L.isFold.mem_Icc_of_le_apply (c := -L.height (γ t)) (by linarith [hγ t])
          (by linarith)).2
        linarith
    · rw [hHt, L.time_flow h5]
      linarith
  obtain ⟨v, -, hv⟩ := hφ.exists_gauge_of_homotopy hH.continuousOn hHA
  -- back to the circle of the surface
  let f : R.surface L.side → R.surface V := fun z => L.foot (R.incl L.side z)
  have hf : ∀ t, f (γ' t) = γ t := fun t => by
    simp only [f]
    rw [hγ', L.foot_flow (hI (h2 t))]
  have hfc : ContinuousOn f γ'.range := L.continuousOn_foot.comp
    (R.incl L.side).continuous.continuousOn (by
      rintro _ ⟨t, rfl⟩
      rw [mem_preimage, hγ', L.time_flow (hI (h2 t))]
      exact hI (h2 t))
  have hfm : MapsTo f γ'.range γ.range := by
    rintro _ ⟨t, rfl⟩
    exact ⟨t, (hf t).symm⟩
  have hPH : ∀ t, P (R.incl V (f (γ' t))) = H (1, γ' t) := fun t => by
    have h3 := hP ⟨le_rfl, by norm_num⟩ (γ t)
    rw [hΦ.map_zero] at h3
    rw [hf, h3, hHt, one_mul, sub_add_cancel]
  have hH0 : ∀ z, H (0, z) = R.incl L.side z := fun z => by
    simp only [H, zero_mul, hΦ.map_zero]
  refine ⟨fun z => u z * (v z)⁻¹ * m (f z), ?_⟩
  rintro _ ⟨t, rfl⟩
  have hz : γ' t ≠ (R.surface L.side).point := fun h => by
    have h3 := L.time_flow (hI (h2 t)) (γ t)
    rw [← hγ', h, R.incl_point, hw] at h3
    linarith [hγ t]
  filter_upwards [nhdsWithin_le_nhds (hu _ hz), hv _ ⟨t, rfl⟩,
    ((hfc _ ⟨t, rfl⟩).tendsto_nhdsWithin hfm).eventually (hm _ (hfm ⟨t, rfl⟩)),
    self_mem_nhdsWithin] with _ h3 h4 h5 ⟨t', ht'⟩
  subst ht'
  simp only [hPH] at h5
  rw [h5, h4, h3, hH0, hH0]
  group

end SideReading.Lens

end FurtherProofs.FloerNaturality

end
