/-
Families of one-forms with unit periods along a path of pointed curves.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Connection.Variation
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.Rauch.DualLoops
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Periods.BilinearRatio
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Periods.Family
import Canon.Lemmas.FurtherNotions.Ghost.OneCurve

/-!
# Families of one-forms with unit periods

Along a smooth path of pointed curves the holomorphic one-forms with unit periods on a Lagrangian
subgroup have expansions at the points which are differentiable in time.  Along a motion with
expansions `ℓ` the expansions `w` of such a form change by `-d (ℓ w)` and by the combination of the
normalised forms of the second kind which cancels the poles: this is **Rauch's variation**.

## Main results

* `FurtherNotions.Ghost.hasDerivAt_coeff_of_const_periods`: Rauch's variation.
* `FurtherNotions.Ghost.exists_unitPeriodFamily`: the families.
-/

open Set Filter Topology HahnSeries AlgebraicTopology BordismB FarTopology.ConformalBlocks
open StableMappingClass.Moduli
open CFT.InsertionData (powerTuples)
open FarTopology.ConformalBlocks.Connection (residueSum)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.Ghost

/-- A holomorphic one-form is holomorphic on every set. -/
theorem isHolomorphicFormOn_of_mem {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [ChartedSpace ℂ X] {θ : CovectorField X}
    (h : θ ∈ holomorphicForms X) (Q : Set X) : IsHolomorphicFormOn θ Q := fun e he => by
  obtain ⟨g, hg, hgu⟩ := h e he
  exact ⟨g, hg.mono (image_mono (inter_subset_inter_right _ (subset_univ _))),
    fun x hx => hgu x ⟨hx.1, mem_univ x⟩⟩

variable {S : MarkedSurface} {m : ℕ} {c : ℝ → PointedCurve S m} {t : ℝ}
  {L : Submodule ℤ (singularCohomologyB ℤ S.surface.carrier ℤ 1)}

/-- **Rauch's variation**: along a motion with expansions `ℓ` the expansions `w` of a smooth family
of holomorphic one-forms with constant periods over a basis of `L` change by `-d (ℓ w)` and by the
combination of the normalised forms of the second kind which cancels the poles. -/
theorem hasDerivAt_coeff_of_const_periods (hc : PointedCurve.IsSmoothPath c)
    (hL : S.surface.IsCupLagrangian L) {n : ℕ}
    {a : Fin n → singularCohomologyB ℤ S.surface.carrier ℤ 1} {γ : Fin n → ℝ → S.surface.carrier}
    (ha : Submodule.span ℤ (range a) = L) (hγ : ∀ i, IsDualLoop S.surface (a i) (γ i))
    {θ : ℝ → CovectorField S.surface.carrier} (hθ : IsSmoothFormFamilyAt θ t)
    (hhol : ∀ᶠ τ in 𝓝 t, letI := (c τ).complexStructure.chartedSpace
      θ τ ∈ holomorphicForms S.surface.carrier)
    {r : Fin n → ℂ} (hr : ∀ i, ∀ᶠ τ in 𝓝 t, pathIntegral (θ τ) (γ i) = r i)
    {w : ℝ → PointIndex S m → LaurentSeries ℂ}
    (hw : ∀ᶠ τ in 𝓝 t, ∀ i, IsFormExpansion (θ τ) ((c τ).insertion.coord i) (w τ i))
    {V : ∀ y : S.surface.carrier, TangentSpace (𝓡 2) y} {ℓ : PointIndex S m → LaurentSeries ℂ}
    (hV : PointedCurve.IsMotion c t V ℓ) {M : ℕ}
    (hM : ∀ j, ∀ k : ℤ, k < -(M : ℤ) → (ℓ j).coeff k = 0)
    {η : PointIndex S m → ℕ → CovectorField S.surface.carrier}
    {C : PointIndex S m → ℕ → PointIndex S m → LaurentSeries ℂ}
    (hη : ∀ i q, letI := (c t).complexStructure.chartedSpace
      IsHolomorphicFormOn (η i q) {(c t).point i}ᶜ ∧
        HasZeroPeriods S.surface (η i q) {(c t).point i}ᶜ L)
    [DecidableEq (PointIndex S m)]
    (hexp : ∀ i q j, IsFormExpansion (η i q) ((c t).insertion.coord j) (C i q j))
    (hpol : ∀ i q j, ∀ k : ℤ, k < 0 →
      (C i q j).coeff k = if j = i ∧ k = -((q : ℤ) + 2) then 1 else 0)
    (i : PointIndex S m) (k : ℤ) :
    HasDerivAt (fun τ => (w τ i).coeff k) (((-Connection.differential (ℓ * w t) -
      ∑ j, ∑ q ∈ Finset.range M, ((q + 1 : ℂ) * (ℓ j * w t j).coeff (-(q + 1 : ℤ))) • C j q :
        PointIndex S m → LaurentSeries ℂ) i).coeff k) t := by
  have hwp : ∀ᶠ τ in 𝓝 t, w τ ∈ powerTuples _ := by
    filter_upwards [hhol, hw] with τ hτ hwτ j
    let := (c τ).complexStructure.chartedSpace
    have : RiemannSurface S.surface.carrier := (c τ).complexStructure.isRiemannSurface
    let P : CFT.InsertionData S.surface.carrier (PointIndex S m) := (c τ).insertion
    obtain ⟨d, hd0, hd⟩ := exists_isFormExpansion_of_isHolomorphicFormOn P (i := j) hτ
      isOpen_univ (mem_univ _)
    rw [(hwτ j).unique (c τ).complexStructure.hasRegularCharts (P.2 j).1
      (zero_mem_coord_target P j) hd]
    exact hd0
  have hfam : ∀ y ∉ range fun i => (c t).point i, IsHolomorphicFamilyNear c θ t y := fun y _ =>
    hθ.isHolomorphicFamilyNear hhol y
  choose C' E hC' hE hEc using fun j => exists_isFormExpansion_variation hc hV j j
    (hhol.mono fun τ hτ => let := (c τ).complexStructure.chartedSpace
      isHolomorphicFormOn_of_mem hτ _) (fun y _ => hθ y)
    (hw.mono fun τ hτ => hτ j) (N := 0) (hwp.mono fun τ hτ => hτ j)
  have hC'0 : ∀ j, ∀ k < 0, (C' j).coeff k = 0 := fun j k hk =>
    (hC' j k).unique ((hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq
      (hwp.mono fun τ hτ => hτ j k hk))
  have hper : HasZeroPeriods S.surface (formVariation θ t V) (range fun i => (c t).point i)ᶜ L := by
    intro b hb δ hδ hδr
    obtain ⟨z, hz⟩ := exists_pathIntegral_eq_sum ha hγ hb
    refine (hasDerivAt_pathIntegral_family hfam hV hδ.1 hδ.2.1 hδr).unique
      ((hasDerivAt_const t (∑ i, z i * r i)).congr_of_eventuallyEq ?_)
    filter_upwards [hhol, eventually_all.2 hr] with τ hτ hrτ
    rw [hz (c τ).complexStructure _ hτ δ hδ]
    exact Finset.sum_congr rfl fun i _ => by rw [hrτ i]
  let := (c t).complexStructure.chartedSpace
  have : RiemannSurface S.surface.carrier := (c t).complexStructure.isRiemannSurface
  set P : CFT.InsertionData S.surface.carrier (PointIndex S m) := (c t).insertion
  have hC := (c t).complexStructure.hasRegularCharts
  have hs := (c t).complexStructure.contMDiffOn_chart
  have hsub : ∀ p, (range P.point)ᶜ ⊆ ({(c t).point p}ᶜ : Set S.surface.carrier) :=
    fun p x hx h => hx ⟨p, h.symm⟩
  have hη' : ∀ p q, IsHolomorphicFormOn (η p q) (range P.point)ᶜ ∧
      HasZeroPeriods S.surface (η p q) (range P.point)ᶜ L := fun p q => by
    refine ⟨fun e he => ?_, fun a ha γ hγ hr => (hη p q).2 a ha γ hγ (hr.trans (hsub p))⟩
    obtain ⟨g, hg, hgu⟩ := (hη p q).1 e he
    exact ⟨g, hg.mono (image_mono (inter_subset_inter_right _ (hsub p))),
      fun x hx => hgu x ⟨hx.1, hsub p hx.2⟩⟩
  have hwt := hwp.self_of_nhds
  have hE0 := expansion_eq_sum_of_form P hC hs
    (fun θ hθ h0 => eq_zero_of_hasZeroPeriods_compl (c t).complexStructure hL
      (finite_range _) hθ h0) hη' hexp hpol
    (isHolomorphicFormOn_formVariation hfam hV) hper (E := E) hE
    (fun q => by rw [hEc, hC'0 q _ (by norm_num)]; norm_num) (fun _ => M) fun q k hk => by
      rw [hEc, hC'0 q k (by omega), zero_add, LaurentSeries.coeff_mul_eq_zero_of_lt (a := 0)
        (b := -(M : ℤ)) (hwt q) (hM q) (by omega), mul_zero]
  refine (hC' i k).congr_deriv ?_
  have h := congrArg (fun f => (f i).coeff k) hE0
  simp only [hEc, Finset.sum_apply, HahnSeries.coeff_sum, Pi.smul_apply, HahnSeries.coeff_smul,
    smul_eq_mul] at h
  simp only [Pi.sub_apply, Pi.neg_apply, HahnSeries.coeff_sub, HahnSeries.coeff_neg,
    Connection.coeff_differential, Finset.sum_apply, HahnSeries.coeff_sum, Pi.smul_apply,
    HahnSeries.coeff_smul, smul_eq_mul, Pi.mul_apply]
  have hsum : ∀ x, ∑ q ∈ Finset.range M,
      ((C' x).coeff (-((q : ℤ) + 2)) + ((-((q : ℤ) + 2) + 1 : ℤ) : ℂ) *
        (w t x * ℓ x).coeff (-((q : ℤ) + 2) + 1)) * (C x q i).coeff k =
      -∑ q ∈ Finset.range M,
        (q + 1 : ℂ) * (ℓ x * w t x).coeff (-(q + 1 : ℤ)) * (C x q i).coeff k := fun x => by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [hC'0 x _ (by omega), show -((q : ℤ) + 2) + 1 = -(q + 1 : ℤ) by ring, mul_comm (ℓ x)]
    push_cast
    ring
  simp only [hsum, Finset.sum_neg_distrib] at h
  rw [mul_comm (ℓ i)]
  linear_combination h

/-- **One-forms with unit periods move in families** near every time of a smooth path, and their
expansions vary by Rauch's formula. -/
theorem exists_unitPeriodFamily (hc : PointedCurve.IsSmoothPath c) (t : ℝ)
    (hL : S.surface.IsCupLagrangian L) [DecidableEq (PointIndex S m)] :
    ∃ (g : ℕ) (θ : ℝ → Fin g → CovectorField S.surface.carrier)
      (w : ℝ → Fin g → PointIndex S m → LaurentSeries ℂ),
      (∀ᶠ τ in 𝓝 t, HasUnitPeriods (c τ) L (θ τ)) ∧
      (∀ᶠ τ in 𝓝 t, ∀ j i, IsFormExpansion (θ τ j) ((c τ).insertion.coord i) (w τ j i)) ∧
      (∀ τ j, w τ j ∈ powerTuples _) ∧
      ∀ (V : ∀ y : S.surface.carrier, TangentSpace (𝓡 2) y) (ℓ : PointIndex S m → LaurentSeries ℂ),
        PointedCurve.IsMotion c t V ℓ → ∀ M : ℕ, (∀ j, ∀ k : ℤ, k < -(M : ℤ) → (ℓ j).coeff k = 0) →
        ∀ (η : PointIndex S m → ℕ → CovectorField S.surface.carrier)
          (C : PointIndex S m → ℕ → PointIndex S m → LaurentSeries ℂ),
        (∀ i q, letI := (c t).complexStructure.chartedSpace
          IsHolomorphicFormOn (η i q) {(c t).point i}ᶜ ∧
            HasZeroPeriods S.surface (η i q) {(c t).point i}ᶜ L) →
        (∀ i q j, IsFormExpansion (η i q) ((c t).insertion.coord j) (C i q j)) →
        (∀ i q j, ∀ k : ℤ, k < 0 →
          (C i q j).coeff k = if j = i ∧ k = -((q : ℤ) + 2) then 1 else 0) →
        ∀ j i k, HasDerivAt (fun τ => (w τ j i).coeff k) (((-Connection.differential (ℓ * w t j) -
          ∑ i, ∑ q ∈ Finset.range M, ((q + 1 : ℂ) * (ℓ i * w t j i).coeff (-(q + 1 : ℤ))) • C i q :
            PointIndex S m → LaurentSeries ℂ) i).coeff k) t := by
  obtain ⟨n, -, a, b, γ, δ, -, ha, hsa, -, -, hγ, -, -⟩ :=
    exists_isPeriodRatio (c t).complexStructure hL hL
  obtain ⟨θ, hθ, hhol, hunit⟩ :=
    exists_isSmoothFormFamilyAt_unit_periods hc t hL n a γ ha hsa fun i => (hγ i).1
  have hexp : ∀ τ j i, ∃ d : LaurentSeries ℂ, (∀ k < 0, d.coeff k = 0) ∧
      ((letI := (c τ).complexStructure.chartedSpace
        θ j τ ∈ holomorphicForms S.surface.carrier) →
          IsFormExpansion (θ j τ) ((c τ).insertion.coord i) d) := fun τ j i => by
    let := (c τ).complexStructure.chartedSpace
    have : RiemannSurface S.surface.carrier := (c τ).complexStructure.isRiemannSurface
    let P : CFT.InsertionData S.surface.carrier (PointIndex S m) := (c τ).insertion
    by_cases h : θ j τ ∈ holomorphicForms S.surface.carrier
    · obtain ⟨d, hd0, hd⟩ := exists_isFormExpansion_of_isHolomorphicFormOn P (i := i) h
        isOpen_univ (mem_univ _)
      exact ⟨d, hd0, fun _ => hd⟩
    · exact ⟨0, fun _ _ => rfl, fun h' => absurd h' h⟩
  choose w hw0 hw using hexp
  have hwe : ∀ j, ∀ᶠ τ in 𝓝 t, ∀ i, IsFormExpansion (θ j τ) ((c τ).insertion.coord i) (w τ j i) :=
    fun j => (hhol j).mono fun τ hτ i => hw τ j i hτ
  refine ⟨n, fun τ j => θ j τ, w, ?_, eventually_all.2 hwe, fun τ j i => hw0 τ j i,
    fun V ℓ hV M hM η C hη hC hpol j => hasDerivAt_coeff_of_const_periods hc hL hsa
      (fun i => (hγ i).1) (hθ j) (hhol j) (fun i => hunit i j) (hwe j) hV hM hη hC hpol⟩
  filter_upwards [eventually_all.2 hhol, eventually_all.2 fun i => eventually_all.2 (hunit i)]
    with τ hτ hu
  exact ⟨hτ, a, γ, ha, hsa, fun i => (hγ i).1, hu⟩

end FurtherNotions.Ghost

end
