/-
The Sobolev spaces of orbifold forms and of singular connections do not depend on the smooth
reference connection.
-/
import Canon.InstantonFloer.SobolevConnections
import Canon.Lemmas.InstantonFloer.ConeEnergy
import Canon.Lemmas.InstantonFloer.SobolevComparison

/-!
# Independence of the reference connection

A smooth orbifold 1-form `a₀` changes the connection of a bundle to another smooth orbifold
connection `Ǎ₁ + a₀` on the same bundle.  The two Sobolev norms are equivalent on the smooth
orbifold forms, so the two spaces of Sobolev forms are equal, and so are the two spaces of
singular connections.

## Main results

* `InstantonFloer.ConeBundle.shift`: the bundle with the connection `Ǎ₁ + a₀`.
* `InstantonFloer.ConeBundle.exists_sobolevNormSq_shift_le`: the norms are equivalent.
* `InstantonFloer.ConeBundle.sobolevForms_shift`: the Sobolev forms are the same.
* `InstantonFloer.singularConnectionSpace_shift`: the singular connections are the same.
-/

open Matrix Filter MeasureTheory Set
open scoped ContDiff Topology ENNReal NNReal

noncomputable section

namespace InstantonFloer

namespace ConeBundle

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] {S : Set X}
  (B : ConeBundle X S) {p : ℕ}

/-- The plane of the surface has empty interior, so the points off it are dense. -/
theorem dense_compl_plane : Dense {x : Coord | x 2 = 0 ∧ x 3 = 0}ᶜ := by
  refine Dense.mono (fun x hx h => hx h.1) ?_ (s₁ := {x : Coord | x 2 ≠ 0})
  intro x
  have ht : Tendsto (fun t : ℝ => Function.update x 2 t) (𝓝[≠] (x 2)) (𝓝 x) := by
    have hc : Continuous fun t : ℝ => Function.update x 2 t :=
      continuous_const.update 2 continuous_id
    simpa using (hc.tendsto (x 2)).mono_left nhdsWithin_le_nhds
  rcases eq_or_ne (x 2) 0 with h | h
  · refine mem_closure_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin] with t ht'
    simpa [h] using ht'
  · exact subset_closure h

/-- The components of `Ǎ₁ + a₀` obey the law of a connection under a change of chart. -/
theorem cross_connection_add {a₀ : B.Index → TensorField 1} (ha : a₀ ∈ B.forms 1) {i j : B.Index}
    {U : Set Coord} {φ : Coord → Coord} {h : Coord → Matrix (Fin 3) (Fin 3) ℝ} (hU : IsOpen U)
    (hUi : U ⊆ B.coverDomain i) (hm : MapsTo φ U (B.coverDomain j)) (hφ : ContDiffOn ℝ ∞ φ U)
    (hh : ∀ a b, ContDiffOn ℝ ∞ (fun r => h r a b) U)
    (hover : ∀ r ∈ U, B.coverChart j (φ r) = B.coverChart i r)
    (htr : ∀ r ∈ U, B.coverChart i r ∉ S → h r = B.transition i j r (φ r)) {r : Coord} (hr : r ∈ U)
    (μ : Fin 4) (v : Fin 3 → ℝ) :
    crossProduct (∑ ν, jacobian φ r ν μ • B.components a₀ j (φ r) ν) (h r *ᵥ v) =
      h r *ᵥ crossProduct (B.components a₀ i r μ) v := by
  set F : Coord → Fin 3 → ℝ := fun x =>
    crossProduct (∑ ν, jacobian φ x ν μ • B.components a₀ j (φ x) ν) (h x *ᵥ v) -
      h x *ᵥ crossProduct (B.components a₀ i x μ) v
  suffices F r = 0 by
    simp only [F] at this
    exact sub_eq_zero.1 this
  have hF0 : ∀ x ∈ U ∩ {x : Coord | x 2 = 0 ∧ x 3 = 0}ᶜ, F x = 0 := by
    rintro x ⟨hx, hxP⟩
    have hS : B.coverChart i x ∉ S := fun hxS => hxP ((B.coverChart_mem_iff (hUi hx)).1 hxS)
    have e : ∑ ν, jacobian φ x ν μ • B.components a₀ j (φ x) ν =
        h x *ᵥ B.components a₀ i x μ := by
      have hν : ∀ ν, (Equiv.funUnique (Fin 1) (Fin 4)).symm ν = ![ν] := fun ν => by
        funext s; fin_cases s; rfl
      have hc : ∀ k z ν, B.components a₀ k z ν = a₀ k z ![ν] := fun _ _ _ => rfl
      have e0 := ha.2.2.2 i j U φ hU hUi hm hφ hover x hx hS ![μ]
      rw [← (Equiv.funUnique (Fin 1) (Fin 4)).symm.sum_comp] at e0
      simpa [hν, hc, htr x hx hS] using e0
    simp only [F, sub_eq_zero, e]
    rw [htr x hx hS]
    exact (rotation_mulVec (B.transition_mem i j x (hUi hx) (φ x) (hm hx) (hover x hx).symm hS)
      _ _).1
  have hmul : ∀ {u : Coord → Fin 3 → ℝ}, (∀ s, ContDiffOn ℝ ∞ (fun x => u x s) U) →
      ∀ s, ContDiffOn ℝ ∞ (fun x => (h x *ᵥ u x) s) U := fun {u} hu s => by
    simp only [mulVec, dotProduct]
    exact ContDiffOn.sum fun t _ => (hh s t).mul (hu t)
  have hcomp : ∀ k ν s, ContDiffOn ℝ ∞ (fun x => B.components a₀ k x ν s) (B.coverDomain k) :=
    fun k ν s => ha.1 k ![ν] s
  have hsum : ∀ s, ContDiffOn ℝ ∞
      (fun x => (∑ ν, jacobian φ x ν μ • B.components a₀ j (φ x) ν) s) U := fun s => by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact ContDiffOn.sum fun ν _ => (contDiffOn_jacobian hU hφ ν μ).mul ((hcomp j ν s).comp hφ hm)
  have hL : ∀ s, ContDiffOn ℝ ∞ (fun x => crossProduct
      (∑ ν, jacobian φ x ν μ • B.components a₀ j (φ x) ν) (h x *ᵥ v) s) U :=
    contDiffOn_cross (u := fun x => ∑ ν, jacobian φ x ν μ • B.components a₀ j (φ x) ν)
      (v := fun x => h x *ᵥ v) hsum (hmul (u := fun _ => v) fun _ => contDiffOn_const)
  have hR : ∀ s, ContDiffOn ℝ ∞
      (fun x => (h x *ᵥ crossProduct (B.components a₀ i x μ) v) s) U :=
    hmul (u := fun x => crossProduct (B.components a₀ i x μ) v)
      (contDiffOn_cross (u := fun x => B.components a₀ i x μ) (v := fun _ => v)
        (fun t => (hcomp i μ t).mono hUi) fun _ => contDiffOn_const)
  have hFc : ContinuousOn F U :=
    ((contDiffOn_pi.2 hL).continuousOn).sub (contDiffOn_pi.2 hR).continuousOn
  have hcl : r ∈ closure (U ∩ {x : Coord | x 2 = 0 ∧ x 3 = 0}ᶜ) :=
    dense_compl_plane.open_subset_closure_inter hU hr
  have hne : (𝓝[U ∩ {x : Coord | x 2 = 0 ∧ x 3 = 0}ᶜ] r).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 hcl
  have h0 : Tendsto F (𝓝[U ∩ {x : Coord | x 2 = 0 ∧ x 3 = 0}ᶜ] r) (𝓝 0) :=
    Tendsto.congr' (eventually_nhdsWithin_of_forall fun x hx => (hF0 x hx).symm) tendsto_const_nhds
  have h1 : Tendsto F (𝓝[U ∩ {x : Coord | x 2 = 0 ∧ x 3 = 0}ᶜ] r) (𝓝 (F r)) :=
    Tendsto.mono_left (hFc.continuousWithinAt hr) (nhdsWithin_mono r inter_subset_left)
  exact tendsto_nhds_unique h1 h0

/-- The orbifold bundle `B` with the connection `Ǎ₁ + a₀` for a smooth orbifold 1-form `a₀`. -/
def shift (a₀ : B.forms 1) : ConeBundle X S :=
  { B with
    connection := B.connection + B.components (a₀ : B.Index → TensorField 1)
    contDiffOn_connection := fun i μ s => (B.contDiffOn_connection i μ s).add (a₀.2.1 i ![μ] s)
    exists_lift := fun i j x hx y hy he => by
      obtain ⟨U, φ, h, hU, hxU, hUi, hφx, hm, hφ, hh, hall⟩ := B.exists_lift i j x hx y hy he
      refine ⟨U, φ, h, hU, hxU, hUi, hφx, hm, hφ, hh, fun r hr =>
        ⟨(hall r hr).1, (hall r hr).2.1, (hall r hr).2.2.1, (hall r hr).2.2.2.1, fun μ v => ?_⟩⟩
      have h1 := (hall r hr).2.2.2.2 μ v
      have h2 := B.cross_connection_add a₀.2 hU hUi hm hφ hh (fun r hr => (hall r hr).1)
        (fun r hr => (hall r hr).2.2.1) hr μ v
      simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib, map_add, LinearMap.add_apply,
        mulVec_add, h1, h2]
      abel }

/-- A Sobolev norm of zero is zero. -/
theorem sobolevNormSq_sub_self (k : ℕ) (a : B.Index → TensorField p) :
    B.sobolevNormSq k (a - a) = 0 := by
  have hz : ∀ G A l, iterCovDeriv G A (0 : TensorField p) l = 0 := by
    intro G A l
    induction l with
    | zero => rfl
    | succ l ih =>
      funext r idx
      simp [iterCovDeriv, covDeriv, ih, partialDeriv]
  rw [sub_self]
  refine Finset.sum_eq_zero fun l _ => ?_
  have he : ∀ x, B.energyDensity l (0 : B.Index → TensorField p) x = 0 := fun x => by
    simp [energyDensity, hz, tensorLengthSq]
  simp [he]

/-- The smooth orbifold forms are of every class `Ľ²_k`. -/
theorem forms_le_sobolevForms (p k : ℕ) : B.forms p ≤ B.sobolevForms p k := fun b hb =>
  Submodule.subset_span ⟨hb.2.1, fun _ => ⟨b, hb⟩,
    by simp only [sobolevNormSq_sub_self]; exact tendsto_const_nhds,
    fun _ _ => TendstoUniformlyOn.tendstoLocallyUniformlyOn
      fun _ hu => Eventually.of_forall fun _ _ _ => refl_mem_uniformity hu⟩

/-- In some orbifold chart over each point, the covariant derivatives by one smooth connection of
a form are bounded by those by another, with one constant for all points. -/
theorem exists_chartEnergy_le {A A' : B.Index → Coord → Fin 4 → Fin 3 → ℝ}
    (hA : ∀ i μ s, ContDiffOn ℝ ∞ (fun x => A i x μ s) (B.coverDomain i))
    (hA' : ∀ i μ s, ContDiffOn ℝ ∞ (fun x => A' i x μ s) (B.coverDomain i)) (k p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ B.forms p, ∀ x, ∃ i, ∃ r ∈ B.coverDomain i, B.coverChart i r = x ∧
      ∀ l ≤ k, tensorLengthSq (B.metric i r) (iterCovDeriv (B.metric i) (A' i) (a i) l r) /
          p.factorial ≤
        C * ∑ j ∈ Finset.range (k + 1),
          tensorLengthSq (B.metric i r) (iterCovDeriv (B.metric i) (A i) (a i) j r) /
            p.factorial := by
  obtain ⟨T, i, K, hK, hcover⟩ := B.exists_finite_compact_cover
  choose C hC0 hC using fun (t : T) (l : ℕ) =>
    exists_tensorLengthSq_iterCovDeriv_le (B.isOpen_coverDomain (i t)) (B.contDiffOn_metric _)
      (B.posDef_metric _) (hA (i t)) (B.contDiffOn_metric _) (B.posDef_metric _) (hA' (i t))
      (isSmoothOperator_id (p := p) _) (hK t t.2).1 (hK t t.2).2 l
  refine ⟨∑ t : T, ∑ l ∈ Finset.range (k + 1), C t l,
    Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun l _ => hC0 t l, fun a ha x => ?_⟩
  obtain ⟨t, ht, r, hr, hrx⟩ := hcover x
  refine ⟨i t, r, (hK t ht).2 hr, hrx, fun l hl => ?_⟩
  have hpos : ∀ j, 0 ≤ tensorLengthSq (B.metric (i t) r)
      (iterCovDeriv (B.metric (i t)) (A (i t)) (a (i t)) j r) := fun j =>
    tensorLengthSq_nonneg (B.posDef_metric _ r ((hK t ht).2 hr)) _
  rw [← Finset.sum_div, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine (hC ⟨t, ht⟩ l (a (i t)) (contDiffOn_form ha (i t)) r hr).trans (mul_le_mul ?_
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (Nat.succ_le_succ hl))
      fun j _ _ => hpos j) (Finset.sum_nonneg fun j _ => hpos j)
    (Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun l _ => hC0 t l))
  refine le_trans ?_ (Finset.single_le_sum (f := fun t : T => ∑ l ∈ Finset.range (k + 1), C t l)
    (fun t _ => Finset.sum_nonneg fun l _ => hC0 t l) (Finset.mem_univ ⟨t, ht⟩))
  exact Finset.single_le_sum (fun l _ => hC0 _ l) (Finset.mem_range.2 (Nat.lt_succ_of_le hl))

/-- Bounds on the energy densities integrate to a bound on the Sobolev norms. -/
theorem sum_lintegral_le {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {k : ℕ}
    {f g : ℕ → Y → ℝ≥0∞} (hg : ∀ j, AEMeasurable (g j) μ) {C : ℝ≥0}
    (h : ∀ l ≤ k, f l ≤ᵐ[μ] fun x => C * ∑ j ∈ Finset.range (k + 1), g j x) :
    ∑ l ∈ Finset.range (k + 1), ∫⁻ x, f l x ∂μ ≤
      ((k + 1) * C : ℝ≥0) * ∑ j ∈ Finset.range (k + 1), ∫⁻ x, g j x ∂μ := by
  calc ∑ l ∈ Finset.range (k + 1), ∫⁻ x, f l x ∂μ
      ≤ ∑ _l ∈ Finset.range (k + 1), ∫⁻ x, C * ∑ j ∈ Finset.range (k + 1), g j x ∂μ :=
        Finset.sum_le_sum fun l hl => lintegral_mono_ae (h l (Nat.le_of_lt_succ
          (Finset.mem_range.1 hl)))
    _ = _ := by
        rw [Finset.sum_const, Finset.card_range, lintegral_const_mul' _ _ ENNReal.coe_ne_top,
          lintegral_finsetSum' _ fun j _ => hg j, nsmul_eq_mul]
        push_cast
        ring

/-- The Sobolev norms for `Ǎ₁` and `Ǎ₁ + a₀` are equivalent on the smooth orbifold forms. -/
theorem exists_sobolevNormSq_shift_le (a₀ : B.forms 1) (k p : ℕ) :
    ∃ C : ℝ≥0, ∀ a ∈ B.forms p, (B.shift a₀).sobolevNormSq k a ≤ C * B.sobolevNormSq k a ∧
      B.sobolevNormSq k a ≤ C * (B.shift a₀).sobolevNormSq k a := by
  let _ : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  obtain ⟨C₁, -, hC₁⟩ := B.exists_chartEnergy_le B.contDiffOn_connection
    (A' := (B.shift a₀).connection) (B.shift a₀).contDiffOn_connection k p
  obtain ⟨C₂, -, hC₂⟩ := B.exists_chartEnergy_le (A := (B.shift a₀).connection)
    (B.shift a₀).contDiffOn_connection B.contDiffOn_connection k p
  have key : ∀ (B₁ B₂ : ℕ → X → ℝ≥0∞) (e₁ e₂ : (i : B.Index) → ℕ → Coord → ℝ),
      (∀ i, ∀ r ∈ B.coverDomain i, B.coverChart i r ∉ S → ∀ l,
        B₁ l (B.coverChart i r) = ENNReal.ofReal (e₁ i l r) ∧
          B₂ l (B.coverChart i r) = ENNReal.ofReal (e₂ i l r) ∧ 0 ≤ e₁ i l r) →
      ∀ C : ℝ, (∀ x, ∃ i, ∃ r ∈ B.coverDomain i, B.coverChart i r = x ∧
        ∀ l ≤ k, e₂ i l r ≤ C * ∑ j ∈ Finset.range (k + 1), e₁ i j r) →
      ∀ l ≤ k, B₂ l ≤ᵐ[B.volume.restrict Sᶜ]
        fun x => (C.toNNReal : ℝ≥0∞) * ∑ j ∈ Finset.range (k + 1), B₁ j x := by
    intro B₁ B₂ e₁ e₂ he C hC l hl
    filter_upwards [ae_restrict_mem B.isClosed_surface.measurableSet.compl] with x hx
    obtain ⟨i, r, hr, rfl, hle⟩ := hC x
    rw [(he i r hr hx l).2.1, Finset.sum_congr rfl fun j _ => (he i r hr hx j).1,
      ← ENNReal.ofReal_sum_of_nonneg fun j _ => (he i r hr hx j).2.2, ← ENNReal.ofReal]
    rw [← ENNReal.ofReal_mul' (Finset.sum_nonneg fun j _ => (he i r hr hx j).2.2)]
    exact ENNReal.ofReal_le_ofReal (hle l hl)
  refine ⟨(k + 1) * (C₁.toNNReal + C₂.toNNReal), fun a ha => ?_⟩
  have hn : ∀ (B' : ConeBundle X S) (b : B'.Index → TensorField p) (i : B'.Index) (r : Coord) l,
      r ∈ B'.coverDomain i → 0 ≤ B'.chartEnergy l b i r := fun B' b i r l hr =>
    div_nonneg (tensorLengthSq_nonneg (B'.posDef_metric i r hr) _) (Nat.cast_nonneg _)
  have h₁ := key (fun l => B.energyDensity l a) (fun l => (B.shift a₀).energyDensity l a)
    (fun i l r => B.chartEnergy l a i r) (fun i l r => (B.shift a₀).chartEnergy l a i r)
    (fun i r hr hS l => ⟨energyDensity_eq ha l hr hS,
      energyDensity_eq (B := B.shift a₀) ha l hr hS, hn B a i r l hr⟩) C₁ (hC₁ a ha)
  have h₂ := key (fun l => (B.shift a₀).energyDensity l a) (fun l => B.energyDensity l a)
    (fun i l r => (B.shift a₀).chartEnergy l a i r) (fun i l r => B.chartEnergy l a i r)
    (fun i r hr hS l => ⟨energyDensity_eq (B := B.shift a₀) ha l hr hS,
      energyDensity_eq ha l hr hS, hn (B.shift a₀) a i r l hr⟩) C₂ (hC₂ a ha)
  constructor
  · refine (sum_lintegral_le (fun j => aemeasurable_energyDensity ha j) h₁).trans ?_
    exact mul_le_mul' (ENNReal.coe_le_coe.2 (mul_le_mul_right (le_add_of_nonneg_right
      zero_le) _)) le_rfl
  · refine (sum_lintegral_le (fun j => aemeasurable_energyDensity (B := B.shift a₀) ha j)
      h₂).trans ?_
    exact mul_le_mul' (ENNReal.coe_le_coe.2 (mul_le_mul_right (le_add_of_nonneg_left
      zero_le) _)) le_rfl

/-- The spaces of Sobolev forms for `Ǎ₁` and `Ǎ₁ + a₀` are equal. -/
theorem sobolevForms_shift (a₀ : B.forms 1) (p k : ℕ) :
    (B.shift a₀).sobolevForms p k = B.sobolevForms p k := by
  obtain ⟨C, hC⟩ := B.exists_sobolevNormSq_shift_le a₀ k p
  refine congrArg (Submodule.span ℝ) (Set.ext fun b => and_congr_right fun _ =>
    exists_congr fun a => and_congr_left fun _ => ⟨fun h => ?_, fun h => ?_⟩)
  · have h' := ENNReal.Tendsto.const_mul h (.inr (ENNReal.coe_ne_top (r := C)))
    rw [mul_zero] at h'
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h' (fun _ => zero_le)
      fun mn => (hC _ ((B.forms p).sub_mem (a mn.1).2 (a mn.2).2)).2
  · have h' := ENNReal.Tendsto.const_mul h (.inr (ENNReal.coe_ne_top (r := C)))
    rw [mul_zero] at h'
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h' (fun _ => zero_le)
      fun mn => (hC _ ((B.forms p).sub_mem (a mn.1).2 (a mn.2).2)).1

end ConeBundle

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] {S : Set X}

/-- The space of singular connections does not depend on the smooth reference connection. -/
theorem singularConnectionSpace_shift (B : ConeBundle X S) (a₀ : B.forms 1) (k : ℕ) :
    singularConnectionSpace (B.shift a₀) k = singularConnectionSpace B k := by
  have hdir : ((B.shift a₀).sobolevForms 1 k).map (B.shift a₀).components =
      (B.sobolevForms 1 k).map B.components := by rw [B.sobolevForms_shift a₀ 1 k]; rfl
  have hmem : B.connection + B.components (a₀ : B.Index → TensorField 1) ∈
      singularConnectionSpace B k := by
    rw [singularConnectionSpace, AffineSubspace.mem_mk', vsub_eq_sub, add_sub_cancel_left]
    exact Submodule.mem_map_of_mem (B.forms_le_sobolevForms 1 k a₀.2)
  rw [singularConnectionSpace, hdir]
  have he := AffineSubspace.mk'_eq hmem
  rw [singularConnectionSpace, AffineSubspace.direction_mk'] at he
  exact he

end InstantonFloer
