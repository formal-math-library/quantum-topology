/-
Discs of a setting of compactness as maps of the open half plane.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.EndDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.SeenDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.SeveralPlaces
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.NearMoved

/-!
# Discs as maps of the open half plane

The restriction of a disc to the open half plane is a curve there, whose energy is the difference
of the actions of its ends.  Discs that converge to a building of two levels converge as such maps,
seen from the places of its discs.  Places move apart when the images of one point leave the compact
sets.

## Main results

* `KnotContact.Compactness.HasCylinderEnds.energy_eq`: the energy of a disc.
* `KnotContact.Compactness.IsEndDisc.isCurve_toComplex`,
  `KnotContact.Compactness.IsEndDisc.energy_toComplex`: discs on the open half plane.
* `KnotContact.Compactness.IsEndDisc.eq_one_of_smul`: discs that are cylinders there.
* `KnotContact.Compactness.TendstoStar.tendsto_halfMap`,
  `KnotContact.Compactness.TendstoStar.tendsto_move`: convergence there.
-/

open Bornology Filter MeasureTheory Metric Set Topology UpperHalfPlane
open scoped MatrixGroups

noncomputable section

namespace KnotContact.Compactness

variable {ι κ : Type*} {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι} {T : Target}
  {c : ι} {w : ℂ → Phase}

/-- **The energy of a disc** is the difference of the actions of its ends. -/
theorem HasCylinderEnds.energy_eq {Z : Finset ℝ} {e : ℝ → ι} (h : IsSetting 𝒯 L R V) (hT : T ∈ 𝒯)
    (hw : HasCylinderEnds T L R V Z c e w) :
    T.energy upperHalf {z | ∀ a ∈ Z, z ≠ (a : ℂ)} w =
      ENNReal.ofReal (V.action c - ∑ a ∈ Z, V.action (e a)) := by
  have h₁ : Tendsto (fun m : ℕ => ((m : ℝ) + 1, 1 / ((m : ℝ) + 1))) atTop (atTop ×ˢ 𝓝[>] 0) :=
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).prodMk
      (tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        Eventually.of_forall fun m => mem_Ioi.2 Nat.one_div_pos_of_nat⟩)
  set O : ℕ → Set ℂ := fun m =>
    ball 0 ((m : ℝ) + 1) \ ⋃ a : Z, closedBall ((a : ℝ) : ℂ) (1 / ((m : ℝ) + 1)) with hO
  have h₂ : Monotone O := fun m k hmk => by
    have h₃ : (m : ℝ) + 1 ≤ k + 1 := by exact_mod_cast Nat.succ_le_succ hmk
    exact sdiff_subset_sdiff (ball_subset_ball h₃) (iUnion_mono fun a =>
      closedBall_subset_closedBall (one_div_le_one_div_of_le (by positivity) h₃))
  have h₃ : {z | ∀ a ∈ Z, z ≠ (a : ℂ)} = ⋃ m, O m := by
    ext z
    simp only [hO, mem_iUnion, Set.mem_sdiff, mem_ball_zero_iff, mem_ofPred_eq, mem_closedBall,
      not_exists, not_le]
    constructor
    · intro hz
      have h₄ : ∀ᶠ q : ℝ × ℝ in atTop ×ˢ 𝓝[>] 0, ‖z‖ < q.1 ∧ ∀ a : Z, q.2 < dist z (a : ℝ) :=
        (tendsto_fst.eventually (eventually_gt_atTop _)).and (eventually_all.2 fun a =>
          tendsto_snd.eventually (nhdsWithin_le_nhds (gt_mem_nhds (dist_pos.2 (hz a a.2)))))
      exact (h₁.eventually h₄).exists
    · rintro ⟨m, -, hm⟩ a ha rfl
      exact (hm ⟨a, ha⟩).not_ge (by simpa using (Nat.one_div_pos_of_nat (α := ℝ) (n := m)).le)
  refine tendsto_nhds_unique ?_ ((ENNReal.tendsto_ofReal hw.tendsto_energy).comp h₁ |>.congr'
    ((h₁.eventually (hw.eventually_energy_eq h hT)).mono fun m hm => hm.2.symm))
  rw [h₃, Target.energy, iUnion_inter, setLIntegral_iUnion_of_directed _
    (Monotone.directed_le fun m k hmk => inter_subset_inter_left _ (h₂ hmk))]
  exact tendsto_atTop_iSup fun m k hmk => lintegral_mono_set (inter_subset_inter_left _ (h₂ hmk))

/-- Discs as maps of the open half plane. -/
theorem IsEndDisc.exists_halfMap {b : κ → ℝ} {e : κ → ι} (hw : IsEndDisc T L R V b c e w) :
    ∃ W : HalfMap, ∀ z : ℍ, W z = w z :=
  ⟨⟨fun z => w z, hw.continuousOn.1.comp_continuous continuous_coe fun z =>
    ⟨z.im_pos.le, fun _ => ne_ofReal_of_im_pos z.im_pos _⟩⟩, fun _ => rfl⟩

/-- A disc that is a cylinder on the open half plane, up to a Möbius transformation, has one
puncture. -/
theorem IsEndDisc.eq_one_of_smul (h : IsSetting 𝒯 L R V) {m : ℕ} {b : Fin m → ℝ} {e : Fin m → ι}
    (hw : IsEndDisc T L R V b c e w) {i : ι} {ρ₀ : ℝ} (hρ : 0 < ρ₀) {g : SL(2, ℝ)}
    (hV : ∀ z : ℍ, w z = scaleFibre ρ₀ (V.map i (g • z : ℍ))) : m = 1 := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    rw [← Matrix.det_fin_two]
    exact g.2
  have hg (z : ℍ) : ((g • z : ℍ) : ℂ) = (g 0 0 * z + g 0 1) / (g 1 0 * z + g 1 1) := by
    rw [coe_specialLinearGroup_apply]
    simp
  generalize g 0 0 = α, g 0 1 = β, g 1 0 = γ, g 1 1 = δ at hdet hg
  have hV' (z : ℂ) (hz : 0 < z.im) : 0 < ((α * z + β) / (γ * z + δ) : ℂ).im ∧
      w z = scaleFibre ρ₀ (V.map i ((α * z + β) / (γ * z + δ))) := by
    have h₁ := hg ⟨z, hz⟩
    have h₂ := hV ⟨z, hz⟩
    rw [h₁] at h₂
    exact ⟨h₁ ▸ (g • (⟨z, hz⟩ : ℍ)).im_pos, h₂⟩
  have hv {x : ℝ} (h₁ : α * x + β ≠ 0) (h₂ : γ * x + δ ≠ 0) : ∃ y : ℝ, y ≠ 0 ∧
      Tendsto (fun z : ℂ => (α * z + β) / (γ * z + δ)) (𝓝 x) (𝓝 y) := by
    refine ⟨(α * x + β) / (γ * x + δ), div_ne_zero h₁ h₂, ?_⟩
    have h₃ : ContinuousAt (fun z : ℂ => (α * z + β) / (γ * z + δ)) x :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by exact_mod_cast h₂)
    simpa using h₃.tendsto
  obtain rfl | hγ := eq_or_ne γ 0
  · have hα : α ≠ 0 := by rintro rfl; simp at hdet
    have hδ : δ = α⁻¹ := eq_inv_of_mul_eq_one_right (by simpa using hdet)
    subst hδ
    refine hw.eq_one_of_eq h hρ (x₀ := -β / α) (a := fun t => α ^ 2 * t) hV'
      (fun x hx => hv (fun h₁ => hx ?_) (by simpa)) (fun t _ => ?_) (Or.inl ?_)
    · rw [eq_div_iff hα]
      linarith
    · have hα' : (α : ℂ) ≠ 0 := by exact_mod_cast hα
      push_cast
      field_simp
      ring
    · refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · simpa using ((continuous_const_mul (α ^ 2)).tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        exact mul_pos (by positivity) ht
  · have hα : α = 0 := by
      by_contra hα
      obtain ⟨s, hs, h₁⟩ := hw.exists_top
      have h₂ : ((α / γ : ℝ) : ℂ) ∈ upperHalf ∧ ((α / γ : ℝ) : ℂ) ≠ 0 :=
        ⟨by simp [upperHalf], Complex.ofReal_ne_zero.2 (div_ne_zero hα hγ)⟩
      have h₃ : Tendsto (fun t : ℝ => ((α * (t * Complex.I) + β) / (γ * (t * Complex.I) + δ) : ℂ))
          atTop (𝓝 (α / γ : ℝ)) := by
        have h₃ : ContinuousAt (fun y : ℂ => (α + β * y) / (γ + δ * y)) 0 :=
          ContinuousAt.div (by fun_prop) (by fun_prop) (by simpa using hγ)
        have h₄ : Tendsto (fun t : ℝ => (t * Complex.I : ℂ)⁻¹) atTop (𝓝 0) :=
          tendsto_inv₀_cobounded.comp (tendsto_mul_I.mono_right inf_le_left)
        have h₅ := h₃.tendsto.comp h₄
        rw [mul_zero, add_zero, mul_zero, add_zero, ← Complex.ofReal_div] at h₅
        refine h₅.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with t ht
        have h₆ : (t * Complex.I : ℂ) ≠ 0 := by simpa using ht.ne'
        rw [Function.comp_apply, ← mul_div_mul_right _ _ h₆]
        simp only [add_mul, mul_assoc, inv_mul_cancel₀ h₆, mul_one]
      have h₄ : Tendsto (fun t : ℝ => w (t * Complex.I)) atTop
          (𝓝 (scaleFibre ρ₀ (V.map i (α / γ : ℝ)))) := by
        have h₄ := ((h.continuousOn_map i) _ ⟨h₂.2, h₂.1⟩).tendsto.comp (tendsto_nhdsWithin_iff.2
          ⟨h₃, by
            filter_upwards [eventually_gt_atTop 0] with t ht
            have h₅ := (hV' (t * Complex.I) (by simpa)).1
            exact ⟨by simpa using ne_ofReal_of_im_pos h₅ 0, h₅.le⟩⟩)
        refine (h₄.fst_nhds.prodMk_nhds (h₄.snd_nhds.const_smul ρ₀)).congr' ?_
        filter_upwards [eventually_gt_atTop 0] with t ht
        rw [(hV' (t * Complex.I) (by simpa)).2]
        rfl
      exact h.not_tendsto_relDist_map c (Or.inr tendsto_id) hs h₄
        (smul_ne_zero hρ.ne' (h.map_snd_ne_zero _ h₂.1 h₂.2)) (h₁.comp tendsto_mul_I)
    subst hα
    have hβ : β = -γ⁻¹ := by
      field_simp
      linarith
    subst hβ
    refine hw.eq_one_of_eq h hρ (x₀ := -δ / γ) (a := fun t => (γ ^ 2)⁻¹ * t⁻¹) hV'
      (fun x hx => hv (by simpa) fun h₁ => hx ?_) (fun t ht => ?_) (Or.inr ?_)
    · rw [eq_div_iff hγ]
      linarith
    · have hγ' : (γ : ℂ) ≠ 0 := by exact_mod_cast hγ
      have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
      push_cast
      field_simp
      ring_nf
      simp
    · exact tendsto_inv_nhdsGT_zero.const_mul_atTop (by positivity)

section

variable {W : HalfMap} (hW : ∀ z : ℍ, W z = w z)
include hW

theorem toComplex_eventuallyEq {z : ℂ} (hz : 0 < z.im) : W.toComplex =ᶠ[𝓝 z] w := by
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hz] with y hy
  rw [HalfMap.toComplex, hW, ofComplex_apply_of_im_pos hy]

/-- Discs as curves on the open half plane. -/
theorem IsEndDisc.isCurve_toComplex {b : κ → ℝ} {e : κ → ι} (hw : IsEndDisc T L R V b c e w) :
    IsCurve T.acs L univ {z | 0 < z.im} W.toComplex := by
  obtain ⟨-, Z, e', -, -, hw⟩ := hw
  have h₁ {z : ℂ} (hz : 0 < z.im) : z ∈ {z | ∀ a ∈ Z, z ≠ (a : ℂ)} ∩ upperHalf :=
    ⟨fun a _ => ne_ofReal_of_im_pos hz a, hz.le⟩
  have h₂ {z : ℂ} (hz : 0 < z.im) := toComplex_eventuallyEq hW hz
  refine ⟨isOpen_upperHalfPlaneSet, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_,
    by simp [mapsTo_empty]⟩
  · refine (ContDiffAt.congr_of_eventuallyEq ?_ (h₂ hz.1)).contDiffWithinAt
    exact hw.contDiffOn.contDiffAt (inter_mem (hw.isOpen.mem_nhds (h₁ hz.1).1)
      (upperHalf_mem_nhds hz.1))
  · rw [(h₂ hz.1).eq_of_nhds]
    exact hw.mapsTo (h₁ hz.1)
  · rw [fderivWithin_univ, (h₂ hz.1).fderiv_eq, (h₂ hz.1).eq_of_nhds, ← fderivWithin_upperHalf hz.1]
    exact hw.holomorphic z (h₁ hz.1)

/-- The energy of a disc as a map of the open half plane. -/
theorem IsEndDisc.energy_toComplex [Fintype κ] (h : IsSetting 𝒯 L R V) (hT : T ∈ 𝒯) {b : κ → ℝ}
    {e : κ → ι} (hw : IsEndDisc T L R V b c e w) : ∑ i, V.action (e i) ≤ V.action c ∧
      T.energy univ {z | 0 < z.im} W.toComplex =
        ENNReal.ofReal (V.action c - ∑ i, V.action (e i)) := by
  obtain ⟨hb, Z, e', hZ, he, hw⟩ := hw
  rw [sum_eq_sum_of_range_eq hb hZ he, ← hw.energy_eq h hT]
  refine ⟨hw.sum_action_le h hT, ?_⟩
  have h₁ : volume {z : ℂ | z.im = 0} = 0 :=
    Measure.addHaar_submodule volume (LinearMap.ker Complex.imLm) fun h => by
      have h₁ : Complex.I ∈ LinearMap.ker Complex.imLm := h ▸ Submodule.mem_top
      simp at h₁
  have h₂ : ({z | ∀ a ∈ Z, z ≠ (a : ℂ)} ∩ upperHalf : Set ℂ) =ᵐ[volume] {z | 0 < z.im} := by
    refine Filter.eventuallyEq_set.2 ?_
    filter_upwards [compl_mem_ae_iff.2 h₁] with z hz
    exact ⟨fun h => h.2.lt_of_ne' hz, fun h => ⟨fun a _ => ne_ofReal_of_im_pos h a, h.le⟩⟩
  rw [Target.energy, Target.energy, setLIntegral_congr h₂, inter_univ]
  refine setLIntegral_congr_fun isOpen_upperHalfPlaneSet.measurableSet fun z hz => ?_
  have h₃ := toComplex_eventuallyEq hW hz
  simp only [Target.density, fderivWithin_univ, h₃.fderiv_eq, h₃.eq_of_nhds,
    fderivWithin_upperHalf hz]

end

section Places

variable {α : Type*} {l : Filter α}

/-- Places move apart when they leave the compact sets of the half plane. -/
theorem tendsto_cocompact_iff_smul {g : α → SL(2, ℝ)} :
    Tendsto g l (cocompact SL(2, ℝ)) ↔ Tendsto (fun n => g n • I) l (cocompact ℍ) := by
  have h := isProperMap_iff_tendsto_cocompact.1 isProperMap_smul_I
  exact ⟨h.2.comp, fun h' => (tendsto_comap_iff.2 h').mono_right (comap_cocompact_le h.1)⟩

/-- Places may be exchanged. -/
theorem tendsto_cocompact_symm {g g' : α → SL(2, ℝ)}
    (h : Tendsto (fun n => (g n)⁻¹ * g' n) l (cocompact SL(2, ℝ))) :
    Tendsto (fun n => (g' n)⁻¹ * g n) l (cocompact SL(2, ℝ)) := by
  simpa [Function.comp_def] using
    (Homeomorph.inv SL(2, ℝ)).isClosedEmbedding.tendsto_cocompact.comp h

/-- The half plane seen from the place `w`. -/
theorem coe_toSL2R_inv_smul (w z : ℍ) : (((toSL2R w)⁻¹ • z : ℍ) : ℂ) = (z - w.re) / w.im := by
  have h := coe_toSL2R_smul w ((toSL2R w)⁻¹ • z)
  rw [smul_inv_smul] at h
  rw [h, add_sub_cancel_right, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 w.im_pos.ne')]

/-- Points that run to the boundary leave the compact sets of the half plane. -/
theorem tendsto_cocompact_of_coe {v : α → ℍ}
    (h : (∃ x : ℝ, Tendsto (fun n => (v n : ℂ)) l (𝓝 x)) ∨
      Tendsto (fun n => (v n : ℂ)) l (cobounded ℂ)) : Tendsto v l (cocompact ℍ) := by
  obtain ⟨x, h⟩ | h := h
  · refine (hasBasis_cocompact.tendsto_right_iff).2 fun K hK => ?_
    have h₁ : ((↑) '' K : Set ℂ)ᶜ ∈ 𝓝 (x : ℂ) := by
      refine (hK.image continuous_coe).isClosed.isOpen_compl.mem_nhds ?_
      rintro ⟨z, -, hz⟩
      exact ne_ofReal_of_im_pos z.im_pos x hz
    filter_upwards [h h₁] with n hn hn' using hn ⟨_, hn', rfl⟩
  · rw [Metric.cobounded_eq_cocompact] at h
    exact (tendsto_comap_iff.2 h).mono_right (comap_cocompact_le continuous_coe)

/-- Points that converge in the half plane do not leave its compact sets. -/
theorem not_tendsto_cocompact_of_coe [l.NeBot] {v : α → ℍ} {z : ℂ} (hz : 0 < z.im)
    (h : Tendsto (fun n => (v n : ℂ)) l (𝓝 z)) : ¬ Tendsto v l (cocompact ℍ) := by
  have h₁ : Tendsto v l (𝓝 ⟨z, hz⟩) := isEmbedding_coe.tendsto_nhds_iff.2 h
  exact h₁.not_tendsto (disjoint_nhds_cocompact _)

end Places

section Convergence

variable {κ κ₁ : Type*} {D : ℕ → Set ℂ} {a : ℕ → κ → ℝ} {u : ℕ → ℂ → Phase} {b : κ → ℝ}
  {w : ℂ → Phase}

/-- Discs that converge at all points converge as maps of the open half plane. -/
theorem TendstoDisc.tendsto_halfMap (hu : TendstoDisc D a u b w) {U : ℕ → HalfMap}
    (hU : ∀ n (z : ℍ), U n z = u n z) {W : HalfMap} (hW : ∀ z : ℍ, W z = w z)
    (hW' : ∀ z, W z ∈ punctured)
    (hD : ∀ ε > 0, ∀ᶠ n in atTop, ∀ z : ℍ, ‖(z : ℂ)‖ ≤ ε⁻¹ → ε ≤ z.im → (z : ℂ) ∈ D n) :
    Tendsto U atTop (𝓝 W) := by
  refine tendsto_iff_isNearMap.2 fun ε hε => ?_
  obtain ⟨δ, hδ, h₁⟩ := exists_isNearMap_of_relDist hW' hε
  filter_upwards [hu.near ε hε δ hδ, hD ε hε] with n h₂ h₃
  refine h₁ _ fun z hz hz' => ?_
  rw [hU, hW]
  refine h₂ z (h₃ z hz hz') fun i => hz'.trans ?_
  simpa using Complex.im_le_norm ((z : ℂ) - b i)

variable {f : κ → κ₁} {A : Set κ₁} {b : κ₁ → ℝ} {b' : κ → ℝ} {w' : κ₁ → ℂ → Phase}
  {q t s r : ℕ → κ₁ → ℝ} {U : ℕ → HalfMap} {W : HalfMap}

/-- The discs converge to the upper disc of the building as maps of the open half plane. -/
theorem TendstoStar.tendsto_halfMap [Finite κ₁] (hu : TendstoStar f A a u b w b' w' q t s r)
    (hU : ∀ n (z : ℍ), U n z = u n z) (hW : ∀ z : ℍ, W z = w z) (hW' : ∀ z, W z ∈ punctured) :
    Tendsto U atTop (𝓝 W) := by
  refine hu.top.tendsto_halfMap hU hW hW' fun ε hε => ?_
  have h₁ : ∀ᶠ n in atTop, ∀ i, r n i ≤ ε := eventually_all.2 fun i => by
    by_cases hi : i ∈ A
    · exact (hu.tendsto_radius i hi).1.eventually_le_const hε
    · obtain ⟨j, rfl, -⟩ := hu.existsUnique i hi
      exact .of_forall fun n => (hu.free j hi n).2.trans_le hε.le
  filter_upwards [h₁] with n h₁ z _ hz
  refine ⟨z.im_pos.le, fun i => ⟨ne_ofReal_of_im_pos z.im_pos _, (h₁ i).trans (hz.trans ?_)⟩⟩
  simpa using Complex.im_le_norm ((z : ℂ) - q n i)

/-- Seen from their places, the discs converge to the lower discs as maps of the open half plane. -/
theorem TendstoStar.tendsto_move (hu : TendstoStar f A a u b w b' w' q t s r) {i : κ₁} (hi : i ∈ A)
    (hU : ∀ n (z : ℍ), U n z = u n z) {v : ℕ → ℍ} (hv : ∀ n, (v n : ℂ) = q n i + t n i * Complex.I)
    (hW : ∀ z : ℍ, W z = w' i z) (hW' : ∀ z, W z ∈ punctured) :
    Tendsto (fun n => (U n).move (toSL2R (v n)) (s n i)) atTop (𝓝 W) := by
  refine (hu.lower i hi).tendsto_halfMap (fun n z => ?_) hW hW' fun ε hε => ?_
  · have h₁ : (v n).re = q n i ∧ (v n).im = t n i :=
      ⟨by simpa using congrArg Complex.re (hv n), by simpa using congrArg Complex.im (hv n)⟩
    rw [← h₁.1, ← h₁.2, add_comm, ← coe_toSL2R_smul, ← hU]
    rfl
  filter_upwards [(hu.tendsto_radius i hi).2.eventually_ge_atTop ε⁻¹] with n hn z hz _
  obtain ⟨h₁, -, -⟩ := hu.pos n i hi
  rw [le_div_iff₀ h₁] at hn
  refine ⟨z.im_pos.le, by nlinarith, fun j _ => ne_ofReal_of_im_pos ?_ _⟩
  simpa using mul_pos h₁ z.im_pos

end Convergence

end KnotContact.Compactness
