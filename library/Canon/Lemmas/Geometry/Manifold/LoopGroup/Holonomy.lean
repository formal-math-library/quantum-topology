/-
Transport and holonomy of Sobolev connections: smoothness, sections, fibres.
-/
import Canon.Lemmas.Geometry.Manifold.LoopGroup.Slice
import Canon.Lemmas.WittenVolume.SmoothLog

/-!
# Holonomy

Let `G` be a compact group of unitary elements with Lie algebra `𝔤`.  The transport of a connection
of class `H^(s-1)` with values in `𝔤` depends smoothly on it, its value at `T` has local smooth
sections through every connection and, for connected `G`, is onto `G`.  Two connections with the
same value at `T` differ by exactly one transform that is one at zero.

## Main results

* `LoopGauge.exists_groupLog`: a smooth logarithm on the group near one.
* `LoopGauge.contDiff_transport`: smoothness.
* `LoopGauge.exists_transport_section`: sections.
* `LoopGauge.exists_transport_eq`: surjectivity.
* `LoopGauge.eq_one_of_act_eq`: freeness of the based transforms.
* `LoopGauge.exists_act_eq_of_transport_eq`: the fibres.
-/

open Filter Function Topology NormedSpace SobolevCircle Set
open scoped ContDiff

noncomputable section

namespace LoopGauge

variable {A : Type*} [CStarAlgebra A] [FiniteDimensional ℝ A] {T : ℝ} [hT : Fact (0 < T)]
  {s : ℝ} {𝔤 : Submodule ℝ A} {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  {ι : G →* A}

/-- A logarithm on the group near one, smooth in the ambient algebra and inverse to `exp` near
zero. -/
theorem exists_groupLog (hι : Continuous ι) (hinj : Injective ι)
    (h𝔤 : ∀ X, X ∈ 𝔤 ↔ X ∈ Gauge.lieAlgebra (MonoidHom.mrange ι)) :
    ∃ (O : Set A) (L : A → 𝔤), IsOpen O ∧ (1 : A) ∈ O ∧ ContDiffOn ℝ ∞ L O ∧ L 1 = 0 ∧
      (∀ g, ι g ∈ O → exp (L (ι g) : A) = ι g) ∧
      ∀ᶠ X : 𝔤 in 𝓝 0, exp (X : A) ∈ O ∧ L (exp (X : A)) = X := by
  let bs := Module.finBasis ℝ 𝔤
  have hec : ∀ w, ∃ z, ι z = exp (WittenVolume.ofCoordCLM bs w) := fun w => by
    have h := (h𝔤 (WittenVolume.ofCoordCLM bs w)).1 (bs.equivFun.symm w).2 1
    rwa [one_smul] at h
  choose ec hec using hec
  obtain ⟨O, U, lg, hO, h1O, hU, h0U, hlg, hlgU, hlgι⟩ :=
    WittenVolume.exists_smoothLog hι hinj h𝔤 bs hec
  let C : (Fin (Module.finrank ℝ 𝔤) → ℝ) ≃L[ℝ] 𝔤 := bs.equivFun.symm.toContinuousLinearEquiv
  have hC : ∀ w, (C w : A) = WittenVolume.ofCoordCLM bs w := fun w => rfl
  have hU' : ∀ᶠ X : 𝔤 in 𝓝 0, C.symm X ∈ U :=
    C.symm.continuous.tendsto' 0 0 (map_zero _) (hU.mem_nhds h0U)
  have hnear : ∀ᶠ X : 𝔤 in 𝓝 0, exp (X : A) ∈ O ∧ C (lg (exp (X : A))) = X := by
    filter_upwards [hU'] with X hX
    obtain ⟨h₁, h₂⟩ := hlgU _ hX
    rw [← hC, C.apply_symm_apply] at h₁ h₂
    exact ⟨h₁, by rw [h₂, C.apply_symm_apply]⟩
  refine ⟨O, fun a => C (lg a), hO, h1O, C.contDiff.comp_contDiffOn hlg, ?_, fun g hg => ?_, hnear⟩
  · simpa using hnear.self_of_nhds.2
  · rw [hC, ← hec, (hlgι g hg).2]

/-- The transport at a time in the period is smooth. -/
theorem contDiff_transport (hι : Continuous ι) (hinj : Injective ι) (hu : ∀ g, ι g ∈ unitary A)
    (h𝔤 : ∀ X, X ∈ 𝔤 ↔ X ∈ Gauge.lieAlgebra (MonoidHom.mrange ι)) (hs : 1 / 2 < s) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    ContDiff ℝ ∞ fun a : Vec 𝔤 (s - 1) => transport T hs (Vec.map 𝔤.subtypeL a) t := by
  refine contDiff_iff_contDiffAt.2 fun a₀ => ?_
  obtain ⟨Ψ, W, V, X, hW, ha₀, hV, hX, -, -, hall, -⟩ :=
    exists_slice (T := T) hι hinj hu h𝔤 hs a₀
  have hsmooth : ContDiffOn ℝ ∞ (fun a => exp (step T t • (X a : A)) *
      transport T hs (Vec.map 𝔤.subtypeL a₀) t *
        exp (-(Vec.vals hs (V a) (t : AddCircle T) : A))) W :=
    ((contDiff_exp.comp_contDiffOn ((𝔤.subtypeL.contDiff.comp_contDiffOn hX).const_smul _)).mul
      contDiffOn_const).mul (contDiff_exp.comp_contDiffOn (((𝔤.subtypeL.comp
        ((ContinuousMap.evalCLM ℝ (t : AddCircle T)).comp (Vec.vals hs))).contDiff.comp_contDiffOn
          hV).neg))
  exact (hsmooth.congr fun a ha => (hall a ha).2.2 t ht).contDiffAt (hW.mem_nhds ha₀)

/-- **Sections of the holonomy** through every connection. -/
theorem exists_transport_section (hι : Continuous ι) (hinj : Injective ι)
    (hu : ∀ g, ι g ∈ unitary A) (h𝔤 : ∀ X, X ∈ 𝔤 ↔ X ∈ Gauge.lieAlgebra (MonoidHom.mrange ι))
    (hs : 1 / 2 < s) (a₀ : Vec 𝔤 (s - 1)) :
    ∃ (O : Set A) (σ : A → Vec 𝔤 (s - 1)), IsOpen O ∧
      transport T hs (Vec.map 𝔤.subtypeL a₀) T ∈ O ∧ ContDiffOn ℝ ∞ σ O ∧
      σ (transport T hs (Vec.map 𝔤.subtypeL a₀) T) = a₀ ∧
      ∀ g, ι g ∈ O → transport T hs (Vec.map 𝔤.subtypeL (σ (ι g))) T = ι g := by
  obtain ⟨O, L, hO, h1O, hL, hL1, hexp, -⟩ := exists_groupLog hι hinj h𝔤
  obtain ⟨Ψ, htr, -⟩ := exists_directions (T := T) hι hu h𝔤 hs a₀
  obtain ⟨g₀, hg₀⟩ := transport_subtype_mem (T := T) hι hu h𝔤 hs a₀ T
  have hmul : ContDiff ℝ ∞ fun x : A => x * star (ι g₀) := contDiff_id.mul contDiff_const
  have h11 : ι g₀ * star (ι g₀) = 1 := (Unitary.mem_iff.1 (hu g₀)).2
  refine ⟨(fun x => x * star (ι g₀)) ⁻¹' O,
    fun x => a₀ + Vec.incl (sub_le_self s zero_le_one) (Ψ (L (x * star (ι g₀)))),
    hO.preimage hmul.continuous, ?_, ?_, ?_, fun g hg => ?_⟩
  · simpa [hg₀, h11] using h1O
  · exact contDiffOn_const.add (((Vec.incl (sub_le_self s zero_le_one)).comp Ψ).contDiff
      |>.comp_contDiffOn (hL.comp hmul.contDiffOn fun x hx => hx))
  · simp [hg₀, h11, hL1]
  · simp only [mem_preimage, star_apply_eq_inv hu, ← map_mul] at hg
    rw [htr _ T ⟨hT.out.le, le_rfl⟩, step_eq_one (by linarith [hT.out]), one_smul, hg₀,
      star_apply_eq_inv hu, ← map_mul, hexp _ hg, ← map_mul, inv_mul_cancel_right]

/-- For a connected group every element is a holonomy. -/
theorem exists_transport_eq [ConnectedSpace G] (hι : Continuous ι) (hinj : Injective ι)
    (hu : ∀ g, ι g ∈ unitary A) (h𝔤 : ∀ X, X ∈ 𝔤 ↔ X ∈ Gauge.lieAlgebra (MonoidHom.mrange ι))
    (hs : 1 / 2 < s) (g : G) :
    ∃ a : Vec 𝔤 (s - 1), transport T hs (Vec.map 𝔤.subtypeL a) T = ι g := by
  obtain ⟨O, L, hO, h1O, -, -, hexp, -⟩ := exists_groupLog hι hinj h𝔤
  set S := {g | ∃ a : Vec 𝔤 (s - 1), transport T hs (Vec.map 𝔤.subtypeL a) T = ι g}
  have hstep : ∀ g g', g' ∈ S → ι (g * g'⁻¹) ∈ O → g ∈ S := by
    rintro g g' ⟨a, ha⟩ hg
    obtain ⟨Ψ, htr, -⟩ := exists_directions (T := T) hι hu h𝔤 hs a
    refine ⟨a + Vec.incl (sub_le_self s zero_le_one) (Ψ (L (ι (g * g'⁻¹)))), ?_⟩
    rw [htr _ T ⟨hT.out.le, le_rfl⟩, step_eq_one (by linarith [hT.out]), one_smul, ha,
      hexp _ hg, ← map_mul, inv_mul_cancel_right]
  have hopen : IsOpen S := isOpen_iff_mem_nhds.2 fun g' hg' => by
    have hc : Continuous fun g => ι g * star (ι g') := hι.mul continuous_const
    filter_upwards [hc.continuousAt.preimage_mem_nhds (hO.mem_nhds (x := ι g' * star (ι g'))
      (by rw [(Unitary.mem_iff.1 (hu g')).2]; exact h1O))] with g hg
    exact hstep g g' hg' (by rwa [map_mul, ← star_apply_eq_inv hu])
  have hclosed : IsClosed S := ⟨isOpen_iff_mem_nhds.2 fun g hg => by
    have hc : Continuous fun g' => ι g * star (ι g') := continuous_const.mul hι.star
    filter_upwards [hc.continuousAt.preimage_mem_nhds (hO.mem_nhds (x := ι g * star (ι g))
      (by rw [(Unitary.mem_iff.1 (hu g)).2]; exact h1O))] with g' hg' hmem
    exact hg (hstep g g' hmem (by rwa [map_mul, ← star_apply_eq_inv hu]))⟩
  obtain ⟨g₀, hg₀⟩ := transport_subtype_mem (T := T) hι hu h𝔤 hs (0 : Vec 𝔤 (s - 1)) T
  show g ∈ S
  rw [IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨g₀, 0, hg₀⟩]
  exact mem_univ g

omit [Group G] [TopologicalSpace G] [CompactSpace G] in
/-- A transform that is one at zero fixes no connection unless it is one. -/
theorem eq_one_of_act_eq {hs : 1 / 2 < s} {u : Vec A s}
    (hu : ∀ x : AddCircle T, Vec.vals hs u x ∈ unitary A)
    (hu0 : Vec.vals hs u (0 : AddCircle T) = 1) {a : Vec A (s - 1)}
    (ha : Vec.map (starMap A) a = -a) (h : act T hs u a = a) : u = Vec.const T 1 :=
  Vec.ext_vals (T := T) hs fun x => QuotientAddGroup.induction_on x fun t => by
    have ht := transport_act hu ha t
    rw [h, hu0, one_mul] at ht
    have h1 := congrArg (fun z => star (transport T hs a t) * z) ht
    simp only [← mul_assoc, (Unitary.mem_iff.1 (transport_mem_unitary hs a t)).1, one_mul] at h1
    rw [Vec.vals_const, ← star_star (Vec.vals hs u (t : AddCircle T)), ← h1, star_one]

omit [Group G] [TopologicalSpace G] [CompactSpace G] in
/-- Constants with the same exponential differ by a transform that is one at zero. -/
theorem exists_act_const_eq (hs : 1 / 2 < s) {ξ η : A} (hξ : star ξ = -ξ) (hη : star η = -η)
    (h : exp (T • ξ) = exp (T • η)) :
    ∃ v : Vec A s, (∀ x : AddCircle T, Vec.vals hs v x ∈ unitary A) ∧
      Vec.vals hs v (0 : AddCircle T) = 1 ∧
      act T hs v (Vec.incl (sub_le_self s zero_le_one) (Vec.const T ξ : Vec A s)) =
        Vec.incl (sub_le_self s zero_le_one) (Vec.const T η : Vec A s) := by
  have h1 : 1 / 2 < max s 2 - 1 := by linarith [le_max_right s 2]
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  obtain ⟨v, hv, hv0, heq, -⟩ := exists_isConstantGauge_of_exp_eq (T := T) hs (le_max_left s 2) h1
    (Vec.const T η) (by simpa using contDiff_const) (fun x => by simpa using hη)
    (h := fun t => exp (t • η)) (by simp) (fun t => UnitaryEquation.mem_unitary_of_mul_star_eq_one
      (by rw [UnitaryEquation.star_exp_mul_exp hη, ← exp_add_of_commute
        (((Commute.refl η).smul_left t).smul_right (-t)), ← add_smul, add_neg_cancel, zero_smul,
        exp_zero]))
    (fun t => by simpa using hasDerivAt_exp_smul_const η t) hξ h
  rw [isConstantGauge_iff hv] at heq
  exact ⟨v, hv, hv0, by simpa only [Vec.incl_const] using heq⟩

/-- **The fibres of the holonomy** are the orbits of the based transforms. -/
theorem exists_act_eq_of_transport_eq (hι : Continuous ι) (hu : ∀ g, ι g ∈ unitary A)
    (h𝔤 : ∀ X, X ∈ 𝔤 ↔ X ∈ Gauge.lieAlgebra (MonoidHom.mrange ι)) (hs : 1 / 2 < s)
    {a b : Vec 𝔤 (s - 1)} (h : transport T hs (Vec.map 𝔤.subtypeL a) T =
      transport T hs (Vec.map 𝔤.subtypeL b) T) :
    ∃ u : Vec A s, (∀ x : AddCircle T, Vec.vals hs u x ∈ Set.range ι) ∧
      Vec.vals hs u (0 : AddCircle T) = 1 ∧
      act T hs u (Vec.map 𝔤.subtypeL a) = Vec.map 𝔤.subtypeL b := by
  set a' := Vec.map 𝔤.subtypeL a
  set b' := Vec.map 𝔤.subtypeL b
  have ha : Vec.map (starMap A) a' = -a' := map_star_subtype hu h𝔤 a
  have hb : Vec.map (starMap A) b' = -b' := map_star_subtype hu h𝔤 b
  obtain ⟨g, ξ, hξ, -, hg, hg0, hga⟩ := exists_isConstantGauge (T := T) hs a' ha
  obtain ⟨k, η, hη, -, hk, hk0, hkb⟩ := exists_isConstantGauge (T := T) hs b' hb
  have hTz : ((T : ℝ) : AddCircle T) = 0 := AddCircle.coe_period T
  rw [transport_eq_of_isConstantGauge ha hξ hg hga, transport_eq_of_isConstantGauge hb hη hk hkb,
    hTz, hg0, hk0, star_one, one_mul, mul_one, one_mul, mul_one] at h
  obtain ⟨v, hv, hv0, hvξ⟩ := exists_act_const_eq (T := T) hs hξ hη h
  set g' := Vec.map (starMap A) g with hg'def
  have hg' : ∀ x : AddCircle T, Vec.vals hs g' x ∈ unitary A := fun x => by
    simpa [hg'def] using Unitary.star_mem (hg x)
  have hga' : act T hs g' a' =
      Vec.incl (sub_le_self s zero_le_one) (Vec.const T ξ : Vec A s) := by
    conv_lhs => rw [← (isConstantGauge_iff hg).1 hga]
    rw [← act_mul hg, hg'def, star_mul_eq_one hg, act_one]
  set u := Vec.bilin (mulMap A) hs (abs_self_le hs)
    (Vec.bilin (mulMap A) hs (abs_self_le hs) k v) g' with hu_def
  have hu0 : Vec.vals hs u (0 : AddCircle T) = 1 := by
    simp [hu_def, hk0, hv0, hg'def, hg0]
  have huu : ∀ x : AddCircle T, Vec.vals hs u x ∈ unitary A := fun x => by
    rw [hu_def, vals_mul, vals_mul]
    exact mul_mem (mul_mem (hk x) (hv x)) (hg' x)
  have hact : act T hs u a' = b' := by
    rw [hu_def, act_mul hg', hga', act_mul hv, hvξ, (isConstantGauge_iff hk).1 hkb]
  refine ⟨u, fun x => QuotientAddGroup.induction_on x fun t => ?_, hu0, hact⟩
  obtain ⟨p, hp⟩ := transport_subtype_mem (T := T) hι hu h𝔤 hs a t
  obtain ⟨q, hq⟩ := transport_subtype_mem (T := T) hι hu h𝔤 hs b t
  have ht := transport_act huu ha t
  rw [hact, hu0, one_mul] at ht
  refine ⟨q⁻¹ * p, ?_⟩
  rw [map_mul, ← star_apply_eq_inv hu, ← hp, ← hq, ht, star_mul, star_star, mul_assoc,
    (Unitary.mem_iff.1 (transport_mem_unitary hs a' t)).1, mul_one]

end LoopGauge
