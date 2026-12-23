/-
Holomorphic sections of high level that concentrate at a peak.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Sections.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Sections that concentrate

Let a holomorphic section of some level take, at one point, a value larger than all its values
outside a set `U`.  Its powers times finitely many fixed sections that do not vanish at the point
are sections of all large levels, and outside `U` they are small beside their values near the point.

## Main definition

* `FurtherTheory.Faithful.IsConcentrated`: small outside one set beside the values on another.

## Main results

* `FurtherTheory.Faithful.exists_concentrated`: for functions on any space.
* `FurtherTheory.Faithful.exists_concentrated_globalSections`: for the sections of an ample
  prequantum bundle.
* `FurtherTheory.Faithful.setIntegral_compl_le_of_isConcentrated`: the same for integrals.
-/

open Filter Topology MeasureTheory FlatConnection QuantumRep.SUn
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

/-- The function `F` is concentrated on `U`, seen from `V`: on `V` it is at least some number
`c > 0` in norm, and outside `U` at most `ε c`. -/
def IsConcentrated {T : Type*} (U V : Set T) (ε : ℝ) (F : T → ℂ) : Prop :=
  ∃ c > 0, (∀ y ∈ V, c ≤ ‖F y‖) ∧ ∀ y ∉ U, ‖F y‖ ≤ ε * c

section Graded

variable {T B : Type*} {𝒮 : ℕ+ → Set (T → ℂ)}

/-- In a graded family closed under products the powers of a member times another one are
members. -/
theorem pow_mul_mem (hmul : ∀ k l, ∀ F ∈ 𝒮 k, ∀ G ∈ 𝒮 l, F * G ∈ 𝒮 (k + l)) {k₀ r : ℕ+}
    {F₀ G : T → ℂ} (hF₀ : F₀ ∈ 𝒮 k₀) (hG : G ∈ 𝒮 r) :
    ∀ (j : ℕ) (k : ℕ+), (k : ℕ) = j * k₀ + r → F₀ ^ j * G ∈ 𝒮 k
  | 0, k, hk => by
    rw [zero_mul, zero_add] at hk
    rwa [pow_zero, one_mul, PNat.coe_injective hk]
  | j + 1, k, hk => by
    obtain ⟨l, hl⟩ : ∃ l : ℕ+, (l : ℕ) = j * k₀ + r := ⟨⟨_, by positivity⟩, rfl⟩
    have e : k = k₀ + l := PNat.coe_injective (by
      rw [hk, PNat.add_coe, hl]
      ring)
    rw [pow_succ', mul_assoc, e]
    exact hmul k₀ l F₀ hF₀ _ (pow_mul_mem hmul hF₀ hG j l hl)

/-- **Powers of a function with a peak concentrate.**  In a graded family of continuous functions
on a compact space, closed under products, let `F₀` have at `x` a larger value than anywhere
outside `U`, and let there be, in all large degrees, members that do not vanish at `x`.  Then in
all large degrees there are members that concentrate on `U`, seen from one neighbourhood of `x`.
If the norms of the members are constant on the fibres of `proj`, so is this neighbourhood. -/
theorem exists_concentrated [TopologicalSpace T] [CompactSpace T]
    (hcont : ∀ k, ∀ F ∈ 𝒮 k, Continuous F)
    (hmul : ∀ k l, ∀ F ∈ 𝒮 k, ∀ G ∈ 𝒮 l, F * G ∈ 𝒮 (k + l)) {proj : T → B}
    (hproj : ∀ k, ∀ F ∈ 𝒮 k, ∀ y y', proj y = proj y' → ‖F y‖ = ‖F y'‖) {x : T}
    (hx : ∀ᶠ k in atTop, ∃ F ∈ 𝒮 k, F x ≠ 0) {k₀ : ℕ+} {F₀ : T → ℂ} (hF₀ : F₀ ∈ 𝒮 k₀)
    {U : Set T} {q : ℝ} (hq0 : 0 ≤ q) (hq : q < ‖F₀ x‖) (hU : ∀ y ∉ U, ‖F₀ y‖ ≤ q) :
    ∃ V : Set T, IsOpen V ∧ x ∈ V ∧ (∀ y y', proj y = proj y' → y ∈ V → y' ∈ V) ∧
      ∀ ε > 0, ∀ᶠ k in atTop, ∃ F ∈ 𝒮 k, IsConcentrated U V ε F := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hx
  let r : Fin k₀ → ℕ+ := fun i => ⟨N + i, by positivity⟩
  have hr : ∀ i, (r i : ℕ) = N + i := fun _ => rfl
  choose τ hτ hτx using fun i : Fin k₀ => hN (r i) (PNat.coe_le_coe _ _ |>.1 (by simp [hr]))
  have : Nonempty (Fin k₀) := ⟨⟨0, k₀.pos⟩⟩
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min fun i => ‖τ i x‖
  set δ := ‖τ i₀ x‖ / 2 with hδ
  have hδ0 : 0 < δ := half_pos (norm_pos_iff.2 (hτx i₀))
  have hδτ : ∀ i, δ < ‖τ i x‖ := fun i => (half_lt_self (norm_pos_iff.2 (hτx i₀))).trans_le (hi₀ i)
  obtain ⟨M, hM⟩ : ∃ M, ∀ i y, ‖τ i y‖ ≤ M := by
    choose M hM using fun i => isCompact_univ.exists_bound_of_continuousOn
      (hcont _ _ (hτ i)).continuousOn
    obtain ⟨i₁, hi₁⟩ := Finite.exists_max M
    exact ⟨M i₁, fun i y => (hM i y trivial).trans (hi₁ i)⟩
  have hM0 : 0 < M := hδ0.trans ((hδτ i₀).trans_le (hM i₀ x))
  set m := (q + ‖F₀ x‖) / 2 with hm
  have hqm : q < m := by linarith
  have hmx : m < ‖F₀ x‖ := by linarith
  have hm0 : 0 < m := hq0.trans_lt hqm
  refine ⟨{y | m < ‖F₀ y‖} ∩ ⋂ i, {y | δ < ‖τ i y‖}, ?_, ⟨hmx, Set.mem_iInter.2 hδτ⟩, ?_, ?_⟩
  · exact (isOpen_lt continuous_const (hcont _ _ hF₀).norm).inter
      (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (hcont _ _ (hτ i)).norm)
  · rintro y y' h ⟨h1, h2⟩
    refine ⟨by simpa only [Set.mem_ofPred_eq, hproj _ _ hF₀ y y' h] using h1,
      Set.mem_iInter.2 fun i => ?_⟩
    have := Set.mem_iInter.1 h2 i
    simpa only [Set.mem_ofPred_eq, hproj _ _ (hτ i) y y' h] using this
  · intro ε hε
    have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hq0 hm0.le)
      ((div_lt_one hm0).2 hqm)
    obtain ⟨J, hJ⟩ := eventually_atTop.1 (hlim.eventually_le_const
      (show 0 < ε * δ / M by positivity))
    refine eventually_atTop.2 ⟨⟨N + J * k₀, by positivity⟩, fun k hk => ?_⟩
    have hk' : (N : ℕ) + J * k₀ ≤ k := hk
    let i : Fin k₀ := ⟨(k - N) % k₀, Nat.mod_lt _ k₀.pos⟩
    set j := ((k : ℕ) - N) / k₀ with hj
    have hkj : (k : ℕ) = j * k₀ + r i := by
      have h : j * k₀ + ((k : ℕ) - N) % k₀ = k - N := Nat.div_add_mod' _ _
      have h' : (r i : ℕ) = N + (k - N) % k₀ := hr i
      omega
    have hjJ : J ≤ j := (Nat.le_div_iff_mul_le k₀.pos).2 (by omega)
    refine ⟨F₀ ^ j * τ i, pow_mul_mem hmul hF₀ (hτ i) j k hkj, m ^ j * δ, by positivity, ?_, ?_⟩
    · rintro y ⟨h1, h2⟩
      rw [Pi.mul_apply, Pi.pow_apply, norm_mul, norm_pow]
      exact mul_le_mul (pow_le_pow_left₀ hm0.le h1.le j) (Set.mem_iInter.1 h2 i).le hδ0.le
        (by positivity)
    · intro y hy
      rw [Pi.mul_apply, Pi.pow_apply, norm_mul, norm_pow]
      refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hU y hy) j) (hM i y) (norm_nonneg _)
        (by positivity)).trans ?_
      have h := hJ j hjJ
      rw [div_pow, div_le_div_iff₀ (by positivity) hM0] at h
      linarith

end Graded

section Integral

variable {X : Type*} {U V : Set X} {ε : ℝ} {F : X → ℂ}

/-- Concentration is kept by maps. -/
theorem IsConcentrated.comp {Y : Type*} (hF : IsConcentrated U V ε F) (Ψ : Y → X) :
    IsConcentrated (Ψ ⁻¹' U) (Ψ ⁻¹' V) ε (F ∘ Ψ) := by
  obtain ⟨c, hc, h1, h2⟩ := hF
  exact ⟨c, hc, fun y hy => h1 _ hy, fun y hy => h2 _ hy⟩

/-- Concentration is kept by multiplication with a scalar. -/
theorem IsConcentrated.const_smul (hF : IsConcentrated U V ε F) {a : ℂ} (ha : a ≠ 0) :
    IsConcentrated U V ε (a • F) := by
  obtain ⟨c, hc, h1, h2⟩ := hF
  have ha' : 0 < ‖a‖ := norm_pos_iff.2 ha
  refine ⟨‖a‖ * c, by positivity, fun y hy => ?_, fun y hy => ?_⟩
  · rw [Pi.smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_left (h1 y hy) ha'.le
  · rw [Pi.smul_apply, norm_smul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h2 y hy) ha'.le

/-- **The integral over the complement.**  For a weight between two positive numbers the part of
the integral of `‖F‖²` outside `U` is at most a multiple of `ε²` times the whole, and the factor
does not depend on `F`. -/
theorem setIntegral_compl_le_of_isConcentrated [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] (hF : IsConcentrated U V ε F) (hU : MeasurableSet U)
    (hV : MeasurableSet V) (hμ : μ V ≠ 0) {w : X → ℝ} {a b : ℝ} (ha : 0 < a)
    (hw : ∀ x, a ≤ w x ∧ w x ≤ b) (hint : Integrable (fun x => w x * ‖F x‖ ^ 2) μ) :
    ∫ x in Uᶜ, w x * ‖F x‖ ^ 2 ∂μ ≤
      ε ^ 2 * (b * μ.real Set.univ / (a * μ.real V)) * ∫ x, w x * ‖F x‖ ^ 2 ∂μ := by
  obtain ⟨c, hc, h1, h2⟩ := hF
  have hV0 : 0 < μ.real V := ENNReal.toReal_pos hμ (measure_ne_top _ _)
  have hX : Nonempty X := (nonempty_of_measure_ne_zero hμ).to_subtype.map Subtype.val
  have hb : 0 < b := ha.trans_le ((hw hX.some).1.trans (hw hX.some).2)
  have hw0 : ∀ x, 0 ≤ w x * ‖F x‖ ^ 2 := fun x => mul_nonneg (ha.le.trans (hw x).1) (sq_nonneg _)
  have e1 : ∫ x in Uᶜ, w x * ‖F x‖ ^ 2 ∂μ ≤ b * (ε * c) ^ 2 * μ.real Set.univ := by
    refine (setIntegral_mono_on hint.integrableOn (integrableOn_const (measure_ne_top _ _))
      hU.compl fun x hx => mul_le_mul (hw x).2 (pow_le_pow_left₀ (norm_nonneg _) (h2 x hx) 2)
        (sq_nonneg _) hb.le).trans ?_
    rw [setIntegral_const, smul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (measureReal_mono (Set.subset_univ _)) (by positivity)
  have e2 : a * c ^ 2 * μ.real V ≤ ∫ x, w x * ‖F x‖ ^ 2 ∂μ := by
    refine le_trans ?_ (setIntegral_le_integral hint (.of_forall hw0) (s := V))
    rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) hint.integrableOn hV
      fun x hx => mul_le_mul (hw x).1 (pow_le_pow_left₀ hc.le (h1 x hx) 2) (sq_nonneg _)
        (ha.le.trans (hw x).1)
  refine e1.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left e2 (by positivity)))
  field_simp

end Integral

section Sections

variable {g n : ℕ} {d : ZMod n} (Q : QuantumModuli g n d)

variable {Q} in
/-- The norm of a global section is a function on the moduli space, if the irreducible part of
the bundle is dense. -/
theorem norm_eq_of_proj_eq (hdense : Dense {p | Q.proj p ∈ irreducibleModuli g n d}) {k : ℕ+}
    {h : SurfaceGroupExtension g →* SL(2, ℝ)} {hh : IsTeichmullerPoint h} {F : Q.Total → ℂ}
    (hF : F ∈ Q.globalSections k h hh) {y y' : Q.Total} (e : Q.proj y = Q.proj y') :
    ‖F y‖ = ‖F y'‖ := by
  obtain ⟨c, rfl⟩ := (Q.proj_eq_iff y y').1 e
  refine congrFun (Continuous.ext_on hdense hF.1.norm (hF.1.comp (continuous_const_smul c)).norm
    fun z hz => ?_) y
  have hz' : Q.proj (c • z) ∈ irreducibleModuli g n d :=
    (Q.proj_eq_iff z (c • z)).2 ⟨c, rfl⟩ ▸ hz
  have h1 : F (c • z) * (c : ℂ) ^ (k : ℕ) = F z := hF.2.1.2 c ⟨z, hz⟩ ⟨c • z, hz'⟩ rfl
  show ‖F z‖ = ‖F (c • z)‖
  rw [← h1, norm_mul, norm_pow, Circle.norm_coe, one_pow, mul_one]

/-- **Sections that concentrate.**  If a holomorphic section of some level takes at one point a
value larger than all its values outside `U`, then in all large levels there are holomorphic
sections that concentrate on `U`, seen from one neighbourhood of the point. -/
theorem exists_concentrated_globalSections (hQ : Q.IsAmple)
    (hdense : Dense {p | Q.proj p ∈ irreducibleModuli g n d})
    {h : SurfaceGroupExtension g →* SL(2, ℝ)} {hh : IsTeichmullerPoint h} {k₀ : ℕ+}
    {F₀ : Q.Total → ℂ} (hF₀ : F₀ ∈ Q.globalSections k₀ h hh) {x : Q.Total}
    {U : Set (SpecialUnitaryModuli g n d)} {q : ℝ} (hq0 : 0 ≤ q) (hq : q < ‖F₀ x‖)
    (hU : ∀ y, Q.proj y ∉ U → ‖F₀ y‖ ≤ q) :
    ∃ V : Set (SpecialUnitaryModuli g n d), IsOpen V ∧ Q.proj x ∈ V ∧ ∀ ε > 0, ∀ᶠ k in atTop,
      ∃ F ∈ Q.globalSections k h hh, IsConcentrated (Q.proj ⁻¹' U) (Q.proj ⁻¹' V) ε F := by
  obtain ⟨V, hV, hxV, hsat, hconc⟩ := exists_concentrated (𝒮 := fun k => Q.globalSections k h hh)
    (proj := Q.proj) (fun k F hF => hF.1)
    (fun k l F hF G hG => ⟨hF.1.mul hG.1, mul_mem_verlindeFibre hF.2 hG.2⟩)
    (fun k F hF y y' e => norm_eq_of_proj_eq hdense hF e)
    ((hQ h hh).mono fun k hk => hk.1 x) hF₀ hq0 hq (U := Q.proj ⁻¹' U) hU
  have hpre : Q.proj ⁻¹' (Q.proj '' V) = V :=
    Set.Subset.antisymm (fun y ⟨y', hy', e⟩ => hsat y' y e hy') (Set.subset_preimage_image _ _)
  refine ⟨Q.proj '' V, Q.isQuotientMap_proj.isOpen_preimage.1 (hpre.symm ▸ hV),
    Set.mem_image_of_mem _ hxV, ?_⟩
  rwa [hpre]

end Sections

end FurtherTheory.Faithful

end
