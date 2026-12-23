/-
Sections over the moduli space as local functions of the values of vacua.
-/
import Canon.Lemmas.FurtherProofs.LaszloVacuum.Continuation

/-!
# The local function of a section

Near a word that has the values of a point a section of level `k` is a holomorphic function of the
values of the vacua of level `M`, homogeneous of degree `k / M`, up to continuous `M`-th roots of
unity.

## Main results

* `LaszloVacuum.ValueSystem.IsDiscriminant.eventually_exists_smul_mem`: the values of the vacua
  determine the point, continuously.
* `LaszloVacuum.ValueSystem.IsDiscriminant.exists_localFunction`: the function.
-/

noncomputable section

open CFT FlatConnection LaszloRoute Module QuantumRep.SUn Topology Filter Set
open scoped MatrixGroups

namespace LaszloVacuum

variable {g N : ℕ} {Q : QuantumModuli g N 0} {hN : 2 ≤ N}
  {h : SurfaceGroupExtension g →* SL(2, ℝ)} {hh : IsTeichmullerPoint h}

namespace ValueSystem

variable {W : ValueSystem Q hN h hh} {ι : Type} [Fintype ι] {M : ℕ+}
  {φ : ι → Dual ℂ (vacuumModule hN M)} {Δ : Dual ℂ (vacuumModule hN M)}

/-- Points at which the vacua have nearly the same ratios as at `p₀` lie near the fibre of `p₀`. -/
theorem IsDiscriminant.eventually_exists_smul_mem (hD : W.IsDiscriminant φ Δ) {p₀ : Q.Total} {a : ι}
    (ha : W.value M (φ a) p₀ ≠ 0) {U : Set Q.Total} (hU : U ∈ 𝓝 p₀) :
    ∀ᶠ x in 𝓝 (W.ratio φ a p₀), ∀ p, W.value M (φ a) p ≠ 0 → W.ratio φ a p = x →
      ∃ c : Circle, c • p ∈ U := by
  have hval : ∀ ψ ∈ vacuaFibre hN M (mirrorMarking h), Continuous (W.value M ψ) :=
    fun ψ hψ => (W.mem_globalSections M ψ hψ).1
  suffices h1 : {p | W.value M (φ a) p ≠ 0 → ∃ c : Circle, c • p ∈ U} ∈
      comap (W.ratio φ a) (𝓝 (W.ratio φ a p₀)) by
    obtain ⟨O, hO, hOU⟩ := h1
    filter_upwards [hO] with x hx p hp hpx
    exact hOU (show W.ratio φ a p ∈ O from hpx ▸ hx) hp
  refine mem_iff_ultrafilter.2 fun 𝒰 h𝒰 => ?_
  by_contra h1
  have h2 : ∀ᶠ p in (𝒰 : Filter Q.Total), W.value M (φ a) p ≠ 0 ∧ ∀ c : Circle, c • p ∉ U := by
    filter_upwards [Ultrafilter.compl_mem_iff_notMem.2 h1] with p hp
    simpa using hp
  obtain ⟨q, hq⟩ : ∃ q, (𝒰 : Filter Q.Total) ≤ 𝓝 q := ⟨_, 𝒰.le_nhds_lim⟩
  -- the ratios at the limit
  have hlim : ∀ ψ ∈ vacuaFibre hN M (mirrorMarking h),
      W.value M ψ q * W.value M (φ a) p₀ = W.value M ψ p₀ * W.value M (φ a) q := fun ψ hψ => by
    rw [← hD.span_eq] at hψ
    induction hψ using Submodule.span_induction with
    | mem ψ h4 =>
      obtain ⟨i, rfl⟩ := h4
      rw [← eq_div_iff ha, mul_div_right_comm]
      exact tendsto_nhds_unique_of_eventuallyEq
        (((hval _ (hD.apply_mem i)).tendsto q).mono_left hq)
        ((tendsto_pi_nhds.1 (tendsto_iff_comap.2 h𝒰) i).mul
          (((hval _ (hD.apply_mem a)).tendsto q).mono_left hq))
        (h2.mono fun p hp => (div_mul_cancel₀ _ hp.1).symm)
    | zero => simp [value]
    | add x y _ _ hx hy =>
      simp only [value, LinearMap.add_apply] at *
      linear_combination hx + hy
    | smul c x _ hx =>
      simp only [value, LinearMap.smul_apply, smul_eq_mul] at *
      linear_combination c * hx
  obtain ⟨c, rfl⟩ : ∃ c : Circle, c • p₀ = q := by
    refine (Q.proj_eq_iff _ _).1 (not_ne_iff.1 fun h3 => ?_)
    obtain ⟨ψ, hψ, h4, h5⟩ := hD.isAmple.separates p₀ q h3
    have h6 := hlim ψ hψ
    rw [h4, zero_mul] at h6
    exact mul_ne_zero h5 ha h6
  have h3 : ∀ᶠ p in 𝓝 (c • p₀), c⁻¹ • p ∈ U :=
    (continuous_const_smul c⁻¹).continuousAt.eventually_mem (by rwa [inv_smul_smul])
  obtain ⟨p, hp, hp'⟩ := (h2.and (hq h3)).exists
  exact hp.2 _ hp'

/-- The values of the generators at a word. -/
def wordValue (φ : ι → Dual ℂ (vacuumModule hN M)) (u : List (RootFactor N)) : ι → ℂ :=
  fun i => φ i (loopOrbitVector hN M u)

/-- **The local function of a section.**  Near a word a section is a homogeneous holomorphic
function `G` of the values of the vacua of level `M`, up to `M`-th roots of unity that are
continuous. -/
theorem IsDiscriminant.exists_localFunction (hD : W.IsDiscriminant φ Δ) {w₀ : List (RootFactor N)}
    {p₀ : Q.Total} {ν₀ : ℂ} (h₀ : W.IsOver w₀ p₀ ν₀) (hΔ₀ : Δ (loopOrbitVector hN M w₀) ≠ 0)
    {k : ℕ+} {s : Q.Total → ℂ} (hs : s ∈ Q.globalSections k h hh) :
    ∃ (O : Set (ι → ℂ)) (G J : (ι → ℂ) → ℂ) (χ : Dual ℂ (vacuumModule hN (M + 1 : ℕ+))),
      IsOpen O ∧ wordValue φ w₀ ∈ O ∧ DifferentiableOn ℂ G O ∧
      (∀ z ∈ O, fderiv ℂ G z z = k / M * G z) ∧ ContinuousOn J O ∧
      J (wordValue φ w₀) = χ (loopOrbitVector hN (M + 1 : ℕ+) w₀) ∧
      ∀ u, wordValue φ u ∈ O → Δ (loopOrbitVector hN M u) ≠ 0 ∧ ∀ p ν, W.IsOver u p ν →
        χ (loopOrbitVector hN (M + 1 : ℕ+) u) ≠ 0 ∧
        J (wordValue φ u) ^ (M : ℕ) = χ (loopOrbitVector hN (M + 1 : ℕ+) u) ^ (M : ℕ) ∧
        G (wordValue φ u) * χ (loopOrbitVector hN (M + 1 : ℕ+) u) ^ (k : ℕ) =
          J (wordValue φ u) ^ (k : ℕ) * (ν ^ (k : ℕ) * s p) := by
  have hφ := hD.apply_mem
  have hval : ∀ K : ℕ+, ∀ ψ ∈ vacuaFibre hN K (mirrorMarking h), Continuous (W.value K ψ) :=
    fun K ψ hψ => (W.mem_globalSections K ψ hψ).1
  have hΔp : W.value M Δ p₀ ≠ 0 := right_ne_zero_of_mul (h₀.apply_eq M Δ hD.mem ▸ hΔ₀)
  obtain ⟨l, hl⟩ := Submodule.mem_span_range_iff_exists_fun ℂ |>.1 (hD.span_eq ▸ hD.mem)
  obtain ⟨a, ha⟩ : ∃ a, φ a (loopOrbitVector hN M w₀) ≠ 0 := by
    by_contra! h1
    refine hΔ₀ ?_
    rw [← hl, LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun i _ => by rw [LinearMap.smul_apply, h1, smul_zero]
  have hap : W.value M (φ a) p₀ ≠ 0 := right_ne_zero_of_mul (h₀.apply_eq M _ (hφ a) ▸ ha)
  obtain ⟨O, σ, e, hO, hxO, he, hol, hσ⟩ := hD.hasCoordinates p₀ a hΔp hap
  obtain ⟨χ, hχ, hχp⟩ := hD.isAmple_add_one.exists_ne_zero p₀
  -- the sections in the coordinates
  let H : ∀ K : ℕ, (Q.Total → ℂ) → (ι → ℂ) → ℂ := fun K s x => s (σ x) / e x ^ K
  let X : (ι → ℂ) → ι → ℂ := fun z i => z i / z a
  set z₀ := wordValue φ w₀
  have hX : ∀ {u p ν}, W.IsOver u p ν → W.ratio φ a p = X (wordValue φ u) :=
    fun hu => hu.ratio_eq hφ
  have hXd : ∀ z : ι → ℂ, z a ≠ 0 → DifferentiableAt ℂ X z := fun z hz =>
    differentiableAt_pi.2 fun i => by fun_prop (disch := exact hz)
  have hHd : ∀ (K : ℕ+) (s) (_ : s ∈ Q.globalSections K h hh) (z : ι → ℂ), z a ≠ 0 → X z ∈ O →
      DifferentiableAt ℂ (fun z => H K s (X z)) z := fun K s hs z hz hzO =>
    ((hol K s hs).differentiableAt (hO.mem_nhds hzO)).comp z (hXd z hz)
  have hφs : W.value M (φ a) ∈ Q.globalSections M h hh := W.mem_globalSections M _ (hφ a)
  have hχs : W.value (M + 1 : ℕ+) χ ∈ Q.globalSections (M + 1) h hh := W.mem_globalSections _ _ hχ
  let HA : (ι → ℂ) → ℂ := fun z => H M (W.value M (φ a)) (X z)
  let HX : (ι → ℂ) → ℂ := fun z => H (M + 1 : ℕ+) (W.value (M + 1 : ℕ+) χ) (X z)
  let P : (ι → ℂ) → ℂ := fun z => z a / HA z
  have hx₀ : W.ratio φ a p₀ = X z₀ := hX h₀
  rw [hx₀] at hxO
  have hfac : ∀ {u p ν}, W.IsOver u p ν → X (wordValue φ u) ∈ O →
      Q.proj p ∈ irreducibleModuli g N 0 → Q.proj (σ (X (wordValue φ u))) = Q.proj p →
      ∃ ζ ≠ 0, ∀ K : ℕ+, ∀ s ∈ Q.globalSections K h hh,
        ν ^ (K : ℕ) * s p = ζ ^ (K : ℕ) * H K s (X (wordValue φ u)) := fun hu hO hp hpr =>
    exists_factor hu.ne_zero (he _ hO) hp hpr
  obtain ⟨ζ₀, hζ₀, hζ⟩ := hfac h₀ hxO (hD.mem_irreducibleModuli _ hΔp) (hx₀ ▸ hσ.self_of_nhds)
  have hφ₀ : φ a (loopOrbitVector hN M w₀) = ζ₀ ^ (M : ℕ) * HA z₀ :=
    (h₀.apply_eq M _ (hφ a)).trans (hζ M _ hφs)
  have hHA₀ : HA z₀ ≠ 0 := right_ne_zero_of_mul (hφ₀ ▸ ha)
  have hχ₀ : χ (loopOrbitVector hN (M + 1 : ℕ+) w₀) = ζ₀ ^ ((M + 1 : ℕ+) : ℕ) * HX z₀ :=
    (h₀.apply_eq _ _ hχ).trans (hζ _ _ hχs)
  have hHX₀ : HX z₀ ≠ 0 := right_ne_zero_of_mul (hχ₀ ▸ (h₀.apply_eq _ _ hχ) ▸
    mul_ne_zero (pow_ne_zero _ h₀.ne_zero) hχp)
  have hP₀ : P z₀ = ζ₀ ^ (M : ℕ) := (div_eq_iff hHA₀).2 hφ₀
  have hPd : ∀ z : ι → ℂ, z a ≠ 0 → X z ∈ O → HA z ≠ 0 → DifferentiableAt ℂ P z :=
    fun z h1 h2 h3 => by
      have h4 : DifferentiableAt ℂ HA z := hHd M _ hφs z h1 h2
      fun_prop (disch := exact h3)
  let η : (ι → ℂ) → ℂ := fun z => ζ₀ * (P z / P z₀) ^ ((M : ℂ)⁻¹)
  -- the neighbourhood
  have hnear : ∀ᶠ z in 𝓝 z₀, (z a ≠ 0 ∧ X z ∈ O ∧ HA z ≠ 0 ∧ HX z ≠ 0) ∧ ∑ i, l i * z i ≠ 0 ∧
      P z / P z₀ ∈ Complex.slitPlane ∧ ∀ p, W.value M (φ a) p ≠ 0 → W.ratio φ a p = X z →
        ∃ c : Circle, Q.proj (σ (W.ratio φ a (c • p))) = Q.proj (c • p) ∧
          W.value M Δ (c • p) ≠ 0 := by
    have h1 : ContinuousAt (fun z : ι → ℂ => z a) z₀ := (continuous_apply a).continuousAt
    have h2 : ∀ᶠ z in 𝓝 z₀, ∀ p, W.value M (φ a) p ≠ 0 → W.ratio φ a p = X z →
        ∃ c : Circle, c • p ∈ {p | Q.proj (σ (W.ratio φ a p)) = Q.proj p ∧ W.value M Δ p ≠ 0} :=
      (hXd z₀ ha).continuousAt.eventually (hx₀ ▸ hD.eventually_exists_smul_mem hap
        (hσ.and ((hval M Δ hD.mem).continuousAt.eventually_ne hΔp)))
    refine ((h1.eventually_ne ha).and (((hXd z₀ ha).continuousAt.eventually
      (hO.mem_nhds hxO)).and (((hHd M _ hφs z₀ ha hxO).continuousAt.eventually_ne hHA₀).and
        ((hHd _ _ hχs z₀ ha hxO).continuousAt.eventually_ne hHX₀)))).and
          ((continuous_finsetSum _ fun i _ => by fun_prop).continuousAt.eventually_ne ?_ |>.and
            (((hPd z₀ ha hxO hHA₀).continuousAt.div_const _).eventually
              (Complex.isOpen_slitPlane.mem_nhds ?_) |>.and h2))
    · rw [← hl, LinearMap.sum_apply] at hΔ₀
      exact hΔ₀
    · change P z₀ / P z₀ ∈ _
      rw [div_self (hP₀ ▸ pow_ne_zero _ hζ₀)]
      exact Complex.one_mem_slitPlane
  obtain ⟨O', hO', hO'o, hz₀⟩ := mem_nhds_iff.1 hnear
  have hηd : ∀ z ∈ O', DifferentiableAt ℂ η z := fun z hz => by
    obtain ⟨⟨h1, h2, h3, -⟩, -, h4, -⟩ := hO' hz
    have h5 := hPd z h1 h2 h3
    have h5 : DifferentiableAt ℂ (fun z => P z / P z₀) z := by fun_prop
    exact (h5.cpow (differentiableAt_const _) h4).const_mul _
  have hηM : ∀ z ∈ O', η z ^ (M : ℕ) = P z := fun z hz => by
    rw [mul_pow, Complex.cpow_nat_inv_pow _ M.ne_zero, ← hP₀, mul_div_cancel₀]
    exact hP₀ ▸ pow_ne_zero _ hζ₀
  refine ⟨O', fun z => η z ^ (k : ℕ) * H k s (X z), fun z => η z * P z * HX z, χ, hO'o, hz₀,
    fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, ?_, fun u hu => ⟨?_, fun p ν hp => ?_⟩⟩
  · obtain ⟨⟨h1, h2, -⟩, -⟩ := hO' hz
    exact (((hηd z hz).pow _).mul (hHd k s hs z h1 h2)).differentiableWithinAt
  · obtain ⟨⟨h1, h2, -⟩, -, h4, -⟩ := hO' hz
    have h5 : ∀ᶠ t : ℂ in 𝓝 0, 1 + t ≠ 0 :=
      (continuous_const.add continuous_id).continuousAt.eventually_ne (by simp)
    have h6 : HasDerivAt (fun t : ℂ => (1 + t) * (P z / P z₀)) (P z / P z₀) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_add 1).mul_const (P z / P z₀)
    have h7 := (((h6.cpow_const (c := (M : ℂ)⁻¹) (by simpa using h4)).const_mul ζ₀).fun_pow
      (k : ℕ)).mul_const (H k s (X z))
    have h8 : HasLineDerivAt ℂ (fun z => η z ^ (k : ℕ) * H k s (X z))
        (k / M * (η z ^ (k : ℕ) * H k s (X z))) z z := by
      refine (h7.congr_deriv ?_).congr_of_eventuallyEq (h5.mono fun t ht => ?_)
      · have h8 : P z / P z₀ ≠ 0 := Complex.slitPlane_ne_zero h4
        have h9 : η z ^ ((k : ℕ) - 1) * η z = η z ^ (k : ℕ) := pow_sub_one_mul k.ne_zero _
        rw [add_zero, one_mul, Complex.cpow_sub _ _ h8, Complex.cpow_one, ← h9,
          mul_assoc (M : ℂ)⁻¹, div_mul_cancel₀ _ h8]
        simp only [η]
        ring
      · have h8 : X (z + t • z) = X z := funext fun i => by
          simp only [X, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← one_add_mul]
          exact mul_div_mul_left _ _ ht
        have h9 : P (z + t • z) = (1 + t) * P z := by
          simp only [P, HA, h8, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
        simp only [η, h8, h9, mul_div_assoc]
    exact ((((hηd z hz).pow _).mul (hHd k s hs z h1 h2)).hasFDerivAt.hasLineDerivAt z).unique h8
  · obtain ⟨⟨h1, h2, h3, -⟩, -⟩ := hO' hz
    exact (((hηd z hz).mul (hPd z h1 h2 h3)).mul
      (hHd _ _ hχs z h1 h2)).continuousAt.continuousWithinAt
  · change η z₀ * P z₀ * HX z₀ = _
    rw [hχ₀, hP₀, PNat.add_coe, PNat.one_coe, pow_succ']
    congr 2
    change ζ₀ * (P z₀ / P z₀) ^ _ = ζ₀
    rw [div_self (hP₀ ▸ pow_ne_zero _ hζ₀), Complex.one_cpow, mul_one]
  · have h1 := (hO' hu).2.1
    rw [← hl, LinearMap.sum_apply]
    exact h1
  · obtain ⟨⟨h1, h2, h3, h4⟩, -, -, h5⟩ := hO' hu
    have h6 : W.value M (φ a) p ≠ 0 :=
      right_ne_zero_of_mul ((hp.apply_eq M _ (hφ a)).symm.trans_ne h1)
    obtain ⟨c, h7, h8⟩ := h5 p h6 (hX hp)
    have h9 := hD.mem_irreducibleModuli _ h8
    have h10 : Q.proj (c • p) = Q.proj p := ((Q.proj_eq_iff _ _).2 ⟨c, rfl⟩).symm
    have h11 : W.ratio φ a (c • p) = X (wordValue φ u) := by
      rw [← hX hp]
      ext i
      have h12 := fun i => apply_mul_pow_eq (s := W.value M (φ i)) (W.mem_globalSections M _ (hφ i))
        (h10 ▸ h9) (rfl : c • p = c • p)
      rw [ratio, ratio, ← h12, ← h12, mul_div_mul_right _ _ (pow_ne_zero _ c.coe_ne_zero)]
    obtain ⟨ζ, hζ, hζ'⟩ := hfac hp h2 (h10 ▸ h9) (by rw [← h11, h7, h10])
    have h12 : P (wordValue φ u) = ζ ^ (M : ℕ) :=
      (div_eq_iff h3).2 ((hp.apply_eq M _ (hφ a)).trans (hζ' M _ hφs))
    have h13 : χ (loopOrbitVector hN (M + 1 : ℕ+) u) =
        ζ * (P (wordValue φ u) * HX (wordValue φ u)) := by
      rw [hp.apply_eq _ _ hχ, hζ' _ _ hχs, h12, ← mul_assoc, ← pow_succ']
      rfl
    beta_reduce
    rw [h13, mul_assoc (η _), hζ' k s hs]
    refine ⟨mul_ne_zero hζ (mul_ne_zero (h12 ▸ pow_ne_zero _ hζ) h4), ?_, by ring⟩
    rw [mul_pow, mul_pow ζ, hηM _ hu, h12]

end ValueSystem

end LaszloVacuum

end
