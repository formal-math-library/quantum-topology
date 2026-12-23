/-
Multiplicative functions on the sheets of a covering of a closed surface.
-/
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.Abel
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.Cover
import Canon.Lemmas.FurtherProofs.LaszloVacuum.Heisenberg.PolarTuple

/-!
# Multiplicative functions on the sheets of a covering

A group acts on the half-plane and permutes the sheets of a covering of the closed surface.  For two
points of the covering over one point of the surface there are functions, one on every sheet, that
the group permutes up to phases, with a simple zero at one of the two points, a simple pole at the
other one, and the product one.

## Main definitions

* `LaszloRigidity.IsSheetFunction`: functions on the sheets with given orders over one point.

## Main results

* `LaszloRigidity.exists_isSheetFunction`: functions with one zero and one pole.
-/

open Complex Set Filter Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open FurtherTheory.Faithful LowDimensionalTopology.TwistedHodge LaszloVacuum
open scoped MatrixGroups

noncomputable section

namespace LaszloRigidity

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {F : Γ →* Circle} {D : ℂ → ℤ} {p z : ℂ}

/-- The points of two sheets over different points of the surface. -/
theorem orbitDivisor_translate_eq_zero (H : Subgroup Γ) (hp : p ∈ upperHalfPlaneSet)
    (hz : z ∈ offOrbits ι {p}) (s t : Γ) :
    orbitDivisor (ι.comp H.subtype) (moebius (ι s⁻¹) p) (moebius (ι t⁻¹) z) = 0 := by
  refine orbitDivisor_of_notMem fun ⟨γ, hγ⟩ => hz.2 p rfl (t * γ * s⁻¹) ?_
  rw [map_mul, map_mul, moebius_mul _ _ hp, moebius_mul _ _ (moebius_mem _ hp)]
  refine (congrArg _ hγ).trans ?_
  rw [← moebius_mul _ _ hz.1, ← map_mul, mul_inv_cancel, map_one, moebius_one hz.1]

open Classical in
/-- The points of two sheets over one point of the surface. -/
theorem orbitDivisor_translate (H : Subgroup Γ)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1)
    (hp : p ∈ upperHalfPlaneSet) (s t : Γ) :
    orbitDivisor (ι.comp H.subtype) (moebius (ι s⁻¹) p) (moebius (ι t⁻¹) p) =
      if t⁻¹ * s ∈ H then 1 else 0 := by
  split_ifs with h
  · refine orbitDivisor_of_mem ⟨⟨_, h⟩, ?_⟩
    change moebius (ι (t⁻¹ * s)) _ = _
    rw [← moebius_mul _ _ hp, ← map_mul, mul_inv_cancel_right]
  · refine orbitDivisor_of_notMem fun ⟨γ, hγ⟩ => h ?_
    have h1 : t * γ * s⁻¹ = 1 := hfree _ p hp (by
      rw [map_mul, map_mul, moebius_mul _ _ hp, moebius_mul _ _ (moebius_mem _ hp)]
      refine (congrArg _ hγ).trans ?_
      rw [← moebius_mul _ _ hp, ← map_mul, mul_inv_cancel, map_one, moebius_one hp])
    rw [← mul_inv_eq_one.1 h1, inv_mul_cancel_left]
    exact γ.2

/-- A multiplicative function can be chosen to be regular where its divisor is zero. -/
theorem exists_isMultiplicative_regular (h : HasMultiplier ι D F) :
    ∃ f, IsMultiplicative ι F D f ∧ ∀ z ∈ upperHalfPlaneSet, D z = 0 →
      AnalyticAt ℂ f z ∧ ∀ γ, f (moebius (ι γ) z) = F γ * f z := by
  obtain ⟨f₀, hf₀⟩ := h
  set f := toMeromorphicNFOn f₀ upperHalfPlaneSet
  have hff : ∀ z ∈ upperHalfPlaneSet, ∀ᶠ w in 𝓝[≠] z, f w = f₀ w := fun z hz =>
    hf₀.meromorphicOn.toMeromorphicNFOn_eq_self_on_nhdsNE hz
  have hnf : MeromorphicNFOn f upperHalfPlaneSet := meromorphicNFOn_toMeromorphicNFOn _ _
  have hD : ∀ z ∈ upperHalfPlaneSet, meromorphicOrderAt f z = D z := fun z hz => by
    rw [meromorphicOrderAt_toMeromorphicNFOn hf₀.meromorphicOn hz, hf₀.order_eq z hz]
  have hm : IsMultiplicative ι F D f := {
    meromorphicOn := hnf.meromorphicOn
    apply_moebius γ z hz := by
      filter_upwards [(tendsto_moebius_nhdsNE (ι γ) hz).eventually (hff _ (moebius_mem _ hz)),
        hff z hz, hf₀.apply_moebius γ z hz] with w h1 h2 h3
      rw [h1, h2, h3]
    order_eq := hD }
  have ha : ∀ z ∈ upperHalfPlaneSet, D z = 0 → AnalyticAt ℂ f z := fun z hz h0 =>
    (hnf hz).meromorphicOrderAt_nonneg_iff_analyticAt.1 (by rw [hD z hz, h0]; rfl)
  refine ⟨f, hm, fun z hz h0 => ⟨ha z hz h0, fun γ => ?_⟩⟩
  have h1 : ContinuousAt (fun w => f (moebius (ι γ) w)) z :=
    (ha _ (moebius_mem _ hz) (by rw [hm.divisor_moebius γ hz, h0])).continuousAt.comp
      (analyticAt_moebius (ι γ) hz).1.continuousAt
  exact tendsto_nhds_unique (h1.tendsto.mono_left nhdsWithin_le_nhds)
    (((continuousAt_const.mul (ha z hz h0).continuousAt).tendsto.mono_left
      nhdsWithin_le_nhds).congr' ((hm.apply_moebius γ z hz).mono fun w hw => hw.symm))

/-- Finite products of multiplicative functions. -/
theorem isMultiplicative_prod {J : Type*} (s : Finset J) {F : J → Γ →* Circle} {D : J → ℂ → ℤ}
    {f : J → ℂ → ℂ} (h : ∀ j, IsMultiplicative ι (F j) (D j) (f j)) :
    IsMultiplicative ι (∏ j ∈ s, F j) (∑ j ∈ s, D j) (∏ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact {
      meromorphicOn := fun z _ => MeromorphicAt.const 1 z
      apply_moebius := fun γ z _ => by simp
      order_eq := fun z _ => by simp }
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
    exact (h a).mul ih

variable {J : Type*} [Fintype J] {σ : Γ →* Equiv.Perm J} {n : J → ℤ} {u : Γ → J → Circle}
  {f : J → ℂ → ℂ}

/-- The functions `f j` on the sheets `j` of a covering are permuted by `σ` up to the phases `u`.
Their product is one, they are holomorphic off the orbit of `p`, and at `p` the order of `f j` is
`n j`. -/
structure IsSheetFunction (ι : Γ →* SL(2, ℝ)) (σ : Γ →* Equiv.Perm J) (p : ℂ) (n : J → ℤ)
    (u : Γ → J → Circle) (f : J → ℂ → ℂ) : Prop where
  analyticAt : ∀ z ∈ offOrbits ι {p}, ∀ j, AnalyticAt ℂ (f j) z
  prod_eq_one : ∀ z ∈ offOrbits ι {p}, ∏ j, f j z = 1
  apply_moebius : ∀ γ, ∀ z ∈ offOrbits ι {p}, ∀ j,
    f (σ γ j) (moebius (ι γ) z) = u γ j * f j z
  meromorphicAt : ∀ j, MeromorphicAt (f j) p
  order_eq : ∀ j, meromorphicOrderAt (f j) p = n j

namespace IsSheetFunction

/-- The functions have no zeros off the orbit. -/
theorem ne_zero (hf : IsSheetFunction ι σ p n u f) (hz : z ∈ offOrbits ι {p}) (j : J) :
    f j z ≠ 0 := fun h0 =>
  zero_ne_one ((Finset.prod_eq_zero (Finset.mem_univ j) h0).symm.trans (hf.prod_eq_one z hz))

/-- The phases are a cocycle. -/
theorem phase_mul (hf : IsSheetFunction ι σ p n u f) (h : IsProperCocompact ι)
    (hp : p ∈ upperHalfPlaneSet) (γ δ : Γ) (j : J) : u (γ * δ) j = u γ (σ δ j) * u δ j := by
  obtain ⟨z, hz⟩ := (eventually_mem_offOrbits h (finite_singleton p)
    (singleton_subset_iff.2 hp) hp).exists
  refine Circle.ext (mul_right_cancel₀ (hf.ne_zero hz j) ?_)
  rw [← hf.apply_moebius _ z hz, map_mul, map_mul, Equiv.Perm.mul_apply, moebius_mul _ _ hz.1,
    hf.apply_moebius γ _ (moebius_mem_offOrbits (singleton_subset_iff.2 hp) δ hz),
    hf.apply_moebius δ z hz, Circle.coe_mul, mul_assoc]

/-- The product of the phases is one. -/
theorem prod_phase (hf : IsSheetFunction ι σ p n u f) (h : IsProperCocompact ι)
    (hp : p ∈ upperHalfPlaneSet) (γ : Γ) : ∏ j, (u γ j : ℂ) = 1 := by
  obtain ⟨z, hz⟩ := (eventually_mem_offOrbits h (finite_singleton p)
    (singleton_subset_iff.2 hp) hp).exists
  have h1 := hf.prod_eq_one _ (moebius_mem_offOrbits (singleton_subset_iff.2 hp) γ hz)
  rw [← Equiv.prod_comp (σ γ), Finset.prod_congr rfl fun j _ => hf.apply_moebius γ z hz j,
    Finset.prod_mul_distrib, hf.prod_eq_one z hz, mul_one] at h1
  exact h1

end IsSheetFunction

/-- **Functions on the sheets** of a covering with one zero and one pole over the point `p`. -/
theorem exists_isSheetFunction [DecidableEq J] (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1)
    (htr : ∀ i j, ∃ γ, σ γ i = j) (hσ : ∀ γ i, σ γ i = i → σ γ = 1)
    (hp : p ∈ upperHalfPlaneSet) (i k : J) :
    ∃ u f, IsSheetFunction ι σ p (Pi.single i 1 - Pi.single k 1) u f := by
  choose t ht using htr i
  have hker : ∀ γ, γ ∈ σ.ker ↔ σ γ i = i := fun γ =>
    ⟨fun hγ => by rw [MonoidHom.mem_ker.1 hγ]; rfl, fun hγ => hσ γ i hγ⟩
  have hH : ∀ γ j, (t (σ γ j))⁻¹ * γ * t j ∈ σ.ker := fun γ j => by
    rw [hker, map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ht, map_inv,
      Equiv.Perm.inv_eq_iff_eq, ht]
  have hmem : ∀ a j, (t j)⁻¹ * t a ∈ σ.ker ↔ j = a := fun a j => by
    rw [hker, map_mul, Equiv.Perm.mul_apply, ht, map_inv, Equiv.Perm.inv_eq_iff_eq, ht, eq_comm]
  have hc : IsProperCocompact (ι.comp σ.ker.subtype) := isProperCocompact_comp_subtype h σ.ker
  have hfree' : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι.comp σ.ker.subtype γ) z = z → γ = 1 :=
    fun γ z hz hγ => Subtype.ext (hfree γ z hz hγ)
  obtain ⟨F, hF⟩ := exists_hasMultiplier_sub hfree' hc (moebius_mem (ι (t i)⁻¹) hp)
    (moebius_mem (ι (t k)⁻¹) hp)
  obtain ⟨D, hD⟩ : ∃ D, D = orbitDivisor (ι.comp σ.ker.subtype) (moebius (ι (t i)⁻¹) p) -
    orbitDivisor (ι.comp σ.ker.subtype) (moebius (ι (t k)⁻¹) p) := ⟨_, rfl⟩
  rw [← hD] at hF
  have hD0 : ∀ z ∈ offOrbits ι {p}, ∀ j, D (moebius (ι (t j)⁻¹) z) = 0 := fun z hz j => by
    rw [hD, Pi.sub_apply, orbitDivisor_translate_eq_zero _ hp hz,
      orbitDivisor_translate_eq_zero _ hp hz, sub_zero]
  have hDp : ∀ j, D (moebius (ι (t j)⁻¹) p) = (Pi.single i 1 - Pi.single k 1 : J → ℤ) j :=
    fun j => by
      rw [hD, Pi.sub_apply, orbitDivisor_translate _ hfree hp, orbitDivisor_translate _ hfree hp,
        Pi.sub_apply, Pi.single_apply, Pi.single_apply]
      simp only [hmem]
  obtain ⟨f, hf, hreg⟩ := exists_isMultiplicative_regular hF
  have hsheet : ∀ γ j, ∀ z ∈ upperHalfPlaneSet, moebius (ι (t (σ γ j))⁻¹) (moebius (ι γ) z) =
      moebius (ι.comp σ.ker.subtype ⟨_, hH γ j⟩) (moebius (ι (t j)⁻¹) z) := fun γ j z hz => by
    change _ = moebius (ι ((t (σ γ j))⁻¹ * γ * t j)) _
    rw [← moebius_mul _ _ hz, ← moebius_mul _ _ hz, ← map_mul, ← map_mul, mul_inv_cancel_right]
  have hm : ∀ j, IsMultiplicative (ι.comp σ.ker.subtype)
      (F.comp (MulAut.conjNormal (t j)⁻¹ : MulAut σ.ker).toMonoidHom)
      (D ∘ moebius (ι (t j)⁻¹)) (f ∘ moebius (ι (t j)⁻¹)) := fun j =>
    hf.comp _ _ fun γ => by
      change _ = ι (MulAut.conjNormal (t j)⁻¹ γ : σ.ker) * _
      rw [MulAut.conjNormal_apply, ← map_mul, inv_mul_cancel_right]
      exact (map_mul ι _ _).symm
  -- the product of the functions has no zeros and no poles
  obtain ⟨c, hc0, hG⟩ := (isMultiplicative_prod Finset.univ hm).exists_eq_const hc fun z hz => by
    rw [Finset.sum_apply]
    by_cases hpz : ∀ γ, moebius (ι γ) p ≠ z
    · exact (Finset.sum_eq_zero fun j _ => hD0 z ⟨hz, by rintro _ rfl; exact hpz⟩ j).ge
    · push Not at hpz
      obtain ⟨γ, rfl⟩ := hpz
      rw [← Equiv.sum_comp (σ γ)]
      refine (Eq.trans (Finset.sum_congr rfl fun j _ => ?_)
        (show ∑ j, (Pi.single i 1 - Pi.single k 1 : J → ℤ) j = 0 by simp)).ge
      rw [Function.comp_apply, hsheet γ j p hp, hf.divisor_moebius _ (moebius_mem _ hp), hDp]
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq c⁻¹ (Fintype.card_pos_iff.2 ⟨i⟩)
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    rw [zero_pow (Fintype.card_pos_iff.2 ⟨i⟩).ne', eq_comm, inv_eq_zero] at hμ
    exact hc0 hμ
  have ha : ∀ z ∈ offOrbits ι {p}, ∀ j, AnalyticAt ℂ (f ∘ moebius (ι (t j)⁻¹)) z := fun z hz j =>
    (hreg _ (moebius_mem _ hz.1) (hD0 z hz j)).1.comp (analyticAt_moebius _ hz.1).1
  refine ⟨fun γ j => F ⟨_, hH γ j⟩, fun j z => μ * f (moebius (ι (t j)⁻¹) z),
    fun z hz j => analyticAt_const.mul (ha z hz j), fun z hz => ?_, fun γ z hz j => ?_,
    fun j => (MeromorphicAt.const μ p).mul ((hm j).meromorphicOn p hp), fun j => ?_⟩
  · have h1 : ContinuousAt (∏ j, f ∘ moebius (ι (t j)⁻¹)) z :=
      (Finset.analyticAt_prod _ fun j _ => ha z hz j).continuousAt
    have h2 := tendsto_nhds_unique (h1.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' ((hG z hz.1).mono fun w hw => hw.symm))
    rw [Finset.prod_apply] at h2
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hμ]
    exact (congrArg _ h2).trans (inv_mul_cancel₀ hc0)
  · rw [hsheet γ j z hz.1, (hreg _ (moebius_mem _ hz.1) (hD0 z hz j)).2]
    ring
  · have h1 := meromorphicOrderAt_mul (MeromorphicAt.const μ p) ((hm j).meromorphicOn p hp)
    rw [(hm j).order_eq p hp, Function.comp_apply, hDp, meromorphicOrderAt_const, if_neg hμ0,
      zero_add] at h1
    exact h1

end LaszloRigidity
