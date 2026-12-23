/-
The invariants of Eynard and Orantin of the spectral curve of a torus knot exist.
-/
import Canon.Lemmas.Homfly.TorusKnot.Curve
import Canon.Lemmas.TopologicalRecursion.Existence

/-!
# The invariants of the spectral curve of a torus knot

The differentials are analytic at the ramification points, so the general theorems on existence,
structure and uniqueness of the invariants apply.

## Main results

* `Homfly.TorusKnot.analyticAt_spectralDx_of_mem`,
  `Homfly.TorusKnot.analyticAt_spectralDy_of_mem`.
* `Homfly.TorusKnot.mem_iff_analyticAt_spectralDx`: the ramification points are the zeros of
  `dx` at which it is analytic.
* `Homfly.TorusKnot.exists_isGenusZeroInvariants`: existence.
-/

noncomputable section

namespace Homfly.TorusKnot

open Filter TopologicalRecursion
open scoped Topology

variable {P Q : ℕ} {l : ℂˣ} {R : Finset ℂ}
  (hR : ∀ s, s ∈ R ↔ s ≠ 0 ∧ s ≠ 1 ∧ (l : ℂ) ^ 2 * s ≠ 1 ∧ spectralDx P Q l s = 0)

/-- At infinity `dx` has a pole, so that `x` is not ramified there. -/
theorem not_tendsto_spectralDx (hP : 0 < P) (Q : ℕ) (l : ℂˣ) :
    ¬ Tendsto (fun s => s ^ 2 * spectralDx P Q l s) (Bornology.cobounded ℂ) (𝓝 0) := fun h => by
  have hf : ContinuousAt (fun w : ℂ => P + Q / (w - 1) - Q * (l : ℂ) ^ 2 / (w - (l : ℂ) ^ 2)) 0 := by
    fun_prop (disch := simp)
  have h0 := tendsto_nhds_unique ((hf.tendsto.comp tendsto_inv₀_cobounded).congr' ?_)
    (h.mul tendsto_inv₀_cobounded)
  · simp [div_neg, hP.ne'] at h0
  filter_upwards [Bornology.eventually_ne_cobounded 0, Bornology.eventually_ne_cobounded 1,
    Bornology.eventually_ne_cobounded ((l : ℂ) ^ 2)⁻¹] with s h0 h1 h2
  have h2 : (l : ℂ) ^ 2 * s ≠ 1 := fun e => h2 (eq_inv_of_mul_eq_one_right e)
  rw [spectralDx_eq h0 h1 h2]
  have := sub_ne_zero.2 (Ne.symm h1)
  have := sub_ne_zero.2 (Ne.symm h2)
  simp only [Function.comp_apply]
  field_simp

include hR

/-- `dx` is analytic at the ramification points. -/
theorem analyticAt_spectralDx_of_mem {a : ℂ} (ha : a ∈ R) :
    AnalyticAt ℂ (spectralDx P Q l) a :=
  analyticAt_spectralDx ((hR a).1 ha).1 ((hR a).1 ha).2.1 ((hR a).1 ha).2.2.1

/-- `dy` is analytic at the ramification points. -/
theorem analyticAt_spectralDy_of_mem (c d : ℤ) {a : ℂ} (ha : a ∈ R) :
    AnalyticAt ℂ (spectralDy c d l) a :=
  analyticAt_spectralDy ((hR a).1 ha).1 ((hR a).1 ha).2.1 ((hR a).1 ha).2.2.1

/-- The ramification points are the zeros of `dx` at which it is analytic: its value at `0`, `1`
and `λ⁻¹` is `0`, but at each it is unbounded nearby. -/
theorem mem_iff_analyticAt_spectralDx (hP : 0 < P) (hQ : 0 < Q) (hl : (l : ℂ) ^ 2 ≠ 1) (a : ℂ) :
    a ∈ R ↔ AnalyticAt ℂ (spectralDx P Q l) a ∧ spectralDx P Q l a = 0 := by
  have hQ0 : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hQ.ne'
  have hl0 : (l : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 l.ne_zero
  refine ⟨fun ha => ⟨analyticAt_spectralDx_of_mem hR ha, ((hR a).1 ha).2.2.2⟩, fun h => ?_⟩
  have hgood : ∀ᶠ z in 𝓝[≠] a, z ≠ 0 ∧ z ≠ 1 ∧ (l : ℂ) ^ 2 * z ≠ 1 := by
    have hfin : ∀ᶠ z in 𝓝 a, z ∉ ({0, 1, ((l : ℂ) ^ 2)⁻¹} : Set ℂ) \ {a} :=
      ((Set.toFinite _).sdiff (t := {a})).isClosed.isOpen_compl.eventually_mem (by simp)
    filter_upwards [mem_nhdsWithin_of_mem_nhds hfin, self_mem_nhdsWithin] with z h1 (h2 : z ≠ a)
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, h2, not_false_eq_true,
      and_true, not_or] at h1
    exact ⟨h1.1, h1.2.1, fun e => h1.2.2 (eq_inv_of_mul_eq_one_right e)⟩
  have key : ∀ u v : ℂ → ℂ, ContinuousAt u a → ContinuousAt v a → u a = 0 → v a ≠ 0 →
      (∀ z, z ≠ 0 → z ≠ 1 → (l : ℂ) ^ 2 * z ≠ 1 →
        u z * (P / z + Q / (1 - z) - Q * (l : ℂ) ^ 2 / (1 - (l : ℂ) ^ 2 * z)) = v z) → False := by
    intro u v hu hv hu0 hv0 he
    have h1 : Tendsto (fun z => u z * spectralDx P Q l z) (𝓝[≠] a)
        (𝓝 (u a * spectralDx P Q l a)) :=
      (hu.mul h.1.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
    rw [hu0, zero_mul] at h1
    refine hv0 (tendsto_nhds_unique (hv.tendsto.mono_left nhdsWithin_le_nhds) (h1.congr' ?_))
    filter_upwards [hgood] with z hz
    rw [spectralDx_eq hz.1 hz.2.1 hz.2.2, he z hz.1 hz.2.1 hz.2.2]
  have h0 : a ≠ 0 := fun e => by
    subst e
    refine key id (fun z => P + z * (Q / (1 - z) - Q * (l : ℂ) ^ 2 / (1 - (l : ℂ) ^ 2 * z)))
      continuousAt_id (by fun_prop (disch := simp)) rfl (by simp [hP.ne']) fun z z0 _ _ => ?_
    simp only [id_eq]
    field_simp
    ring
  have h1 : a ≠ 1 := fun e => by
    subst e
    refine key (fun z => 1 - z)
      (fun z => Q + (1 - z) * (P / z - Q * (l : ℂ) ^ 2 / (1 - (l : ℂ) ^ 2 * z)))
      (by fun_prop) (by fun_prop (disch := simp [sub_ne_zero, Ne.symm hl])) (sub_self 1)
      (by simpa using hQ0) fun z _ z1 _ => ?_
    have := sub_ne_zero.2 (Ne.symm z1)
    field_simp
    ring
  refine (hR a).2 ⟨h0, h1, fun e => ?_, h.2⟩
  refine key (fun z => 1 - (l : ℂ) ^ 2 * z)
    (fun z => -(Q * (l : ℂ) ^ 2) + (1 - (l : ℂ) ^ 2 * z) * (P / z + Q / (1 - z)))
    (by fun_prop) (by fun_prop (disch := simp [sub_ne_zero, h0, Ne.symm h1])) (by simp [e])
    (by simp [e, hQ0, hl0]) fun z _ _ z2 => ?_
  have := sub_ne_zero.2 (Ne.symm z2)
  field_simp
  ring

/-- The invariants of the spectral curve exist. -/
theorem exists_isGenusZeroInvariants (hP : 0 < P) (hQ : 0 < Q) (hl : (l : ℂ) ^ 2 ≠ 1) {c d : ℤ}
    (hcd : (P : ℤ) * d + (Q : ℤ) * c = 1)
    {σ : ℂ → ℂ → ℂ} (hσ : ∀ a ∈ R, IsDeckInvolution (spectralDx P Q l) a (σ a)) :
    ∃ ω, IsGenusZeroInvariants (spectralDx P Q l) (spectralDy c d l) R σ ω :=
  ⟨_, isGenusZeroInvariants_pointInvariant (fun _ ha => analyticAt_spectralDx_of_mem hR ha)
    (fun _ ha => analyticAt_spectralDy_of_mem hR c d ha) hσ
    (mem_iff_analyticAt_spectralDx hR hP hQ hl) (fun a ha => by
      obtain ⟨h0, h1, h2, h3⟩ := (hR a).1 ha
      have h := mul_spectralDy_of_spectralDx_eq_zero hcd h0 h1 h2 h3
      exact right_ne_zero_of_mul (h ▸ one_div_ne_zero h0)) (not_tendsto_spectralDx hP Q l)⟩

end Homfly.TorusKnot
