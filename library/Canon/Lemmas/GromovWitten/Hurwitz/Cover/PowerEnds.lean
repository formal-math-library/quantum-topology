/-
The monodromy of a covering along a circle, in coordinates in which it is a power.
-/
import Canon.Lemmas.Covering.Classification
import Canon.Lemmas.StableMappingClass.Moduli.Compact.PlaneCoverSurface

/-!
# Power maps and cycles

Over a punctured disc a covering is a union of power maps `u ↦ uᵏ`, and a circle round the centre
permutes the points over its beginning with one cycle of the length `k` for each of them.

## Main definitions

* `GromovWitten.IsPowerEnds`: the parametrisations of the parts.

## Main results

* `GromovWitten.IsPowerEnds.monodromy_circle`: the monodromy in these coordinates.
* `GromovWitten.IsPowerEnds.card_support`: the number of points that move.
-/

open Set Function Metric Topology
open StableMappingClass.Moduli
open scoped Real unitInterval

noncomputable section

namespace GromovWitten

variable {Y : Type*} [TopologicalSpace Y] {V : Set ℂ} {q : Y → V} {ι : Type*} {h : ℂ → ℂ}
  {k : ι → ℕ} {A : ι → ℂ → Y}

/-- The maps `A a` of the punctured unit disc parametrise the part of `Y` over the image of the
punctured disc by `h`, and `q` is there `h` of a power. -/
structure IsPowerEnds (q : Y → V) (h : ℂ → ℂ) (k : ι → ℕ) (A : ι → ℂ → Y) : Prop where
  pos : ∀ a, 0 < k a
  apply : ∀ a, ∀ u ∈ ring 0 1, (q (A a u) : ℂ) = h (u ^ k a)
  continuousOn : ∀ a, ContinuousOn (A a) (ring 0 1)
  injOn : ∀ a, InjOn (A a) (ring 0 1)
  disjoint : Pairwise (Disjoint on fun a => A a '' ring 0 1)
  exists_eq : ∀ y, (q y : ℂ) ∈ h '' ring 0 1 → ∃ a, ∃ u ∈ ring 0 1, A a u = y

/-- A rotation keeps the punctured disc. -/
theorem mul_exp_mem_ring {u : ℂ} (hu : u ∈ ring 0 1) (t : ℝ) :
    u * Complex.exp (t * Complex.I) ∈ ring 0 1 := by
  simpa [ring, Complex.norm_exp_ofReal_mul_I] using hu

namespace IsPowerEnds

variable (P : IsPowerEnds q h k A) (cov : IsCoveringMap q)
include P

/-- The circle turns the parameter by a part of the full angle. -/
theorem monodromy_circle {y : V} (c : Path y y) {w₀ : ℂ} (s : ℝ)
    (hc : ∀ t, (c t : ℂ) = h (w₀ * Complex.exp ((s * t : ℝ) * Complex.I))) {a : ι} {u : ℂ}
    (hu : u ∈ ring 0 1) (huw : u ^ k a = w₀) (hy : q (A a u) = y) :
    (cov.monodromy (.mk c) ⟨A a u, hy⟩ : Y) =
      A a (u * Complex.exp ((s / k a : ℝ) * Complex.I)) := by
  have hk : (k a : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (P.pos a).ne'
  rw [cov.monodromy_mk_eq_of_lift c ⟨A a u, hy⟩
    (Γ := fun t => A a (u * Complex.exp ((s / k a * t : ℝ) * Complex.I)))]
  · simp
  · exact (P.continuousOn a).comp_continuous (by fun_prop) fun t => mul_exp_mem_ring hu _
  · intro t
    refine Subtype.ext ((P.apply a _ (mul_exp_mem_ring hu _)).trans ?_)
    rw [hc, mul_pow, huw, ← Complex.exp_nat_mul]
    congr 3
    push_cast
    field_simp
  · simp

variable {w₀ : ℂ} (hw₀ : w₀ ∈ ring 0 1) (hh : InjOn h (ring 0 1)) {y : V} (hy : (y : ℂ) = h w₀)
include hw₀ hh hy

/-- The points over a value are given by the roots. -/
theorem exists_equiv : ∃ G : (Σ a, {u : ℂ // u ^ k a = w₀}) ≃ q ⁻¹' {y}, ∀ x, G x = A x.1 x.2 := by
  have hmem : ∀ {a} {u : ℂ}, u ^ k a = w₀ → u ∈ ring 0 1 := fun {a u} hu =>
    (pow_mem_ring_iff (P.pos a)).1 (hu ▸ hw₀)
  let G : (Σ a, {u : ℂ // u ^ k a = w₀}) → q ⁻¹' {y} := fun x => ⟨A x.1 x.2, Subtype.ext <| by
    rw [P.apply _ _ (hmem x.2.2), x.2.2, hy]⟩
  refine ⟨Equiv.ofBijective G ⟨?_, fun ⟨e, he⟩ => ?_⟩, fun _ => rfl⟩
  · rintro ⟨a, u, hu⟩ ⟨a', u', hu'⟩ hG
    have hG' : A a u = A a' u' := congrArg Subtype.val hG
    obtain rfl : a = a' := by
      by_contra hne
      exact disjoint_left.1 (P.disjoint hne) (mem_image_of_mem _ (hmem hu))
        (hG' ▸ mem_image_of_mem _ (hmem hu'))
    obtain rfl := P.injOn a (hmem hu) (hmem hu') hG'
    rfl
  · have he' : (q e : ℂ) = h w₀ := (congrArg Subtype.val (show q e = y from he)).trans hy
    obtain ⟨a, u, hu, rfl⟩ := P.exists_eq e ⟨w₀, hw₀, he'.symm⟩
    exact ⟨⟨a, u, hh ((pow_mem_ring_iff (P.pos a)).2 hu) hw₀ ((P.apply a u hu).symm.trans he')⟩,
      rfl⟩

/-- **The number of labels that a loop moves.**  The loop runs along a path, then once along the
circle, and back along the path. -/
theorem card_support [Fintype ι] {z₀ : V} {δ : Path.Homotopic.Quotient z₀ y} {c : Path y y} {s : ℝ}
    (hs : s = 2 * π ∨ s = -(2 * π))
    (hc : ∀ t, (c t : ℂ) = h (w₀ * Complex.exp ((s * t : ℝ) * Complex.I)))
    {S : Type*} [Fintype S] [DecidableEq S] (ε : S ≃ q ⁻¹' {z₀}) {τ : Equiv.Perm S}
    (hτ : ∀ x, cov.monodromy ((δ.trans (.mk c)).trans δ.symm) (ε x) = ε (τ x)) :
    τ.support.card = ∑ a with k a ≠ 1, k a := by
  obtain ⟨G, hG⟩ := P.exists_equiv hw₀ hh hy
  let Θ : (Σ a, {u : ℂ // u ^ k a = w₀}) ≃ S :=
    (G.trans (Equiv.ofBijective _ (cov.monodromy_bijective δ)).symm).trans ε.symm
  have hΘ : ∀ x, cov.monodromy δ (ε (Θ x)) = G x := fun x => by
    simp only [Θ, Equiv.trans_apply, ε.apply_symm_apply]
    exact (Equiv.ofBijective _ (cov.monodromy_bijective δ)).apply_symm_apply (G x)
  have hmove : ∀ x, τ (Θ x) = Θ x ↔ k x.1 = 1 := fun x => by
    have h1 : cov.monodromy δ (ε (τ (Θ x))) = cov.monodromy (.mk c) (G x) := by
      rw [← hτ, cov.monodromy_trans_apply, cov.monodromy_trans_apply, hΘ,
        ← cov.monodromy_trans_apply, Path.Homotopic.Quotient.symm_trans, cov.monodromy_refl, id]
    have hu : (x.2 : ℂ) ∈ ring 0 1 := (pow_mem_ring_iff (P.pos x.1)).1 (by rwa [x.2.2])
    have hk : ((k x.1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (P.pos x.1).ne'
    have hq : q (A x.1 x.2) = y := (congrArg q (hG x)).symm.trans (G x).2
    have hGx : G x = ⟨A x.1 x.2, hq⟩ := Subtype.ext (hG x)
    rw [← ε.injective.eq_iff, ← (cov.monodromy_bijective δ).injective.eq_iff, h1, hΘ,
      ← Subtype.coe_inj, hGx, P.monodromy_circle cov c s hc hu x.2.2 hq,
      (P.injOn x.1).eq_iff (mul_exp_mem_ring hu _) hu,
      mul_eq_left₀ (ne_zero_of_mem_ring le_rfl hu), Complex.exp_eq_one_iff]
    constructor
    · rintro ⟨m, hm⟩
      have hm' : s / k x.1 = m * (2 * π) := by
        refine Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero (hm.trans ?_))
        push_cast
        ring
      have h1 : (1 : ℝ) = |(m : ℝ)| * k x.1 := by
        have hs' : |s| = 2 * π := by
          rcases hs with rfl | rfl <;> simp [abs_of_pos Real.pi_pos]
        rw [div_eq_iff hk] at hm'
        rw [hm', abs_mul, abs_mul, abs_of_pos Real.two_pi_pos, Nat.abs_cast] at hs'
        exact (mul_right_cancel₀ Real.two_pi_pos.ne' (by linear_combination hs')).symm
      have h2 : |m| * k x.1 = 1 := mod_cast h1.symm
      exact Nat.eq_one_of_mul_eq_one_left (m := m.natAbs) (by zify; exact h2)
    · intro h1
      rcases hs with rfl | rfl
      · exact ⟨1, by simp [h1]⟩
      · exact ⟨-1, by simp [h1]⟩
  have hcard : ∀ a, Nat.card {u : ℂ // u ^ k a = w₀} = k a := fun a => by
    have h := encard_pow_eq (P.pos a) (ne_zero_of_mem_ring le_rfl hw₀)
    exact (Nat.card_coe_set_eq {u : ℂ | u ^ k a = w₀}).trans (by rw [ncard, h, ENat.toNat_natCast])
  have : ∀ a, Finite {u : ℂ // u ^ k a = w₀} := fun a =>
    Nat.finite_of_card_ne_zero ((hcard a).trans_ne (P.pos a).ne')
  rw [← Nat.subtype_card τ.support fun _ => Equiv.Perm.mem_support,
    ← Nat.card_congr (Θ.subtypeEquiv (p := fun x => k x.1 ≠ 1) fun x => (hmove x).not.symm),
    Nat.card_congr (Equiv.subtypeSigmaEquiv _ fun a => k a ≠ 1), Nat.card_sigma]
  simp only [hcard]
  exact (Finset.sum_subtype _ (by simp) _).symm

end IsPowerEnds

end GromovWitten
