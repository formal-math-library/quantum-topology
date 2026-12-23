/-
Normal fields of a moving metric which are tangent to given discs.
-/
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Analysis.InnerProductSpace.Continuous
import Canon.Lemmas.FurtherProofs.KuperbergFramed.BentFields

/-!
# Normal fields tangent to discs

The normal `n` of a surface depends on the metric.  For a path of metrics which are adapted to discs
at both ends, a shear which fixes the directions of the surface makes the normals tangent to the
discs at all times; then they extend over the discs.

## Main definitions

* `FurtherProofs.KuperbergFramed.tangentPart`: the part of a vector orthogonal to another one.

## Main results

* `FurtherProofs.KuperbergFramed.exists_extension_eq_zero`: Tietze's theorem for functions which
  vanish on a second closed set.
* `FurtherProofs.KuperbergFramed.exists_tangent_normal`: the shear and the normal field.
* `FurtherProofs.KuperbergFramed.exists_crossing_field`: fields which cross the discs near a point
  of the rim, with given directions at both ends and along the rim.
-/

open Set Filter Topology
open scoped unitInterval

noncomputable section

namespace FurtherProofs.KuperbergFramed

section Extension

variable {X V : Type*} [TopologicalSpace X] [NormalSpace X] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Extension by zero**: a continuous function on a closed set `A` which vanishes on a second
closed set `B` extends to a continuous function which vanishes on `B`. -/
theorem exists_extension_eq_zero {A B : Set X} (hA : IsClosed A) (hB : IsClosed B) {f : X → V}
    (hf : ContinuousOn f A) (h0 : ∀ x ∈ A, x ∈ B → f x = 0) :
    ∃ F : X → V, Continuous F ∧ (∀ x ∈ A, F x = f x) ∧ ∀ x ∈ B, F x = 0 := by
  have hBf : ∀ x ∈ B, A.indicator f x = 0 := fun x hx => by
    by_cases hxA : x ∈ A
    · rw [indicator_of_mem hxA, h0 x hxA hx]
    · exact indicator_of_notMem hxA f
  have hAB : ContinuousOn (A.indicator f) (A ∪ B) :=
    (hf.congr fun x hx => indicator_of_mem hx f).union_of_isClosed
      (continuousOn_const.congr hBf) hA hB
  have := TietzeExtension.of_tvs ℝ (E := V)
  obtain ⟨F, hF⟩ := ContinuousMap.exists_restrict_eq (hA.union hB) ⟨_, hAB.domRestrict⟩
  have hF' : ∀ x ∈ A ∪ B, F x = A.indicator f x := fun x hx => DFunLike.congr_fun hF ⟨x, hx⟩
  exact ⟨F, F.continuous, fun x hx => (hF' x (.inl hx)).trans (indicator_of_mem hx f),
    fun x hx => (hF' x (.inr hx)).trans (hBf x hx)⟩

end Extension

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {u w x : V}

/-- The part of `w` which is orthogonal to `u`, times the square of the length of `u`. -/
def tangentPart (u w : V) : V := ‖u‖ ^ 2 • w - inner ℝ u w • u

/-- It is orthogonal to `u`. -/
theorem inner_tangentPart (u w : V) : inner ℝ u (tangentPart u w) = 0 := by
  rw [tangentPart, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  ring

/-- Products with vectors which are orthogonal to `u`. -/
theorem inner_tangentPart_left (hx : inner ℝ u x = 0) :
    inner ℝ (tangentPart u w) x = ‖u‖ ^ 2 * inner ℝ w x := by
  rw [tangentPart, inner_sub_left, real_inner_smul_left, real_inner_smul_left, hx, mul_zero,
    sub_zero]

/-- It is on the side of `w`, unless `w` is a multiple of `u`. -/
theorem inner_tangentPart_pos (hu : u ≠ 0) (hx : inner ℝ u x = 0) (hw : inner ℝ w x ≠ 0) :
    0 < inner ℝ w (tangentPart u w) := by
  have h1 : tangentPart u w ≠ 0 := fun h => by
    have h2 := inner_tangentPart_left (w := w) hx
    rw [h, inner_zero_left] at h2
    exact mul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.2 hu)) hw h2.symm
  have h2 := inner_tangentPart_left (w := w) (inner_tangentPart u w)
  rw [real_inner_self_eq_norm_sq] at h2
  have h3 : 0 < ‖tangentPart u w‖ ^ 2 := pow_pos (norm_pos_iff.2 h1) 2
  exact pos_of_mul_pos_right (h2 ▸ h3) (sq_nonneg _)

/-- It depends continuously on the two vectors. -/
theorem continuous_tangentPart : Continuous fun z : V × V => tangentPart z.1 z.2 := by
  unfold tangentPart
  fun_prop

variable [FiniteDimensional ℝ V] {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M]

/-- **Normals which are tangent to discs.** Let `n` be a path of normals of the surface `S` with the
gradient `G`, which at both ends are tangent to the discs `D` with the normal field `W`. There are
tangent vectors `s` of the surface such that the vectors `n - ⟪G, n⟫ s` are tangent to the discs at
all times, and the field of these directions extends to a field `N` which is tangent to the discs.
Nothing changes at both ends and in the set `C`, where the normals do not depend on the time. -/
theorem exists_tangent_normal {G W : M → V} {n : I × M → V} (hG : Continuous G) (hW : Continuous W)
    (hn : Continuous n) {S D C : Set M} (hS : IsClosed S) (hD : IsClosed D) (hC : IsClosed C)
    (hCD : Disjoint C D) (hGn : ∀ t, ∀ p ∈ S, 0 < inner ℝ (G p) (n (t, p)))
    (hW0 : ∀ p ∈ D, W p ≠ 0)
    (hGW : ∀ p ∈ D, p ∈ S → ∃ u, inner ℝ (G p) u = 0 ∧ inner ℝ (W p) u ≠ 0)
    (hN : ∀ t, t = 0 ∨ t = 1 → ∀ p ∈ D, p ∈ S → inner ℝ (W p) (n (t, p)) = 0)
    (hv : ∀ t, ∀ p ∈ C, p ∈ S → ‖n (t, p)‖⁻¹ • n (t, p) = ‖n (0, p)‖⁻¹ • n (0, p)) :
    ∃ s N : I × M → V, Continuous s ∧ Continuous N ∧ (∀ t p, inner ℝ (G p) (s (t, p)) = 0) ∧
      (∀ t p, t = 0 ∨ t = 1 ∨ p ∈ C → s (t, p) = 0) ∧
      (∀ t, ∀ p ∈ S, N (t, p) = ‖n (t, p) - inner ℝ (G p) (n (t, p)) • s (t, p)‖⁻¹ •
        (n (t, p) - inner ℝ (G p) (n (t, p)) • s (t, p))) ∧
      (∀ t, ∀ p ∈ D, inner ℝ (W p) (N (t, p)) = 0) ∧ ∀ t, ∀ p ∈ C, N (t, p) = N (0, p) := by
  have hG0 : ∀ p ∈ S, G p ≠ 0 := fun p hp h => by
    have h1 := hGn 0 p hp
    rw [h, inner_zero_left] at h1
    exact h1.false
  have hGc : Continuous fun q : I × M => G q.2 := hG.comp continuous_snd
  have hWc : Continuous fun q : I × M => W q.2 := hW.comp continuous_snd
  -- the shear
  let v : M → V := fun p => tangentPart (G p) (W p)
  have hvc : Continuous v := continuous_tangentPart.comp (hG.prodMk hW)
  have hWv : ∀ p ∈ D, p ∈ S → 0 < inner ℝ (W p) (v p) := fun p hp hpS => by
    obtain ⟨u, hu, hu'⟩ := hGW p hp hpS
    exact inner_tangentPart_pos (hG0 p hpS) hu hu'
  obtain ⟨c, hc, hcA, hcB⟩ := exists_extension_eq_zero (X := I × M) (V := ℝ)
    (A := univ ×ˢ (D ∩ S)) (B := {0, 1} ×ˢ univ ∪ univ ×ˢ C) (isClosed_univ.prod (hD.inter hS))
    (((finite_singleton (1 : I)).insert 0).isClosed.prod isClosed_univ |>.union
      (isClosed_univ.prod hC))
    (f := fun q => inner ℝ (W q.2) (n q) / (inner ℝ (G q.2) (n q) * inner ℝ (W q.2) (v q.2)))
    (((hWc.inner hn).continuousOn).div ((hGc.inner hn).mul (hWc.inner
      (hvc.comp continuous_snd))).continuousOn fun q hq =>
        (mul_pos (hGn q.1 q.2 hq.2.2) (hWv q.2 hq.2.1 hq.2.2)).ne')
    (by
      rintro ⟨t, p⟩ ⟨-, hpD, hpS⟩ (⟨ht, -⟩ | ⟨-, hp⟩)
      · simp [hN t ht p hpD hpS]
      · exact absurd hpD (disjoint_left.1 hCD hp))
  let s : I × M → V := fun q => c q • v q.2
  have hsc : Continuous s := hc.smul (hvc.comp continuous_snd)
  have hGs : ∀ q : I × M, inner ℝ (G q.2) (s q) = 0 := fun q => by
    rw [real_inner_smul_right, inner_tangentPart, mul_zero]
  let m : I × M → V := fun q => n q - inner ℝ (G q.2) (n q) • s q
  have hmc : Continuous m := hn.sub ((hGc.inner hn).smul hsc)
  have hm0 : ∀ t, ∀ p ∈ S, m (t, p) ≠ 0 := fun t p hp h => by
    have h1 : inner ℝ (G p) (m (t, p)) = inner ℝ (G p) (n (t, p)) := by
      rw [inner_sub_right, real_inner_smul_right, hGs (t, p), mul_zero, sub_zero]
    rw [h, inner_zero_right] at h1
    exact (hGn t p hp).ne h1
  have hWm : ∀ t, ∀ p ∈ D, p ∈ S → inner ℝ (W p) (m (t, p)) = 0 := fun t p hp hpS => by
    have h1 : s (t, p) = c (t, p) • v p := rfl
    rw [inner_sub_right, real_inner_smul_right, h1, real_inner_smul_right,
      hcA (t, p) ⟨trivial, hp, hpS⟩]
    field_simp [(hGn t p hpS).ne', (hWv p hp hpS).ne']
    ring
  -- an extension of the normal, made tangent to the discs
  obtain ⟨N₀, hN₀c, hN₀, -⟩ := exists_extension_eq_zero (X := I × M) (isClosed_univ.prod hS)
    isClosed_empty (f := fun q => ‖m q‖⁻¹ • m q)
    ((hmc.norm.continuousOn.inv₀ fun q hq => norm_ne_zero_iff.2 (hm0 q.1 q.2 hq.2)).smul
      hmc.continuousOn) fun _ _ h => h.elim
  obtain ⟨F, hFc, hFD, hFS⟩ := exists_extension_eq_zero (X := I × M) (isClosed_univ.prod hD)
    (isClosed_univ.prod hS) (f := fun q => (inner ℝ (W q.2) (N₀ q) / ‖W q.2‖ ^ 2) • W q.2)
    (((hWc.inner hN₀c).continuousOn.div (hWc.norm.pow 2).continuousOn fun q hq =>
      pow_ne_zero 2 (norm_ne_zero_iff.2 (hW0 q.2 hq.2))).smul hWc.continuousOn)
    fun q hq hqS => by
      rw [hN₀ q hqS, real_inner_smul_right, hWm q.1 q.2 hq.2 hqS.2, mul_zero, zero_div, zero_smul]
  have hFW : ∀ t, ∀ p ∈ D, inner ℝ (W p) (N₀ (t, p) - F (t, p)) = 0 := fun t p hp => by
    rw [hFD (t, p) ⟨trivial, hp⟩, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 (hW0 p hp))),
      sub_self]
  have hN₁ : Continuous fun q => N₀ q - F q := hN₀c.sub hFc
  -- which does not depend on the time in the set `C`
  obtain ⟨H, hHc, hHC, hH⟩ := exists_extension_eq_zero (X := I × M) (isClosed_univ.prod hC)
    (isClosed_univ.prod (hS.union hD))
    (f := fun q => N₀ q - F q - (N₀ (0, q.2) - F (0, q.2)))
    (hN₁.sub (hN₁.comp (continuous_const.prodMk continuous_snd))).continuousOn (by
      rintro ⟨t, p⟩ ⟨-, hp⟩ ⟨-, hpS | hpD⟩
      · have h1 : ∀ t, N₀ (t, p) - F (t, p) = ‖n (0, p)‖⁻¹ • n (0, p) := fun t => by
          have h2 : m (t, p) = n (t, p) := by simp [m, s, hcB (t, p) (.inr ⟨trivial, hp⟩)]
          rw [hFS (t, p) ⟨trivial, hpS⟩, hN₀ (t, p) ⟨trivial, hpS⟩, h2, sub_zero, hv t p hp hpS]
        exact sub_eq_zero.2 ((h1 t).trans (h1 0).symm)
      · exact absurd hpD (disjoint_left.1 hCD hp))
  refine ⟨s, fun q => N₀ q - F q - H q, hsc, hN₁.sub hHc, fun t p => hGs (t, p), fun t p h => ?_,
    fun t p hp => ?_, fun t p hp => ?_, fun t p hp => ?_⟩
  · have h1 : c (t, p) = 0 := hcB (t, p) (by
      rcases h with h | h | h
      exacts [.inl ⟨.inl h, trivial⟩, .inl ⟨.inr h, trivial⟩, .inr ⟨trivial, h⟩])
    simp only [s, h1, zero_smul]
  · simp only [hFS (t, p) ⟨trivial, hp⟩, hH (t, p) ⟨trivial, .inl hp⟩, sub_zero,
      hN₀ (t, p) ⟨trivial, hp⟩]
    rfl
  · simp only [hH (t, p) ⟨trivial, .inr hp⟩, sub_zero, hFW t p hp]
  · simp only [hHC (_, p) ⟨trivial, hp⟩]
    abel

/-- **Fields which cross the discs** near a base point `P` of a rim `R`: they extend given
directions at the ends and along the rim. -/
theorem exists_crossing_field {P : M} {R : Set M} (hR : IsClosed R) (hPR : P ∈ R)
    [NeBot (𝓝[R \ {P}] P)] {r : M → V} (hr : ∀ᶠ p in 𝓝 P, ContinuousAt r p) {K : I × M → V}
    (hK : ∀ᶠ p in 𝓝 P, ∀ t, ContinuousAt K (t, p)) (hrK : ∀ t, 0 < inner ℝ (r P) (K (t, P)))
    {a₀ : I → M → V} (ha₀ : ∀ t, t = 0 ∨ t = 1 → ∀ᶠ p in 𝓝 P, ContinuousAt (a₀ t) p ∧
      0 < inner ℝ (r p) (a₀ t p))
    (hKa : ∀ t, t = 0 ∨ t = 1 → ∀ᶠ p in 𝓝[R \ {P}] P, ∃ c : ℝ, a₀ t p = c • K (t, p)) :
    ∃ a : I × M → V, Continuous a ∧ ∀ᶠ p in 𝓝 P, ∀ t, 0 < inner ℝ (r p) (a (t, p)) ∧
      (t = 0 ∨ t = 1 → ∃ c : ℝ, 0 < c ∧ a (t, p) = c • a₀ t p) ∧
      (p ∈ R → ∃ c : ℝ, a (t, p) = c • K (t, p)) := by
  have hpos {f : I × M → V} (hf : ∀ t, ContinuousAt f (t, P))
      (h0 : ∀ t, 0 < inner ℝ (r P) (f (t, P))) : ∀ᶠ p in 𝓝 P, ∀ t, 0 < inner ℝ (r p) (f (t, p)) :=
    eventually_forall_time (Q := fun q => 0 < inner ℝ (r q.2) (f q)) fun t => by
      rw [← nhds_prod_eq]
      exact ((hr.self_of_nhds.comp (x := (t, P)) continuousAt_snd).inner (hf t)).eventually
        (lt_mem_nhds (h0 t))
  have hend (t : I) (ht : t = 0 ∨ t = 1) : ∀ᶠ p in 𝓝 P, (ContinuousAt (a₀ t) p ∧
      0 < inner ℝ (r p) (a₀ t p)) ∧ (p ∈ R \ {P} → ∃ c : ℝ, a₀ t p = c • K (t, p)) :=
    (ha₀ t ht).and (eventually_nhdsWithin_iff.1 (hKa t ht))
  obtain ⟨Z, hZ, hZc, hZQ⟩ := exists_mem_nhds_isClosed_subset ((hr.and hK).and
    ((hpos hK.self_of_nhds hrK).and ((hend 0 (.inl rfl)).and (hend 1 (.inr rfl)))))
  have hPZ := mem_of_mem_nhds hZ
  replace hend {t : I} (ht : t = 0 ∨ t = 1) {p : M} (hp : p ∈ Z) : (ContinuousAt (a₀ t) p ∧
      0 < inner ℝ (r p) (a₀ t p)) ∧ (p ∈ R \ {P} → ∃ c : ℝ, a₀ t p = c • K (t, p)) := by
    rcases ht with rfl | rfl
    exacts [(hZQ hp).2.2.1, (hZQ hp).2.2.2]
  -- the direction along the rim
  let A : I × M → V := fun q => (inner ℝ (r q.2) (K q))⁻¹ • K q
  have hA (t : I) {p : M} (hp : p ∈ Z) : ContinuousAt A (t, p) :=
    ((((hZQ hp).1.1.comp (x := (t, p)) continuousAt_snd).inner ((hZQ hp).1.2 t)).inv₀
      ((hZQ hp).2.1 t).ne').smul ((hZQ hp).1.2 t)
  obtain ⟨A₁, hA₁c, hA₁, -⟩ := exists_extension_eq_zero (X := I × M) (isClosed_univ.prod hZc)
    isClosed_empty (f := A) (fun q hq => (hA q.1 hq.2).continuousWithinAt) fun _ _ h => h.elim
  -- at the ends it agrees with the given one
  let f : I → M → V := fun t p => (inner ℝ (r p) (a₀ t p))⁻¹ • a₀ t p - A (t, p)
  have hf {t : I} (ht : t = 0 ∨ t = 1) {p : M} (hp : p ∈ Z) : ContinuousAt (f t) p :=
    ((((hZQ hp).1.1.inner (hend ht hp).1.1).inv₀ (hend ht hp).1.2.ne').smul (hend ht hp).1.1).sub
      ((hA t hp).comp (f := fun p => (t, p)) (Continuous.prodMk_right t).continuousAt)
  have hf0 {t : I} (ht : t = 0 ∨ t = 1) {p : M} (hp : p ∈ Z) (hpR : p ∈ R \ {P}) : f t p = 0 := by
    obtain ⟨c, hc⟩ := (hend ht hp).2 hpR
    have h1 := (hend ht hp).1.2
    have h2 := (hZQ hp).2.1 t
    have h3 : c ≠ 0 := fun h0 => by simp [hc, h0] at h1
    simp only [f, A, hc, real_inner_smul_right, smul_smul, sub_eq_zero]
    congr 1
    field_simp
  have hfR {t : I} (ht : t = 0 ∨ t = 1) {p : M} (hp : p ∈ Z) (hpR : p ∈ R) : f t p = 0 := by
    by_cases hpP : p = P
    · subst hpP
      refine tendsto_nhds_unique ((hf ht hPZ).tendsto.mono_left nhdsWithin_le_nhds)
        (tendsto_const_nhds.congr' ?_) (f := f t) (l := 𝓝[R \ {p}] p)
      filter_upwards [mem_nhdsWithin_of_mem_nhds hZ, self_mem_nhdsWithin] with q h1 h2
        using (hf0 ht h1 h2).symm
    · exact hf0 ht hp ⟨hpR, hpP⟩
  have hfc {t : I} (ht : t = 0 ∨ t = 1) :
      ContinuousOn (fun q : I × M => f q.1 q.2) ({t} ×ˢ Z) := by
    have h1 : ContinuousOn (fun q : I × M => f t q.2) ({t} ×ˢ Z) := fun q hq =>
      ((hf ht hq.2).comp (x := q) continuousAt_snd).continuousWithinAt
    exact h1.congr fun q hq => congrArg (f · q.2) hq.1
  obtain ⟨F, hFc, hFA, hFB⟩ := exists_extension_eq_zero (X := I × M)
    ((isClosed_singleton.prod hZc).union (isClosed_singleton.prod hZc))
    (isClosed_univ.prod (hZc.inter hR))
    ((hfc (.inl rfl)).union_of_isClosed (hfc (.inr rfl)) (isClosed_singleton.prod hZc)
      (isClosed_singleton.prod hZc)) (by
      rintro ⟨t, p⟩ (⟨ht, hp⟩ | ⟨ht, hp⟩) hpR
      exacts [hfR (.inl ht) hp hpR.2.2, hfR (.inr ht) hp hpR.2.2])
  have haR (t : I) {p : M} (hp : p ∈ Z) (hpR : p ∈ R) : A₁ (t, p) + F (t, p) = A (t, p) := by
    rw [hFB (t, p) ⟨trivial, hp, hpR⟩, add_zero, hA₁ (t, p) ⟨trivial, hp⟩]
  refine ⟨fun q => A₁ q + F q, hA₁c.add hFc, ?_⟩
  filter_upwards [hZ, hpos (f := fun q => A₁ q + F q) (fun t => (hA₁c.add hFc).continuousAt)
    fun t => by
      rw [haR t hPZ hPR, real_inner_smul_right, inv_mul_cancel₀ (hrK t).ne']
      exact one_pos] with p hp hp' t
  refine ⟨hp' t, fun ht => ⟨_, inv_pos.2 (hend ht hp).1.2, ?_⟩, fun hpR => ⟨_, haR t hp hpR⟩⟩
  rw [hFA (t, p) (ht.imp (⟨·, hp⟩) (⟨·, hp⟩)), hA₁ (t, p) ⟨trivial, hp⟩]
  exact add_sub_cancel _ _

end FurtherProofs.KuperbergFramed
