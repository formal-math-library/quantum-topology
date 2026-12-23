/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.PlaneCurve.TangentDirections
import Canon.PlaneCurve.HilbertSeries

/-!
# The ideals of colength two of a singular germ

The ideal `D` of the functions singular along a direction `d` has the two coordinates
"derivative across `d`" and "second derivative along `d`" modulo `(x, y) D`.  So in the local ring
of a singular germ `f` it needs two generators when the second derivative of `f` along `d`
vanishes, that is, when `d` lies in the tangent cone, and one otherwise.

## Main results

* `FurtherTheory.mem_origin_mul_directionIdeal_iff`
* `FurtherTheory.generatorCount_directionIdeal`
-/

open Module PlaneCurve

set_option maxSynthPendingDepth 3

namespace FurtherTheory

/-- The ring structure of the local ring of a germ, named for a shorter instance search. -/
noncomputable local instance localRingCommRingDoublePoint (f : convergentSeries) :
    CommRing (LocalRing f) :=
  Ideal.Quotient.commRing _

/-- A pair of coefficients adapted to a non-zero direction. -/
theorem exists_dual_direction (d : Direction) : ∃ s t : ℂ, d.1.1 * s + d.1.2 * t = 1 := by
  by_cases h : d.1.1 = 0
  · exact ⟨0, d.1.2⁻¹, by
      rw [mul_zero, zero_add, mul_inv_cancel₀ fun h' => d.2 (Prod.ext h h')]⟩
  · exact ⟨d.1.1⁻¹, 0, by rw [mul_zero, add_zero, mul_inv_cancel₀ h]⟩

/-- Membership of `(x, y) D` is the vanishing of the derivative across `d` and of the second
derivative along it. -/
theorem mem_origin_mul_directionIdeal_iff (d : Direction) {s t : ℂ}
    (hst : d.1.1 * s + d.1.2 * t = 1) {g : convergentSeries} (hg : g ∈ directionIdeal d.1) :
    g ∈ origin * directionIdeal d.1 ↔ jetMap (t, -s) g 1 = 0 ∧ secondJet d.1 g = 0 := by
  constructor
  · intro h
    refine Submodule.mul_induction_on h (fun a ha b hb => ?_) fun a b ha hb => ?_
    · have hb' := directionIdeal_le_maximal _ hb
      rw [(mem_directionIdeal (t, -s) (a * b)).1
          (sq_le_directionIdeal _ (Ideal.mul_mem_mul ha hb')),
        secondJet_mul d.1 ha hb', (mem_directionIdeal d.1 b).1 hb]
      simp
    · simp [map_add, ha, hb]
  rintro ⟨h0, hQ⟩
  obtain ⟨u, v, r, hr, rfl⟩ := exists_linear_add g (directionIdeal_le_maximal _ hg)
  rw [map_add, (mem_directionIdeal (t, -s) r).1 (sq_le_directionIdeal _ hr), add_zero,
    jetMap_linear] at h0
  have h0' : t * u + -s * v = 0 := by simpa using h0
  have huv := (mem_directionIdeal_linear _ u v).1
    (((directionIdeal d.1).add_mem_iff_left (sq_le_directionIdeal _ hr)).1 hg)
  have hu : u = 0 := by linear_combination (-u) * hst + s * huv + d.1.2 * h0'
  have hv : v = 0 := by linear_combination (-v) * hst + t * huv - d.1.1 * h0'
  subst hu hv
  rw [zero_smul, zero_smul, zero_add, zero_add] at hQ ⊢
  let n : convergentSeries := s • X 0 + t • X 1
  have hn : n ∈ origin :=
    Ideal.add_mem _ (Submodule.smul_of_tower_mem origin s (Ideal.subset_span (Or.inl rfl)))
      (Submodule.smul_of_tower_mem origin t (Ideal.subset_span (Or.inr rfl)))
  have hjn : jetMap d.1 n 1 = 1 := by simp [n, jetMap_linear, hst]
  suffices ∀ z ∈ origin * origin,
      z - secondJet d.1 z • (n * n) ∈ origin * directionIdeal d.1 by
    simpa [hQ] using this r hr
  have hsub : ∀ a ∈ origin, a - jetMap d.1 a 1 • n ∈ directionIdeal d.1 := fun a ha => by
    rw [mem_directionIdeal, map_sub, map_smul]
    ext i; fin_cases i
    · simp [((mem_origin_iff a).1 ha), ((mem_origin_iff n).1 hn), jetMap]
    · simp [hjn]
  intro z hz
  refine Submodule.mul_induction_on hz (fun a ha b hb => ?_) fun a b ha hb => ?_
  · rw [secondJet_mul d.1 ha hb]
    set α := jetMap d.1 a 1
    set β := jetMap d.1 b 1
    have e : a * b - (α * β) • (n * n) = a * (b - β • n) + (β • n) * (a - α • n) := by
      simp only [Algebra.smul_def, map_mul]
      ring
    rw [e]
    exact add_mem (Ideal.mul_mem_mul ha (hsub b hb))
      (Ideal.mul_mem_mul (Submodule.smul_of_tower_mem origin β hn) (hsub a ha))
  · rw [map_add, add_smul, add_sub_add_comm]
    exact add_mem ha hb

/-- The number of generators of an ideal of `R` read upstairs: it is the dimension of a space on
which the preimage maps linearly with kernel `(x, y) D + (f)`. -/
theorem generatorCount_map_eq_finrank {f : convergentSeries} {D : Ideal convergentSeries}
    {V : Type} [AddCommGroup V] [Module ℂ V] (hfD : Ideal.span {f} ≤ D)
    (φ : convergentSeries →ₗ[ℂ] V) (hs : ∀ w, ∃ g ∈ D, φ g = w)
    (hker : ∀ g ∈ D, φ g = 0 ↔ g ∈ origin * D ⊔ Ideal.span {f}) :
    generatorCount f (D.map (Ideal.Quotient.mk (Ideal.span {f}))) = finrank ℂ V := by
  set q := Ideal.Quotient.mk (Ideal.span {f})
  let φ' : LocalRing f →ₗ[ℂ] V := (Ideal.span {f}).restrictScalars ℂ |>.liftQ φ fun g hg =>
    (hker g (hfD hg)).2 (Ideal.mem_sup_right hg)
  let ψ : D.map q →ₗ[ℂ] V := φ'.comp ((D.map q).subtype.restrictScalars ℂ)
  have hψ : Function.Surjective ψ := fun w => by
    obtain ⟨g, hg, rfl⟩ := hs w
    exact ⟨⟨q g, Ideal.mem_map_of_mem _ hg⟩, rfl⟩
  have hkerψ : LinearMap.ker ψ = (maximalIdeal f •
      ⊤ : Submodule (LocalRing f) (D.map q)).restrictScalars ℂ := by
    ext ⟨z, hz⟩
    rw [LinearMap.mem_ker, Submodule.restrictScalars_mem, Submodule.mem_smul_top_iff, smul_eq_mul]
    obtain ⟨g, hg, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hz
    show φ g = 0 ↔ q g ∈ maximalIdeal f * D.map q
    rw [maximalIdeal, ← Ideal.map_mul, ← Ideal.mem_comap,
      Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker]
    exact hker g hg
  rw [generatorCount, ← (Submodule.Quotient.restrictScalarsEquiv ℂ _).finrank_eq,
    ((Submodule.quotEquivOfEq _ _ hkerψ).symm.trans (ψ.quotKerEquivOfSurjective hψ)).finrank_eq]

/-- In the local ring of a singular germ the ideal of a direction needs two generators when the
direction lies in the tangent cone and one otherwise. -/
theorem generatorCount_directionIdeal {f : convergentSeries} (hf : f ∈ origin ^ 2)
    (d : Direction) :
    generatorCount f ((directionIdeal d.1).map (Ideal.Quotient.mk (Ideal.span {f}))) =
      if secondJet d.1 f = 0 then 2 else 1 := by
  obtain ⟨s, t, hst⟩ := exists_dual_direction d
  set D := directionIdeal d.1
  have hfsq : f ∈ origin * origin := pow_two origin ▸ hf
  have hfD : Ideal.span {f} ≤ D :=
    (Ideal.span_singleton_le_iff_mem _).2 (sq_le_directionIdeal _ hfsq)
  let n : convergentSeries := s • X 0 + t • X 1
  have hn : n ∈ origin :=
    Ideal.add_mem _ (Submodule.smul_of_tower_mem origin s (Ideal.subset_span (Or.inl rfl)))
      (Submodule.smul_of_tower_mem origin t (Ideal.subset_span (Or.inr rfl)))
  let ℓ : convergentSeries := d.1.2 • X 0 + (-d.1.1) • X 1
  have hℓ : ℓ ∈ D := (mem_directionIdeal_linear _ _ _).2 (by ring)
  have hℓj : jetMap (t, -s) ℓ 1 = 1 := by
    rw [jetMap_linear]
    simp
    linear_combination hst
  have hnj : jetMap d.1 n 1 = 1 := by simp [n, jetMap_linear, hst]
  have hnn : n * n ∈ D := sq_le_directionIdeal _ (Ideal.mul_mem_mul hn hn)
  have hnn0 : jetMap (t, -s) (n * n) = 0 :=
    (mem_directionIdeal _ _).1 (sq_le_directionIdeal _ (Ideal.mul_mem_mul hn hn))
  have hfjet : jetMap (t, -s) f = 0 :=
    (mem_directionIdeal _ _).1 (sq_le_directionIdeal _ hfsq)
  split_ifs with hQ
  · have hfmD : Ideal.span {f} ≤ origin * D := (Ideal.span_singleton_le_iff_mem _).2
      ((mem_origin_mul_directionIdeal_iff d hst
        (hfD (Ideal.mem_span_singleton_self f))).2 ⟨by rw [hfjet]; rfl, hQ⟩)
    rw [generatorCount_map_eq_finrank hfD (V := ℂ × ℂ)
      (((LinearMap.proj 1).comp (jetMap (t, -s))).prod (secondJet d.1)) (fun w => ?_)
      fun g hg => ?_]
    · simp
    · refine ⟨w.1 • ℓ + (w.2 - w.1 * secondJet d.1 ℓ) • (n * n),
        add_mem (Submodule.smul_of_tower_mem D _ hℓ) (Submodule.smul_of_tower_mem D _ hnn), ?_⟩
      simp [hℓj, hnn0, secondJet_mul d.1 hn hn, hnj]
    · rw [sup_eq_left.2 hfmD, mem_origin_mul_directionIdeal_iff d hst hg]
      simp
  · rw [generatorCount_map_eq_finrank hfD (V := ℂ)
      ((LinearMap.proj 1).comp (jetMap (t, -s))) (fun w => ?_) fun g hg => ?_]
    · simp
    · exact ⟨w • ℓ, Submodule.smul_of_tower_mem D _ hℓ, by simp [hℓj]⟩
    constructor
    · intro h
      have h' : jetMap (t, -s) g 1 = 0 := h
      set c := secondJet d.1 g / secondJet d.1 f
      have hmem : g - c • f ∈ origin * D := by
        refine (mem_origin_mul_directionIdeal_iff d hst
          (sub_mem hg (Submodule.smul_of_tower_mem D c
            (hfD (Ideal.mem_span_singleton_self f))))).2 ⟨?_, ?_⟩
        · simp [h', hfjet]
        · rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hQ, sub_self]
      rw [← sub_add_cancel g (c • f)]
      exact add_mem (Ideal.mem_sup_left hmem)
        (Ideal.mem_sup_right (Submodule.smul_of_tower_mem _ c (Ideal.mem_span_singleton_self f)))
    · intro h
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 h
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hb
      have hcf : jetMap (t, -s) (c * f) = 0 :=
        (mem_directionIdeal _ _).1 (Ideal.mul_mem_left _ c
          (sq_le_directionIdeal _ hfsq))
      have ha' := ((mem_origin_mul_directionIdeal_iff d hst (Ideal.mul_le_right ha)).1 ha).1
      simp [ha', hcf]

end FurtherTheory
