/-
The deformations and obstructions of a disc that is joined to a closed map at its centre.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.DiscSequence
import Canon.Lemmas.GromovWitten.TorusKnotBrane.DiscGenerator

/-!
# The centre of a disc

An invariant disc `D` with boundary on the brane of a torus knot is joined to a closed map at its
centre.  So the values there of the sections of the tangent bundle of `X` along `D` matter.  Those
of the deformations of `D` form a complex line `V` in the tangent space of `X`.  All sections over
the punctured disc have a value in its quotient by `V`, which is `0` if the boundary values are
tangent to the brane.

## Main definition

* `GromovWitten.FixedMaps.centreLine`: the line `V`.

## Main results

* `GromovWitten.FixedMaps.exists_equiv_discH0`: the deformations of a disc.
* `GromovWitten.FixedMaps.exists_centreClass`: the values modulo `V`.
-/

open Complex ComplexConjugate Metric Set
open GromovWitten.TorusKnotBrane FurtherNotions.TorusKnotBrane

noncomputable section

namespace GromovWitten.FixedMaps

variable {P Q μ : ℕ} {ε : ℝ}

/-- The coordinates of the value at the centre are modes of the section. -/
theorem sectionMode_centre {s : puncturedSections} {G : ℂ → Fin 3 → ℂ}
    (hG : DifferentiableOn ℂ G (ball 0 1)) (hs : EqOn s.1 G puncturedDisc) {i : Fin 3} {k : ℤ}
    (hk : k + discWeight P Q μ i = 0) : sectionMode P Q μ i k s = G 0 i := by
  have h1 : closedBall (0 : ℂ) |1 / 2| ⊆ ball 0 1 :=
    closedBall_subset_ball (by rw [abs_of_pos] <;> norm_num)
  have h2 : Real.circleAverage (fun t => t ^ (-(k + discWeight P Q μ i)) * s.1 t i) 0 (1 / 2) =
      Real.circleAverage (fun t => G t i) 0 (1 / 2) := by
    refine Real.circleAverage_congr_sphere fun t ht => ?_
    rw [mem_sphere_zero_iff_norm, abs_of_pos (by norm_num)] at ht
    have h0 : t ≠ 0 := norm_pos_iff.1 (ht ▸ by norm_num)
    rw [hk, neg_zero, zpow_zero, one_mul, hs (mem_puncturedDisc.2 ⟨ht ▸ by norm_num, h0⟩)]
  exact h2.trans ((differentiableOn_pi.1 hG i).diffContOnCl_ball h1).circleAverage

/-- The **values at the centre** of the deformations of the invariant discs: a complex line in the
tangent space of `X`. -/
def centreLine (P Q : ℕ) : Submodule ℂ (Fin 3 → ℂ) :=
  ℂ ∙ ![if Q ≤ P then (Q : ℂ) else 0, if P ≤ Q then (P : ℂ) else 0, 0]

/-- The value at the centre of a deformation of a disc. -/
def deformationCentre (P Q : ℕ) (ε : ℝ) (μ : ℕ) : discH0 P Q ε μ →ₗ[ℝ] (Fin 3 → ℂ) :=
  centreValue P Q μ ∘ₗ Submodule.inclusion
    (p := (interiorSections P Q μ ⊓ boundarySections P Q ε μ).toSubmodule) inf_le_left

/-- The value at the centre is given by one mode. -/
theorem deformationCentre_eq (hP : 0 < P) (hQ : 0 < Q) (hμ : 0 < μ) (v : discH0 P Q ε μ) :
    deformationCentre P Q ε μ v =
      (deformationModes P Q ε μ v (min (P * μ) (Q * μ)) / Q) •
        ![if Q ≤ P then (Q : ℂ) else 0, if P ≤ Q then (P : ℂ) else 0, 0] := by
  obtain ⟨κ₀, h₀, κ₁, h₁, hT⟩ := exists_mem_braneTangent_iff hP hQ ε
  obtain ⟨G, hG, hs⟩ := v.2.1
  have hm := sectionMode_of_deformation hP hQ hμ h₀ h₁ hT v.2.1 v.2.2
  have hQ' : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hQ.ne'
  refine (centreValue_eq hG hs).trans (funext (Fin.forall_fin_succ.2 ⟨?_, Fin.forall_fin_two.2
    ⟨?_, ?_⟩⟩))
  · change G 0 0 = _ * if Q ≤ P then (Q : ℂ) else 0
    rw [← sectionMode_centre (P := P) (Q := Q) (μ := μ) hG hs (i := 0) (k := -(Q * μ : ℕ))
      (by simp [discWeight])]
    rcases le_or_gt Q P with h | h
    · rw [min_eq_right (Nat.mul_le_mul_right μ h), if_pos h, div_mul_cancel₀ _ hQ']
      rfl
    · have h1 := (hm (-(Q * μ : ℕ))).2.2
      rw [sectionMode_eq_zero v.2.1 (i := 1) (by
        simp only [discWeight, Matrix.cons_val_one, Matrix.cons_val_zero]
        push_cast
        nlinarith), mul_zero] at h1
      simpa [h.not_ge, hP.ne'] using h1
  · change G 0 1 = _ * if P ≤ Q then (P : ℂ) else 0
    rw [← sectionMode_centre (P := P) (Q := Q) (μ := μ) hG hs (i := 1) (k := -(P * μ : ℕ))
      (by simp [discWeight])]
    have h1 := (hm (-(P * μ : ℕ))).2.2
    rcases le_or_gt P Q with h | h
    · rw [min_eq_left (Nat.mul_le_mul_right μ h)]
      rw [if_pos h, div_mul_eq_mul_div, eq_div_iff hQ', mul_comm, ← h1, mul_comm]
      rfl
    · rw [sectionMode_eq_zero v.2.1 (i := 0) (by
        simp only [discWeight, Matrix.cons_val_zero]
        push_cast
        nlinarith), mul_zero] at h1
      simpa [h.not_ge, hQ.ne'] using h1.symm
  · exact ((sectionMode_centre (P := P) (Q := Q) (μ := μ) hG hs (i := 2) (k := (P + Q) * μ)
      (by simp [discWeight])).symm.trans (hm _).1).trans (mul_zero _).symm

/-- The modes of the deformations of a disc. -/
theorem mem_range_deformationModes (hP : 0 < P) (hQ : 0 < Q) (hμ : 0 < μ) {m : ℕ → ℂ} :
    m ∈ LinearMap.range (deformationModes P Q ε μ) ↔
      conj (m 0) = -m 0 ∧ ∀ k, min (P * μ) (Q * μ) < k → m k = 0 := by
  obtain ⟨κ₀, h₀, κ₁, h₁, hT⟩ := exists_mem_braneTangent_iff hP hQ ε
  constructor
  · rintro ⟨v, rfl⟩
    have hm (k : ℕ) := sectionMode_of_deformation hP hQ hμ h₀ h₁ hT v.2.1 v.2.2 (-k)
    refine ⟨?_, fun k hk => ?_⟩
    · have h := (hm 0).2.1
      rw [Nat.cast_zero, neg_zero, neg_zero] at h
      exact (neg_eq_iff_eq_neg.2 h).symm
    · rcases min_lt_iff.1 hk with hk | hk <;> zify at hk
      · have h := (hm k).2.2
        rw [sectionMode_eq_zero v.2.1 (i := 1) (by simp [discWeight]; linarith), mul_zero] at h
        exact (mul_eq_zero.1 h).resolve_left (Nat.cast_ne_zero.2 hP.ne')
      · exact sectionMode_eq_zero v.2.1 (by simp [discWeight]; linarith)
  · rintro ⟨h1, h2⟩
    have h3 (k : ℕ) (hk : k ≤ min (P * μ) (Q * μ)) :
        Pi.single k (m k) ∈ LinearMap.range (deformationModes P Q ε μ) := by
      obtain ⟨s, hs, hs', h⟩ := exists_deformation hP hQ hμ hT hk (b := m k) fun h => h ▸ h1
      exact ⟨⟨s, hs, hs'⟩, funext fun n => (h n).trans (Pi.single_apply k (m k) n).symm⟩
    have h4 : m = ∑ k ∈ Finset.range (min (P * μ) (Q * μ) + 1), Pi.single k (m k) := by
      ext n
      rw [Finset.sum_apply, Finset.sum_pi_single]
      split_ifs with hn
      · rfl
      · exact h2 n (not_le.1 fun h => hn (Finset.mem_range.2 (Nat.lt_succ_iff.2 h)))
    rw [h4]
    exact Submodule.sum_mem _ fun k hk => h3 k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))

/-- The circle turns the value at the centre. -/
theorem centreValue_sectionRotation (a : Circle) (s : (interiorSections P Q μ).toSubmodule)
    (i : Fin 3) : centreValue P Q μ ((interiorSections P Q μ).toRepresentation a s) i =
      (a : ℂ) ^ discWeight P Q μ i * centreValue P Q μ s i := by
  have h (r : (interiorSections P Q μ).toSubmodule) :
      sectionMode P Q μ i (-discWeight P Q μ i) r.1 = centreValue P Q μ r i := by
    obtain ⟨r, G, hG, hr⟩ := r
    rw [centreValue_eq hG hr, sectionMode_centre hG hr (neg_add_cancel _)]
  rw [← h, ← h]
  exact (sectionMode_sectionRotation P Q μ a s.1 i _).trans (by rw [neg_neg])

/-- **The deformations of a disc** are given by the value at the centre, a complex number for each
of the smaller weights, and a real number for turning the disc in itself. -/
theorem exists_equiv_discH0 (hP : 0 < P) (hQ : 0 < Q) (hμ : 0 < μ) (ε : ℝ) :
    ∃ L : discH0 P Q ε μ ≃ₗ[ℝ]
        centreLine P Q × (Finset.Ioo 0 (min (P * μ) (Q * μ)) → ℂ) × ℝ,
      (∀ v, ((L v).1 : Fin 3 → ℂ) = deformationCentre P Q ε μ v) ∧
      (∀ a v k, (L ((discH0 P Q ε μ).ρ a v)).2.1 k = (a : ℂ) ^ (k : ℕ) * (L v).2.1 k) ∧
      ∀ a v, (L ((discH0 P Q ε μ).ρ a v)).2.2 = (L v).2.2 := by
  have hc (v) := deformationCentre_eq (ε := ε) hP hQ hμ v
  have hr {b : ℕ → ℂ} := mem_range_deformationModes (ε := ε) hP hQ hμ (m := b)
  let f : discH0 P Q ε μ →ₗ[ℝ] centreLine P Q × (Finset.Ioo 0 (min (P * μ) (Q * μ)) → ℂ) × ℝ :=
    LinearMap.prod
      { toFun := fun v => ⟨deformationCentre P Q ε μ v, by
          rw [hc]
          exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)⟩
        map_add' := fun v w => Subtype.ext (map_add (deformationCentre P Q ε μ) v w)
        map_smul' := fun c v => Subtype.ext (map_smul (deformationCentre P Q ε μ) c v) }
      (LinearMap.prod (LinearMap.pi fun k => LinearMap.proj (k : ℕ) ∘ₗ deformationModes P Q ε μ)
        (imLm ∘ₗ LinearMap.proj 0 ∘ₗ deformationModes P Q ε μ))
  have hQ' : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hQ.ne'
  have h0 : 0 < min (P * μ) (Q * μ) := lt_min (Nat.mul_pos hP hμ) (Nat.mul_pos hQ hμ)
  have hf : Function.Bijective f := by
    refine ⟨(injective_iff_map_eq_zero f).2 fun v hv => ?_, fun ⟨⟨w, hw⟩, b, r⟩ => ?_⟩
    · obtain ⟨h1, h2, h3⟩ : deformationCentre P Q ε μ v = 0 ∧
          (fun k : Finset.Ioo 0 (min (P * μ) (Q * μ)) => deformationModes P Q ε μ v k) = 0 ∧
            (deformationModes P Q ε μ v 0).im = 0 :=
        ⟨congrArg (fun q => (q.1 : Fin 3 → ℂ)) hv, congrArg (·.2.1) hv, congrArg (·.2.2) hv⟩
      obtain ⟨h4, h5⟩ := hr.1 ⟨v, rfl⟩
      refine deformationModes_injective hP hQ hμ ε ((funext fun k => ?_).trans (map_zero _).symm)
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · have h6 := congrArg re h4
        rw [conj_re, neg_re] at h6
        exact Complex.ext (by simpa using self_eq_neg.1 h6) h3
      · rcases lt_trichotomy k (min (P * μ) (Q * μ)) with h6 | rfl | h6
        · exact congrFun h2 ⟨k, Finset.mem_Ioo.2 ⟨hk, h6⟩⟩
        · rw [hc, smul_eq_zero, div_eq_zero_iff, or_iff_left hQ'] at h1
          refine h1.resolve_right fun h => ?_
          rcases le_total Q P with h7 | h7
          · simpa [h7, hQ.ne'] using congrFun h 0
          · simpa [h7, hP.ne'] using congrFun h 1
        · exact h5 k h6
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
      obtain ⟨v, hv⟩ := hr (b := fun k => if k = 0 then r * I else
        if h : k ∈ Finset.Ioo 0 (min (P * μ) (Q * μ)) then b ⟨k, h⟩ else
          if k = min (P * μ) (Q * μ) then c * Q else 0) |>.2 ⟨by simp, fun k hk =>
        (if_neg (h0.trans hk).ne').trans ((dif_neg fun h => (Finset.mem_Ioo.1 h).2.not_gt hk).trans
          (if_neg hk.ne'))⟩
      refine ⟨v, Prod.ext (Subtype.ext ((hc v).trans ?_)) (Prod.ext (funext fun k => ?_) ?_)⟩
      · rw [(congrFun hv _).trans ((if_neg h0.ne').trans ((dif_neg fun h =>
          (Finset.mem_Ioo.1 h).2.false).trans (if_pos rfl))), mul_div_cancel_right₀ _ hQ']
      · refine (congrFun hv k).trans ?_
        rw [if_neg (Finset.mem_Ioo.1 k.2).1.ne', dif_pos k.2]
      · exact (congrArg im (congrFun hv 0)).trans (by simp)
  refine ⟨.ofBijective f hf, fun v => rfl, fun a v k => deformationModes_apply P Q ε μ a v k,
    fun a v => congrArg im ((deformationModes_apply P Q ε μ a v 0).trans ?_)⟩
  rw [pow_zero, one_mul]
  rfl

/-- Every vector of the line is the value at the centre of a deformation. -/
theorem exists_deformationCentre_eq (hP : 0 < P) (hQ : 0 < Q) (hμ : 0 < μ) (ε : ℝ)
    {w : Fin 3 → ℂ} (hw : w ∈ centreLine P Q) :
    ∃ v : discH0 P Q ε μ, deformationCentre P Q ε μ v = w := by
  obtain ⟨L, hL, -⟩ := exists_equiv_discH0 hP hQ hμ ε
  obtain ⟨v, hv⟩ := L.surjective (⟨w, hw⟩, 0)
  exact ⟨v, (hL v).symm.trans (congrArg (fun q => (q.1 : Fin 3 → ℂ)) hv)⟩

/-- The obstructions vanish on the sections with tangent boundary values. -/
theorem obstruction_eq_zero_of_mem_boundarySections {κ₀ κ₁ : ℝ} (hκ : κ₀ ≠ 0)
    (hT : ∀ v : Fin 3 → ℂ, v ∈ braneTangent P Q ε ![1, 1, 0] ↔
      κ₀ * (v 0).re = -P * (v 2).re ∧ κ₀ * (v 1).re = Q * (v 2).re ∧
        -P * (v 0).im + Q * (v 1).im + κ₁ * (v 2).im = 0)
    {s : puncturedSections} (hs : s ∈ (boundarySections P Q ε μ).toSubmodule) (k : ℤ) :
    obstruction P Q μ κ₀ κ₁ k s = 0 := by
  obtain ⟨e1, e2, e3⟩ := sectionMode_tangent hT hs k
  have hκ' : (κ₀ : ℂ) ≠ 0 := ofReal_ne_zero.2 hκ
  simp only [obstruction, LinearMap.coe_mk, AddHom.coe_mk, div_mul_eq_mul_div]
  rw [← e1, ← e2, mul_div_cancel_left₀ _ hκ', mul_div_cancel_left₀ _ hκ']
  linear_combination e3

/-- The generator of the rotations acts on the obstructions by characters. -/
theorem obstruction_discGenerator (κ₀ κ₁ : ℝ) (k : ℤ) (s : puncturedSections) :
    obstruction P Q μ κ₀ κ₁ k (discGenerator P Q μ s) =
      -(k * I) * obstruction P Q μ κ₀ κ₁ k s := by
  simp only [obstruction, LinearMap.coe_mk, AddHom.coe_mk, sectionMode_discGenerator, map_mul,
    map_neg, conj_I, map_intCast]
  push_cast
  ring

/-- **The value at the centre modulo the line `V`** of those of the deformations extends to all
sections over the punctured disc, and vanishes if the boundary values are tangent to the brane. -/
theorem exists_centreClass (hP : 0 < P) (hQ : 0 < Q) (hμ : 0 < μ) (ε : ℝ) :
    ∃ β : puncturedSections →ₗ[ℝ] (Fin 3 → ℂ),
      (∀ s : (interiorSections P Q μ).toSubmodule, β s - centreValue P Q μ s ∈ centreLine P Q) ∧
      (∀ s ∈ (boundarySections P Q ε μ).toSubmodule, β s = 0) ∧
      (∀ a s i, β (sectionRotation P Q μ a s) i = (a : ℂ) ^ discWeight P Q μ i * β s i) ∧
      ∀ s i, β (discGenerator P Q μ s) i = discWeight P Q μ i * I * β s i := by
  obtain ⟨κ₀, h₀, κ₁, h₁, hT⟩ := exists_mem_braneTangent_iff hP hQ ε
  set O := obstruction P Q μ κ₀ κ₁ with hO
  have hPμ : (0 : ℤ) < P * μ := by positivity
  have hQμ : (0 : ℤ) < Q * μ := by positivity
  have hP' : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hP.ne'
  have hQ' : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hQ.ne'
  have hκ : (κ₀ : ℂ) ≠ 0 := ofReal_ne_zero.2 h₀.ne'
  have hc : ((P ^ 2 + Q ^ 2 + κ₀ * κ₁ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  push_cast at hc
  -- the third coordinate
  let z : puncturedSections →ₗ[ℝ] ℂ := (-(κ₀ / (P ^ 2 + Q ^ 2 + κ₀ * κ₁)) : ℂ) •
    (conjAe.toLinearMap ∘ₗ O (-((P + Q) * μ)))
  have hz {s : puncturedSections} {G : ℂ → Fin 3 → ℂ} (hG : DifferentiableOn ℂ G (ball 0 1))
      (hs : EqOn s.1 G puncturedDisc) : z s = G 0 2 := by
    have hi : s ∈ (interiorSections P Q μ).toSubmodule := ⟨G, hG, hs⟩
    have e := fun i => sectionMode_eq_zero hi (i := i) (k := -((P + Q) * μ))
    have e0 := e 0 (by simp [discWeight]; linarith)
    have e1 := e 1 (by simp [discWeight]; linarith)
    have e2 := e 2 (by simp [discWeight]; linarith)
    have e3 := sectionMode_centre (P := P) (Q := Q) (μ := μ) hG hs (i := 2) (k := (P + Q) * μ)
      (by simp [discWeight])
    simp only [z, hO, obstruction, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.coe_mk,
      AddHom.coe_mk, neg_neg, e0, e1, e2, e3]
    simp
    field_simp
    ring
  have hb {s : puncturedSections} (hs : s ∈ (boundarySections P Q ε μ).toSubmodule) (k : ℤ) :
      O k s = 0 := obstruction_eq_zero_of_mem_boundarySections h₀.ne' hT hs k
  have ha (k : ℤ) (a : Circle) (s : puncturedSections) :
      O k (sectionRotation P Q μ a s) = (a : ℂ) ^ (-k) * O k s :=
    obstruction_sectionRotation P Q μ κ₀ κ₁ k a s
  have hzb {s : puncturedSections} (hs : s ∈ (boundarySections P Q ε μ).toSubmodule) : z s = 0 := by
    simp [z, hb hs]
  have hza (a : Circle) (s : puncturedSections) : z (sectionRotation P Q μ a s) =
      (a : ℂ) ^ discWeight P Q μ 2 * z s := by
    have h1 : conj ((a : ℂ) ^ (-(-((P + Q) * μ) : ℤ))) = (a : ℂ) ^ discWeight P Q μ 2 := by
      rw [map_zpow₀, ← Circle.coe_inv_eq_conj, Circle.coe_inv, inv_zpow', neg_neg]
      rfl
    refine (congrArg (fun w => (-(κ₀ / (P ^ 2 + Q ^ 2 + κ₀ * κ₁)) : ℂ) * conj w)
      (ha _ a s)).trans ?_
    rw [map_mul, h1]
    exact mul_left_comm _ _ _
  have hd (k : ℤ) (s : puncturedSections) : O k (discGenerator P Q μ s) = -(k * I) * O k s :=
    obstruction_discGenerator κ₀ κ₁ k s
  have hzd (s : puncturedSections) : z (discGenerator P Q μ s) =
      discWeight P Q μ 2 * I * z s := by
    refine (congrArg (fun w => (-(κ₀ / (P ^ 2 + Q ^ 2 + κ₀ * κ₁)) : ℂ) * conj w) (hd _ s)).trans ?_
    rw [map_mul, map_neg, map_mul, conj_I, map_intCast, mul_left_comm]
    refine congrArg (· * _) ?_
    simp [discWeight]
  rcases le_or_gt P Q with h | h
  · refine ⟨LinearMap.pi ![(-(2 * P : ℂ)⁻¹) • O (-(Q * μ)), 0, z], ?_, fun s hs => ?_,
      fun a s => ?_, fun s => ?_⟩
    · rintro ⟨s, G, hG, hs⟩
      have hi : s ∈ (interiorSections P Q μ).toSubmodule := ⟨G, hG, hs⟩
      have e0 := sectionMode_centre (P := P) (Q := Q) (μ := μ) hG hs (i := 0) (k := -(Q * μ))
        (by simp [discWeight])
      have e1 : Q * sectionMode P Q μ 1 (-(Q * μ)) s = (if Q ≤ P then (Q : ℂ) else 0) * G 0 1 := by
        split_ifs with h1
        · obtain rfl := le_antisymm h h1
          rw [sectionMode_centre hG hs (by simp [discWeight])]
        · rw [sectionMode_eq_zero hi (by simp [discWeight]; nlinarith), mul_zero, zero_mul]
      have e2 := sectionMode_eq_zero hi (i := 2) (k := -(Q * μ)) (by simp [discWeight]; linarith)
      have e3 := sectionMode_eq_zero hi (i := 2) (k := Q * μ) (by simp [discWeight]; linarith)
      rw [centreValue_eq hG hs]
      refine Submodule.mem_span_singleton.2 ⟨-(G 0 1 / P), funext (Fin.forall_fin_succ.2
        ⟨?_, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩)⟩
      · have e4 : O (-(Q * μ)) s = 2 * ((if Q ≤ P then (Q : ℂ) else 0) * G 0 1 - P * G 0 0) := by
          simp only [hO, obstruction, LinearMap.coe_mk, AddHom.coe_mk, neg_neg, e0, e2, e3,
            map_zero]
          linear_combination 2 * e1
        change -(G 0 1 / P) * (if Q ≤ P then (Q : ℂ) else 0) =
          -(2 * P : ℂ)⁻¹ * O (-(Q * μ)) s - G 0 0
        rw [e4]
        field_simp
        ring
      · change -(G 0 1 / P) * (if P ≤ Q then (P : ℂ) else 0) = 0 - G 0 1
        rw [if_pos h, neg_mul, div_mul_cancel₀ _ hP', zero_sub]
      · exact (mul_zero _).trans (sub_eq_zero.2 (hz hG hs)).symm
    · refine funext (Fin.forall_fin_succ.2 ⟨?_, Fin.forall_fin_two.2 ⟨rfl, hzb hs⟩⟩)
      simp [hb hs]
    · refine Fin.forall_fin_succ.2 ⟨?_, Fin.forall_fin_two.2 ⟨(mul_zero _).symm, hza a s⟩⟩
      refine (congrArg (fun w => -(2 * P : ℂ)⁻¹ * w) (ha _ a s)).trans
        ((mul_left_comm _ _ _).trans ?_)
      rw [neg_neg]
      rfl
    · refine Fin.forall_fin_succ.2 ⟨?_, Fin.forall_fin_two.2 ⟨(mul_zero _).symm, hzd s⟩⟩
      refine (congrArg (fun w => -(2 * P : ℂ)⁻¹ * w) (hd _ s)).trans
        ((mul_left_comm _ _ _).trans (congrArg (· * _) ?_))
      simp [discWeight]
  · refine ⟨LinearMap.pi ![0, (2 * Q : ℂ)⁻¹ • O (-(P * μ)), z], ?_, fun s hs => ?_,
      fun a s => ?_, fun s => ?_⟩
    · rintro ⟨s, G, hG, hs⟩
      have hi : s ∈ (interiorSections P Q μ).toSubmodule := ⟨G, hG, hs⟩
      have e0 := sectionMode_eq_zero hi (i := 0) (k := -(P * μ)) (by simp [discWeight]; nlinarith)
      have e1 := sectionMode_centre (P := P) (Q := Q) (μ := μ) hG hs (i := 1) (k := -(P * μ))
        (by simp [discWeight])
      have e2 := sectionMode_eq_zero hi (i := 2) (k := -(P * μ)) (by simp [discWeight]; linarith)
      have e3 := sectionMode_eq_zero hi (i := 2) (k := P * μ) (by simp [discWeight]; linarith)
      rw [centreValue_eq hG hs]
      refine Submodule.mem_span_singleton.2 ⟨-(G 0 0 / Q), funext (Fin.forall_fin_succ.2
        ⟨?_, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩)⟩
      · change -(G 0 0 / Q) * (if Q ≤ P then (Q : ℂ) else 0) = 0 - G 0 0
        rw [if_pos h.le, neg_mul, div_mul_cancel₀ _ hQ', zero_sub]
      · have e4 : O (-(P * μ)) s = 2 * (Q * G 0 1) := by
          simp only [hO, obstruction, LinearMap.coe_mk, AddHom.coe_mk, neg_neg, e0, e1, e2, e3,
            map_zero]
          ring
        change -(G 0 0 / Q) * (if P ≤ Q then (P : ℂ) else 0) =
          (2 * Q : ℂ)⁻¹ * O (-(P * μ)) s - G 0 1
        rw [e4, if_neg h.not_ge]
        field_simp
        ring
      · exact (mul_zero _).trans (sub_eq_zero.2 (hz hG hs)).symm
    · refine funext (Fin.forall_fin_succ.2 ⟨rfl, Fin.forall_fin_two.2 ⟨?_, hzb hs⟩⟩)
      simp [hb hs]
    · refine Fin.forall_fin_succ.2 ⟨(mul_zero _).symm, Fin.forall_fin_two.2 ⟨?_, hza a s⟩⟩
      refine (congrArg (fun w => (2 * Q : ℂ)⁻¹ * w) (ha _ a s)).trans
        ((mul_left_comm _ _ _).trans ?_)
      rw [neg_neg]
      rfl
    · refine Fin.forall_fin_succ.2 ⟨(mul_zero _).symm, Fin.forall_fin_two.2 ⟨?_, hzd s⟩⟩
      refine (congrArg (fun w => (2 * Q : ℂ)⁻¹ * w) (hd _ s)).trans
        ((mul_left_comm _ _ _).trans (congrArg (· * _) ?_))
      simp [discWeight]

/-- A section over the punctured disc is the sum of one that extends to the disc with the value `0`
at the centre and of one with tangent boundary values if it is trivial in the obstructions and its
value at the centre is `0` modulo the line `V`. -/
theorem exists_centreValue_eq_zero (hP : 0 < P) (hQ : 0 < Q) (hμ : 0 < μ)
    {β : puncturedSections →ₗ[ℝ] (Fin 3 → ℂ)}
    (h1 : ∀ s : (interiorSections P Q μ).toSubmodule, β s - centreValue P Q μ s ∈ centreLine P Q)
    (h2 : ∀ s ∈ (boundarySections P Q ε μ).toSubmodule, β s = 0) {s : puncturedSections}
    (hs : s ∈ (interiorSections P Q μ).toSubmodule ⊔ (boundarySections P Q ε μ).toSubmodule)
    (h : β s ∈ centreLine P Q) : ∃ r : (interiorSections P Q μ).toSubmodule,
      centreValue P Q μ r = 0 ∧ s - r ∈ (boundarySections P Q ε μ).toSubmodule := by
  obtain ⟨r, hr, b, hb, rfl⟩ := Submodule.mem_sup.1 hs
  rw [map_add, h2 b hb, add_zero] at h
  obtain ⟨v, hv⟩ := exists_deformationCentre_eq hP hQ hμ ε (w := centreValue P Q μ ⟨r, hr⟩)
    (sub_sub_cancel (β r) (centreValue P Q μ ⟨r, hr⟩) ▸ Submodule.sub_mem _ h (h1 ⟨r, hr⟩))
  have h3 : centreValue P Q μ ⟨v.1, v.2.1⟩ = centreValue P Q μ ⟨r, hr⟩ := hv
  have h4 := map_sub (centreValue P Q μ) ⟨r, hr⟩ ⟨v.1, v.2.1⟩
  rw [h3, sub_self] at h4
  refine ⟨_, h4, ?_⟩
  rw [Submodule.coe_sub]
  have h5 : r + b - (r - v.1) = b + v.1 := by abel
  exact h5 ▸ Submodule.add_mem _ hb v.2.2

/-- The generator of the rotations preserves the tangent boundary values up to a section that
extends to the disc with the value `0` at the centre.  Its boundary values need not be
continuous. -/
theorem exists_discGenerator_sub_mem (hP : 0 < P) (hQ : 0 < Q) (hμ : 0 < μ) {s : puncturedSections}
    (hs : s ∈ (boundarySections P Q ε μ).toSubmodule) : ∃ r : (interiorSections P Q μ).toSubmodule,
      centreValue P Q μ r = 0 ∧
        discGenerator P Q μ s - r ∈ (boundarySections P Q ε μ).toSubmodule := by
  obtain ⟨κ₀, h₀, κ₁, -, hT⟩ := exists_mem_braneTangent_iff hP hQ ε
  obtain ⟨β, h1, h2, -, h3⟩ := exists_centreClass hP hQ hμ ε
  refine exists_centreValue_eq_zero hP hQ hμ h1 h2
    (mem_of_obstruction_eq_zero hP hQ hμ h₀.ne' hT fun k _ _ _ => ?_) ?_
  · rw [obstruction_discGenerator, obstruction_eq_zero_of_mem_boundarySections h₀.ne' hT hs,
      mul_zero]
  · have h4 : β (discGenerator P Q μ s) = 0 := funext fun i => by
      rw [h3, h2 s hs, Pi.zero_apply, mul_zero]
    exact h4 ▸ Submodule.zero_mem _

end GromovWitten.FixedMaps
