/-
Tangent planes of link cobordisms along their time slices, and those of the cap.
-/
import Canon.Knot.CobordismCylinder
import Canon.Lemmas.Knot.Cobordism.Cap
import Canon.Lemmas.Links3.Knot.TangentPlane

/-!
# Tangent planes of link cobordisms

Tangent planes are Mathlib's tangent cones, `tangentConeAt`.

## Main results

* `Published3.mem_tangentConeAt_cylinder_iff`: the tangent planes of the cylinder over a link.
* `Published3.mk_zero_mem_tangentConeAt_iff`: the horizontal vectors in the tangent planes, where
  the time slice is a link.
* `Published3.eq_of_mem_tangentConeAt_cap`: the equations of the tangent planes of the cap.
* `Published3.exists_mem_tangentConeAt_cap`: after the time `1 / 2` these planes are not horizontal.
-/

open scoped Manifold ContDiff Topology

open Set Filter

namespace Published3

variable {n : ℕ} {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

/-- The tangent plane of the cylinder over a link is spanned by the velocity of the link and the
direction of the time. -/
theorem mem_tangentConeAt_cylinder_iff (i : Fin n) (s t : ℝ) {w : EuclideanSpace ℝ (Fin 3) × ℝ} :
    w ∈ tangentConeAt ℝ {p : EuclideanSpace ℝ (Fin 3) × ℝ | p.1 ∈ L.carrier} (L i s, t) ↔
      ∃ a : ℝ, w.1 = a • deriv (L i) s := by
  have hch := Knot.isPositiveChart_cylinderMap L (Knot.LinkCobordism.cylinder L).coframe i
    isOpen_univ s le_rfl fun τ _ u => by
      show 0 < Knot.wedge (Knot.collarCoframe (L.velocityAt (L i u))) _ _
      rw [L.velocityAt_apply]
      exact Knot.wedge_collarCoframe_pos (L.deriv_ne_zero i u)
  have hq : ((s, t) : ℝ × ℝ) ∈ Ioo (s - Real.pi) (s + Real.pi) ×ˢ (univ : Set ℝ) :=
    ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, mem_univ _⟩
  have h := tangentConeAt_eq_range_fderiv hch hq
  have hv : ∀ v : ℝ × ℝ, fderiv ℝ (fun q : ℝ × ℝ => (L i q.1, q.2)) (s, t) v =
      (v.1 • deriv (L i) s, v.2) := fun v => by
    have e : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by simp
    conv_lhs => rw [e]
    rw [map_add, map_smul, map_smul, L.fderiv_cylinderMap_fst, L.fderiv_cylinderMap_snd]
    simp
  change tangentConeAt ℝ _ (L i s, t) = _ at h
  rw [h]
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨v.1, by rw [hv]⟩
  · rintro ⟨a, ha⟩
    exact ⟨(a, w.2), by rw [hv]; exact Prod.ext ha.symm rfl⟩

variable {n₀ n₁ : ℕ}
  {L₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}

/-- If the slice of a link cobordism at the time `t` is the link `L`, and the tangent plane of the
surface at a point of `L` is not horizontal, then the horizontal vectors in it are the multiples of
the velocity of `L`. -/
theorem mk_zero_mem_tangentConeAt_iff (S : Knot.LinkCobordism L₀ L₁) {t : ℝ}
    (h : ∀ x, (x, t) ∈ S.carrier ↔ x ∈ L.carrier) (i : Fin n) (s : ℝ)
    (hw : ∃ w ∈ tangentConeAt ℝ S.carrier (L i s, t), w.2 ≠ 0) {v : EuclideanSpace ℝ (Fin 3)} :
    (v, (0 : ℝ)) ∈ tangentConeAt ℝ S.carrier (L i s, t) ↔ ∃ a : ℝ, v = a • deriv (L i) s := by
  have hL : ∀ u, (L i u, t) ∈ S.carrier := fun u => (h _).2 (mem_iUnion.2 ⟨i, u, rfl⟩)
  obtain ⟨V, φ, hφ, q, hq, hqL⟩ := S.exists_chart' _ (hL s)
  have hT : tangentConeAt ℝ S.carrier (L i s, t) = range (fderiv ℝ φ q) := by
    rw [← hqL]
    exact tangentConeAt_eq_range_fderiv hφ hq
  have hv : (deriv (L i) s, (0 : ℝ)) ∈ tangentConeAt ℝ S.carrier (L i s, t) := by
    have hγ : HasDerivAt (fun u => (L i u, t)) (deriv (L i) s, (0 : ℝ)) s :=
      ((L.contDiff i).differentiable (by simp) s).hasDerivAt.prodMk (hasDerivAt_const s t)
    have h3 := (hγ.hasFDerivAt.hasFDerivWithinAt (s := univ)).mapsTo_tangent_cone
      (show (1 : ℝ) ∈ tangentConeAt ℝ univ s by simp)
    refine tangentConeAt_mono (s := (fun u => (L i u, t)) '' univ) ?_ (by simpa using h3)
    rintro _ ⟨u, -, rfl⟩
    exact hL u
  constructor
  · intro hv'
    rw [hT] at hw hv hv'
    obtain ⟨_, ⟨c, rfl⟩, hc⟩ := hw
    obtain ⟨b, hb⟩ := hv
    obtain ⟨a, ha⟩ := hv'
    set D := fderiv ℝ φ q
    have hD : ∀ r : ℝ × ℝ, (D r).2 = r.1 * (D (1, 0)).2 + r.2 * (D (0, 1)).2 := fun r => by
      have e : r = r.1 • ((1 : ℝ), (0 : ℝ)) + r.2 • ((0 : ℝ), (1 : ℝ)) := by simp
      conv_lhs => rw [e]
      rw [map_add, map_smul, map_smul]
      simp
    have ha0 : (D a).2 = 0 := by rw [ha]
    have hb0 : (D b).2 = 0 := by rw [hb]
    rw [hD] at ha0 hb0 hc
    have hdet : a.1 * b.2 - a.2 * b.1 = 0 := by
      by_contra hne
      refine hc ?_
      have h1 : (a.1 * b.2 - a.2 * b.1) * (D (1, 0)).2 = 0 := by
        linear_combination b.2 * ha0 - a.2 * hb0
      have h2 : (a.1 * b.2 - a.2 * b.1) * (D (0, 1)).2 = 0 := by
        linear_combination a.1 * hb0 - b.1 * ha0
      rw [(mul_eq_zero.1 h1).resolve_left hne, (mul_eq_zero.1 h2).resolve_left hne]
      simp
    have hbne : b ≠ 0 := by
      rintro rfl
      rw [map_zero] at hb
      exact L.deriv_ne_zero i s (congrArg Prod.fst hb).symm
    obtain ⟨k, hk⟩ : ∃ k : ℝ, a = k • b := by
      by_cases hb1 : b.1 = 0
      · have hb2 : b.2 ≠ 0 := fun hb2 => hbne (Prod.ext hb1 hb2)
        have ha1 : a.1 = 0 := by
          rw [hb1, mul_zero, sub_zero] at hdet
          exact (mul_eq_zero.1 hdet).resolve_right hb2
        exact ⟨a.2 / b.2, Prod.ext (by simp [ha1, hb1]) (by simp [div_mul_cancel₀ _ hb2])⟩
      · refine ⟨a.1 / b.1, Prod.ext (by simp [div_mul_cancel₀ _ hb1]) ?_⟩
        show a.2 = a.1 / b.1 * b.2
        field_simp
        linarith
    refine ⟨k, ?_⟩
    have h4 : D a = k • D b := by rw [hk, map_smul]
    rw [ha, hb] at h4
    exact congrArg Prod.fst h4
  · rintro ⟨a, rfl⟩
    rw [hT] at hv ⊢
    obtain ⟨b, hb⟩ := hv
    exact ⟨a • b, by rw [map_smul, hb]; simp⟩

/-! ### The cap -/

/-- The tangent planes of the cap `x₂ = 0`, `x₀² + x₁² = ρ t` satisfy the two linear equations that
are obtained by differentiation. -/
theorem eq_of_mem_tangentConeAt_cap {p w : EuclideanSpace ℝ (Fin 3) × ℝ} (hp : p ∈ Knot.capCarrier)
    (hw : w ∈ tangentConeAt ℝ Knot.capCarrier p) :
    w.1 2 = 0 ∧ 2 * (p.1 0 * w.1 0 + p.1 1 * w.1 1) = deriv Knot.capProfile p.2 * w.2 := by
  have hc : ∀ k : Fin 3, HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => p.1 k)
      ((EuclideanSpace.proj k).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ)) p :=
    fun k => ((EuclideanSpace.proj k).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ)).hasFDerivAt
  have key : ∀ {f : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ}
      {f' : EuclideanSpace ℝ (Fin 3) × ℝ →L[ℝ] ℝ}, HasFDerivAt f f' p →
      (∀ q ∈ Knot.capCarrier, f q = 0) → f' w = 0 := by
    intro f f' hf h0
    have h1 : HasFDerivWithinAt f (0 : EuclideanSpace ℝ (Fin 3) × ℝ →L[ℝ] ℝ) Knot.capCarrier p :=
      (hasFDerivWithinAt_const (0 : ℝ) p Knot.capCarrier).congr h0 (h0 p hp)
    exact hf.hasFDerivWithinAt.unique_on h1 hw
  constructor
  · exact key (hc 2) fun q hq => hq.1
  · have hρ : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => Knot.capProfile p.2)
        (deriv Knot.capProfile p.2 • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ) p :=
      ((Knot.contDiff_capProfile.differentiable (by simp) p.2).hasDerivAt).comp_hasFDerivAt p
        hasFDerivAt_snd
    have h := key ((((hc 0).mul (hc 0)).add ((hc 1).mul (hc 1))).sub hρ) fun q hq => by
      have : q.1 0 ^ 2 + q.1 1 ^ 2 = Knot.capProfile q.2 := hq.2
      simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply]
      linarith
    simp at h
    linarith

/-- After the time `1 / 2` the tangent planes of the cap are not horizontal. -/
theorem exists_mem_tangentConeAt_cap {p : EuclideanSpace ℝ (Fin 3) × ℝ} (hp : p ∈ Knot.capCarrier)
    (ht : 1 / 2 < p.2) : ∃ w ∈ tangentConeAt ℝ Knot.capCarrier p, w.2 ≠ 0 := by
  have hc : ContDiffOn ℝ ∞ (fun u : ℝ => Real.sqrt (Knot.capProfile u)) (Ioi (1 / 2)) :=
    Knot.contDiff_capProfile.contDiffOn.sqrt fun u hu => (Knot.capProfile_pos hu).ne'
  have hd : DifferentiableAt ℝ (fun u : ℝ => Real.sqrt (Knot.capProfile u)) p.2 :=
    (hc.differentiableOn (by simp) p.2 ht).differentiableAt (isOpen_Ioi.mem_nhds ht)
  have hr : 0 < Real.sqrt (Knot.capProfile p.2) := Real.sqrt_pos.2 (Knot.capProfile_pos ht)
  set r := Real.sqrt (Knot.capProfile p.2) with hrdef
  have hγ : HasDerivAt (fun u : ℝ => ((Real.sqrt (Knot.capProfile u) / r) • p.1, u))
      ((deriv (fun u : ℝ => Real.sqrt (Knot.capProfile u)) p.2 / r) • p.1, (1 : ℝ)) p.2 :=
    ((hd.hasDerivAt.div_const r).smul_const p.1).prodMk (hasDerivAt_id p.2)
  refine ⟨((deriv (fun u : ℝ => Real.sqrt (Knot.capProfile u)) p.2 / r) • p.1, 1), ?_, one_ne_zero⟩
  have h0 : ((Real.sqrt (Knot.capProfile p.2) / r) • p.1, p.2) = p := by
    rw [← hrdef, div_self hr.ne', one_smul]
  have h1 : (fun u : ℝ => ((Real.sqrt (Knot.capProfile u) / r) • p.1, u)) '' Ioi (1 / 2) ⊆
      Knot.capCarrier := by
    rintro _ ⟨u, hu, rfl⟩
    have hq : p.1 0 ^ 2 + p.1 1 ^ 2 = Knot.capProfile p.2 := hp.2
    have h2 : p.1 2 = 0 := hp.1
    have hsq := Real.sq_sqrt (Knot.capProfile_pos hu).le
    have hr2 : r ^ 2 = Knot.capProfile p.2 := Real.sq_sqrt (Knot.capProfile_pos ht).le
    refine ⟨by simp [h2], ?_⟩
    show ((Real.sqrt (Knot.capProfile u) / r) • p.1) 0 ^ 2 +
      ((Real.sqrt (Knot.capProfile u) / r) • p.1) 1 ^ 2 = Knot.capProfile u
    simp only [PiLp.smul_apply, smul_eq_mul, mul_pow, div_pow]
    rw [← mul_add, hq, hsq, hr2]
    exact div_mul_cancel₀ _ (Knot.capProfile_pos ht).ne'
  have h3 := (hγ.hasFDerivAt.hasFDerivWithinAt (s := Ioi (1 / 2))).mapsTo_tangent_cone
    (show (1 : ℝ) ∈ tangentConeAt ℝ (Ioi (1 / 2)) p.2 by
      rw [tangentConeAt_of_mem_nhds (isOpen_Ioi.mem_nhds ht)]
      exact mem_univ _)
  rw [h0] at h3
  refine tangentConeAt_mono h1 ?_
  simpa using h3

end Published3
