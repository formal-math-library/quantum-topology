import Canon.Lemmas.EulerStructure.TorusFieldHomology
import Canon.Lemmas.EulerStructure.TubeProfile
import Canon.Lemmas.Manifold.TangentExtension

/-!
# The opposite class does not depend on the parallels

The opposite of a relative vector field on the exterior of a tube turns, near the boundary tori,
through the field along one of the parallels.  Two parallels which are not opposite give homologous
fields.  So the Chern class of a field does not depend on the parallels.

## Main definitions

* `FurtherTheorems.SurgeryNumber.planeCollar`: the collars, for any choice of the parallels.

## Main results

* `FurtherTheorems.SurgeryNumber.hasChernClassOn_planeCollar`
-/

open Manifold3.IsChargeStructure Set Knot.Tube
open scoped ContDiff Manifold

noncomputable section

namespace FurtherTheorems.SurgeryNumber

/-- The linear map `(x, y, z) ↦ (a x + b y, c x + d y, z)`. -/
def planeMap (a b c d : ℝ) : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
  let x := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let y := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let z := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  (a • x + b • y).prod ((c • x + d • y).prod z)

theorem planeMap_apply (a b c d : ℝ) (p : ℝ × ℝ × ℝ) :
    planeMap a b c d p = (a * p.1 + b * p.2.1, c * p.1 + d * p.2.1, p.2.2) :=
  rfl

/-- An invertible matrix reaches every point. -/
theorem exists_planeMap_eq {a b c d : ℝ} (h : a * d - b * c ≠ 0) (q : ℝ × ℝ × ℝ) :
    ∃ p : ℝ × ℝ × ℝ, p.2.2 = q.2.2 ∧ planeMap a b c d p = q := by
  refine ⟨((d * q.1 - b * q.2.1) / (a * d - b * c), (a * q.2.1 - c * q.1) / (a * d - b * c), q.2.2),
    rfl, ?_⟩
  rw [planeMap_apply]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · show a * (_ / _) + b * (_ / _) = _
    rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff h]
    ring
  · show c * (_ / _) + d * (_ / _) = _
    rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff h]
    ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {n : ℕ} {L : Knot.Link (𝓡 3) M n} (T : Knot.Tube L) {a b c d a' b' c' d' : ℝ}

/-- The collar chart of the `i`-th boundary torus in the exterior of a tube, with the two angles
changed by a matrix. -/
def planeCollar (a b c d : ℝ) (i : Fin n) (p : ℝ × ℝ × ℝ) : M :=
  T i (polarMap 1 (1 / 2) (planeMap a b c d p))

/-- The differential of a collar chart. -/
theorem mfderiv_planeCollar (i : Fin n) (p v : ℝ × ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (planeCollar T a b c d i) p v : EuclideanSpace ℝ (Fin 3)) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (fun q => T i (polarMap 1 (1 / 2) q)) (planeMap a b c d p)
        (planeMap a b c d v) := by
  have h1 := mfderiv_comp (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ × ℝ)) (I'' := 𝓡 3) p
    (T.mdifferentiableAt_comp_polarMap i 1 (1 / 2) (planeMap a b c d p))
    (planeMap a b c d).mdifferentiableAt
  refine (congrArg (fun φ : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) => φ v) h1).trans ?_
  rw [ContinuousLinearMap.mfderiv_eq]
  rfl

/-- The condition on the boundary does not depend on the parallels. -/
theorem isOutwardOn_planeCollar (h : a * d - b * c ≠ 0) (h' : a' * d' - b' * c' ≠ 0) {S : Set M}
    {u : ∀ x : M, TangentSpace (𝓡 3) x} (hu : IsOutwardOn (range (planeCollar T a b c d)) S u) :
    IsOutwardOn (range (planeCollar T a' b' c' d')) S u := by
  refine ⟨hu.1, ?_⟩
  rintro _ ⟨i, rfl⟩ p hp hS
  obtain ⟨q, hq, e⟩ := exists_planeMap_eq h (planeMap a' b' c' d' p)
  have hcol : planeCollar T a b c d i q = planeCollar T a' b' c' d' i p :=
    congrArg (fun q => T i (polarMap 1 (1 / 2) q)) e
  obtain ⟨v, hv, hv0⟩ := hu.2 _ ⟨i, rfl⟩ q (hq.trans hp) (by rwa [hcol])
  obtain ⟨w, hw, ew⟩ := exists_planeMap_eq h' (planeMap a b c d v)
  refine ⟨w, ?_, hw.trans_lt hv0⟩
  rw [mfderiv_planeCollar, ew, ← e, ← mfderiv_planeCollar, ← hcol]
  exact hv

variable [IsManifold (𝓡 3) ∞ M]

theorem isRelativeOn_planeCollar (h : a * d - b * c ≠ 0) (h' : a' * d' - b' * c' ≠ 0) {R : Set M}
    {u : ∀ x : M, TangentSpace (𝓡 3) x} (hu : IsRelativeOn (range (planeCollar T a b c d)) R u) :
    IsRelativeOn (range (planeCollar T a' b' c' d')) R u :=
  ⟨hu.1, isOutwardOn_planeCollar T h h' hu.2⟩

theorem homologousOn_planeCollar (h : a * d - b * c ≠ 0) (h' : a' * d' - b' * c' ≠ 0) {R : Set M}
    {u v : ∀ x : M, TangentSpace (𝓡 3) x}
    (hu : HomologousOn (range (planeCollar T a b c d)) R u v) :
    HomologousOn (range (planeCollar T a' b' c' d')) R u v := by
  refine ⟨isRelativeOn_planeCollar T h h' hu.1, isRelativeOn_planeCollar T h h' hu.2.1,
    fun x hx => ?_⟩
  obtain ⟨F, hF, hout, hF01⟩ := hu.2.2 x hx
  exact ⟨F, hF, fun t ht => isOutwardOn_planeCollar T h h' (hout t ht), hF01⟩

/-- A function of the radius: `sin (2π (r - 1))` for `1 ≤ r ≤ 3 / 2` and zero elsewhere. -/
def ripple (r : ℝ) : ℝ := Real.sin (Real.pi * max 0 (min 1 (2 * (r - 1))))

theorem continuous_ripple : Continuous ripple := by
  unfold ripple
  fun_prop

theorem ripple_eq_zero {r : ℝ} (h : r ≤ 1 ∨ 3 / 2 ≤ r) : ripple r = 0 := by
  rcases h with h | h
  · rw [ripple, max_eq_left ((min_le_right _ _).trans (by linarith)), mul_zero, Real.sin_zero]
  · rw [ripple, min_eq_left (by linarith), max_eq_right zero_le_one, mul_one, Real.sin_pi]

theorem ripple_collar {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    ripple (1 + 1 / 2 * z) = Real.sin (Real.pi * z) := by
  rw [ripple, show 2 * (1 + 1 / 2 * z - 1) = z by ring, min_eq_right hz.2, max_eq_right hz.1]

/-- The field with the coordinates `(α, β)` along the tori about the components, times the function
of the radius. -/
def rippleField (α β : ℝ) : ∀ x : M, TangentSpace (𝓡 3) x :=
  T.profileField 2 (fun _ r => (α * ripple r, ((β * ripple r : ℝ) : ℂ) * Complex.I)) fun _ => 0

omit [IsManifold (𝓡 3) ∞ M] in
/-- The field on a collar. -/
theorem rippleField_collar (α β : ℝ) (i : Fin n) {p : ℝ × ℝ × ℝ} (hp : p.2.2 ∈ Icc (0 : ℝ) 1) :
    rippleField T α β (T i (polarMap 1 (1 / 2) p)) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (fun q => T i (polarMap 1 (1 / 2) q)) p
        (α * Real.sin (Real.pi * p.2.2), β * Real.sin (Real.pi * p.2.2), 0) := by
  have h0 := hp.1
  have h1 := hp.2
  have hn : ‖(polarMap 1 (1 / 2) p).2‖ = 1 + 1 / 2 * p.2.2 := by
    show ‖((1 + 1 / 2 * p.2.2 : ℝ) : ℂ) * Complex.exp (p.2.1 * Complex.I)‖ = _
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
  rw [rippleField, T.profileField_apply i _ (hn.trans_lt (by linarith)), T.mfderiv_comp_polarMap,
    fderiv_polarMap, ← ripple_collar hp]
  refine congrArg _ (Prod.ext ?_ ?_)
  · show α * ripple ‖(polarMap 1 (1 / 2) p).2‖ = _
    rw [hn]
  · show ((β * ripple ‖(polarMap 1 (1 / 2) p).2‖ : ℝ) : ℂ) * Complex.I *
      (polarMap 1 (1 / 2) p).2 = _
    rw [hn]
    show _ * _ * (((1 + 1 / 2 * p.2.2 : ℝ) : ℂ) * Complex.exp (p.2.1 * Complex.I)) = _
    push_cast
    ring

omit [IsManifold (𝓡 3) ∞ M] in
/-- The field vanishes off the collars. -/
theorem rippleField_eq_zero (α β : ℝ) {x : M}
    (h : ∀ i (p : ℝ × ℝ × ℝ), p.2.2 ∈ Icc (0 : ℝ) 1 → x ≠ T i (polarMap 1 (1 / 2) p)) :
    rippleField T α β x = 0 := by
  refine T.profileField_eq fun i p _ e => ?_
  have h1 : ripple ‖p.2‖ = 0 := by
    refine ripple_eq_zero ?_
    by_contra! hp
    refine h i (p.1, Complex.arg p.2, 2 * (‖p.2‖ - 1)) ⟨by linarith, by linarith⟩
      (e.symm.trans (congrArg (T i) (Prod.ext rfl ?_)))
    show p.2 = ((1 + 1 / 2 * (2 * (‖p.2‖ - 1)) : ℝ) : ℂ) * Complex.exp (Complex.arg p.2 * Complex.I)
    rw [show 1 + 1 / 2 * (2 * (‖p.2‖ - 1)) = ‖p.2‖ by ring, Complex.norm_mul_exp_arg_mul_I]
  have h2 : profileVec (fun r => (α * ripple r, ((β * ripple r : ℝ) : ℂ) * Complex.I)) p = 0 := by
    rw [profileVec, h1]
    simp
  rw [h2]
  exact (map_zero _).symm

/-- The field is continuous. -/
theorem continuous_rippleField [T2Space M] (α β : ℝ) :
    Continuous fun x => (⟨x, rippleField T α β x⟩ : TangentBundle (𝓡 3) M) := by
  refine (T.continuous_profileField (Z := Unit) (r := 3 / 2) (R := 2)
    (F := fun _ _ r => (α * ripple r, ((β * ripple r : ℝ) : ℂ) * Complex.I)) (by norm_num)
    (fun _ => ?_) (Manifold.continuous_tangent_zero continuous_id) fun z i p hp _ => ?_).comp
      (Continuous.prodMk_right ())
  · have h1 := continuous_ripple.comp (continuous_snd (X := Unit) (Y := ℝ))
    exact (continuous_const.mul h1).prodMk
      ((Complex.continuous_ofReal.comp (continuous_const.mul h1)).mul continuous_const)
  · have h1 : profileVec (fun r => (α * ripple r, ((β * ripple r : ℝ) : ℂ) * Complex.I)) p = 0 := by
      rw [profileVec, ripple_eq_zero (Or.inr hp.le)]
      simp
    rw [h1]
    exact (map_zero _).symm

omit [IsManifold (𝓡 3) ∞ M] in
/-- Opposite fields in terms of the standard collars and the direction `(a, c)` of the parallel. -/
theorem isOppositeOn_planeCollar_iff (h : a * d - b * c ≠ 0) {R : Set M}
    {u ū : ∀ x : M, TangentSpace (𝓡 3) x} :
    IsOppositeOn (range (planeCollar T a b c d)) R u ū ↔
      (∀ i (q : ℝ × ℝ × ℝ), q.2.2 ∈ Icc (0 : ℝ) 1 →
        u (T i (polarMap 1 (1 / 2) q)) =
          mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (fun q => T i (polarMap 1 (1 / 2) q)) q (0, 0, -1) ∧
        ū (T i (polarMap 1 (1 / 2) q)) =
          Real.cos (Real.pi * q.2.2) • u (T i (polarMap 1 (1 / 2) q)) + Real.sin (Real.pi * q.2.2) •
            mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (fun q => T i (polarMap 1 (1 / 2) q)) q (a, c, 0)) ∧
      ∀ x ∈ R, (∀ i (q : ℝ × ℝ × ℝ), q.2.2 ∈ Icc (0 : ℝ) 1 → x ≠ T i (polarMap 1 (1 / 2) q)) →
        ū x = -u x := by
  have e0 : planeMap a b c d (0, 0, -1) = (0, 0, -1) := by simp [planeMap_apply]
  have e1 : planeMap a b c d (1, 0, 0) = (a, c, 0) := by simp [planeMap_apply]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i q hq => ?_, fun x hx hx' => h2 x hx ?_⟩
    · obtain ⟨p, hp, rfl⟩ := exists_planeMap_eq h q
      obtain ⟨h3, h4⟩ := h1 _ ⟨i, rfl⟩ p (hp ▸ hq)
      rw [mfderiv_planeCollar, e0] at h3
      rw [mfderiv_planeCollar, e1] at h4
      exact ⟨h3, h4⟩
    · rintro _ ⟨i, rfl⟩ p hp
      exact hx' i _ hp
  · rintro ⟨h1, h2⟩
    refine ⟨?_, fun x hx hx' => h2 x hx fun i q hq => ?_⟩
    · rintro _ ⟨i, rfl⟩ p hp
      obtain ⟨h3, h4⟩ := h1 i (planeMap a b c d p) hp
      rw [mfderiv_planeCollar, mfderiv_planeCollar, e0, e1]
      exact ⟨h3, h4⟩
    · obtain ⟨p, hp, rfl⟩ := exists_planeMap_eq h q
      exact hx' _ ⟨i, rfl⟩ p (hp ▸ hq)

/-- **Opposites through different parallels.**  When the parallels are not opposite, the opposites
of a field are homologous. -/
theorem exists_isOppositeOn_planeCollar [T2Space M] (h : a * d - b * c ≠ 0)
    (h' : a' * d' - b' * c' ≠ 0)
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, a + t * (a' - a) ≠ 0 ∨ c + t * (c' - c) ≠ 0)
    {u ū : ∀ x : M, TangentSpace (𝓡 3) x}
    (hu : IsRelativeOn (range (planeCollar T a b c d)) T.exterior u)
    (hū : IsRelativeOn (range (planeCollar T a b c d)) T.exterior ū)
    (ho : IsOppositeOn (range (planeCollar T a b c d)) T.exterior u ū) :
    ∃ ū' : ∀ x : M, TangentSpace (𝓡 3) x,
      IsOppositeOn (range (planeCollar T a' b' c' d')) T.exterior u ū' ∧
        HomologousOn (range (planeCollar T a b c d)) T.exterior ū ū' := by
  obtain ⟨h1, h2⟩ := (isOppositeOn_planeCollar_iff T h).1 ho
  -- the fields of the homotopy on the collars
  have hcol : ∀ (t : ℝ) (i : Fin n) (q : ℝ × ℝ × ℝ), q.2.2 ∈ Icc (0 : ℝ) 1 →
      ū (T i (polarMap 1 (1 / 2) q)) +
          t • rippleField T (a' - a) (c' - c) (T i (polarMap 1 (1 / 2) q)) =
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (fun q => T i (polarMap 1 (1 / 2) q)) q
          (Real.sin (Real.pi * q.2.2) * (a + t * (a' - a)),
            Real.sin (Real.pi * q.2.2) * (c + t * (c' - c)), -Real.cos (Real.pi * q.2.2)) := by
    intro t i q hq
    obtain ⟨h3, h4⟩ := h1 i q hq
    rw [h4, h3, rippleField_collar T _ _ i hq]
    set D : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (fun q => T i (polarMap 1 (1 / 2) q)) q
    show Real.cos (Real.pi * q.2.2) • D (0, 0, -1) + Real.sin (Real.pi * q.2.2) • D (a, c, 0) +
      t • D ((a' - a) * Real.sin (Real.pi * q.2.2), (c' - c) * Real.sin (Real.pi * q.2.2), 0) = D _
    simp only [← map_smul, ← map_add]
    congr 1
    ext <;> simp <;> ring
  have hoff : ∀ (t : ℝ), ∀ x ∈ T.exterior,
      (∀ i (q : ℝ × ℝ × ℝ), q.2.2 ∈ Icc (0 : ℝ) 1 → x ≠ T i (polarMap 1 (1 / 2) q)) →
      ū x + t • rippleField T (a' - a) (c' - c) x = -u x := fun t x hx hx' => by
    rw [h2 x hx hx', rippleField_eq_zero T _ _ hx', smul_zero, add_zero]
  have hcont : ContinuousOn (fun p : ℝ × M => (⟨p.2, ū p.2 +
      p.1 • rippleField T (a' - a) (c' - c) p.2⟩ : TangentBundle (𝓡 3) M))
        (univ ×ˢ T.exterior) := by
    have h3 := Manifold.continuousOn_tangent_smul_add_smul (p := fun p : ℝ × M => p.2)
      (s := univ ×ˢ T.exterior) (a := fun _ => 1) (b := fun p => p.1)
      (hū.1.comp continuous_snd.continuousOn fun _ hp => hp.2)
      ((continuous_rippleField T (a' - a) (c' - c)).comp continuous_snd).continuousOn
      continuousOn_const continuous_fst.continuousOn
    simpa only [one_smul] using h3
  have hrel : ∀ t ∈ Icc (0 : ℝ) 1, IsOutwardOn (range (planeCollar T a b c d)) T.exterior
      fun x => ū x + t • rippleField T (a' - a) (c' - c) x := by
    intro t ht
    refine ⟨fun x hx => ?_, ?_⟩
    · by_cases hx' : ∀ i (q : ℝ × ℝ × ℝ), q.2.2 ∈ Icc (0 : ℝ) 1 → x ≠ T i (polarMap 1 (1 / 2) q)
      · exact (hoff t x hx hx').trans_ne (neg_ne_zero.2 (hu.2.1 x hx))
      · push Not at hx'
        obtain ⟨i, q, hq, rfl⟩ := hx'
        intro h0
        have h3 := T.mfderiv_comp_polarMap_injective i (a := 1) (b := 1 / 2) (by norm_num)
          (p := q) (by have := hq.1; positivity)
          (((hcol t i q hq).symm.trans h0).trans (map_zero _).symm)
        have h4 : Real.sin (Real.pi * q.2.2) * (a + t * (a' - a)) = 0 :=
          congrArg (fun v : ℝ × ℝ × ℝ => v.1) h3
        have h5 : Real.sin (Real.pi * q.2.2) * (c + t * (c' - c)) = 0 :=
          congrArg (fun v : ℝ × ℝ × ℝ => v.2.1) h3
        have h6 : -Real.cos (Real.pi * q.2.2) = 0 := congrArg (fun v : ℝ × ℝ × ℝ => v.2.2) h3
        have h7 := Real.sin_sq_add_cos_sq (Real.pi * q.2.2)
        have h8 : Real.sin (Real.pi * q.2.2) ≠ 0 := fun h8 => by
          rw [h8, neg_eq_zero.1 h6] at h7
          norm_num at h7
        rcases hne t ht with h9 | h9
        · exact h9 ((mul_eq_zero.1 h4).resolve_left h8)
        · exact h9 ((mul_eq_zero.1 h5).resolve_left h8)
    · rintro _ ⟨i, rfl⟩ p hp -
      refine ⟨(0, 0, -1), ?_, by norm_num⟩
      rw [mfderiv_planeCollar]
      refine (hcol t i (planeMap a b c d p) (by rw [planeMap_apply, hp]; simp)).trans ?_
      refine congrArg _ ?_
      rw [planeMap_apply, planeMap_apply, hp]
      simp
  refine ⟨fun x => ū x + (1 : ℝ) • rippleField T (a' - a) (c' - c) x,
    (isOppositeOn_planeCollar_iff T h').2 ⟨fun i q hq => ⟨(h1 i q hq).1, ?_⟩, hoff 1⟩, hū,
    ⟨?_, hrel 1 ⟨zero_le_one, le_rfl⟩⟩,
      fun x hx => ⟨fun t x => ū x + t • rippleField T (a' - a) (c' - c) x,
        hcont.mono (prod_mono (subset_univ _) ?_), fun t ht => ?_, fun y hy => ⟨by simp, rfl⟩⟩⟩
  · rw [hcol 1 i q hq, (h1 i q hq).1]
    set D : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (fun q => T i (polarMap 1 (1 / 2) q)) q
    show D _ = Real.cos (Real.pi * q.2.2) • D (0, 0, -1) +
      Real.sin (Real.pi * q.2.2) • D (a', c', 0)
    simp only [← map_smul, ← map_add]
    congr 1
    ext <;> simp
  · exact hcont.comp (Continuous.prodMk_right (1 : ℝ)).continuousOn fun x hx => ⟨mem_univ _, hx⟩
  · exact sdiff_subset.trans (connectedComponentIn_subset _ _)
  · have h3 := hrel t ht
    have h4 : connectedComponentIn T.exterior x \ {x} ⊆ T.exterior :=
      sdiff_subset.trans (connectedComponentIn_subset _ _)
    exact ⟨fun y hy => h3.1 y (h4 hy), fun c hc p hp hy => h3.2 c hc p hp (h4 hy)⟩

/-- The Chern class is the same for two collars whose parallels turn into each other on a
segment. -/
theorem hasChernClassOn_planeCollar_of_segment [T2Space M] (h : a * d - b * c ≠ 0)
    (h' : a' * d' - b' * c' ≠ 0)
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, a + t * (a' - a) ≠ 0 ∨ c + t * (c' - c) ≠ 0)
    {l : Knot.Link (𝓡 3) M 1} {V : Knot.Tube l} {u : ∀ x : M, TangentSpace (𝓡 3) x}
    (hu : HasChernClassOn (range (planeCollar T a b c d)) T.exterior V u) :
    HasChernClassOn (range (planeCollar T a' b' c' d')) T.exterior V u := by
  obtain ⟨ū, ⟨u', hu', ho⟩, v, w, h1, h2, h3⟩ := hu
  obtain ⟨ū', ho', hh⟩ := exists_isOppositeOn_planeCollar T h h' hne hu'.2.1 h1.1 ho
  exact ⟨ū', ⟨u', homologousOn_planeCollar T h h' hu', ho'⟩, v, w,
    homologousOn_planeCollar T h h' (hh.symm.trans h1), h2, homologousOn_planeCollar T h h' h3⟩

/-- **The Chern class does not depend on the parallels.** -/
theorem hasChernClassOn_planeCollar [T2Space M] (h : a * d - b * c ≠ 0)
    (h' : a' * d' - b' * c' ≠ 0)
    {l : Knot.Link (𝓡 3) M 1} {V : Knot.Tube l} {u : ∀ x : M, TangentSpace (𝓡 3) x}
    (hu : HasChernClassOn (range (planeCollar T a b c d)) T.exterior V u) :
    HasChernClassOn (range (planeCollar T a' b' c' d')) T.exterior V u := by
  by_cases hne : ∀ t ∈ Icc (0 : ℝ) 1, a + t * (a' - a) ≠ 0 ∨ c + t * (c' - c) ≠ 0
  · exact hasChernClassOn_planeCollar_of_segment T h h' hne hu
  -- opposite parallels: turn by a right angle first
  push Not at hne
  obtain ⟨s, -, h1, h2⟩ := hne
  have hac : 0 < a ^ 2 + c ^ 2 := by
    by_contra h0
    obtain rfl : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg c]
    obtain rfl : c = 0 := by nlinarith [sq_nonneg c]
    simp at h
  have key : ∀ p q : ℝ, p * a - q * c = 0 → p * c + q * a = 0 → p = 0 ∧ q = 0 := fun p q e1 e2 => by
    have e : (p ^ 2 + q ^ 2) * (a ^ 2 + c ^ 2) = 0 := by
      linear_combination (p * a - q * c) * e1 + (p * c + q * a) * e2
    have e' := (mul_eq_zero.1 e).resolve_right hac.ne'
    exact ⟨by nlinarith [sq_nonneg p, sq_nonneg q], by nlinarith [sq_nonneg p, sq_nonneg q]⟩
  refine hasChernClassOn_planeCollar_of_segment T (a := -c) (b := -a) (c := a) (d := -c)
    (by nlinarith) h' (fun t _ => ?_)
    (hasChernClassOn_planeCollar_of_segment T h (by nlinarith) (fun t _ => ?_) hu)
  · by_contra! h0
    obtain ⟨k1, k2⟩ := h0
    obtain ⟨e1, e2⟩ := key (s * (1 - t)) (t * (1 - s)) (by linear_combination s * k2 - t * h2)
      (by linear_combination t * h1 - s * k1)
    rcases mul_eq_zero.1 e1 with rfl | e1
    · simp at h1 h2
      simp [h1, h2] at h
    · obtain rfl : t = 1 := by linarith
      obtain rfl : s = 1 := by linarith
      simp at h1 h2
      simp [h1, h2] at h'
  · by_contra! h0
    obtain ⟨k1, k2⟩ := h0
    obtain ⟨e1, e2⟩ := key (1 - t) t (by linear_combination k1) (by linear_combination k2)
    linarith

end FurtherTheorems.SurgeryNumber
