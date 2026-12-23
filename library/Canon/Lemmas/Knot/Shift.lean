/-
The push-off of a framed link to a fixed distance along its field: the field of unit vectors, the
thin band around the link, and the linking integral.
-/
import Canon.Lemmas.Knot.FramedSelfLinking
import Canon.Lemmas.Knot.PushoffCable
import Canon.Lemmas.Knot.CurveFamily

/-!
# Push-offs of a framed link to a fixed distance

For a framed link `L` in a real inner product space, `L.shift i a` is the `i`-th component moved
to the distance `a` along the field: the curve `t ↦ L i t + (a / ‖v‖) • v`, `v = L.framing i t`.
It is the push-off `Knot.FramedLink.pushoff` of the framed link `L.unitFramed`, which has the same
curves and the field of unit vectors `v / ‖v‖`, and which is isotopic to `L`.

## Main results

* `Knot.FramedLink.exists_pos_shift_band`: the curves `L.shift i a`, for `|a|` small, sweep out an
  embedded band around every component.
* `Knot.FramedLink.exists_pos_forall_exists_link_shift`: they form links.
* `Knot.FramedLink.exists_pos_forall_isotopic_of_shift`: these links are isotopic to `L`.
* `Knot.FramedLink.exists_pos_forall_linkingIntegral_shift`: in `ℝ³`, the Gauss linking integral
  of a component with its shift is that with its push-off along the field itself.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot

namespace FramedLink

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

/-- The `i`-th component of a framed link moved to the distance `a` along its field: the curve
`t ↦ L i t + (a / ‖v‖) • v`, where `v = L.framing i t`. -/
def shift (L : FramedLink E n) (i : Fin n) (a : ℝ) (t : ℝ) : E :=
  L.toFun i t + (a / ‖L.framing i t‖) • L.framing i t

/-- The framed link with the curves of `L` and the field of unit vectors `v / ‖v‖`. -/
def unitFramed (L : FramedLink E n) : FramedLink E n :=
  withFraming L.toLink (fun i t => ‖L.framing i t‖⁻¹ • L.framing i t)
    (fun i => ((((L.contDiff_framing i).norm ℝ fun t => L.framing_ne_zero i t)).inv
      fun t => norm_ne_zero_iff.2 (L.framing_ne_zero i t)).smul (L.contDiff_framing i))
    (fun i t => by simp only [L.periodic_framing i t])
    (fun i t c h => L.not_tangent i t (‖L.framing i t‖ * c) (by
      have hne : ‖L.framing i t‖ ≠ 0 := norm_ne_zero_iff.2 (L.framing_ne_zero i t)
      have h' := congrArg (fun x => ‖L.framing i t‖ • x) h
      simp only [smul_smul, mul_inv_cancel₀ hne, one_smul] at h'
      exact h'))

/-- The framed link `L.unitFramed` has the same underlying link as `L`. -/
@[simp] theorem unitFramed_toLink (L : FramedLink E n) : L.unitFramed.toLink = L.toLink := rfl

/-- The framed link `L.unitFramed` has the same curves as `L`. -/
@[simp] theorem unitFramed_toFun (L : FramedLink E n) : L.unitFramed.toFun = L.toFun := rfl

/-- The field of `L.unitFramed` is the field `v` of `L` divided by its length: `‖v‖⁻¹ • v`. -/
theorem unitFramed_framing (L : FramedLink E n) (i : Fin n) (t : ℝ) :
    L.unitFramed.framing i t = ‖L.framing i t‖⁻¹ • L.framing i t := rfl

/-- The field of `L.unitFramed` consists of unit vectors. -/
theorem norm_unitFramed_framing (L : FramedLink E n) (i : Fin n) (t : ℝ) :
    ‖L.unitFramed.framing i t‖ = 1 := by
  rw [unitFramed_framing, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 (L.framing_ne_zero i t))]

/-- The shift of `L` is the push-off of `L.unitFramed`. -/
theorem pushoff_unitFramed (L : FramedLink E n) (i : Fin n) (a : ℝ) :
    L.unitFramed.pushoff i a = L.shift i a := by
  funext t
  simp only [pushoff, shift, unitFramed_toFun, unitFramed_framing, smul_smul, div_eq_mul_inv]

/-- The shift as a sum of the curve and a multiple of the unit field. -/
theorem shift_eq (L : FramedLink E n) (i : Fin n) (a : ℝ) :
    L.shift i a = fun t => L.toFun i t + a • L.unitFramed.framing i t := by
  rw [← pushoff_unitFramed]
  rfl

/-- The shift of a component by the distance `0` is the component itself. -/
@[simp] theorem shift_zero (L : FramedLink E n) (i : Fin n) : L.shift i 0 = L.toFun i := by
  funext t
  simp [shift]

/-- Every point of the shift by `a` lies at the distance `|a|` from the point of the component
with the same parameter. -/
theorem dist_shift (L : FramedLink E n) (i : Fin n) (a t : ℝ) :
    dist (L.shift i a t) (L.toFun i t) = |a| := by
  have hne : ‖L.framing i t‖ ≠ 0 := norm_ne_zero_iff.2 (L.framing_ne_zero i t)
  rw [dist_eq_norm, shift, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_div,
    abs_norm, div_mul_cancel₀ _ hne]

/-- The shift is a smooth curve. -/
theorem contDiff_shift (L : FramedLink E n) (i : Fin n) (a : ℝ) : ContDiff ℝ ∞ (L.shift i a) := by
  rw [shift_eq]
  exact (L.toLink.contDiff i).add ((L.unitFramed.contDiff_framing i).const_smul a)

/-- The shift is smooth in the distance and the parameter jointly. -/
theorem contDiff_shift_prod (L : FramedLink E n) (i : Fin n) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => L.shift i p.1 p.2 := by
  have e : (fun p : ℝ × ℝ => L.shift i p.1 p.2) =
      fun p : ℝ × ℝ => L.toFun i p.2 + p.1 • L.unitFramed.framing i p.2 := by
    funext p
    rw [shift_eq]
  rw [e]
  exact ((L.toLink.contDiff i).comp contDiff_snd).add
    (contDiff_fst.smul ((L.unitFramed.contDiff_framing i).comp contDiff_snd))

/-- The shift is a closed curve of period `2π`. -/
theorem periodic_shift (L : FramedLink E n) (i : Fin n) (a : ℝ) :
    Function.Periodic (L.shift i a) (2 * Real.pi) := by
  intro t
  simp only [shift, L.periodic_framing i t]
  rw [show L.toFun i (t + 2 * Real.pi) = L.toFun i t from L.toLink.periodic i t]

/-- The velocity of the shift. -/
theorem deriv_shift (L : FramedLink E n) (i : Fin n) (a t : ℝ) :
    deriv (L.shift i a) t = deriv (L.toFun i) t + a • deriv (L.unitFramed.framing i) t := by
  rw [shift_eq]
  exact deriv_add_const_smul_field (L.toLink.contDiff i) (L.unitFramed.contDiff_framing i) a t

/-- The shift depends only on the direction of the field: a field multiplied by a positive
function gives the same shifts. -/
theorem shift_eq_of_framing_eq_smul {L L' : FramedLink E n} (hL : ∀ i t, L'.toFun i t = L.toFun i t)
    (φ : Fin n → ℝ → ℝ) (hφ : ∀ i t, 0 < φ i t)
    (hf : ∀ i t, L'.framing i t = φ i t • L.framing i t) (i : Fin n) (a : ℝ) :
    L'.shift i a = L.shift i a := by
  funext t
  have hne : ‖L.framing i t‖ ≠ 0 := norm_ne_zero_iff.2 (L.framing_ne_zero i t)
  have hφ' : φ i t ≠ 0 := (hφ i t).ne'
  simp only [shift, hL, hf, norm_smul, Real.norm_eq_abs, abs_of_pos (hφ i t), smul_smul]
  congr 2
  field_simp

/-- The framed link with the field of unit vectors is isotopic to the framed link itself. -/
theorem unitFramed_isotopic (L : FramedLink E n) : L.unitFramed.IsotopicB L := by
  refine isotopic_of_framing_segment _ _ (fun _ _ => rfl) ?_
  intro u hu i t c h
  have hne : ‖L.framing i t‖ ≠ 0 := norm_ne_zero_iff.2 (L.framing_ne_zero i t)
  have hpos : 0 < ‖L.framing i t‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
  set μ : ℝ := (1 - u) * ‖L.framing i t‖⁻¹ + u with hμ
  have hμpos : 0 < μ := by
    rcases eq_or_lt_of_le hu.1 with h0 | h0
    · rw [hμ, ← h0]
      simpa using hpos
    · have : 0 ≤ (1 - u) * ‖L.framing i t‖⁻¹ :=
        mul_nonneg (by linarith [hu.2]) (inv_nonneg.2 hpos.le)
      linarith
  have h1 : μ • L.framing i t = c • deriv (L.toFun i) t := by
    have h' : (1 - u) • L.unitFramed.framing i t + u • L.framing i t =
        c • deriv (L.toFun i) t := h
    rw [← h', hμ, add_smul, unitFramed_framing, smul_smul]
  refine L.not_tangent i t (μ⁻¹ * c) ?_
  rw [mul_smul, ← h1, smul_smul, inv_mul_cancel₀ hμpos.ne', one_smul]

/-- **The thin band of a framed link.**  For small `ε₀ > 0` the points `L.shift i a t` with
`|a| ≤ ε₀` are pairwise different for different components, distances, or parameters modulo
`2π`, and the curves `L.shift i a` have nowhere vanishing velocity. -/
theorem exists_pos_shift_band (L : FramedLink E n) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      (∀ (i j : Fin n) (s t a b : ℝ), |a| ≤ ε₀ → |b| ≤ ε₀ → L.shift i a s = L.shift j b t →
        i = j ∧ a = b ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) ∧
      ∀ (i : Fin n) (t a : ℝ), |a| ≤ ε₀ → deriv (L.shift i a) t ≠ 0 := by
  have hc : ∀ i, ContDiff ℝ 1 (L.toFun i) := fun i =>
    (L.toLink.contDiff i).of_le (by exact_mod_cast le_top)
  have hv : ∀ i, ContDiff ℝ 1 (L.unitFramed.framing i) := fun i =>
    (L.unitFramed.contDiff_framing i).of_le (by exact_mod_cast le_top)
  obtain ⟨ε₁, hε₁, hinj, hind⟩ := NormalBand.exists_pos_band (c := L.toFun)
    (v := L.unitFramed.framing) Real.two_pi_pos hc hv (fun i => L.toLink.periodic i)
    (fun i => L.unitFramed.periodic_framing i) (fun i j s t h => L.toLink.injective h)
    (fun i t => (LinearIndependent.pair_iff' (L.toLink.deriv_ne_zero i t)).2
      fun a h => L.unitFramed.not_tangent i t a h.symm)
  refine ⟨ε₁, hε₁, fun i j s t a b ha hb h => ?_, fun i t a ha => ?_⟩
  · rw [shift_eq, shift_eq] at h
    exact hinj i j s t a b ha hb h
  · rw [deriv_shift]
    simpa using (hind i t a ha).ne_zero 0

/-- For small `|a|` the shifts of the components of a framed link by `a` form a link. -/
theorem exists_pos_forall_exists_link_shift (L : FramedLink E n) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ a : ℝ, |a| ≤ ε₀ →
      ∃ P : Link 𝓘(ℝ, E) E n, ∀ i t, P i t = L.shift i a t := by
  obtain ⟨ε₀, hε₀, hinj, hder⟩ := L.exists_pos_shift_band
  refine ⟨ε₀, hε₀, fun a ha => ⟨Link.ofContDiff (fun i => L.shift i a)
    (fun i => L.contDiff_shift i a) (fun i => L.periodic_shift i a) (fun i t => hder i t a ha)
    (fun i j s t h => ?_), fun i t => rfl⟩⟩
  obtain ⟨hij, -, hk⟩ := hinj i j s t a a ha ha h
  exact ⟨hij, hk⟩

/-- For small `|a|` a link formed by the shifts of the components of a framed link by `a` is
isotopic to the link itself, through the shifts by the distances between `a` and `0`. -/
theorem exists_pos_forall_isotopic_of_shift (L : FramedLink E n) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ a : ℝ, |a| ≤ ε₀ → ∀ P : Link 𝓘(ℝ, E) E n,
      (∀ i t, P i t = L.shift i a t) → P.IsotopicB L.toLink := by
  obtain ⟨ε₀, hε₀, hinj, hder⟩ := L.exists_pos_shift_band
  refine ⟨ε₀, hε₀, fun a ha P hP => ?_⟩
  have hlev : ∀ u ∈ Set.Icc (0 : ℝ) 1, |(1 - u) * a| ≤ ε₀ := by
    intro u hu
    rw [abs_mul, abs_of_nonneg (by linarith [hu.2] : (0 : ℝ) ≤ 1 - u)]
    calc (1 - u) * |a| ≤ 1 * |a| := by
          exact mul_le_mul_of_nonneg_right (by linarith [hu.1]) (abs_nonneg a)
      _ ≤ ε₀ := by simpa using ha
  refine Link.isotopic_of_curveFamily P L.toLink (fun u i t => L.shift i ((1 - u) * a) t)
    (fun i => ?_) (fun u _ i => L.periodic_shift i _) (fun u hu i t => hder i t _ (hlev u hu))
    (fun u hu i j s t h => ?_) (fun i t => ?_) (fun i t => ?_)
  · have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => ((1 - p.1) * a, p.2) :=
      ((contDiff_const.sub contDiff_fst).mul contDiff_const).prodMk contDiff_snd
    exact (L.contDiff_shift_prod i).comp h1
  · obtain ⟨hij, -, hk⟩ := hinj i j s t _ _ (hlev u hu) (hlev u hu) h
    exact ⟨hij, hk⟩
  · simp [hP]
  · simp

/-- In `ℝ³` and for small `ε > 0`, the Gauss linking integral of a component of a framed link
with its shift to the distance `ε` is the same as with its push-off by `ε` along the field
itself, and the component and its shift are the two components of a link. -/
theorem exists_pos_forall_linkingIntegral_shift (K : FramedLink (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ i : Fin n,
      linkingIntegral (K.toFun i) (K.shift i ε) = linkingIntegral (K.toFun i) (K.pushoff i ε) ∧
        ∃ P : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2,
          P 0 = K.toFun i ∧ P 1 = K.shift i ε := by
  obtain ⟨ε₁, hε₁, h1⟩ := K.unitFramed_isotopic.exists_pos_forall_linkingIntegral_pushoff_eq
  obtain ⟨k, ε₂, hε₂, h2⟩ := K.unitFramed.exists_int_forall_linkingIntegral_pushoff
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε hle i => ⟨?_, ?_⟩⟩
  · have := h1 ε hε (hle.trans (min_le_left _ _)) i
    rwa [pushoff_unitFramed] at this
  · obtain ⟨-, P, hP0, hP1⟩ := h2 ε hε (hle.trans (min_le_right _ _)) i
    exact ⟨P, hP0, by rw [hP1, pushoff_unitFramed]⟩

/-- **The linking integral does not depend on the distance.**  If the shifts of a component of a
framed link in `ℝ³` by the distances between `ε₁` and `ε` do not meet the component, then the
Gauss linking integrals of the component with its shifts by `ε₁` and by `ε` agree. -/
theorem linkingIntegral_shift_eq_of_forall_ne (K : FramedLink (EuclideanSpace ℝ (Fin 3)) n)
    (i : Fin n) {ε₁ ε : ℝ} (hle : ε₁ ≤ ε)
    (hne : ∀ a ∈ Set.Icc ε₁ ε, ∀ s t, K.toFun i s ≠ K.shift i a t) :
    linkingIntegral (K.toFun i) (K.shift i ε₁) = linkingIntegral (K.toFun i) (K.shift i ε) := by
  have hσ : ∀ u : ℝ, ε₁ + Real.smoothTransition u * (ε - ε₁) ∈ Set.Icc ε₁ ε := fun u =>
    ⟨by nlinarith [Real.smoothTransition.nonneg u],
      by nlinarith [Real.smoothTransition.le_one u, Real.smoothTransition.nonneg u]⟩
  have h1 : ContDiff ℝ 2 fun p : ℝ × ℝ => K.toFun i p.2 :=
    ((K.toLink.contDiff i).comp contDiff_snd).of_le ENat.LEInfty.out
  have hlev : ContDiff ℝ ∞ fun p : ℝ × ℝ => (ε₁ + Real.smoothTransition p.1 * (ε - ε₁), p.2) :=
    (contDiff_const.add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      contDiff_const)).prodMk contDiff_snd
  have h2 : ContDiff ℝ 2 fun p : ℝ × ℝ =>
      K.shift i (ε₁ + Real.smoothTransition p.1 * (ε - ε₁)) p.2 :=
    ((K.contDiff_shift_prod i).comp hlev).of_le ENat.LEInfty.out
  have key := linkingIntegral_eq_of_contDiff_family (g₁ := fun _ s => K.toFun i s)
    (g₂ := fun u t => K.shift i (ε₁ + Real.smoothTransition u * (ε - ε₁)) t) h1 h2
    (fun _ => K.toLink.periodic i) (fun u => K.periodic_shift i _)
    (fun u s t => hne _ (hσ u) s t) 0 1
  simp only [Real.smoothTransition.zero, Real.smoothTransition.one, zero_mul, add_zero, one_mul,
    add_sub_cancel] at key
  exact key

/-- **The self-linking numbers through the shifts.**  For a framed link `K` in `ℝ³` there are
integers `k i`, the self-linking numbers, with two properties.  For small `ε > 0` the Gauss
linking integral of the component `i` with its push-off by `ε` along the field is `4π k i`.
And for every `ε > 0` such that the shifts of the component `i` by the distances in `(0, ε]` do
not meet this component, its Gauss linking integral with its shift by `ε` is `4π k i`. -/
theorem exists_int_forall_linkingIntegral_shift (K : FramedLink (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ k : Fin n → ℤ,
      (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ i : Fin n,
        linkingIntegral (K.toFun i) (K.pushoff i ε) = 4 * Real.pi * k i) ∧
      ∀ (i : Fin n) (ε : ℝ), 0 < ε →
        (∀ a ∈ Set.Ioc 0 ε, ∀ s t, K.toFun i s ≠ K.shift i a t) →
        linkingIntegral (K.toFun i) (K.shift i ε) = 4 * Real.pi * k i := by
  obtain ⟨k, ε₂, hε₂, h2⟩ := K.exists_int_forall_linkingIntegral_pushoff
  obtain ⟨ε₁, hε₁, h1⟩ := K.exists_pos_forall_linkingIntegral_shift
  refine ⟨k, ⟨ε₂, hε₂, fun ε hε hle i => (h2 ε hε hle i).1⟩, fun i ε hε hne => ?_⟩
  have hpos : 0 < min ε (min ε₁ ε₂) := lt_min hε (lt_min hε₁ hε₂)
  have hleε : min ε (min ε₁ ε₂) ≤ ε := min_le_left _ _
  rw [← K.linkingIntegral_shift_eq_of_forall_ne i hleε fun a ha s t =>
    hne a ⟨lt_of_lt_of_le hpos ha.1, ha.2⟩ s t,
    (h1 _ hpos ((min_le_right _ _).trans (min_le_left _ _)) i).1]
  exact (h2 _ hpos ((min_le_right _ _).trans (min_le_right _ _)) i).1

end FramedLink

end Knot

end
