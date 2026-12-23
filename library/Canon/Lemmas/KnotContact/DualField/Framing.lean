/-
Fields on three-space that extend a framing of a knot.
-/
import Canon.Lemmas.KnotContact.DualField.FrameExtension
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.SeifertFrame
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.SeifertNormal

/-!
# The framing that extends to three-space

The framings of a knot that come from two orthogonal fields on space, of which one is near the
tangent of the knot, have odd linking number, since the frame of a Seifert framing is the nontrivial
loop of rotations.  There are such fields for the linking number `-1`.

## Main results

* `KnotContact.IsSeifertNormal.lk_eq_of_angle`, `KnotContact.IsSeifertNormal.exists_angle_of_lk`:
  the linking number of a push-off and the turns of the field from a Seifert framing.
* `KnotContact.IsSeifertNormal.exists_fields`: the two fields on space.
-/

open Set Metric Quaternion Manifold.ClosedBall.PositiveFrames
open scoped RealInnerProductSpace ContDiff Quaternion

noncomputable section

namespace KnotContact

variable {K : SpaceKnot} {N : ℝ → Space}

/-- A field that turns `k` times from a Seifert framing pushes the knot off to a curve that has
linking number `k` with it. -/
theorem IsSeifertNormal.lk_eq_of_angle (hN : IsSeifertNormal K N) {V : ℝ → Space}
    (hV : ContDiff ℝ ∞ V) (hp : Function.Periodic V (2 * Real.pi))
    (ht : ∀ s, ∀ c : ℝ, V s ≠ c • deriv (K 0) s) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {k : ℤ}
    (hk : ∀ s, φ (s + 2 * Real.pi) = φ s + k * (2 * Real.pi))
    (h : ∀ s, 0 < ⟪V s, (torusPoint K N s (φ s)).2⟫) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₀, Knot.lk (K 0) (fun s => K 0 s + ε • V s) = k := by
  let L : Knot.FramedLink Space 1 := Knot.FramedLink.withFraming K (fun _ => V) (fun _ => hV)
    (fun _ => hp) fun i t c => by
      obtain rfl := Subsingleton.elim 0 i
      exact ht t c
  have hiso : L.IsotopicB (hN.framed.twist fun _ => k) := by
    refine (hN.framed.isotopic_turn_of_inner_pos L (fun _ _ => rfl) (φ := fun _ => φ)
      (fun _ => hφ) (fun _ => ⟨k, hk⟩) fun i s => ?_).trans
        (hN.framed.isotopic_turn_turn _ _ _ _ (fun _ => k) (fun _ => hk) fun i t => by ring)
    obtain rfl := Subsingleton.elim 0 i
    have h1 : hN.framed.turnedField (fun _ => φ) 0 s = (torusPoint K N s (φ s)).2 := by
      refine (congrArg (fun v => Knot.normalRot (deriv (K 0) s) v _)
        (Knot.normalPart_of_inner_eq_zero (hN.inner_deriv s))).trans ?_
      rw [Knot.normalRot, torusPoint, cross_unitTangent]
    exact (h s).trans_eq (congrArg (fun v => ⟪V s, v⟫) h1).symm
  obtain ⟨ε₁, hε₁, h1⟩ := hiso.exists_pos_forall_linkingIntegral_pushoff_eq
  obtain ⟨ε₂, hε₂, h2⟩ := hN.framed.exists_pos_forall_linkingIntegral_pushoff_twist fun _ => k
  obtain ⟨ε₃, hε₃, h3⟩ := hN.exists_linkingIntegral_eq_zero
  refine ⟨min ε₁ (min ε₂ ε₃), lt_min hε₁ (lt_min hε₂ hε₃), fun ε hε =>
    lk_eq_of_linkingIntegral_eq ?_⟩
  have hle := hε.2.le
  refine (h1 ε hε.1 (hle.trans (min_le_left _ _)) 0).trans
    ((h2 ε hε.1 (hle.trans ((min_le_right _ _).trans (min_le_left _ _))) 0).trans ?_)
  have h4 := h3 ε hε.1 (hle.trans ((min_le_right _ _).trans (min_le_right _ _)))
  exact (congrArg (· + 4 * Real.pi * (k : ℝ)) h4).trans (zero_add _)

/-- The angle from a Seifert framing of a field that pushes the knot off to a curve that has linking
number `k` with it. -/
theorem IsSeifertNormal.exists_angle_of_lk (hN : IsSeifertNormal K N) {V : ℝ → Space}
    (hV : ContDiff ℝ ∞ V) (hp : Function.Periodic V (2 * Real.pi))
    (ht : ∀ s, ∀ c : ℝ, V s ≠ c • deriv (K 0) s) {k : ℤ}
    (hlk : ∃ ε₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₀, Knot.lk (K 0) (fun s => K 0 s + ε • V s) = k) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ s, φ (s + 2 * Real.pi) = φ s + k * (2 * Real.pi)) ∧
      ∀ s, ∃ r > 0, ⟪V s, N s⟫ = r * Real.cos (φ s) ∧
        ⟪V s, cross (unitTangent K s) (N s)⟫ = r * Real.sin (φ s) := by
  have hd : ContDiff ℝ ∞ (deriv (K 0)) := hN.framed.contDiff_deriv_toFun 0
  have hdp : Function.Periodic (deriv (K 0)) (2 * Real.pi) := hN.framed.periodic_deriv_toFun 0
  have hsum : ∀ s, 0 < ⟪V s, N s⟫ ^ 2 + ⟪V s, Knot.normalQuarter (deriv (K 0) s) (N s)⟫ ^ 2 :=
    fun s => by
      have key := inner_cross_sq (unitTangent K s) (V s) (N s)
      obtain ⟨pp, ee, pe⟩ := (isUnitPair_unitTangent hN s).inner_self
      have h1 : ⟪V s - ⟪V s, unitTangent K s⟫ • unitTangent K s,
          V s - ⟪V s, unitTangent K s⟫ • unitTangent K s⟫ =
            ⟪V s, V s⟫ - ⟪V s, unitTangent K s⟫ ^ 2 := by
        simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, pp,
          real_inner_comm (V s) (unitTangent K s)]
        ring
      have h2 : 0 < ⟪V s - ⟪V s, unitTangent K s⟫ • unitTangent K s,
          V s - ⟪V s, unitTangent K s⟫ • unitTangent K s⟫ := real_inner_self_pos.2 fun h => by
        refine ht s (⟪V s, unitTangent K s⟫ * ‖deriv (K 0) s‖⁻¹) ?_
        rw [← smul_smul]
        exact sub_eq_zero.1 h
      rw [pp, ee, pe, cross_unitTangent] at key
      linarith
  obtain ⟨φ, n, hφ, hφp, hpol⟩ := Knot.Link.AngularForm.exists_polar_angle
    (hV.inner ℝ hN.contDiff)
    (hV.inner ℝ (Knot.contDiff_normalQuarter hd hN.contDiff (K.deriv_ne_zero 0)))
    (fun s => by simp only [hN.periodic s, hp s])
    (fun s => by simp only [hN.periodic s, hp s, hdp s]) hsum
  have hr : ∀ s, ∃ r > 0, ⟪V s, N s⟫ = r * Real.cos (φ s) ∧
      ⟪V s, cross (unitTangent K s) (N s)⟫ = r * Real.sin (φ s) := fun s =>
    ⟨_, Real.sqrt_pos.2 (hsum s), (hpol s).1, by rw [cross_unitTangent]; exact (hpol s).2⟩
  obtain ⟨ε₁, hε₁, h1⟩ := hN.lk_eq_of_angle hV hp ht hφ hφp fun s => by
    obtain ⟨r, hr0, h1, h2⟩ := hr s
    rw [torusPoint, inner_add_right, real_inner_smul_right, real_inner_smul_right, h1, h2]
    nlinarith [Real.sin_sq_add_cos_sq (φ s)]
  obtain ⟨ε₂, hε₂, h2⟩ := hlk
  have h3 : 0 < min ε₁ ε₂ / 2 := half_pos (lt_min hε₁ hε₂)
  have h4 : min ε₁ ε₂ / 2 < min ε₁ ε₂ := half_lt_self (lt_min hε₁ hε₂)
  have h5 : (n : ℤ) = k := (h1 _ ⟨h3, h4.trans_le (min_le_left _ _)⟩).symm.trans
    (h2 _ ⟨h3, h4.trans_le (min_le_right _ _)⟩)
  exact ⟨φ, hφ, fun s => by rw [hφp, h5], hr⟩

/-- **Two orthogonal fields on space**: the one is near the tangent on the knot, the other near the
normal field that turns once backwards from a Seifert framing. -/
theorem IsSeifertNormal.exists_fields (hN : IsSeifertNormal K N) {δ : ℝ} (hδ : 0 < δ) :
    ∃ v w : Space → Space, ContDiff ℝ ∞ v ∧ ContDiff ℝ ∞ w ∧
      (∀ q, ‖v q‖ = 1 ∧ ‖w q‖ = 1 ∧ ⟪v q, w q⟫ = 0) ∧
      ∀ s, ‖v (K 0 s) - (torusPoint K N s (-s)).2‖ < δ ∧ ‖w (K 0 s) - unitTangent K s‖ < δ := by
  obtain ⟨R, hR⟩ := hN.exists_isTorusFrame
  obtain ⟨v, w, hv, hw, hvw, h⟩ := KnotContact.exists_fields K (R := fun s => R (s, -s))
    (hR.continuous.comp (by fun_prop)) (fun s => by
      have h1 := hR.add_right (s, -(s + 2 * Real.pi))
      have h2 := hR.add_left (s, -(s + 2 * Real.pi))
      simp only [neg_add_rev, neg_add_cancel_comm] at h1 h2 ⊢
      rw [h2, h1]) hδ
  have him : ∀ x, imVector (imQuat x) = x := fun x => by
    ext i
    fin_cases i <;> simp [imVector, imQuat]
  refine ⟨v, w, hv, hw, hvw, fun s => ?_⟩
  have h1 := h s
  rwa [hR.adPair_eq, him, him] at h1

end KnotContact
