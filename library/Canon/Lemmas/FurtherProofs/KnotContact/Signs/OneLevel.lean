/-
Problems that are near a problem with punctures off these, and near operators with one end there.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.AffineTargets
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Framings
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.BlockOrder
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.Coefficients
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.EndBounds
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.FamilyBounds
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.NearStars
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.Pieces
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.StarCalculus
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.StarFraming

/-!
# One level of a building

Coefficients on the half plane that are near a problem with punctures off these are cut about the
punctures, where they are near the operators with one end there.  So they are a star, whose pieces
are the problems that are cut out, and they have the product of the signs.

## Main definitions

* `KnotContact.EndProblem.assembled`: unknowns and equations followed by those of pieces.
* `KnotContact.DiscProblem.IsUnfolded`: coefficients with the pieces about the punctures.

## Main results

* `KnotContact.DiscProblem.exists_hasSign_assembled`: the sign.
-/

open Set
open scoped ContDiff

noncomputable section

namespace KnotContact

open ScaledHalfPlane (scale)

/-- The problem with the coefficients `T`, whose added unknowns have the images `φ` and whose
equations are `Q`, followed by those of the problems `Z i` in the coordinates
`(z - y i) / lam i`. -/
def EndProblem.assembled {u n a : ℕ} (φ : Fin u → ℂ → Vec) (Q : Fin n → (ℂ → Vec) → ℝ)
    (Z : Fin a → EndProblem) (y lam : Fin a → ℝ)
    (T : Coefficients ((Fin 3 → ℝ) →L[ℝ] Vec) (Vec →L[ℝ] Vec)) : EndProblem where
  frame := T.1
  potential := T.2
  unknowns := u + ∑ i, (Z i).unknowns
  image := Fin.append φ fun j z => let x := finSigmaFinEquiv.symm j
    (lam x.1)⁻¹ • (Z x.1).image x.2 ((z - y x.1) / lam x.1)
  equations := n + ∑ i, (Z i).equations
  form := Fin.append Q fun j ξ => let x := finSigmaFinEquiv.symm j
    (Z x.1).form x.2 fun ζ => ξ (y x.1 + lam x.1 * ζ)

namespace EndProblem

variable {u n a : ℕ} {φ : Fin u → ℂ → Vec} {Q : Fin n → (ℂ → Vec) → ℝ} {Z : Fin a → EndProblem}
  {y lam : Fin a → ℝ} {T : Coefficients ((Fin 3 → ℝ) →L[ℝ] Vec) (Vec →L[ℝ] Vec)}

theorem assembled_image_left (j : Fin u) :
    (assembled φ Q Z y lam T).image (Fin.castAdd (∑ i, (Z i).unknowns) j) = φ j := by
  dsimp only [assembled]
  exact Fin.append_left _ _ _

theorem assembled_image_right (i : Fin a) (k : Fin (Z i).unknowns) (z : ℂ) :
    (assembled φ Q Z y lam T).image (Fin.natAdd u (finSigmaFinEquiv ⟨i, k⟩)) z =
      (lam i)⁻¹ • (Z i).image k ((z - y i) / lam i) := by
  dsimp only [assembled]
  rw [Fin.append_right]
  exact congrArg (fun x : Σ i, Fin (Z i).unknowns =>
    (lam x.1)⁻¹ • (Z x.1).image x.2 ((z - y x.1) / lam x.1)) (Equiv.symm_apply_apply _ _)

/-- The images of the added unknowns are admitted right-hand sides. -/
theorem assembled_image_mem (hφ : ∀ j, φ j ∈ discTargets (Fin.elim0 : Fin 0 → ℝ))
    (hZ : ∀ i k, (Z i).image k ∈ discTargets (Fin.elim0 : Fin 0 → ℝ)) (hlam : ∀ i, 0 < lam i)
    (j : Fin (assembled φ Q Z y lam T).unknowns) :
    (assembled φ Q Z y lam T).image j ∈ discTargets (Fin.elim0 : Fin 0 → ℝ) := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · rw [assembled_image_left]
    exact hφ j
  · obtain ⟨⟨i, k⟩, rfl⟩ := finSigmaFinEquiv.surjective j
    have h1 (z : ℂ) : (z - y i) / lam i = (-(lam i)⁻¹ * y i : ℝ) + ((lam i)⁻¹ : ℝ) * z := by
      push_cast
      ring
    have h2 : (assembled φ Q Z y lam T).image (Fin.natAdd u (finSigmaFinEquiv ⟨i, k⟩)) =
        (lam i)⁻¹ • fun z => (Z i).image k ((-(lam i)⁻¹ * y i : ℝ) + ((lam i)⁻¹ : ℝ) * z) :=
      funext fun z => (assembled_image_right i k z).trans (by rw [h1]; rfl)
    rw [h2]
    exact (discTargetSpace _).smul_mem _ (affine_mem_discTargets (hZ i k) (inv_pos.2 (hlam i)) _)

theorem assembled_form_left (j : Fin n) :
    (assembled φ Q Z y lam T).form (Fin.castAdd (∑ i, (Z i).equations) j) = Q j := by
  dsimp only [assembled]
  exact Fin.append_left _ _ _

theorem assembled_form_right (i : Fin a) (k : Fin (Z i).equations) (ξ : ℂ → Vec) :
    (assembled φ Q Z y lam T).form (Fin.natAdd n (finSigmaFinEquiv ⟨i, k⟩)) ξ =
      (Z i).form k fun ζ => ξ (y i + lam i * ζ) := by
  dsimp only [assembled]
  rw [Fin.append_right]
  exact congrArg (fun x : Σ i, Fin (Z i).equations =>
    (Z x.1).form x.2 fun ζ => ξ (y x.1 + lam x.1 * ζ)) (Equiv.symm_apply_apply _ _)

end EndProblem

namespace DiscProblem

/-- Farther than `t` from the punctures the coefficients `T` are within `η` of those of `P`, and
about the puncture `i`, seen in the coordinate `(z - y i) / lam i`, they are within `η` of those of
`C i` up to the distance `2 * κ`; the problem `Z i` has these coefficients, continued by those of
`C i`. -/
structure IsUnfolded (P : DiscProblem) (X : Finset ℂ) (C : Fin P.arity → EndOperator)
    (Z : Fin P.arity → EndProblem) (y lam : Fin P.arity → ℝ) (κ t η : ℝ)
    (T : Coefficients ((Fin 3 → ℝ) →L[ℝ] Vec) (Vec →L[ℝ] Vec)) : Prop where
  lam_pos : ∀ i, 0 < lam i
  lam_le : ∀ i, lam i ≤ t
  abs_sub_le : ∀ i, |y i - P.puncture i| ≤ t
  near : IsNearBy (scale X) {z | z ∉ X ∧ ∀ i, t ≤ ‖z - P.puncture i‖} η (P.frame, P.potential) T
  near_end : ∀ i, IsNearBy (‖·‖) {ζ | t ≤ lam i * ‖ζ‖ ∧ lam i * ‖ζ‖ ≤ 2 * κ} η
    ((C i).frame, (C i).potential) (T.zoom (y i) (lam i))
  eq_cut : ∀ i, ((Z i).frame, (Z i).potential) =
    Coefficients.cut (κ / lam i) (T.zoom (y i) (lam i)) ((C i).frame, (C i).potential)

variable {P : DiscProblem} {k : ℤ} {top : EndOperator} {C : Fin P.arity → EndOperator}
  {r : Fin P.arity → Vec} {n : ℕ} {Q : Fin n → (ℂ → Vec) → ℝ} {X : Finset ℂ}

/-- The coefficients are those of a star. -/
private theorem exists_isStar (hC : ∀ i, ContDiff ℝ ∞ (C i).frame) (Λ : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ η' > 0, ∀ κ ∈ Ioc (0 : ℝ) 1, ∃ t > 0, ∀ (Z : Fin P.arity → EndProblem)
      (y lam : Fin P.arity → ℝ) (φ : Fin P.unknowns → ℂ → Vec)
      (T : Coefficients ((Fin 3 → ℝ) →L[ℝ] Vec) (Vec →L[ℝ] Vec)),
      ContDiff ℝ ∞ T.1 → P.IsUnfolded X C Z y lam κ t η' T →
      (∀ j z, ‖φ j z - P.image j z‖ ≤ η' ∧ (P.image j =ᶠ[nhds z] 0 → φ j z = 0)) →
        P.IsStar X Q Z y lam (fun _ => Real.exp (-Λ) * κ / 2) Λ η (.assembled φ Q Z y lam T)
            (blockOrder _ _) (blockOrder _ _) ∧
          ∀ i, IsClose {-Complex.I} {ζ | Real.exp (-Λ) * (Real.exp (-Λ) * κ / 2) ≤ lam i * ‖ζ‖} η
            (C i).frame (Z i).frame (C i).potential (Z i).potential := by
  obtain ⟨K, hK, hcut⟩ := exists_isNearBy_cut
  refine ⟨η / (2 * K), by positivity, fun κ hκ => ?_⟩
  set c := Real.exp (-Λ) with hc
  have hc0 : 0 < c := Real.exp_pos _
  have hΛ : Real.exp Λ = c⁻¹ := by rw [hc, Real.exp_neg, inv_inv]
  have hη' : η / (2 * K) ≤ η := div_le_self hη.le (by linarith)
  refine ⟨min (c ^ 2 * κ / 4) (κ / 2), by have := hκ.1; positivity, fun Z y lam φ T hT h hφ => ?_⟩
  have ht1 : min (c ^ 2 * κ / 4) (κ / 2) ≤ c ^ 2 * κ / 4 := min_le_left _ _
  have ht2 : min (c ^ 2 * κ / 4) (κ / 2) ≤ κ / 2 := min_le_right _ _
  generalize min (c ^ 2 * κ / 4) (κ / 2) = t at ht1 ht2 h
  have hκ0 := hκ.1
  refine ⟨⟨h.lam_pos, fun i => ?_, fun i => ?_, ?_, fun i s hs => ?_, fun i z hz hz' => ?_, ?_, ?_,
    ?_, ?_, ?_⟩, fun i => ?_⟩
  · rw [hΛ, inv_mul_le_iff₀ hc0]
    nlinarith [h.lam_le i, h.abs_sub_le i]
  · rw [hΛ, mul_div_assoc, inv_mul_cancel_left₀ hc0.ne']
    linarith [hκ.2]
  · refine isClose_iff.2 (h.near.mono (fun z hz => ⟨hz.2, fun i => ?_⟩) le_rfl (by positivity)
      (by rwa [one_mul]) fun z _ => (one_mul _).ge)
    have : c * (c * κ / 2) < ‖z - P.puncture i‖ := hz.1 i
    nlinarith
  · have e : (Z i).frame = _ := congrArg Prod.fst (h.eq_cut i)
    have hl := h.lam_pos i
    rw [e, Coefficients.cut_fst_of_le (div_pos hκ0 hl)]
    · change T.1 s = T.1 (y i + lam i * ((s - y i) / lam i))
      rw [mul_div_cancel₀ _ hl.ne', add_sub_cancel]
    · rw [abs_div, abs_of_pos hl]
      refine div_le_div_of_nonneg_right ?_ hl.le
      rw [hΛ, mul_div_assoc, inv_mul_cancel_left₀ hc0.ne'] at hs
      have := h.abs_sub_le i
      rw [abs_sub_comm] at this
      linarith [abs_sub_le s (P.puncture i) (y i)]
  · have e : (Z i).potential = _ := congrArg Prod.snd (h.eq_cut i)
    have hl := h.lam_pos i
    have hl' : (lam i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hl.ne'
    rw [e, Coefficients.cut_snd_of_le (div_pos hκ0 hl)]
    · change T.2 z = (lam i)⁻¹ • lam i • T.2 (y i + lam i * ((z - y i) / lam i))
      rw [mul_div_cancel₀ _ hl', add_sub_cancel, inv_smul_smul₀ hl.ne']
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hl.le]
      refine div_le_div_of_nonneg_right ?_ hl.le
      rw [hΛ, mul_div_assoc, inv_mul_cancel_left₀ hc0.ne'] at hz'
      have := h.abs_sub_le i
      rw [abs_sub_comm, ← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub] at this
      linarith [norm_sub_le_norm_sub_add_norm_sub z (P.puncture i : ℂ) (y i)]
  · intro j z
    have e := congrFun (EndProblem.assembled_image_left (φ := φ) (Q := Q) (Z := Z) (y := y)
      (lam := lam) (T := T) j) z
    exact (congrArg (fun v => ‖v - P.image j z‖) e).trans_le ((hφ j z).1.trans hη')
  · intro j z hz
    exact (congrFun (EndProblem.assembled_image_left (φ := φ) (Q := Q) (Z := Z) (y := y)
      (lam := lam) (T := T) j) z).trans ((hφ j z).2 hz)
  · exact fun i k z => EndProblem.assembled_image_right (φ := φ) (Q := Q) (Z := Z) (y := y)
      (lam := lam) (T := T) i k z
  · exact fun i ξ => congrFun (EndProblem.assembled_form_left (φ := φ) (Q := Q) (Z := Z) (y := y)
      (lam := lam) (T := T) i) ξ
  · exact fun i k ξ => EndProblem.assembled_form_right (φ := φ) (Q := Q) (Z := Z) (y := y)
      (lam := lam) (T := T) i k ξ
  · have hl := h.lam_pos i
    have h1 := hcut (d := (‖·‖))
      (O := {ζ | c * (c * κ / 2) ≤ lam i * ‖ζ‖} \ ({-Complex.I} : Finset ℂ))
      (G := ((C i).frame, (C i).potential)) (T := T.zoom (y i) (lam i))
      (T' := ((C i).frame, (C i).potential)) (η := η / (2 * K)) (div_pos hκ0 hl) (by positivity)
      (fun z _ => ⟨norm_nonneg z, fun hz => hz.trans (by
        have := div_pos hκ0 hl
        linarith)⟩)
      (fun s _ _ _ => ⟨?_, ((hC i).differentiable (by simp)).differentiableAt⟩)
      ((h.near_end i).mono (fun ζ hζ => ⟨?_, ?_⟩) le_rfl (by positivity) (one_mul _).le
        fun ζ _ => (one_mul _).ge)
      (.refl (by positivity))
    · rw [← h.eq_cut i] at h1
      refine isClose_iff.2 (h1.mono subset_rfl one_le_two (by positivity) (by
        field_simp
        exact le_rfl) fun ζ hζ => ?_)
      have h2 : c * (c * κ / 2) ≤ lam i * ‖ζ‖ := hζ.1
      have h3 := h.lam_le i
      have h4 : 1 ≤ ‖ζ‖ := le_of_mul_le_mul_left (by nlinarith) hl
      rw [scale_singleton]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_neg, Complex.norm_I]
      linarith
    · exact ((hT.differentiable (by simp)).comp
        ((differentiable_id.const_mul (lam i)).const_add (y i))).differentiableAt
    · have h2 : c * (c * κ / 2) ≤ lam i * ‖ζ‖ := hζ.1.1
      nlinarith
    · have h2 : ‖ζ‖ ≤ 2 * (κ / lam i) := hζ.2
      rwa [← mul_div_assoc, le_div_iff₀' hl] at h2

theorem IsUnfolded.mono {Z : Fin P.arity → EndProblem} {y lam : Fin P.arity → ℝ} {κ t t' η η' : ℝ}
    {T : Coefficients ((Fin 3 → ℝ) →L[ℝ] Vec) (Vec →L[ℝ] Vec)}
    (h : P.IsUnfolded X C Z y lam κ t η T) (ht : t ≤ t') (hη0 : 0 ≤ η) (hη : η ≤ η') :
    P.IsUnfolded X C Z y lam κ t' η' T where
  lam_pos := h.lam_pos
  lam_le i := (h.lam_le i).trans ht
  abs_sub_le i := (h.abs_sub_le i).trans ht
  near := h.near.mono (fun _ hz => ⟨hz.1, fun i => ht.trans (hz.2 i)⟩) le_rfl hη0 (by rwa [one_mul])
    fun _ _ => (one_mul _).ge
  near_end i := (h.near_end i).mono (fun _ hz => ⟨ht.trans hz.1, hz.2⟩) le_rfl hη0
    (by rwa [one_mul]) fun _ _ => (one_mul _).ge
  eq_cut := h.eq_cut

/-- The boundary condition is totally real, if those of the pieces are. -/
theorem exists_totallyReal_of_isUnfolded (htop : top.IsCap P.radial) (hC : ∀ i, (C i).IsCap (r i))
    (hends : P.HasEnds top C) (hX : P.IsMarkedBy X) :
    ∃ η > 0, ∀ κ ∈ Ioc (0 : ℝ) 1, ∃ t > 0, ∀ (Z : Fin P.arity → EndProblem)
      (y lam : Fin P.arity → ℝ) (T : Coefficients ((Fin 3 → ℝ) →L[ℝ] Vec) (Vec →L[ℝ] Vec)),
      ContDiff ℝ ∞ T.1 → P.IsUnfolded X C Z y lam κ t η T →
      (∀ i s, LinearIndependent ℂ fun j => (Z i).frame s (Pi.single j 1)) →
        ∀ s, LinearIndependent ℂ fun j => T.1 s (Pi.single j 1) := by
  have hover {E : EndOperator} {r : Vec} (h : E.IsCap r) : E.toProblem.IsOver E :=
    ⟨h.isFramed.1, h.isFramed.2.1, h.isFramed.2.2.1, 0, fun _ _ => rfl, fun _ _ _ => rfl⟩
  obtain ⟨A, hA⟩ := hends.exists_isTameFrame hX ⟨_, hover htop⟩ fun i => ⟨_, hover (hC i)⟩
  have hη : 0 < (4 * |A| + 1)⁻¹ := by positivity
  obtain ⟨η, hη, h⟩ := exists_isStar (P := P) (Q := (Fin.elim0 : Fin 0 → (ℂ → Vec) → ℝ)) (X := X)
    (fun i => (hC i).isFramed.1) 0 hη
  refine ⟨η, hη, fun κ hκ => ?_⟩
  obtain ⟨t, ht, h⟩ := h κ hκ
  refine ⟨t, ht, fun Z y lam T hT hZ hr s => ?_⟩
  refine (h Z y lam P.image T hT hZ fun j z => ?_).1.totallyReal hX hA ?_ le_rfl hr s
  · rw [sub_self, norm_zero]
    exact ⟨hη.le, fun h => h.self_of_nhds⟩
  · rw [← div_eq_mul_inv, div_lt_one (by positivity)]
    linarith [le_abs_self A]

/-- **The sign of one level** is the product of the sign of the problem and of those of the
pieces. -/
theorem exists_hasSign_assembled {σ : ℤˣ} (hP : P.HasIndex k) (htop : top.IsCap P.radial)
    (hC : ∀ i, (C i).IsCap (r i)) (hends : P.HasEnds top C) (hQ : P.IsFramedBy Q)
    (h : P.HasSign top C Q σ) (hX : P.IsMarkedBy X) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₀, ∀ (N : ℕ) (A M : ℝ), ∃ (N' : ℕ) (A' M' η : ℝ), 0 < η ∧
      ∀ κ ∈ Ioc (0 : ℝ) 1, ∃ t > 0, ∀ (Z : Fin P.arity → EndProblem) (τ : Fin P.arity → ℤˣ)
        (y lam : Fin P.arity → ℝ) (φ : Fin P.unknowns → ℂ → Vec)
        (T : Coefficients ((Fin 3 → ℝ) →L[ℝ] Vec) (Vec →L[ℝ] Vec)),
        (∀ i, (Z i).IsComparable (C i) (r i) ∧ Even (Z i).unknowns ∧
          (Z i).HasSign (C i) (r i) (τ i) ∧ (Z i).IsPiece N A M δ) →
        P.IsUnfolded X C Z y lam κ t η T →
        (∀ j z, ‖φ j z - P.image j z‖ ≤ η ∧ (P.image j =ᶠ[nhds z] 0 → φ j z = 0)) →
        let D := EndProblem.assembled φ Q Z y lam T
        D.IsOver top → (∀ j, D.image j ∈ discTargets (Fin.elim0 : Fin 0 → ℝ)) →
          D.IsComparable top P.radial ∧ D.HasSign top P.radial (σ * ∏ i, τ i) ∧
            D.IsPiece N' A' M' δ := by
  obtain ⟨δ₁, hδ₁, h1⟩ := exists_isPiece_of_isStar hP hends hQ hX
  obtain ⟨δ₂, hδ₂, h2⟩ := h.of_isStar hP htop hC hends hQ hX
  obtain ⟨δ₃, hδ₃, h3⟩ := htop.exists_isFramed_iff
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), fun δ hδ N A M => ?_⟩
  obtain ⟨hδ0, hδ⟩ := hδ
  rw [lt_min_iff, lt_min_iff] at hδ
  obtain ⟨Λ₁, η₁, N', A', M', hη₁, h1⟩ := h1 δ ⟨hδ0, hδ.1⟩ N A M
  obtain ⟨Λ₂, η₂, hη₂, h2⟩ := h2 δ ⟨hδ0, hδ.2.1⟩ N A M
  have hC' i : ContDiff ℝ ∞ (C i).frame := (hC i).isFramed.1
  obtain ⟨ε₁, hε₁, s1⟩ := exists_isStar (P := P) (Q := Q) (X := X) hC' Λ₁ hη₁
  obtain ⟨ε₂, hε₂, s2⟩ := exists_isStar (P := P) (Q := Q) (X := X) hC' Λ₂ hη₂
  refine ⟨N', A', M', min ε₁ ε₂, lt_min hε₁ hε₂, fun κ hκ => ?_⟩
  obtain ⟨t₁, ht₁, s1⟩ := s1 κ hκ
  obtain ⟨t₂, ht₂, s2⟩ := s2 κ hκ
  refine ⟨min t₁ t₂, lt_min ht₁ ht₂, fun Z τ y lam φ T hZ hT hφ => ?_⟩
  intro D hD hD'
  have hε0 := (lt_min hε₁ hε₂).le
  obtain ⟨s1, -⟩ := s1 Z y lam φ T hD.contDiff_frame
    (hT.mono (min_le_left _ _) hε0 (min_le_left _ _))
    fun j z => ⟨(hφ j z).1.trans (min_le_left _ _), (hφ j z).2⟩
  obtain ⟨s2, s3⟩ := s2 Z y lam φ T hD.contDiff_frame
    (hT.mono (min_le_right _ _) hε0 (min_le_right _ _))
    fun j z => ⟨(hφ j z).1.trans (min_le_right _ _), (hφ j z).2⟩
  have hpiece := h1 Z y lam _ D _ _ (fun i => ⟨(hZ i).1.isOver, (hZ i).2.2.2⟩) hD hD' s1
  have hsign := h2 Z τ y lam _ D _ _
    (fun i => ⟨(hZ i).1, (hZ i).2.1, (hZ i).2.2.1, (hZ i).2.2.2, s3 i⟩) hD hD' s2
  obtain ⟨-, -, -, f, -, -, -, -, -, -, hfar, hf, hform, -⟩ := id hpiece
  have hfr := (h3 δ ⟨hδ0, hδ.2.2⟩ D hD hD' ⟨A', hfar⟩ fun i => by
    rw [funext (hform i)]
    exact sum_mem_discForms fun z hz => puncturedHalf_elim0 ▸ (hf i z hz).1).2 ⟨N', A', M', hpiece⟩
  exact ⟨⟨hD, hfr, hsign.1, A', hfar⟩, hsign, hpiece⟩

end DiscProblem

end KnotContact

end
