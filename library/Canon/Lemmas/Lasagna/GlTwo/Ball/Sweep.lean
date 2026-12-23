/-
The time dependent similarity of a moving ball.
-/
import Canon.Lemmas.Lasagna.GlTwo.Ball.Base

/-!
# Normalising a moving ball

A ball that moves with the time and rests near both ends is carried to the unit ball by similarities
that depend on the time.  A cobordism has a carried one, and the isomorphisms of the similarities
at the two ends commute with the two maps.

## Main definitions and results

* `Lasagna.GlTwo.normalizeBall`: the map of space-time;
* `SphereTheory.exists_carried_normalize`: the carried cobordism and the square.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Lasagna.GlTwo

/-- The similarities that carry a moving ball to the unit ball, as a map of space-time. -/
def normalizeBall (o : ℝ → R3) (ρ : ℝ → ℝ) (p : R3 × ℝ) : R3 × ℝ :=
  ((ρ p.2)⁻¹ • (p.1 - o p.2), p.2)

/-- A clock that rests near both ends and runs with the time away from two given rest zones. -/
theorem exists_rested_clock {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ → ℝ, ContDiff ℝ ∞ c ∧ c 0 = 0 ∧ c 1 = 1 ∧ (∀ t, c t ∈ Icc (0 : ℝ) 1) ∧
      (∃ δ > 0, (∀ t < δ, c t = c 0) ∧ ∀ t > 1 - δ, c t = c 1) ∧
      ∀ t, c t = t ∨ (t < ε ∧ c t < ε) ∨ (1 - ε < t ∧ 1 - ε < c t) := by
  set δ := min ε (1 / 4)
  have hδ : 0 < δ := lt_min hε (by norm_num)
  have hδε : δ ≤ ε := min_le_left _ _
  have hδq : δ ≤ 1 / 4 := min_le_right _ _
  set φ : ℝ → ℝ := fun t => Real.smoothTransition (4 / δ * t - 1)
  set ψ : ℝ → ℝ := fun t => Real.smoothTransition (4 / δ * (t - 1) + 2)
  have hd4 : 0 < 4 / δ := by positivity
  have hdd : 4 / δ * δ = 4 := div_mul_cancel₀ _ hδ.ne'
  have φ0 : ∀ t ≤ δ / 4, φ t = 0 := fun t h =>
    Real.smoothTransition.zero_of_nonpos (by nlinarith [mul_le_mul_of_nonneg_left h hd4.le])
  have φ1 : ∀ t, δ / 2 ≤ t → φ t = 1 := fun t h =>
    Real.smoothTransition.one_of_one_le (by nlinarith [mul_le_mul_of_nonneg_left h hd4.le])
  have ψ0 : ∀ t ≤ 1 - δ / 2, ψ t = 0 := fun t h =>
    Real.smoothTransition.zero_of_nonpos (by nlinarith [mul_le_mul_of_nonneg_left h hd4.le])
  have ψ1 : ∀ t, 1 - δ / 4 ≤ t → ψ t = 1 := fun t h =>
    Real.smoothTransition.one_of_one_le (by nlinarith [mul_le_mul_of_nonneg_left h hd4.le])
  have hφ : ∀ t, φ t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hψ : ∀ t, ψ t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  set c : ℝ → ℝ := fun t => φ t * ((1 - ψ t) * t + ψ t)
  have hc : ContDiff ℝ ∞ c :=
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
      (((contDiff_const.sub (Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul (contDiff_id.sub contDiff_const)).add contDiff_const))).mul
          contDiff_id).add (Real.smoothTransition.contDiff.comp
            ((contDiff_const.mul (contDiff_id.sub contDiff_const)).add contDiff_const)))
  have hlow : ∀ t < δ, c t = φ t * t := fun t h => by
    simp only [c, ψ0 t (by linarith)]
    ring
  have hhigh : ∀ t > 1 - δ, c t = t + ψ t * (1 - t) := fun t h => by
    simp only [c, φ1 t (by linarith)]
    ring
  have hmem : ∀ t, c t ∈ Icc (0 : ℝ) 1 := fun t => by
    rcases lt_or_ge t 0 with h | h
    · simp [c, φ0 t (by linarith)]
    rcases lt_or_ge 1 t with h1 | h1
    · simp [c, φ1 t (by linarith), ψ1 t (by linarith)]
    obtain ⟨a, a'⟩ := hψ t
    have hin : (1 - ψ t) * t + ψ t ∈ Icc (0 : ℝ) 1 := by constructor <;> nlinarith
    exact ⟨mul_nonneg (hφ t).1 hin.1, mul_le_one₀ (hφ t).2 hin.1 hin.2⟩
  have c0 : c 0 = 0 := by simp [hlow 0 hδ]
  have c1 : c 1 = 1 := by simp [hhigh 1 (by linarith)]
  refine ⟨c, hc, c0, c1, hmem, ⟨δ / 4, by positivity, fun t h => ?_, fun t h => ?_⟩, fun t => ?_⟩
  · rw [c0, hlow t (by linarith), φ0 t h.le, zero_mul]
  · rw [c1, hhigh t (by linarith), ψ1 t h.le]
    ring
  rcases lt_or_ge t δ with h | h
  · refine Or.inr (Or.inl ⟨h.trans_le hδε, ?_⟩)
    rw [hlow t h]
    rcases lt_or_ge t 0 with h0 | h0
    · rw [φ0 t (by linarith), zero_mul]
      exact hε
    · exact lt_of_le_of_lt (mul_le_of_le_one_left h0 (hφ t).2) (h.trans_le hδε)
  rcases lt_or_ge (1 - δ) t with h1 | h1
  · refine Or.inr (Or.inr ⟨by linarith, lt_of_lt_of_le (show 1 - ε < min t 1 from
      lt_min (by linarith) (by linarith)) ?_⟩)
    rcases lt_or_ge 1 t with h2 | h2
    · rw [min_eq_right h2.le, hhigh t h1, ψ1 t (by linarith)]
      linarith
    · rw [min_eq_left h2, hhigh t h1]
      exact le_add_of_nonneg_right (mul_nonneg (hψ t).1 (by linarith))
  exact Or.inl (by simp only [c, φ1 t (by linarith), ψ0 t (by linarith)]; ring)

variable {o : ℝ → R3} {ρ : ℝ → ℝ}

/-- The motion of space from the identity that later normalises the ball at the shifted time. -/
def ballMotion (ho : ContDiff ℝ ∞ o) (hρ : ContDiff ℝ ∞ ρ) (hpos : ∀ t, 0 < ρ t) :
    SpaceMotion ℝ where
  toFun u := (similarityMotion (o (u - 2)) (ρ (u - 2))⁻¹ (inv_pos.2 (hpos _))).toFun u
  contDiff' := by
    have hs : ContDiff ℝ ∞ fun p : ℝ × R3 => Real.smoothTransition p.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    have hsub : ContDiff ℝ ∞ fun p : ℝ × R3 => p.1 - 2 := contDiff_fst.sub contDiff_const
    exact (contDiff_const.add (hs.mul (((hρ.comp hsub).inv fun p => (hpos _).ne').sub
      contDiff_const))).smul (contDiff_snd.sub (hs.smul (ho.comp hsub)))
  injective' u := (similarityMotion (o (u - 2)) (ρ (u - 2))⁻¹ (inv_pos.2 (hpos _))).injective' u
  fderiv_injective' u :=
    (similarityMotion (o (u - 2)) (ρ (u - 2))⁻¹ (inv_pos.2 (hpos _))).fderiv_injective' u

theorem ballMotion_zero (ho : ContDiff ℝ ∞ o) (hρ : ContDiff ℝ ∞ ρ) (hpos : ∀ t, 0 < ρ t) (y : R3) :
    (ballMotion ho hρ hpos).toFun 0 y = y :=
  similarityMotion_zero _ (inv_pos.2 (hpos (0 - 2))) y

theorem ballMotion_of_one_le (ho : ContDiff ℝ ∞ o) (hρ : ContDiff ℝ ∞ ρ) (hpos : ∀ t, 0 < ρ t)
    {u : ℝ} (hu : 1 ≤ u) (y : R3) :
    (ballMotion ho hρ hpos).toFun u y = (ρ (u - 2))⁻¹ • (y - o (u - 2)) := by
  simp [ballMotion, similarityMotion, Real.smoothTransition.one_of_one_le hu]

theorem spaceDet_ballMotion_pos (ho : ContDiff ℝ ∞ o) (hρ : ContDiff ℝ ∞ ρ) (hpos : ∀ t, 0 < ρ t)
    (u : ℝ) (y : R3) :
    0 < spaceDet ((Motion.ofSpaceMotion (ballMotion ho hρ hpos)).spaceDeriv (u, y)) := by
  rw [spaceDet_eq_det, Motion.spaceDeriv_eq_fderiv _ (mem_univ _)]
  set s := 1 + Real.smoothTransition u * ((ρ (u - 2))⁻¹ - 1)
  set v := Real.smoothTransition u • o (u - 2)
  have h : HasFDerivAt (fun x : R3 => s • (x - v)) (s • ContinuousLinearMap.id ℝ R3) y :=
    ((hasFDerivAt_id y).sub_const v).const_smul s
  show 0 < LinearMap.det ((fderiv ℝ (fun x : R3 => s • (x - v)) y : R3 →L[ℝ] R3) : R3 →ₗ[ℝ] R3)
  rw [h.fderiv, ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.coe_id,
    LinearMap.det_smul, LinearMap.det_id, mul_one]
  exact pow_pos (simScale_pos (inv_pos.2 (hpos _)) u) _

variable {k : Type} [Field k] {A : SpaceTheory k} (B : SphereTheory A)

/-- **A cobordism has a normalised one, and the ends' similarities commute with the two maps.** -/
theorem SphereTheory.exists_carried_normalize (ho : ContDiff ℝ ∞ o) (hρ : ContDiff ℝ ∞ ρ)
    (hpos : ∀ t, 0 < ρ t) {o₀ o₁ : R3} {ρ₀ ρ₁ : ℝ} (hρ₀ : 0 < ρ₀) (hρ₁ : 0 < ρ₁)
    (hrest : ∃ ε > 0, (∀ t < ε, o t = o₀ ∧ ρ t = ρ₀) ∧ ∀ t > 1 - ε, o t = o₁ ∧ ρ t = ρ₁)
    {X Y X' Y' : SpaceLink} (R : Knot.LinkCobordism X.2 Y.2)
    (hX : RoundLink.IsImage (similarity o₀ ρ₀⁻¹ (inv_pos.2 hρ₀)) X.round X'.round)
    (hY : RoundLink.IsImage (similarity o₁ ρ₁⁻¹ (inv_pos.2 hρ₁)) Y.round Y'.round) :
    ∃ R' : Knot.LinkCobordism X'.2 Y'.2, IsCarried (normalizeBall o ρ) R R' ∧ ∀ n z,
      A.map R' n (B.act _ (preserves_similarity o₀ (inv_pos.2 hρ₀)) X X' hX n z) =
        B.act _ (preserves_similarity o₁ (inv_pos.2 hρ₁)) Y Y' hY n (A.map R n z) := by
  obtain ⟨ε, hε, hb, he⟩ := hrest
  obtain ⟨c, hc, c0, c1, hmem, ⟨δ, hδ, hcb, hce⟩, hclock⟩ := exists_rested_clock hε
  have hoc : ∀ t, o (c t) = o t ∧ ρ (c t) = ρ t := fun t => by
    rcases hclock t with h | ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [h]; exact ⟨rfl, rfl⟩
    · exact ⟨(hb _ h').1.trans (hb _ h).1.symm, (hb _ h').2.trans (hb _ h).2.symm⟩
    · exact ⟨(he _ h').1.trans (he _ h).1.symm, (he _ h').2.trans (he _ h).2.symm⟩
  set M := ballMotion ho hρ hpos
  set G := Motion.ofSpaceMotion M
  set r : ℝ → ℝ := fun t => 2 + c t
  have hval : ∀ t y, G.toFun (r t, y) = (ρ t)⁻¹ • (y - o t) := fun t y => by
    show M.toFun (2 + c t) y = _
    rw [ballMotion_of_one_le ho hρ hpos (by linarith [(hmem t).1]), add_sub_cancel_left,
      (hoc t).1, (hoc t).2]
  have hsweep : sweep G r = normalizeBall o ρ := funext fun p => Prod.ext (hval p.2 p.1) rfl
  have hr : ContDiff ℝ ∞ r := contDiff_const.add hc
  have hrrest : ∃ δ > 0, (∀ t < δ, r t = r 0) ∧ ∀ t > 1 - δ, r t = r 1 :=
    ⟨δ, hδ, fun t h => congrArg (2 + ·) (hcb t h), fun t h => congrArg (2 + ·) (hce t h)⟩
  have hread₀ : ∀ y, Knot.stereoInv (G.toFun (r 0, y)) =
      similarity o₀ ρ₀⁻¹ (inv_pos.2 hρ₀) (Knot.stereoInv y) := fun y => by
    rw [hval, (hb 0 hε).1, (hb 0 hε).2, similarity_stereoInv]
  have hread₁ : ∀ y, Knot.stereoInv (G.toFun (r 1, y)) =
      similarity o₁ ρ₁⁻¹ (inv_pos.2 hρ₁) (Knot.stereoInv y) := fun y => by
    rw [hval, (he 1 (by linarith)).1, (he 1 (by linarith)).2, similarity_stereoInv]
  obtain ⟨τ, -, -, -, -, -, -, -, hτ, hR⟩ := LevelFamily.exists_profile R
  set W := LevelFamily.ofCobordism R
  have hA : ∀ u ∈ (univ : Set ℝ), ∀ q ∈ W.dom, ∀ y, (q, y) ∈ W.carrier → (u, y) ∈ G.source :=
    fun u _ q _ y _ => mem_univ _
  set W' := LevelFamily.moved W G univ isOpen_univ hA
  have hl₀ := hR.isLevelLink_zero hτ
  have hl₁ := hR.isLevelLink_one hτ
  obtain ⟨hr0, hr1⟩ := hτ.isRegular_ends
  have hat : ∀ {q : ℝ}, q ∈ W.dom → ∀ {K}, W.IsLevelLink q K → ∀ {u} {φ : S3 → S3} {K'},
      (∀ y, Knot.stereoInv (G.toFun (u, y)) = φ (Knot.stereoInv y)) →
      RoundLink.IsImage φ K.round K'.round → W'.IsLevelLink (u, q) K' :=
    fun hq _ hK _ _ _ hrd hi => LevelFamily.isLevelLink_moved_of_isImage (mem_univ _) hq hK
      (fun y _ => hrd y) hi fun y _ => spaceDet_ballMotion_pos ho hρ hpos _ y
  have hid : ∀ y, Knot.stereoInv (G.toFun (0, y)) = id (Knot.stereoInv y) := fun y =>
    congrArg Knot.stereoInv (ballMotion_zero ho hρ hpos y)
  have ht : W'.IsTransversal fun t => (r t, τ t) :=
    LevelFamily.isTransversal_moved hτ hr hrrest fun _ => mem_univ _
  have tramp : ∀ {q : ℝ}, W.IsRegular q → ∀ b : ℝ, W'.IsTransversal fun t => (ramp t * b, q) :=
    fun {q} hq b => LevelFamily.isTransversal_moved hq.isTransversal_const
      (contDiff_ramp.mul contDiff_const) ⟨1 / 3, by norm_num,
        fun t ht => by rw [ramp_of_le ht.le, ramp_zero],
        fun t ht => by rw [ramp_of_ge (by linarith), ramp_one]⟩ fun _ => mem_univ _
  obtain ⟨R', hR'⟩ := LevelFamily.exists_pathCobordism ht (L := X') (M := Y')
    (hat hr0.1 hl₀ hread₀ hX) (hat hr1.1 hl₁ hread₁ hY)
  obtain ⟨PL, hPL⟩ := LevelFamily.exists_pathCobordism (tramp hr0 (r 0)) (L := X) (M := X')
    (by simpa using hat hr0.1 hl₀ hid (RoundLink.isImage_id _))
    (by simpa using hat hr0.1 hl₀ hread₀ hX)
  obtain ⟨PM, hPM⟩ := LevelFamily.exists_pathCobordism (tramp hr1 (r 1)) (L := Y) (M := Y')
    (by simpa using hat hr1.1 hl₁ hid (RoundLink.isImage_id _))
    (by simpa using hat hr1.1 hl₁ hread₁ hY)
  have hmove : ∀ {q : ℝ}, q ∈ W.dom → ∀ {K K' : SpaceLink}, W.IsLevelLink q K → ∀ {b : ℝ}
      {g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} (hg : (Manifold.sphereOrientation 3).Preserves
        (Manifold.sphereOrientation 3) g), g Pole.pole = Pole.pole →
      (∀ y, Knot.stereoInv (G.toFun (b, y)) = g (Knot.stereoInv y)) →
      ∀ (hi : RoundLink.IsImage g K.round K'.round) (P : Knot.LinkCobordism K.2 K'.2),
        W'.IsPathCobordism (fun t => (ramp t * b, q)) P →
        ∀ n z, B.act g hg K K' hi n z = A.map P n z := by
    intro q hq K K' hK b g hg hp hrd hi P hP n z
    have hφ : ContDiff ℝ ∞ fun t => ramp t * b := contDiff_ramp.mul contDiff_const
    have key := B.transport_motion' g hg hp (M.reparam (fun t => ramp t * b) hφ)
      (fun y => by simp [SpaceMotion.reparam, M, ballMotion_zero])
      (fun y => by simpa [SpaceMotion.reparam, G, Motion.ofSpaceMotion] using (hrd y).symm) K K' hi P (fun t _ x => ?_) n
      ((B.chart K n).symm z)
    · simpa [SphereTheory.act] using key
    rw [hP.1, hK.1]
    exact LevelFamily.mem_moved_iff (hD := isOpen_univ) (hA := hA) (mem_univ _) hq
  refine ⟨R', ⟨?_, ?_, fun V φ hφ => ?_⟩, fun n z => ?_⟩
  · rw [← hsweep]
    exact injOn_sweep.mono fun p _ => mem_univ _
  · rw [← hsweep]
    exact LevelFamily.carrier_sweep (fun _ => mem_univ _) hτ.2.2.1 hR hR'
  · rw [← hsweep]
    exact LevelFamily.isPositiveChart_sweep hr (fun _ => mem_univ _) hτ ht hR hR'
      (fun z _ => spaceDet_ballMotion_pos ho hρ hpos _ _) hφ
  rw [hmove hr0.1 hl₀ (preserves_similarity _ _) (similarity_pole _ _) hread₀ hX PL hPL,
    hmove hr1.1 hl₁ (preserves_similarity _ _) (similarity_pole _ _) hread₁ hY PM hPM]
  exact DFunLike.congr_fun (A.map_moved_square_along convex_univ (subset_univ _) (mem_univ _)
    (fun y _ => ballMotion_zero ho hρ hpos y) hτ hr hrrest (fun _ => mem_univ _) hl₀
    (hat hr1.1 hl₁ hread₁ hY) hR hR' hPL hPM n) z

end Lasagna.GlTwo

end
