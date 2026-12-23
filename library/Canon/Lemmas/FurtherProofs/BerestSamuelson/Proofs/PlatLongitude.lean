/-
The longitude of a plat of full twists.
-/
import Canon.Lemmas.FurtherProofs.BerestSamuelson.LongitudeDivisibility
import Canon.Lemmas.FurtherProofs.BerestSamuelson.Proofs.GermLongitude
import Canon.Lemmas.FurtherProofs.BerestSamuelson.Proofs.OutlineCircle
import Canon.Lemmas.FurtherProofs.BerestSamuelson.Proofs.OutlineParallel
import Canon.Lemmas.FurtherProofs.BerestSamuelson.Proofs.TwistWords
import Canon.Lemmas.FurtherProofs.BerestSamuelson.SignInvolution

/-!
# The longitude of a plat of full twists

Between the caps of a plat of full twists run two circles, the outlines: the last one is a parallel
of the knot, the first one is trivial. Their cuffed classes agree modulo the image of
`x - A - A⁻¹`, where `x` is the meridian. So a longitude acts on the skein module modulo this image
as a scalar on the image of `A³ + A⁻³ - x`, which gives the divisibility by the denominator of the
operator `T₀`.

## Main results

* `Skein.exists_longitude_outline`: the last outline acts as a longitude.
* `Skein.exists_longitude_of_plat`: the longitude modulo the meridian.
* `Skein.exists_denominator_of_plat`: the divisibility by the denominator of `T₀`.
-/

open scoped Manifold ContDiff
open Set Metric

noncomputable section

namespace Skein

open Canon.PlatModel

/-- The values of a longitude read off two outlines. -/
theorem exists_of_outline_values {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] (A : ℂˣ) (Ψ : V ≃ₗ[ℂ] W) (x : Module.End ℂ V) (X L : Module.End ℂ W)
    (hΨ : ∀ v, Ψ (x v) = X (Ψ v)) {v a b a' b' y : V}
    (ha : a = -((A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2) • v)
    (hb : b = -((A : ℂ) ^ 4 + ((A⁻¹ : ℂˣ) : ℂ) ^ 4) • x v)
    (ha' : Ψ a' = L (Ψ v)) (hb' : Ψ b' = L (X (Ψ v)))
    (h : x y - ((A : ℂ) + ((A⁻¹ : ℂˣ) : ℂ)) • y = ((A : ℂ) ^ 3 + ((A⁻¹ : ℂˣ) : ℂ) ^ 3) • a - b -
      (((A : ℂ) ^ 3 + ((A⁻¹ : ℂˣ) : ℂ) ^ 3) • a' - b')) :
    ∃ n, L (((A : ℂ) ^ 3 + ((A⁻¹ : ℂˣ) : ℂ) ^ 3) • Ψ v - X (Ψ v)) -
        ((A : ℂ) ^ 3 + ((A⁻¹ : ℂˣ) : ℂ) ^ 3 - A - ((A⁻¹ : ℂˣ) : ℂ)) • Ψ v =
      X n - ((A : ℂ) + ((A⁻¹ : ℂˣ) : ℂ)) • n := by
  have h1 : (A : ℂ) * ((A⁻¹ : ℂˣ) : ℂ) = 1 := by simp
  have h' := congrArg Ψ h
  rw [ha, hb] at h'
  simp only [map_sub, map_smul, ha', hb', hΨ, map_neg, neg_smul] at h'
  refine ⟨((A : ℂ) ^ 4 + ((A⁻¹ : ℂˣ) : ℂ) ^ 4) • Ψ v - Ψ y, ?_⟩
  simp only [map_sub, map_smul]
  generalize ((A⁻¹ : ℂˣ) : ℂ) = B at *
  generalize (A : ℂ) = A at *
  have hv : -(A ^ 3 + B ^ 3) * (A ^ 2 + B ^ 2) + (A ^ 4 + B ^ 4) * (A + B) =
      A ^ 3 + B ^ 3 - A - B := by
    linear_combination (A ^ 3 + B ^ 3 - (A + B) * (A * B + 1)) * h1
  linear_combination (norm := module) h' + hv • Ψ v

/-- **The last outline acts as a longitude** on the skein module. -/
theorem exists_longitude_outline {R : Type*} [CommRing R] {A : Rˣ}
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {ρ : QuantumTorus.symmetricSubalgebra A detForm →ₐ[R] Module.End R (KnotSkeinModule K R A)}
    (hρ : IsKnotPeripheralAction K A ρ) {K' : Canon.Knot} {f : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)}
    (hf : IsFootFixing f) (hK' : K'.1.image = platSet (Canon.PlatModel.quarterTurn.trans f))
    (g : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hgo : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g)
    (hg : g '' K.carrier = K'.1.sphereImage) :
    ∃ (x : Module.End R (Canon.SkeinModule K'.complementOrientation R A))
      (Ψ : Canon.SkeinModule K'.complementOrientation R A ≃ₗ[R] KnotSkeinModule K R A) (j : ℤ),
      (∀ L U, K'.IsMeridianExtension L U →
        x (Canon.SkeinModule.mk _ R A L) = Canon.SkeinModule.mk _ R A U) ∧
      (∀ v, Ψ (x v) = ρ (QuantumTorus.threaded A detForm (1, 0)) (Ψ v)) ∧
      ∀ S, IsLinkIn upperRegion S →
        Ψ (spaceClass K' R A (outline f f (topAngle false) ∪ S)) =
            ρ (QuantumTorus.threaded A detForm (j, 1)) (Ψ (spaceClass K' R A S)) ∧
          Ψ (spaceClass K' R A (outline f f (topAngle false) ∪ baseCuff ∪ S)) =
            ρ (QuantumTorus.threaded A detForm (j, 1))
              (ρ (QuantumTorus.threaded A detForm (1, 0)) (Ψ (spaceClass K' R A S))) := by
  obtain ⟨x, Ψ, hx, hΨ, hgerm⟩ := exists_longitude_germParallel hρ g hgo hg
  obtain ⟨P, hP, hout⟩ := exists_isParallelGerm_outline A hf hK'
  obtain ⟨j, hj⟩ := hgerm P hP
  refine ⟨x, Ψ, j, hx, hΨ, fun S hS => ?_⟩
  have hSK : IsLinkIn K'.1.imageᶜ S := hS.mono fun q hq h =>
    disjoint_left.1 (disjoint_platSet hf.image_quarterTurn_trans) (hK' ▸ h) (.inr hq)
  have hval : ∀ T U, IsLinkIn K'.1.imageᶜ T → (∀ u ∈ Ioo (0 : ℝ) 1,
      spaceClass K' R A U = spaceClass K' R A (germParallel P u ∪ T)) →
      Ψ (spaceClass K' R A U) =
        ρ (QuantumTorus.threaded A detForm (j, 1)) (Ψ (spaceClass K' R A T)) := by
    intro T U hT h
    obtain ⟨ε, hε, he⟩ := hj T hT
    have hm : 0 < min ε 1 := lt_min hε one_pos
    rw [h (min ε 1 / 2) ⟨by linarith, by linarith [min_le_right ε 1]⟩]
    exact he _ ⟨by linarith, by linarith [min_le_left ε 1]⟩
  refine ⟨hval S _ hSK fun u hu => (hout S hS u hu).1, ?_⟩
  rw [hval (baseCuff ∪ S) _ (hout S hS (1 / 2) ⟨by norm_num, by norm_num⟩).2.1
    fun u hu => (hout S hS u hu).2.2, ← hΨ]
  refine congrArg (fun v => ρ _ (Ψ v)) ?_
  rw [union_comm]
  refine (apply_spaceClass_eq_union_cuff A hf hK' hx hSK (by norm_num)
    ⟨by linarith [Real.pi_pos], le_rfl⟩ (by norm_num) fun σ hσ t v hv e => ?_).symm
  have h : (1 + σ * Real.cos t) * Real.sin (Real.pi + 1 / 16) < 0 := by
    rw [add_comm Real.pi, Real.sin_add_pi, mul_neg, neg_lt_zero]
    exact mul_pos (by nlinarith [Real.neg_one_le_cos t, hσ.1, hσ.2])
      (Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three]))
  have h' := sin_inv_pos.trans (hS.proj_mem hv).1
  rw [e] at h'
  exact h.not_gt h'

/-- **The longitude modulo the meridian** for a knot on the plat of a word of full twists. -/
theorem exists_longitude_of_plat {A : ℂˣ} (hA : (A : ℂ) ^ 4 ≠ 1)
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {l : List ℤ}
    {K' : Canon.Knot} (hl : ∀ a ∈ l, Even a) (hodd : Odd l.length)
    (hK' : K'.1.image = platSet (twistWord true l))
    (g : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hgo : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g)
    (hg : g '' K.carrier = K'.1.sphereImage)
    {ρ : QuantumTorus.symmetricSubalgebra A detForm →ₐ[ℂ] Module.End ℂ (KnotSkeinModule K ℂ A)}
    (hρ : IsKnotPeripheralAction K A ρ) :
    ∃ j : ℤ, ∀ v, ∃ n, ρ (QuantumTorus.threaded A detForm (j, 1))
          (((A : ℂ) ^ 3 + ((A⁻¹ : ℂˣ) : ℂ) ^ 3) • v -
            ρ (QuantumTorus.threaded A detForm (1, 0)) v) -
        ((A : ℂ) ^ 3 + ((A⁻¹ : ℂˣ) : ℂ) ^ 3 - A - ((A⁻¹ : ℂˣ) : ℂ)) • v =
      ρ (QuantumTorus.threaded A detForm (1, 0)) n - ((A : ℂ) + ((A⁻¹ : ℂˣ) : ℂ)) • n := by
  have hf : IsFootFixing (twistPart true l) := isFootFixing_twistPart true hl
  have hK'' : K'.1.image = platSet (Canon.PlatModel.quarterTurn.trans (twistPart true l)) := by
    rw [hK', twistWord_eq, wordBase_eq]
    simp [hodd, baseTurn]
  have hu : IsUnit ((A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) := by
    refine isUnit_iff_ne_zero.2 fun h0 => hA ?_
    have h1 : (A : ℂ) * ((A⁻¹ : ℂˣ) : ℂ) = 1 := by simp
    linear_combination (A : ℂ) ^ 2 * h0 + ((A : ℂ) * ((A⁻¹ : ℂˣ) : ℂ) + 1) * h1
  obtain ⟨x, Ψ, j, hx, hΨ, hlong⟩ := exists_longitude_outline hρ hf hK'' g hgo hg
  have hag : Agrees K' A x (twistPart true l) ((twistPart true l).trans (Diffeomorph.refl _ _ _)) :=
    Agrees.trans_twistPart (fun S hS => exists_cuffedClass_sub A hf hK'' hx hS) hu hf
      isFootFixing_refl hK'' true hl
  rw [show (twistPart true l).trans (Diffeomorph.refl _ _ _) = twistPart true l from
    Diffeomorph.ext fun _ => rfl] at hag
  refine ⟨j, fun v => ?_⟩
  obtain ⟨v, rfl⟩ := Ψ.surjective v
  have hv : v ∈ Submodule.span ℂ {v | ∃ S, IsLinkIn upperRegion S ∧ v = spaceClass K' ℂ A S} := by
    rw [span_spaceClass A hf.image_quarterTurn_trans hK'']
    trivial
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨S, hS, rfl⟩ := hv
    obtain ⟨y, hy⟩ := hag S (hS.mono subset_union_right)
    obtain ⟨ha, hb⟩ := spaceClass_outline_true A hf hK'' hx hS
    exact exists_of_outline_values A Ψ x _ _ hΨ ha hb (hlong S hS).1 (hlong S hS).2 hy
  | zero => exact ⟨0, by simp⟩
  | add v w _ _ hv hw =>
    obtain ⟨n, hn⟩ := hv
    obtain ⟨n', hn'⟩ := hw
    refine ⟨n + n', ?_⟩
    simp only [map_add, map_sub, map_smul, smul_add] at hn hn' ⊢
    linear_combination (norm := module) hn + hn'
  | smul a v _ hv =>
    obtain ⟨n, hn⟩ := hv
    refine ⟨a • n, ?_⟩
    simp only [map_sub, map_smul] at hn ⊢
    linear_combination (norm := module) a • hn

/-- **The divisibility by the denominator of `T₀`** for a knot that is, up to an orientation
preserving diffeomorphism of the sphere, on the plat of a word of full twists. -/
theorem exists_denominator_of_plat {A : ℂˣ} (hA : ∀ n : ℕ, 0 < n → (A : ℂ) ^ n ≠ 1)
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : ∃ (l : List ℤ) (g : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (K' : Canon.Knot),
      (∀ a ∈ l, Even a) ∧ Odd l.length ∧
      (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g ∧
        g '' K.carrier = K'.1.sphereImage ∧ K'.1.image = platSet (twistWord true l))
    {ρ : QuantumTorus.symmetricSubalgebra A detForm →ₐ[ℂ] Module.End ℂ (KnotSkeinModule K ℂ A)}
    (hρ : IsKnotPeripheralAction K A ρ) (w : KnotSkeinModule K ℂ A) :
    ∃ u : KnotSkeinModule K ℂ A, ((A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2 + 2) • u -
        ρ (QuantumTorus.threaded A detForm (1, 0))
          (ρ (QuantumTorus.threaded A detForm (1, 0)) u) =
      (((A⁻¹ : ℂˣ) : ℂ) - A) • ρ (QuantumTorus.threaded A detForm (1, 0)) w +
        (A : ℂ) ^ 2 • ρ (QuantumTorus.threaded A detForm (1, 1)) w -
        ((A⁻¹ : ℂˣ) : ℂ) ^ 2 • ρ (QuantumTorus.threaded A detForm (1, -1)) w := by
  obtain ⟨l, g, K', hl, hodd, hgo, hg, hK'⟩ := hK
  obtain ⟨j, h⟩ := exists_longitude_of_plat (hA 4 (by norm_num)) hl hodd hK' g hgo hg hρ
  obtain ⟨σ, hσ, hσ'⟩ := exists_signInvolution hρ
  exact DAHA.RankOne.exists_denominator_of_longitude ρ hA (m := 0) (j := j)
    (fun v => by simpa using h v) hσ hσ' w

end Skein

end
