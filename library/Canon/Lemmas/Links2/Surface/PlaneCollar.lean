/-
The complex plane thickened to Euclidean 3-space, with a round band.
-/
import Mathlib.Geometry.Manifold.Instances.Icc
import Canon.Published2.DehnTwist.Band
import Canon.Knot.SelfLinking
import Canon.Lemmas.Knot.PushoffLinkingNumber
import Canon.Lemmas.Manifold.ImmersionCriterion

/-!
# The thickened plane

The product of the complex plane with the line is `ℝ³`.  The annulus with the radii `1/2` and `3/2`
about `0`, with the inner circle as the upper boundary circle, is an annular band of the plane with
the unit circle as its core.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Published2.PlaneCollar

/-- The point of `ℝ³` over the point `p.1` of the plane, at the height `p.2`. -/
def collar (p : ℂ × ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[p.1.re, p.1.im, p.2]

/-- The thickened plane is `ℝ³`, as a vector space. -/
def collarEquiv : (ℂ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := collar
      invFun := fun v => (⟨v 0, v 1⟩, v 2)
      left_inv := fun p => by simp [collar]
      right_inv := fun v => by
        ext i
        fin_cases i <;> simp [collar]
      map_add' := fun p q => by
        ext i
        fin_cases i <;> simp [collar]
      map_smul' := fun r p => by
        ext i
        fin_cases i <;> simp [collar] }

/-- The thickened plane is smoothly embedded. -/
theorem isSmoothEmbedding_collar :
    Manifold.IsSmoothEmbedding (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ collar := by
  refine ⟨?_, collarEquiv.toHomeomorph.isEmbedding⟩
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact (Manifold.isImmersion_iff_injective_mfderiv (by simp)).2
    ⟨collarEquiv.contDiff.contMDiff, fun p => by
      rw [mfderiv_eq_fderiv]
      exact (collarEquiv.hasFDerivAt (x := p)).fderiv ▸ collarEquiv.injective⟩

/-- The parametrization of the annulus with the radii `1/2` and `3/2` about `0`. -/
def annulus (p : Circle × Icc (0 : ℝ) 1) : ℂ := (3 / 2 - (p.2 : ℝ)) • (p.1 : ℂ)

theorem norm_annulus (p : Circle × Icc (0 : ℝ) 1) : ‖annulus p‖ = 3 / 2 - (p.2 : ℝ) := by
  have h : (0 : ℝ) ≤ 3 / 2 - (p.2 : ℝ) := by linarith [p.2.2.2]
  rw [annulus, norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg h]

theorem contMDiff_coe_circle :
    ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle => (z : ℂ)) := by
  haveI : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  exact contMDiff_coe_sphere (E := ℂ) (n := 1)

theorem injective_mfderiv_coe_circle (z : Circle) :
    Function.Injective (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) z) := by
  haveI : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  exact mfderiv_coe_sphere_injective (E := ℂ) (n := 1) z

theorem contMDiff_coe_interval :
    ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ (fun t : Icc (0 : ℝ) 1 => (t : ℝ)) :=
  contMDiff_subtype_coe_Icc

theorem injective_mfderiv_coe_interval (t : Icc (0 : ℝ) 1) :
    Function.Injective (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun t : Icc (0 : ℝ) 1 => (t : ℝ)) t) := by
  have key : ∀ D : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ, (∃ e, D e = 1) → Function.Injective D := by
    rintro D ⟨e, he⟩
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (D : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] ℝ)) (by simp)).2 fun r => ⟨r • e, ?_⟩
    change D (r • e) = r
    rw [map_smul, he, smul_eq_mul, mul_one]
  exact key (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun t : Icc (0 : ℝ) 1 => (t : ℝ)) t)
    ⟨_, mfderiv_subtype_coe_Icc_one t⟩

theorem contMDiff_annulus : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℂ) ∞ annulus := by
  have hz : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℂ) ∞
      (fun p : Circle × Icc (0 : ℝ) 1 => (p.1 : ℂ)) := contMDiff_coe_circle.comp contMDiff_fst
  have ht : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
      (fun p : Circle × Icc (0 : ℝ) 1 => (p.2 : ℝ)) := contMDiff_coe_interval.comp contMDiff_snd
  have hc : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
      (fun _ : Circle × Icc (0 : ℝ) 1 => (3 / 2 : ℝ)) := contMDiff_const
  have h := (hc.sub ht).smul hz
  exact h

/-- What the derivative of the annulus kills, the derivative of a function of the annulus kills. -/
theorem mfderiv_eq_zero_of_annulus {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℂ → F} {h : Circle × Icc (0 : ℝ) 1 → F} {p : Circle × Icc (0 : ℝ) 1}
    (hg : DifferentiableAt ℝ g (annulus p)) (hh : h = g ∘ annulus)
    {v : TangentSpace ((𝓡 1).prod (𝓡∂ 1)) p}
    (hv : mfderiv ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℂ) annulus p v = 0) :
    mfderiv ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, F) h p v = 0 := by
  subst hh
  refine (mfderiv_comp_apply p hg.mdifferentiableAt
    (contMDiff_annulus.mdifferentiable (by simp) p) v).trans ?_
  rw [hv]
  exact ContinuousLinearMap.map_zero _

theorem bijective_mfderiv_annulus (p : Circle × Icc (0 : ℝ) 1) :
    Function.Bijective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℂ) annulus p) := by
  have key : ∀ D : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℂ,
      (∀ v, D v = 0 → v = 0) → Function.Bijective D := fun D hD => by
    have hi : Function.Injective D := (injective_iff_map_eq_zero D).2 hD
    exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (D : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →ₗ[ℝ] ℂ))
      (by simp [Complex.finrank_real_complex])).1 hi⟩
  have hpos : ∀ q : Circle × Icc (0 : ℝ) 1, (0 : ℝ) < 3 / 2 - (q.2 : ℝ) := fun q => by
    linarith [q.2.2.2]
  have h0 : annulus p ≠ 0 := by
    rw [← norm_pos_iff, norm_annulus]
    exact hpos p
  have hN : DifferentiableAt ℝ (fun w : ℂ => ‖w‖) (annulus p) := differentiableAt_id.norm ℝ h0
  have hg1 : DifferentiableAt ℝ (fun w : ℂ => ‖w‖⁻¹ • w) (annulus p) := by
    have h := (hN.inv (norm_ne_zero_iff.2 h0)).smul (differentiableAt_id (𝕜 := ℝ))
    exact h
  have hg2 : DifferentiableAt ℝ (fun w : ℂ => 3 / 2 - ‖w‖) (annulus p) := hN.const_sub (3 / 2)
  have e1 : (fun z : Circle => (z : ℂ)) ∘ (Prod.fst : Circle × Icc (0 : ℝ) 1 → Circle) =
      (fun w : ℂ => ‖w‖⁻¹ • w) ∘ annulus := by
    funext q
    change (q.1 : ℂ) = ‖annulus q‖⁻¹ • annulus q
    rw [norm_annulus]
    exact (inv_smul_smul₀ (hpos q).ne' (q.1 : ℂ)).symm
  have e2 : (fun t : Icc (0 : ℝ) 1 => (t : ℝ)) ∘
      (Prod.snd : Circle × Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1) =
      (fun w : ℂ => 3 / 2 - ‖w‖) ∘ annulus := by
    funext q
    change (q.2 : ℝ) = 3 / 2 - ‖annulus q‖
    rw [norm_annulus]
    ring
  have d1 : mfderiv ((𝓡 1).prod (𝓡∂ 1)) (𝓡 1) (Prod.fst : Circle × Icc (0 : ℝ) 1 → Circle) p =
      ContinuousLinearMap.fst ℝ (TangentSpace (𝓡 1) p.1) (TangentSpace (𝓡∂ 1) p.2) := mfderiv_fst
  have d2 : mfderiv ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 1)
      (Prod.snd : Circle × Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1) p =
      ContinuousLinearMap.snd ℝ (TangentSpace (𝓡 1) p.1) (TangentSpace (𝓡∂ 1) p.2) := mfderiv_snd
  refine key (mfderiv ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℂ) annulus p) fun v hv => Prod.ext ?_ ?_
  · have h := mfderiv_eq_zero_of_annulus hg1 e1 hv
    have hc := mfderiv_comp_apply p (contMDiff_coe_circle.mdifferentiable (by simp) p.1)
      (mdifferentiableAt_fst : MDifferentiableAt ((𝓡 1).prod (𝓡∂ 1)) (𝓡 1)
        (Prod.fst : Circle × Icc (0 : ℝ) 1 → Circle) p) v
    have h' := hc.symm.trans h
    exact (DFunLike.congr_fun d1 v).symm.trans (injective_mfderiv_coe_circle p.1
      (h'.trans (ContinuousLinearMap.map_zero _).symm))
  · have h := mfderiv_eq_zero_of_annulus hg2 e2 hv
    have hc := mfderiv_comp_apply p (contMDiff_coe_interval.mdifferentiable (by simp) p.2)
      (mdifferentiableAt_snd : MDifferentiableAt ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 1)
        (Prod.snd : Circle × Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1) p) v
    have h' := hc.symm.trans h
    exact (DFunLike.congr_fun d2 v).symm.trans (injective_mfderiv_coe_interval p.2
      (h'.trans (ContinuousLinearMap.map_zero _).symm))

/-- The annulus with the radii `1/2` and `3/2` about `0` in the plane, the inner circle being the
upper one. -/
def band : DehnTwist.AnnularBand 𝓘(ℝ, ℂ) ℂ where
  toFun := annulus
  isEmbedding := by
    refine (contMDiff_annulus.continuous.isClosedEmbedding ?_).isEmbedding
    rintro ⟨z, t⟩ ⟨w, u⟩ h
    have ht : t = u := Subtype.ext <| by
      have h' := congrArg norm h
      rw [norm_annulus, norm_annulus] at h'
      change 3 / 2 - (t : ℝ) = 3 / 2 - (u : ℝ) at h'
      linarith
    subst ht
    have h0 : (3 / 2 : ℝ) - (t : ℝ) ≠ 0 :=
      (show (0 : ℝ) < 3 / 2 - (t : ℝ) by linarith [t.2.2]).ne'
    have h2 : (3 / 2 - (t : ℝ)) • (z : ℂ) = (3 / 2 - (t : ℝ)) • (w : ℂ) := h
    exact Prod.ext (Subtype.ext (smul_right_injective ℂ h0 h2)) rfl
  contMDiff := contMDiff_annulus
  bijective_mfderiv := bijective_mfderiv_annulus

/-- The circle at the height `t` of the band has the radius `3/2 - t`. -/
theorem band_apply (z : Circle) (t : Icc (0 : ℝ) 1) :
    band (z, t) = (3 / 2 - (t : ℝ)) • (z : ℂ) :=
  rfl

/-- The core of the band is the unit circle. -/
theorem core_band (z : Circle) : band.core z = z := by
  rw [DehnTwist.AnnularBand.core, band_apply]
  norm_num

/-- In the thickened plane the core of the band at the height `s` is the unit circle at this
height. -/
theorem collar_core (t s : ℝ) :
    collar (band.core (Circle.exp t), s) = !₂[Real.cos t, Real.sin t, s] := by
  rw [core_band, collar, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- The velocity across the band points to the centre. -/
theorem deriv_across (t s : ℝ) :
    deriv (fun x : ℝ => collar (band (Circle.exp t, projIcc 0 1 zero_le_one (1 / 2 + x)), s)) 0 =
      !₂[-Real.cos t, -Real.sin t, 0] := by
  have h1 : (fun x : ℝ =>
      collar (band (Circle.exp t, projIcc 0 1 zero_le_one (1 / 2 + x)), s)) =ᶠ[nhds 0]
      fun x => !₂[Real.cos t, Real.sin t, s] + x • !₂[-Real.cos t, -Real.sin t, 0] := by
    filter_upwards [Ioo_mem_nhds (show (-(1 / 2) : ℝ) < 0 by norm_num)
      (show (0 : ℝ) < 1 / 2 by norm_num)]
      with x hx
    have h2 : ((projIcc (0 : ℝ) 1 zero_le_one (1 / 2 + x) : Icc (0 : ℝ) 1) : ℝ) = 1 / 2 + x :=
      congrArg Subtype.val (projIcc_of_mem _ ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    rw [band_apply, h2, collar, Circle.coe_exp]
    ext i
    fin_cases i <;> simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] <;> ring
  rw [h1.deriv_eq]
  simpa using (((hasDerivAt_id (0 : ℝ)).smul_const
    (!₂[-Real.cos t, -Real.sin t, 0] : EuclideanSpace ℝ (Fin 3))).const_add
      (!₂[Real.cos t, Real.sin t, s] : EuclideanSpace ℝ (Fin 3))).deriv

/-- The velocity upwards is the third basis vector. -/
theorem deriv_up (t s : ℝ) :
    deriv (fun y : ℝ => collar (band.core (Circle.exp t), y)) s = !₂[0, 0, 1] := by
  have h1 : (fun y : ℝ => collar (band.core (Circle.exp t), y)) =
      fun y => !₂[Real.cos t, Real.sin t, 0] + y • !₂[0, 0, 1] := by
    funext y
    rw [collar_core]
    ext i
    fin_cases i <;> simp
  rw [h1]
  simpa using (((hasDerivAt_id s).smul_const (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))).const_add
      (!₂[Real.cos t, Real.sin t, 0] : EuclideanSpace ℝ (Fin 3))).deriv

open Knot Knot.FramedLink in
/-- The unit circle with the field that starts inwards and makes `k` turns, upwards at first, has
the self-linking number `k`. -/
theorem isSelfLinkingNumber_of_framing {K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1} (k : ℤ)
    (hK : ∀ t : ℝ, K.toFun 0 t = !₂[Real.cos t, Real.sin t, 0])
    (hv : ∀ t : ℝ, K.framing 0 t =
      Real.cos (k * t) • !₂[-Real.cos t, -Real.sin t, 0] + Real.sin (k * t) • !₂[0, 0, 1]) :
    K.IsSelfLinkingNumber k := by
  obtain ⟨ε₀, h0, h⟩ := exists_pos_forall_linkingIntegral_pushoff_unknot (-k) (K := K.negFraming)
    (Link.ext fun i t => by rw [Subsingleton.elim i 0]; exact hK t) (fun t => by
      rw [negFraming_framing, hv]
      ext i
      fin_cases i <;> simp)
  obtain ⟨ε₁, h1, h'⟩ := K.exists_pos_forall_linkingIntegral_pushoff_neg
  refine K.exists_pos_forall_link_pushoff 0 (lt_min h0 h1) fun ε hε hle => ?_
  rw [← h' ε hε (hle.trans (min_le_right _ _)), ← pushoff_negFraming]
  simpa using h ε hε (hle.trans (min_le_left _ _))

/-- A framed knot has at most one self-linking number. -/
theorem isSelfLinkingNumber_unique {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} {k l : ℤ}
    (hk : K.IsSelfLinkingNumber k) (hl : K.IsSelfLinkingNumber l) : k = l := by
  obtain ⟨ε₀, h0, h⟩ := hk
  obtain ⟨ε₁, h1, h'⟩ := hl
  obtain ⟨P, hP0, hP1, rfl⟩ := h (min ε₀ ε₁) (lt_min h0 h1) (min_le_left _ _)
  obtain ⟨Q, hQ0, hQ1, rfl⟩ := h' (min ε₀ ε₁) (lt_min h0 h1) (min_le_right _ _)
  simp only [Knot.Link.linkingNumber, hP0, hP1, hQ0, hQ1]

end Published2.PlaneCollar
