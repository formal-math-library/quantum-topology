/-
Volume forms and potentials on products of a family with planes.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Potential.TotallyReal
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.LinkInverse
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Planes.Lines

/-!
# The products of the members of a family with planes

## Main definitions and results

* `SymplecticKhovanov.planePotential Φ M`: the potential `Φ + M |ζ|² / 4`.
* `SymplecticKhovanov.isVolumeFamily_planeVolume`: the volume forms of the products.
-/

open EmbeddedKahler FurtherTheory.SymplecticKhovanov Function Module Set
open SeidelSmith SeidelSmith.Transport
open scoped ContDiff InnerProductSpace

noncomputable section

namespace SymplecticKhovanov

variable {B E W : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [NormedAddCommGroup W] [NormedSpace ℂ W] {d N : ℕ}

/-- The potential `Φ + M |ζ|² / 4` on a product with planes. -/
def planePotential (Φ : E → ℝ) (M : ℝ) (p : PlaneSpace E N) : ℝ :=
  Φ p.fst + M * (‖p.snd‖ ^ 2 / 4)

/-- The potential is smooth. -/
theorem contDiff_planePotential {Φ : E → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (M : ℝ) :
    ContDiff ℝ ∞ (planePotential Φ M : PlaneSpace E N → ℝ) :=
  (hΦ.comp contDiff_withLp_fst).add
    (contDiff_const.mul (((contDiff_norm_sq ℂ).comp contDiff_withLp_snd).div_const 4))

/-- The one-form of the potential. -/
theorem potentialForm_planePotential {Φ : E → ℝ} (hΦ : Differentiable ℝ Φ) (M : ℝ)
    (p v : PlaneSpace E N) : potentialForm (planePotential Φ M) p v =
      potentialForm Φ p.fst v.fst + M * liouvilleForm p.snd v.snd := by
  have h1 := (hΦ p.fst).hasFDerivAt.comp p
    (WithLp.fstL 2 ℝ E (EuclideanSpace ℂ (Fin N))).hasFDerivAt
  have h2 : DifferentiableAt ℝ (fun w : EuclideanSpace ℂ (Fin N) => M * ‖w‖ ^ 2 / 4) p.snd :=
    ((contDiff_const.mul (contDiff_norm_sq ℂ)).div_const 4).differentiable (n := 1) (by simp) _
  have h3 := h1.add (h2.hasFDerivAt.comp p
    (WithLp.sndL 2 ℝ E (EuclideanSpace ℂ (Fin N))).hasFDerivAt)
  have h4 : planePotential Φ M = fun q : PlaneSpace E N => Φ q.fst + M * ‖q.snd‖ ^ 2 / 4 :=
    funext fun q => congrArg (Φ q.fst + ·) (mul_div_assoc _ _ _).symm
  rw [← potentialForm_flat, potentialForm, potentialForm, potentialForm, h4, ← neg_add]
  exact congrArg Neg.neg (DFunLike.congr_fun h3.fderiv (Complex.I • v))

/-- The Levi form of the potential. -/
theorem levi_planePotential {Φ : E → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (M : ℝ) (p v : PlaneSpace E N) :
    levi (planePotential Φ M) p v = levi Φ p.fst v.fst + M * ‖v.snd‖ ^ 2 := by
  have h1 : ContDiff ℝ 2 Φ := hΦ.of_le (WithTop.coe_le_coe.2 le_top)
  have h2 : ContDiff ℝ 2 fun w : EuclideanSpace ℂ (Fin N) => M / 4 * ‖w‖ ^ 2 :=
    contDiff_const.mul (contDiff_norm_sq ℂ)
  have h3 : planePotential Φ M = fun q : PlaneSpace E N => Φ q.fst + M / 4 * ‖q.snd‖ ^ 2 :=
    funext fun q => congrArg (Φ q.fst + ·) (by ring)
  have h4 : ContDiff ℝ 2 fun q : PlaneSpace E N => q.fst :=
    (WithLp.fstL 2 ℝ E (EuclideanSpace ℂ (Fin N))).contDiff
  have h5 : ContDiff ℝ 2 fun q : PlaneSpace E N => q.snd :=
    (WithLp.sndL 2 ℝ E (EuclideanSpace ℂ (Fin N))).contDiff
  have h6 := (WithLp.fstL 2 ℂ E (EuclideanSpace ℂ (Fin N))).hasFDerivAt (x := p)
  have h7 := (WithLp.sndL 2 ℂ E (EuclideanSpace ℂ (Fin N))).hasFDerivAt (x := p)
  rw [h3]
  refine (levi_add (h1.comp h4) (h2.comp h5)).trans (congrArg₂ (· + ·) ?_ ?_)
  · refine (levi_comp h1 h4 (WithLp.fstL 2 ℂ E (EuclideanSpace ℂ (Fin N))).differentiable).trans ?_
    exact congrArg (levi Φ p.fst) (DFunLike.congr_fun h6.fderiv v)
  · refine (levi_comp h2 h5 (WithLp.sndL 2 ℂ E (EuclideanSpace ℂ (Fin N))).differentiable).trans ?_
    rw [levi_const_mul (contDiff_norm_sq ℂ), levi_norm_sq, ← mul_assoc,
      div_mul_cancel₀ M four_ne_zero]
    exact congrArg (M * ‖·‖ ^ 2) (DFunLike.congr_fun h7.fderiv v)

variable {G : B × E → W} {O : Set B} {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ}

/-- The derivative along the product. -/
theorem slope_planes (h : IsTameFamily G O) (b : B) (p v : PlaneSpace E N) :
    slope (fun q : B × PlaneSpace E N => G (q.1, q.2.fst)) (b, p) v = slope G (b, p.fst) v.fst := by
  have h1 := (h.differentiable b p.fst).hasFDerivAt.comp p
    (WithLp.fstL 2 ℂ E (EuclideanSpace ℂ (Fin N))).hasFDerivAt
  exact DFunLike.congr_fun h1.fderiv v

/-- **The volume forms of the products with planes.** -/
theorem isVolumeFamily_planeVolume [FiniteDimensional ℂ E] [FiniteDimensional ℂ W]
    (h : IsTameFamily G O) (hd : finrank ℂ E = d + finrank ℂ W) (hη : IsVolumeFamily G O η) :
    IsVolumeFamily (fun q : B × PlaneSpace E N => G (q.1, q.2.fst)) O (planeVolume N η) := by
  refine ⟨continuousOn_planeVolume hη.continuousOn fun q ⟨b, hb, hq, hs⟩ i =>
    ⟨b, hb, hq, fun j => ?_⟩, fun b hb p hp v hv hv0 hω => ?_⟩
  · rw [← slope_planes h]
    exact hs (i j)
  · have h1 : finrank ℂ (slope G (b, p.fst)).ker = d := (h.isRegularFibre hb).finrank_ker hd hp
    let e := finBasisOfFinrankEq ℂ _ h1
    have he : LinearIndependent ℂ fun i => (e i : E) :=
      e.linearIndependent.map' (Submodule.subtype _) (Submodule.ker_subtype _)
    have h2 : η p.fst (fun i => (e i : E)) ≠ 0 :=
      hη.ne_zero_of_linearIndependent hb hp (fun i => (e i).2) he
    let T := (slope (fun q : B × PlaneSpace E N => G (q.1, q.2.fst)) (b, p)).ker
    have hT : finrank ℂ T = d + N := by
      have h3 : finrank ℂ (PlaneSpace E N) = d + N + finrank ℂ W := by
        rw [(WithLp.linearEquiv 2 ℂ _).finrank_eq, finrank_prod, finrank_euclideanSpace_fin, hd]
        omega
      have h4 := (slope (fun q : B × PlaneSpace E N => G (q.1, q.2.fst)) (b, p) :
        PlaneSpace E N →ₗ[ℂ] W).finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.2 fun w => ?_, finrank_top, h3] at h4
      · exact Nat.add_left_cancel (h4.trans (add_comm _ _))
      · obtain ⟨v, hv⟩ := h.surjective b hb p.fst hp w
        exact ⟨WithLp.toLp 2 (v, 0), (slope_planes h b p _).trans hv⟩
    refine apply_ne_zero_of_isotropic hT (w := Fin.append (fun i => WithLp.toLp 2 ((e i : E), 0))
      fun k => WithLp.toLp 2 (0, EuclideanSpace.single k 1)) (fun i => ?_) ?_ hv hv0 hω
    · refine (slope_planes h b p _).trans (Fin.addCases (fun i => ?_) (fun k => ?_) i)
      · rw [Fin.append_left]
        exact (e i).2
      · rw [Fin.append_right]
        exact map_zero _
    · rwa [planeVolume_append, one_pow, one_mul]

end SymplecticKhovanov
