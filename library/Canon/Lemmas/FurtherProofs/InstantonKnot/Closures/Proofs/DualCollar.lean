/-
Collars of surfaces given by a dual map to the circle.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.Line
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.Manifold.RegularLevelTube.Orientation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Regluing
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Collar
import Canon.Manifold.Period

/-!
# Collars of dual surfaces

A smooth map from a closed oriented 3-manifold to the circle that is regular over `1`, with
connected fibre there, is dual to the middle of an oriented collar of a closed surface.

## Main results

* `InstantonKnot.angularForm_eq_im`: the angular form over `1`.
* `InstantonKnot.exists_dualCollar`: the collar.
-/

open Set Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot

section

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- Over `1` the angular form is the differential of the imaginary part. -/
theorem angularForm_eq_im {θ : M → ℂ} {x : M} (hx : θ x = 1) (v : TangentSpace I x) :
    Manifold.angularForm I θ x (fun _ => v) =
      (2 * Real.pi)⁻¹ * (show ℂ from mfderiv I 𝓘(ℝ, ℂ) θ x v).im := by
  have h : Manifold.angularForm I θ x (fun _ => v) = (2 * Real.pi)⁻¹ *
    (starRingEnd ℂ (θ x) * (show ℂ from mfderiv I 𝓘(ℝ, ℂ) θ x v)).im := rfl
  rw [h, hx, map_one, one_mul]

/-- Where the angular form does not vanish, the differential does not vanish. -/
theorem mfderiv_ne_zero {θ : M → ℂ} {x : M} (hx : θ x = 1) (h : Manifold.angularForm I θ x ≠ 0) :
    mfderiv I 𝓘(ℝ, ℂ) θ x ≠ 0 := fun h0 => by
  refine h (ContinuousAlternatingMap.ext fun v => ?_)
  have hv : v = fun _ => v 0 := funext fun i => congrArg v (Subsingleton.elim _ _)
  rw [hv, angularForm_eq_im hx, h0]
  exact mul_zero _

/-- The differential of the imaginary part. -/
theorem mfderiv_im {θ : M → ℂ} {x : M} (hθ : MDifferentiableAt I 𝓘(ℝ, ℂ) θ x)
    (v : TangentSpace I x) : (show ℝ from mfderiv I 𝓘(ℝ, ℝ) (fun y => (θ y).im) x v) =
      (show ℂ from mfderiv I 𝓘(ℝ, ℂ) θ x v).im := by
  have h : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) Complex.imCLM (θ x) :=
    Complex.imCLM.differentiableAt.mdifferentiableAt
  have := mfderiv_comp_apply x h hθ v
  rw [mfderiv_eq_fderiv, Complex.imCLM.fderiv] at this
  exact this

end

variable {S Y : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

/-- The line as an open interval about zero. -/
def squeeze (ρ t : ℝ) : ℝ := 2 * ρ / Real.pi * Real.arctan t

theorem squeeze_mem {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) : squeeze ρ t ∈ Ioo (-ρ) ρ := by
  have hc : 0 < 2 * ρ / Real.pi := by positivity
  have h1 := mul_lt_mul_of_pos_left (Real.arctan_lt_pi_div_two t) hc
  have h2 := mul_lt_mul_of_pos_left (Real.neg_pi_div_two_lt_arctan t) hc
  have h3 : 2 * ρ / Real.pi * (Real.pi / 2) = ρ := by field_simp
  constructor <;> unfold squeeze <;> linarith

theorem strictMono_squeeze {ρ : ℝ} (hρ : 0 < ρ) : StrictMono (squeeze ρ) := fun _ _ h =>
  mul_lt_mul_of_pos_left (Real.arctan_strictMono h) (by positivity)

@[simp]
theorem squeeze_zero (ρ : ℝ) : squeeze ρ 0 = 0 := by simp [squeeze]

theorem isLocalDiffeomorph_squeeze {ρ : ℝ} (hρ : 0 < ρ) :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (squeeze ρ) := fun t => by
  have hd : HasDerivAt (squeeze ρ) (2 * ρ / Real.pi * (1 / (1 + t ^ 2))) t :=
    (Real.hasDerivAt_arctan t).const_mul _
  have h0 : 2 * ρ / Real.pi * (1 / (1 + t ^ 2)) ≠ 0 := by positivity
  refine Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
    (.of_forall fun _ => (contDiff_const.mul Real.contDiff_arctan).contDiffAt) hd.hasFDerivAt
      ⟨fun a b h => mul_right_cancel₀ h0 h, fun b => ⟨b / _, div_mul_cancel₀ b h0⟩⟩

/-- A collar by which the angle is the height gives an open collar. -/
theorem _root_.FurtherProofs.PropertyP.IsCollar.exists_openCollar [T2Space Y] {θ : Y → ℂ}
    {J : S × ℝ → Y} {ρ : ℝ} (h : PropertyP.IsCollar θ J ρ) (hρ : ρ < Real.pi) (hθ : Continuous θ)
    (hn : ∀ y, ‖θ y‖ = 1) :
    let u : S × ℝ → Y := fun p => J (p.1, squeeze ρ p.2)
    IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ u ∧ IsOpenEmbedding u ∧ IsDual θ u := by
  intro u
  have hm := squeeze_mem h.pos
  have hu : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ u := fun ⟨p, t⟩ =>
    ((((Diffeomorph.refl (𝓡 2) S ∞).isLocalDiffeomorph p).prodMap
      (isLocalDiffeomorph_squeeze h.pos t)).comp (𝓡 3) Y
        (h.isLocalDiffeomorphAt p _ (hm t)) :)
  have hi : Injective u := fun ⟨p, t⟩ ⟨p', t'⟩ he => by
    have h1 := Prod.mk.inj (h.injOn ⟨trivial, hm t⟩ ⟨trivial, hm t'⟩ he)
    exact Prod.ext h1.1 ((strictMono_squeeze h.pos).injective h1.2)
  have ht : ∀ p t, θ (u (p, t)) = Complex.exp (squeeze ρ t * Complex.I) := fun p t =>
    h.apply_eq p _ (hm t)
  have him : ∀ p t, (θ (u (p, t))).im = Real.sin (squeeze ρ t) := fun p t => by
    rw [ht, Complex.exp_ofReal_mul_I_im]
  refine ⟨hu, .of_continuous_injective_isOpenMap hu.contMDiff.continuous hi
    hu.isLocalHomeomorph.isOpenMap, ⟨hθ, hn, fun y => ⟨fun hy => ?_, ?_⟩, fun p => ?_, fun p => ?_⟩⟩
  · obtain ⟨s, hs⟩ := h.exists_eq y (by simpa [hy] using h.pos)
    exact ⟨s, by simpa [u, hy] using hs⟩
  · rintro ⟨p, rfl⟩
    simp [ht]
  · filter_upwards [self_mem_nhdsWithin] with t (h0 : 0 < t)
    rw [him]
    exact Real.sin_pos_of_pos_of_lt_pi (squeeze_zero ρ ▸ strictMono_squeeze h.pos h0)
      ((hm t).2.trans hρ)
  · filter_upwards [self_mem_nhdsWithin] with t (h0 : t < 0)
    rw [him]
    exact Real.sin_neg_of_neg_of_neg_pi_lt (squeeze_zero ρ ▸ strictMono_squeeze h.pos h0)
      (by linarith [(hm t).1])

/-- A collar of a connected surface in an oriented 3-manifold gives the surface an orientation. -/
theorem exists_orientation_of_collar [IsManifold (𝓡 2) ∞ S] [ConnectedSpace S]
    [IsManifold (𝓡 3) ∞ Y] (oY : Manifold.Orientation (𝓡 3) Y) {u : S × ℝ → Y}
    (hu : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ u) :
    ∃ o : Manifold.Orientation (𝓡 2) S, (o.prod Manifold.lineOrientation).Preserves oY u := by
  let F : ℝ × S → Y := u ∘ Prod.swap
  have hF : IsLocalDiffeomorph (𝓘(ℝ).prod (𝓡 2)) (𝓡 3) ∞ F := fun p =>
    ((Diffeomorph.prodComm 𝓘(ℝ) (𝓡 2) ℝ S ∞).isLocalDiffeomorph p).comp (𝓡 3) Y (hu _)
  have hFc : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 3) 1 F := hF.contMDiff.of_le (by simp)
  have hb : ∀ p, Bijective (mfderiv (𝓘(ℝ).prod (𝓡 2)) (𝓡 3) F p) := fun p =>
    ((hF p).mfderivToContinuousLinearEquiv (by simp)).bijective
  obtain ⟨o, ho⟩ := Manifold.Orientation.exists_eq_prod_right Manifold.lineOrientation 0
    (oY.comap F hFc hb)
  obtain ⟨p⟩ : Nonempty S := inferInstance
  have h0 : (Manifold.lineOrientation.prod o).PreservesAt oY F (0, p) := by
    obtain ⟨A, hA, hAo⟩ := Manifold.Orientation.preserves_comap oY F hFc hb (0, p)
    exact ⟨A, hA, by rw [← ho p]; exact hAo⟩
  have h1 : (Manifold.lineOrientation.prod o).Preserves oY F := fun q =>
    Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
      isPreconnected_univ (fun q _ => hF q) trivial h0 trivial
  have h2 : (o.prod Manifold.lineOrientation).Preserves (Manifold.lineOrientation.prod o)
      Prod.swap := Manifold.Orientation.preserves_prod_swap_of_even o _ (by simp)
  exact ⟨o, fun q => Manifold.Orientation.PreservesAt.comp (g := F) (f := Prod.swap) (h1 _) (h2 q)
    (hF.contMDiff.mdifferentiable (by simp) _)
    ((Diffeomorph.prodComm (𝓡 2) 𝓘(ℝ) S ℝ ∞).contMDiff.mdifferentiable (by simp) q)⟩

variable [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]

/-- A map to the circle that is regular over `1`, with connected fibre there, is dual to the middle
of an oriented collar. -/
theorem exists_dualCollar (oY : Manifold.Orientation (𝓡 3) Y) {θ : Y → ℂ}
    (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ) (hn : ∀ y, ‖θ y‖ = 1)
    (hreg : ∀ y, θ y = 1 → Manifold.angularForm (𝓡 3) θ y ≠ 0) (hc : IsConnected {y | θ y = 1}) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) S)
      (_ : IsManifold (𝓡 2) ∞ S) (_ : T2Space S) (_ : CompactSpace S) (_ : ConnectedSpace S)
      (o : Manifold.Orientation (𝓡 2) S) (u : S × ℝ → Y),
      IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ u ∧ IsOpenEmbedding u ∧ IsDual θ u ∧
        (o.prod Manifold.lineOrientation).Preserves oY u := by
  obtain ⟨S, _, _, _, _, _, _, J, ρ, hJ, hρ⟩ := PropertyP.exists_isCollar hθ hn
    (fun y hy => mfderiv_ne_zero hy (hreg y hy)) hc
  obtain ⟨h1, h2, h3⟩ := hJ.exists_openCollar hρ hθ.continuous hn
  obtain ⟨o, ho⟩ := exists_orientation_of_collar oY h1
  exact ⟨S, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, o, _, h1, h2, h3, ho⟩

end FurtherProofs.InstantonKnot
