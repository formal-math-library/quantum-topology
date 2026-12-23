/-
Products of a torus and the circle as products with another rotation.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.FibreCircle
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.SameClass
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.CircleSection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Independence.Moves
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.Proofs.AddedCircle
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.Split
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Weights
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Visible.Proofs.CrossedSurfaces
import Canon.Lemmas.Surface.TorusType

/-!
# Products with a torus of orbits

The marked surface of a product of a surface and the circle is a torus of orbits.  The second
surface meets each orbit once, so in its class there is a surface that is crossed once by each
orbit.  It becomes odd, if necessary, when the torus is added to it.

## Main results

* `InstantonKnot.IsFreeCircleAction.mfderiv_ne_zero`,
  `InstantonKnot.IsFreeCircleAction.isConnected_fibre`: maps that turn with an action.
* `InstantonKnot.Marked.IsRotation.isOfType_torus`: fibres made of orbits are tori.
* `InstantonKnot.Marked.IsProduct.exists_isTwistedProduct`: the other rotation.
-/

open scoped Manifold ContDiff
open Set
open FurtherProofs.PropertyP (IsCircleMap)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- **A connected regular fibre made of orbits** is a torus. -/
theorem Marked.IsRotation.isOfType_torus {A : Marked} {act : Circle → A.Y → A.Y}
    (h : A.IsRotation act) (hc : IsConnected {y | A.surface y = 1}) {τ : A.Y → ℂ}
    (hτ : IsCircleMap τ) (hr : ∀ y, τ y = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℂ) τ y ≠ 0)
    (hcon : IsConnected {y | τ y = 1}) (hinv : ∀ c y, τ (act c y) = τ y) :
    Surface.IsOfType {y | τ y = 1} 1 0 0 := by
  obtain ⟨S, _, _, _, _, _, _, -, F, -, -, hF, -⟩ := h.exists_diffeomorph hc
  let e (s : S) : ℂ := τ (F (s, 1))
  have he : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ e :=
    hτ.contMDiff.comp (F.contMDiff.comp (contMDiff_id.prodMk contMDiff_const))
  have h1 (s : S) (b : Circle) : τ (F (s, b)) = e s := by
    rw [← hinv b⁻¹, hF, inv_mul_cancel]
  have h2 (y : A.Y) : τ y = e (F.symm y).1 :=
    (congrArg τ (F.apply_symm_apply y).symm).trans (h1 _ _)
  have h3 (s : S) (hs : e s = 1) : mfderiv (𝓡 2) 𝓘(ℝ, ℂ) e s ≠ 0 := fun h0 => by
    refine hr (F (s, 1)) hs ?_
    have h4 : HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℂ) e (F.symm (F (s, 1))).1 0 := by
      rw [F.symm_apply_apply]
      exact h0 ▸ (he.mdifferentiableAt (by simp)).hasMFDerivAt
    have h5 := h4.comp (F (s, 1))
      ((contMDiff_fst.comp F.symm.contMDiff).mdifferentiableAt (by simp)).hasMFDerivAt
    rw [ContinuousLinearMap.zero_comp] at h5
    exact (h5.congr_of_eventuallyEq (.of_forall h2)).mfderiv
  have h4 : IsConnected {s | e s = 1} := by
    convert hcon.image (fun y => (F.symm y).1) (by fun_prop)
    ext s
    exact ⟨fun hs => ⟨F (s, 1), hs, by simp⟩, fun ⟨y, hy, h⟩ => h ▸ (h2 y).symm.trans hy⟩
  obtain ⟨φ⟩ := nonempty_homeomorph_circle_of_fibre he (fun _ => hτ.norm_eq_one _) h3 h4
  exact Surface.isOfType_torus.of_homeomorph
    { toFun := fun p => ⟨F (φ.symm p.1, p.2), (h1 _ _).trans (φ.symm p.1).2⟩
      invFun := fun y => (φ ⟨(F.symm y).1, (h2 y).symm.trans y.2⟩, (F.symm y).2)
      left_inv := fun p => by simp
      right_inv := fun y => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }

section Fibres

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {act : Circle → Y → Y} {θ : Y → ℂ}

/-- A map to the circle that turns with an action is regular. -/
theorem IsFreeCircleAction.mfderiv_ne_zero (hact : IsFreeCircleAction act univ)
    (hθ : IsCircleMap θ) (h : ∀ (c : Circle) y, θ (act c y) = c * θ y) (y : Y) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℂ) θ y ≠ 0 := fun h0 => by
  let γ (t : ℝ) : Y := act (Circle.exp t) y
  have hγ : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ γ :=
    hact.contMDiff.comp (contMDiff_circleExp.prodMk contMDiff_const)
  have hγ0 : γ 0 = y := by
    simp only [γ, Circle.exp_zero]
    exact hact.one y trivial
  have h2 := (hθ.contMDiff.mdifferentiable (by simp) (γ 0)).hasMFDerivAt.comp (0 : ℝ)
    (hγ.mdifferentiable (by simp) 0).hasMFDerivAt
  have h3 : HasDerivAt (fun t : ℝ => Complex.exp (t * Complex.I) * θ y) (Complex.I * θ y) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).cexp.mul_const (θ y)
  have h4 : θ ∘ γ = fun t : ℝ => Complex.exp (t * Complex.I) * θ y :=
    funext fun t => (h _ y).trans (by rw [Circle.coe_exp])
  rw [h4, hγ0, h0] at h2
  have h5 : HasFDerivAt (fun t : ℝ => Complex.exp (t * Complex.I) * θ y) (0 : ℝ →L[ℝ] ℂ) 0 :=
    h2.hasFDerivAt
  exact mul_ne_zero Complex.I_ne_zero (norm_ne_zero_iff.1 ((hθ.norm_eq_one y).symm ▸ one_ne_zero))
    (h3.unique h5.hasDerivAt)

/-- The fibres of a map to the circle that turns with an action are connected. -/
theorem IsFreeCircleAction.isConnected_fibre [ConnectedSpace Y] (hact : IsFreeCircleAction act univ)
    (hθ : IsCircleMap θ) (h : ∀ (c : Circle) y, θ (act c y) = c * θ y) :
    IsConnected {y | θ y = 1} := by
  let η (y : Y) : Circle := ⟨θ y, by simp [Submonoid.unitSphere, hθ.norm_eq_one]⟩
  have hη : Continuous η := hθ.contMDiff.continuous.subtype_mk _
  have hc : Continuous fun y => act (η y)⁻¹ y :=
    hact.contMDiff.continuous.comp (hη.inv.prodMk continuous_id)
  convert isConnected_range hc
  ext y
  refine ⟨fun hy => ⟨y, ?_⟩, ?_⟩
  · have h1 : η y = 1 := Circle.ext hy
    simp only [h1, inv_one]
    exact hact.one y trivial
  · rintro ⟨x, rfl⟩
    exact (h _ _).trans (congrArg ((↑) : Circle → ℂ) (inv_mul_cancel (η x)))

end Fibres

open PropertyP InstantonFloer.Admissible in
/-- **A product is a twisted product** of its torus with the circle of its second surface. -/
theorem Marked.IsProduct.exists_isTwistedProduct {A : Marked} (hA : A.IsProduct) :
    IsOddSurface A.curve A.surface 1 ∧ ∃ (g : ℕ) (θ : A.Y → ℂ) (hθ : IsOddSurface A.curve θ g),
      (hθ.marked A.orientation).IsTwistedProduct g ∧ (SameClassOn univ A.grading θ ∨
        SameClassOn univ (fun y => A.grading y * A.surface y) θ) := by
  obtain ⟨act, hact, -, hs, hcon, -, hgr⟩ := hA
  obtain ⟨n, c, h1, h2, h3, h4⟩ := A.isTransverseCurve
  have hc : IsCircles A.curve c := ⟨h1, h2, h3, fun k t => (h4 k t).1⟩
  obtain ⟨θ, hθ, hsame, hturn⟩ := hact.exists_isCircleMap A.isCircleMap_grading hgr
  have key {θ : A.Y → ℂ} (hθ : IsCircleMap θ) (ht : ∀ (c : Circle) y, θ (act c y) = c * θ y)
      (ho : IsOdd A.curve θ) : IsOddSurface A.curve A.surface 1 ∧
        ∃ (g : ℕ) (η : A.Y → ℂ) (hη : IsOddSurface A.curve η g),
          (hη.marked A.orientation).IsTwistedProduct g ∧ SameClassOn univ θ η := by
    obtain ⟨g, hg⟩ := exists_isOfType_fibre A.orientation hθ
      (fun y _ => hact.mfderiv_ne_zero hθ ht y) (hact.isConnected_fibre hθ ht)
    obtain ⟨α, hη⟩ := ho.exists_isOddSurface_of_isOfType hθ
      (fun y _ => hact.mfderiv_ne_zero hθ ht y) hg
    have hrot : (hη.marked A.orientation).IsRotation act :=
      ⟨hact, fun c y => (congrArg _ (ht c y)).trans (mul_left_comm _ _ _)⟩
    have hreg (y : A.Y) (hy : A.surface y = 1) : mfderiv (𝓡 3) 𝓘(ℝ, ℂ) A.surface y ≠ 0 :=
      InstantonKnot.mfderiv_ne_zero hy (A.regular_surface y hy)
    have hS : IsOddSurface A.curve A.surface 1 :=
      ⟨A.isCircleMap_surface, hreg,
        hrot.isOfType_torus (isConnected_iff_connectedSpace.2 hη.isOfType.connectedSpace)
          A.isCircleMap_surface hreg hcon hs, A.isTransverseCurve, A.odd_ncard⟩
    refine ⟨hS, g, _, hη, ⟨hη, act, hrot, A.surface, hS, hs⟩, .const_mul ?_ _ _⟩
    rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
  choose m hm using fun k => exists_hasDegree_circle hθ (c k)
  choose q hq using fun k => exists_hasDegree_circle A.isCircleMap_surface (c k)
  have hodd := (hc.odd_ncard_iff A.isCircleMap_surface A.isTransverseCurve hq).1 A.odd_ncard
  by_cases ho : Odd (∑ k, m k)
  · obtain ⟨hS, g, η, hη, hT, h⟩ := key hθ hturn ⟨n, c, m, hc, hm, ho⟩
    exact ⟨hS, g, η, hη, hT, .inl (hsame.trans h)⟩
  · obtain ⟨hS, g, η, hη, hT, h⟩ := key (hθ.mul A.isCircleMap_surface)
      (fun c y => by rw [hturn, hs, mul_assoc])
      ⟨n, c, fun k => m k + q k, hc, fun k => (hm k).mul (hq k), by
        rw [Finset.sum_add_distrib]
        grind⟩
    obtain ⟨f, hf, hfe⟩ := hsame
    refine ⟨hS, g, η, hη, hT, .inr (.trans ⟨f, hf, fun y hy => ?_⟩ h)⟩
    rw [hfe y hy]
    ring

end FurtherProofs.InstantonKnot
