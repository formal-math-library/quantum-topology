import Canon.Lemmas.FurtherTheory.StolzTeichner.CirclePairing
import Canon.Lemmas.FurtherTheory.StolzTeichner.ClosedSpinors
import Canon.Lemmas.FurtherTheory.StolzTeichner.GermPullback
import Canon.Lemmas.FurtherTheory.StolzTeichner.PairingUnique

/-!
# Green's formula on cylinders

For two harmonic spinors near the core of a cylinder over the point, the integrals of their product
over the two ends agree: the coefficients are complex conjugates of holomorphic functions.

## Main results

* `FurtherTheory.SuperCylinder.exists_coefficient`: the coefficient of a harmonic spinor.
* `FurtherTheory.SuperCylinder.pairing_eq`: Green's formula.
-/

open TopologicalSpace Set Topology
open scoped ContDiff ComplexConjugate

noncomputable section

namespace FurtherTheory

open CSManifold

/-- The boundary values of a function along a morphism that is defined everywhere. -/
theorem Collar.isPullback_comp_inclGerm {S M : CSManifold.{0}} {Y : Collar S} {B : Set M.space}
    {g : Hom Y.total M} {h : range Y.incl ⊆ ((LocalHom.ofHom g).domain : Set Y.total.space) ∧
      (LocalHom.ofHom g).image (range Y.incl) ⊆ B} {U : Opens M.space} {b : M.functions U}
    {a : Y.core.functions ⊤} :
    Germ.IsPullback (Germ.comp (Quot.mk _ ⟨.ofHom g, h⟩ : Germ (range Y.incl) B) Y.inclGerm) b a ↔
      ∃ hU : ∀ x, g (Y.incl x) ∈ U, (g.comp Y.incl).onOpen U hU b = a := by
  have h' : univ ⊆ ((LocalHom.ofHom (g.comp Y.incl)).domain : Set Y.core.space) ∧
      (LocalHom.ofHom (g.comp Y.incl)).image univ ⊆ B := ⟨fun _ _ => trivial, by
    rintro _ ⟨x, -, rfl⟩
    exact h.2 ⟨⟨Y.incl x.1, trivial⟩, ⟨x.1, rfl⟩, rfl⟩⟩
  have e : Germ.comp (Quot.mk _ ⟨.ofHom g, h⟩ : Germ (range Y.incl) B) Y.inclGerm =
      Quot.mk _ ⟨.ofHom (g.comp Y.incl), h'⟩ := Quot.sound (agreeNear_ofHom_comp rfl _)
  rw [e]
  exact Germ.isPullback_ofHom

/-- The integral of a holomorphic function of period one does not depend on the height. -/
theorem integral_add_eq_of_periodic {H : ℂ → ℂ} (hp : ∀ z, H (z + 1) = H z) {τ : ℂ} (hτ : 0 ≤ τ.im)
    (hH : DifferentiableOn ℂ H {z | 0 ≤ z.im ∧ z.im ≤ τ.im}) :
    ∫ t in (0 : ℝ)..1, H (τ + t) = ∫ t in (0 : ℝ)..1, H t := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn H 0 (1 + τ.im * Complex.I)
    (hH.mono fun z hz => by simpa [uIcc_of_le hτ] using hz.2)
  have h1 (y : ℝ) : H (1 + y * Complex.I) = H (y * Complex.I) := by rw [add_comm, hp]
  have h2 : Function.Periodic (fun t : ℝ => H (t + τ.im * Complex.I)) 1 := fun t => by
    change H _ = H _
    rw [Complex.ofReal_add, Complex.ofReal_one, add_right_comm, hp]
  have h3 (t : ℝ) : H (τ + t) = H ((t + τ.re : ℝ) + τ.im * Complex.I) := by
    rw [Complex.ofReal_add, add_assoc, Complex.re_add_im, add_comm]
  simp only [h3]
  rw [intervalIntegral.integral_comp_add_right fun t : ℝ => H (t + τ.im * Complex.I), zero_add,
    add_comm, h2.intervalIntegral_add_eq τ.re 0, zero_add]
  simp [h1] at h
  exact (sub_eq_zero.1 h).symm

namespace SuperCylinder

variable {U : Opens (joinOpens (cylinderOpens (p := 0) ⊤))}
  {a : (planeDomain 0 (cylinderOpens ⊤)).functions U}

/-- On the cylinder over the point the coefficient of a harmonic spinor is the complex conjugate of
a holomorphic function. -/
theorem exists_coefficient (ha : a ∈ harmonicSpinors (cylinderFamily ⊤ 0) U) :
    ∃ G : joinOpens (cylinderOpens (p := 0) ⊤) → ℂ,
      (∀ y ∈ U, HasCoefficient a (oddCoord (Fin.last 0)) y (conj (G y))) ∧
        ∀ s, DifferentiableOn ℂ (fun z => G (cover (s, z))) {z | cover (s, z) ∈ U} := by
  have key : ∀ y ∈ U, ∃ c : ℝ, y ∈ (branchChart ⊤ 0 c).domain ∧ ∃ f : ℂ → ℂ, ∀ᶠ y' in 𝓝 y,
      ∃ L : ℂ →L[ℝ] ℂ, HasCoefficient a (branchChart ⊤ 0 c).coords.θ y'
        (f (branch c (splitPlane 0 y'.1).2)) ∧
          HasFDerivAt f L (branch c (splitPlane 0 y'.1).2) ∧ L 1 - Complex.I * L Complex.I = 0 :=
    fun y hy => by
      obtain ⟨c, hc⟩ := exists_branchChart ⊤ 0 y
      obtain ⟨f, hf⟩ := ha.2 _ ⟨c, rfl⟩ y hc hy
      refine ⟨c, hc, f, ?_⟩
      filter_upwards [hf, (branchChart ⊤ 0 c).domain.2.mem_nhds hc] with y' ⟨w, L, hw, h⟩ hy'
      obtain rfl := hw.unique hy' (hasValue_planeFunction (q := 0) (contDiffOn_branch c) y' hy')
      exact ⟨L, h.1, h.2.1, dirac_eq_zero_iff_apply.1 h.2.2⟩
  have : ∀ y, ∃ r : ℂ, y ∈ U → HasCoefficient a (oddCoord (Fin.last 0)) y (conj r) := fun y => by
    by_cases hy : y ∈ U
    · obtain ⟨c, hc, f, hf⟩ := key y hy
      obtain ⟨L, hL, -⟩ := hf.self_of_nhds
      exact ⟨conj (f _), fun _ => (Complex.conj_conj (f _)).symm ▸ hL.of_restrict_right⟩
    · exact ⟨0, fun h => (hy h).elim⟩
  choose G hG using this
  refine ⟨G, hG, fun s z hz => ?_⟩
  obtain ⟨c, hc, f, hf⟩ := key _ hz
  have hc' : wind z * wind (-c) ∈ Complex.slitPlane := by
    have : (splitPlane 0 (cover (s, z)).1).2 * wind (-c) ∈ Complex.slitPlane := hc.2
    rwa [splitPlane_cover] at this
  obtain ⟨n, hn⟩ := exists_int_add (f := id) (g := fun z => branch c (wind z)) (y := z)
    continuousAt_id (ContinuousAt.comp (g := branch c) (contDiffAt_branch hc').continuousAt
      contDiff_wind.continuous.continuousAt) (.of_forall fun z => wind_branch c (wind_ne_zero z))
  have hs : Continuous fun z => cover (s, z) :=
    continuous_cover.comp (continuous_const.prodMk continuous_id)
  have hf' := hs.continuousAt.eventually hf
  have e : (fun z => G (cover (s, z))) =ᶠ[𝓝 z] fun z => conj (f (n + z)) := by
    filter_upwards [hn, hf', hs.continuousAt.eventually (U.2.mem_nhds hz),
      hs.continuousAt.eventually ((branchChart ⊤ 0 c).domain.2.mem_nhds hc)]
      with w hw ⟨L, hL, _⟩ hU hw'
    rw [splitPlane_cover, hw] at hL
    exact (Complex.conj_conj _).symm.trans (congrArg conj (EuclideanFamily.coefficient_unique
      (Y := cylinderFamily ⊤ 0) isPoint_superDomain ⟨c, rfl⟩
        ((hG _ hU).restrict_right le_top hw') hL))
  obtain ⟨L, -, hL, hL'⟩ := hf'.self_of_nhds
  rw [splitPlane_cover, hn.self_of_nhds] at hL
  exact (((differentiableAt_conj hL hL').comp z
    (differentiableAt_id.const_add _)).congr_of_eventuallyEq e).differentiableWithinAt

theorem translate_theta {p q : ℕ} {V : Opens (EuclideanSpace ℝ (Fin p))}
    {τ : EuclideanSpace ℝ (Fin p) → ℂ} (hτ : ContDiffOn ℝ ∞ τ V) :
    (translate q hτ).onGlobal (oddCoord (Fin.last q)) = oddCoord (Fin.last q) :=
  Subtype.ext (funext fun _ => ExteriorAlgebra.map_apply_ι _ _)

/-- The coefficient of the boundary values of a spinor on the cylinder. -/
theorem hasCoefficient_boundary {g : Hom (circle ⊤ 0).total (planeDomain 0 (cylinderOpens ⊤))}
    (hg : g.onGlobal (oddCoord (Fin.last 0)) = oddCoord (Fin.last 0)) {F : _ → ℂ}
    (hF : ∀ y ∈ U, HasCoefficient a (oddCoord (Fin.last 0)) y (F y))
    {a' : (circle ⊤ 0).core.functions ⊤} (h : ∃ hU : ∀ x, g ((circle ⊤ 0).incl x) ∈ U,
      (g.comp (circle ⊤ 0).incl).onOpen U hU a = a') (t : ℝ) :
    HasCoefficient a' circleTheta (circlePoint t) (F (g (circlePoint t).1)) := by
  obtain ⟨hU, rfl⟩ := h
  have e : (g.comp (circle ⊤ 0).incl).onGlobal (oddCoord (Fin.last 0)) = circleTheta :=
    (g.onGlobal_comp (circle ⊤ 0).incl _).trans (congrArg (circle ⊤ 0).incl.onGlobal hg)
  exact e ▸ (hF _ (hU _)).onOpen (g.comp (circle ⊤ 0).incl) hU

variable {τ : EuclideanSpace ℝ (Fin 0) → ℂ}
  {hτ : ContDiffOn ℝ ∞ τ (⊤ : Opens (EuclideanSpace ℝ (Fin 0)))}
  {h0 : ∀ s : (⊤ : Opens (EuclideanSpace ℝ (Fin 0))), 0 ≤ (τ s).im}

/-- Green's formula: for two harmonic spinors near the core of a cylinder over the point, the
integrals of their product over the two ends agree. -/
theorem pairing_eq {U : Opens (cylinder 0 hτ h0).surface.total.space}
    (hU : (cylinder 0 hτ h0).core ⊆ U) {a b} (ha : a ∈ harmonicSpinors (cylinder 0 hτ h0).surface U)
    (hb : b ∈ harmonicSpinors (cylinder 0 hτ h0).surface U)
    {a₀ a₁ b₀ b₁ : (circle ⊤ 0).core.oddFunctions ⊤}
    (ha₀ : ((cylinder 0 hτ h0).incoming.comp (circle ⊤ 0).inclGerm).IsPullback a a₀.1)
    (ha₁ : ((cylinder 0 hτ h0).outgoing.comp (circle ⊤ 0).inclGerm).IsPullback a a₁.1)
    (hb₀ : ((cylinder 0 hτ h0).incoming.comp (circle ⊤ 0).inclGerm).IsPullback b b₀.1)
    (hb₁ : ((cylinder 0 hτ h0).outgoing.comp (circle ⊤ 0).inclGerm).IsPullback b b₁.1) {w₀ w₁ : ℂ}
    (h₀ : (circle ⊤ 0).IsPairing a₀ b₀ w₀) (h₁ : (circle ⊤ 0).IsPairing a₁ b₁ w₁) : w₀ = w₁ := by
  obtain ⟨F, hF, hF'⟩ := exists_coefficient (U := U) (a := a) ha
  obtain ⟨G, hG, hG'⟩ := exists_coefficient (U := U) (a := b) hb
  let s : (⊤ : Opens (EuclideanSpace ℝ (Fin 0))) := ⟨0, trivial⟩
  have hs (t : ℝ) : translate 0 hτ (circlePoint t).1 = cover (s, τ s + t) := translate_cover 0 hτ _
  have h₀ := h₀.unique isPoint_superDomain (isPairing_circle
    (fun t => hs t ▸ hasCoefficient_boundary (translate_theta hτ) hF
      (Collar.isPullback_comp_inclGerm.1 ha₀) t)
    (fun t => hs t ▸ hasCoefficient_boundary (translate_theta hτ) hG
      (Collar.isPullback_comp_inclGerm.1 hb₀) t))
  have h₁ := h₁.unique isPoint_superDomain (isPairing_circle
    (hasCoefficient_boundary (g := .id _) rfl hF (Collar.isPullback_comp_inclGerm.1 ha₁))
    (hasCoefficient_boundary (g := .id _) rfl hG (Collar.isPullback_comp_inclGerm.1 hb₁)))
  have hp (z : ℂ) : cover (s, z + 1) = cover (s, z) :=
    cover_congr s (wind_eq_iff.2 ⟨1, by rw [Int.cast_one]⟩)
  simp only [← map_mul] at h₀ h₁
  rw [h₀, h₁, intervalIntegral.intervalIntegral_conj, intervalIntegral.intervalIntegral_conj,
    integral_add_eq_of_periodic (H := fun z => F (cover (s, z)) * G (cover (s, z)))
      (fun z => by rw [hp]) (h0 s)]
  · rfl
  refine ((hF' s).mul (hG' s)).mono fun z hz => hU ((mem_core_cylinder 0 hτ h0).2 ?_)
  rwa [cylinderHeight_cover, param_cover]

end SuperCylinder

end FurtherTheory

end
