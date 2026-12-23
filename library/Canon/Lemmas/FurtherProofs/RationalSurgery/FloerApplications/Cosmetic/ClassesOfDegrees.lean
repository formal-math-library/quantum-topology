/-
Two fields whose transition classes differ by classes of the two sides have one class.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerApplications.Cosmetic.LevelExtension
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.TransitionFactors

/-!
# Equal classes from degrees

If the transition classes of two fields differ by a class of degree zero along the circles of the
lower side and one of degree zero along those of the upper side, the fields have one class.

## Main results

* `FarFloer.Cosmetic.mk_eq_mk_of_degreeKer`: the fields have one class.
-/

open scoped Manifold ContDiff Topology
open Set Function PoleDegree EulerVect FloerAnalysis.SpinClass
  FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass

noncomputable section

namespace FurtherProofs.RationalSurgery.FarFloer.Cosmetic

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace R3 M] [IsManifold (𝓡 3) ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} {g g' : ℕ}
  {w w' : ∀ q : M, TangentSpace (𝓡 3) q}

/-- **One class.**  The classes are equal when the difference of the transition classes is a sum
of classes of degree zero along the two families of circles. -/
theorem mk_eq_mk_of_degreeKer (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (F : LowerFlow w g) (G : LowerFlow w' g') (hcov : F.below ∪ G.below = univ)
    (hint : F.below ∩ G.below = F.level) (hlev : G.level = F.level)
    {a : Fin g → C(Circle, F.level)} {b : Fin g' → C(Circle, F.level)}
    (ha : ∀ i, Injective (a i)) (hb : ∀ j, Injective (b j))
    (har : ∀ i, range (Subtype.val ∘ a i) = F.circle i)
    (hbr : ∀ j, range (Subtype.val ∘ b j) = G.circle j) {z : M} (hz : z ∈ F.level)
    (hza : ∀ i, z ∉ F.circle i) (hzb : ∀ j, z ∉ G.circle j)
    {u u' : ∀ x : M, TangentSpace (𝓡 3) x}
    (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
    (hu' : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u') {s₁ s₂ t₁ t₂ : M → ℂ × ℂ}
    (hs₁ : ContinuousOn s₁ F.below) (hs₂ : ContinuousOn s₂ G.below)
    (ht₁ : ContinuousOn t₁ F.below) (ht₂ : ContinuousOn t₂ G.below)
    (l₁ : ∀ q ∈ F.below, IsSpinor (frameCoord he q (u q)) (s₁ q) ∧ s₁ q ≠ 0)
    (l₂ : ∀ q ∈ G.below, IsSpinor (frameCoord he q (u q)) (s₂ q) ∧ s₂ q ≠ 0)
    (l₁' : ∀ q ∈ F.below, IsSpinor (frameCoord he q (u' q)) (t₁ q) ∧ t₁ q ≠ 0)
    (l₂' : ∀ q ∈ G.below, IsSpinor (frameCoord he q (u' q)) (t₂ q) ∧ t₂ q ≠ 0)
    {c c' : C(F.level, Circle)}
    (hc : ∀ q : F.level, spinorFactor (s₁ q) (s₂ q) = ‖spinorFactor (s₁ q) (s₂ q)‖ * c q)
    (hc' : ∀ q : F.level, spinorFactor (t₁ q) (t₂ q) = ‖spinorFactor (t₁ q) (t₂ q)‖ * c' q)
    {x : Bruschlinsky.H1 F.level} (hx : x ∈ degreeKer a)
    (hxb : Bruschlinsky.cls c - Bruschlinsky.cls c' - x ∈ degreeKer b) :
    Manifold.VectorFieldClass.mk u hu = Manifold.VectorFieldClass.mk u' hu' := by
  have hlb : ∀ q ∈ F.level, q ∈ F.below ∧ q ∈ G.below := fun q hq => hint.ge hq
  set φ : M → ℂ := fun q => spinorFactor (s₁ q) (s₂ q)
  set φ' : M → ℂ := fun q => spinorFactor (t₁ q) (t₂ q)
  have hne : ∀ {n : M → ℝ × ℂ} {r₁ r₂ : M → ℂ × ℂ}, (∀ q, n q ≠ 0) →
      (∀ q ∈ F.below, IsSpinor (n q) (r₁ q) ∧ r₁ q ≠ 0) →
      (∀ q ∈ G.below, IsSpinor (n q) (r₂ q) ∧ r₂ q ≠ 0) →
      ∀ q ∈ F.level, spinorFactor (r₁ q) (r₂ q) ≠ 0 := fun {n r₁ r₂} hn h1 h2 q hq e =>
    (h2 q (hlb q hq).2).2 (by
      rw [eq_spinorFactor (hn q) (h1 q (hlb q hq).1).1 (h1 q (hlb q hq).1).2 (h2 q (hlb q hq).2).1,
        e]
      simp)
  have hφ0 : ∀ q ∈ F.level, φ q ≠ 0 := hne (fun q => frameCoord_ne_zero he (hu.2.1 q)) l₁ l₂
  have hφ0' : ∀ q ∈ F.level, φ' q ≠ 0 := hne (fun q => frameCoord_ne_zero he (hu'.2.1 q)) l₁' l₂'
  have hφc : ∀ {r₁ r₂ : M → ℂ × ℂ}, ContinuousOn r₁ F.below → ContinuousOn r₂ G.below →
      (∀ q ∈ F.below, r₁ q ≠ 0) → ContinuousOn (fun q => spinorFactor (r₁ q) (r₂ q)) F.level :=
    fun h1 h2 h0 => continuousOn_spinorFactor (h1.mono fun q hq => (hlb q hq).1)
      (h2.mono fun q hq => (hlb q hq).2) fun q hq => h0 q (hlb q hq).1
  obtain ⟨v, rfl⟩ := Bruschlinsky.cls_surjective x
  obtain ⟨A, B, hA, hA0, hB, hB0, hAB, -⟩ := exists_extensions_quotient F G hlev ha hb har hbr hz
    hza hzb (φ := fun q => φ q / φ' q)
    ((hφc hs₁ hs₂ fun q hq => (l₁ q hq).2).div (hφc ht₁ ht₂ fun q hq => (l₁' q hq).2) hφ0')
    (fun q hq => div_ne_zero (hφ0 q hq) (hφ0' q hq)) (u := c / c') (v := v)
    (fun q => by
      simp only [ContinuousMap.div_apply, Circle.coe_div, norm_div, Complex.ofReal_div]
      conv_lhs => rw [show φ q = ‖φ q‖ * (c q : ℂ) from hc q,
        show φ' q = ‖φ' q‖ * (c' q : ℂ) from hc' q]
      ring) hx (by rw [Bruschlinsky.cls_div]; simpa using neg_mem hxb)
  refine mk_eq_mk_of_factor he hu hu' F.isClosed_below G.isClosed_below hcov hs₁ hs₂ ht₁ ht₂ l₁
    l₂ l₁' l₂' hA hA0 hB hB0 fun q hq => ?_
  rw [hAB q (hint ▸ hq)]
  have := hφ0' q (hint ▸ hq)
  show B q * φ q = φ q / φ' q * B q * φ' q
  field_simp

end FurtherProofs.RationalSurgery.FarFloer.Cosmetic

end
