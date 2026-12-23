/-
A short curve at a bounded distance from almost every point, one step below.
-/
import Canon.Lemmas.Kleinian.Gluing.ChartHom
import Canon.Lemmas.Kleinian.Gluing.Curves
import Canon.Lemmas.Kleinian.Gluing.StepCusp
import Canon.Lemmas.Kleinian.SubgroupTranslates.Kernel

/-!
# Short curves below typical points

The statement about short translations in a plane domain speaks of groups of matrices that act on
the half-plane through a chart.  A group of a disc acting in the chart of the disc becomes such a
group when a Möbius map carries the disc into the domain.  Outside the deep cusps downstairs a
typical point therefore sees, below it, an element of the disc of positive translation length that
moves a point at bounded distance very little.  That element gives a short curve near the point,
and the deep cusps, pulled up along the step, have small measure.

## Main definitions

* `Kleinian.Gluing.CurveModel.deepPoints`: the points deep in the cusps of the discs.

## Main results

* `Kleinian.Gluing.exists_short_of_conjugate`: the statement about matrices, read on a disc.
* `Kleinian.Gluing.tileMass_setOf_mem_le`: exceptional sets of the single discs together.
* `Kleinian.Gluing.CurveModel.exists_short_step`: the short curves of one step.
-/

open Complex Filter Function Hyperbolic MeasureTheory Metric Set Topology
open Kleinian.Deformation Kleinian.PoincareSeries Kleinian.SubgroupTranslates
open scoped ENNReal NNReal UpperHalfPlane MatrixGroups Pointwise

noncomputable section

namespace Kleinian.Gluing

/-- **Short translations, read on a disc.**  Let the conclusion at `τ` of the statement about
short translations in a domain `V` be known.  A group acting in a chart `k` of a disc, lifted to
matrices, becomes a group of the domain after a Möbius map `c` carrying the disc into it; so if it
is not deep in a cusp at `σ` over `τ`, an element of positive translation length moves some point
at bounded distance from `σ` at most `δ`. -/
theorem exists_short_of_conjugate {Γ H : Subgroup SL(2, ℂ)} {V : Set ℂ} {h : ℂ → ℂ} {τ : ℍ}
    {A : ℝ≥0∞} {R δ δ₀ : ℝ}
    (hplane : ∀ (G' : Subgroup SL(2, ℂ)) [MulAction G' ℍ] (k : ℂ → ℂ) (σ : ℍ) (F : Set ℍ),
      G' ≤ Γ → DifferentiableOn ℂ k {z : ℂ | 0 < z.im} → InjOn k {z : ℂ | 0 < z.im} →
      k '' {z : ℂ | 0 < z.im} ⊆ V → k σ = h τ →
      (∀ (g : G') (w : ℍ), (g : SL(2, ℂ)) 1 0 * k w + (g : SL(2, ℂ)) 1 1 ≠ 0) →
      (∀ (g : G') (w : ℍ), moebiusMap g (k w) = k ↑(g • w)) →
      (∀ g : G', ∃ M : SL(2, ℝ), ∀ w : ℍ, g • w = M • w) →
      (∀ g ∈ Γ, ∀ w : ℍ, g 1 0 * k w + g 1 1 ≠ 0 →
        moebiusMap g (k w) ∈ k '' {z : ℂ | 0 < z.im} → g ∈ G') →
      (∃ b ∈ H, b ∉ G') → (∃ a b : G', ¬Commute a b) →
      IsFundamentalDomain G' F (volume : Measure ℍ) → volume F ≤ A →
      (∀ g : G', g ≠ 1 → (∀ c > 0, ∃ w : ℍ, dist w (g • w) < c) → δ₀ ≤ dist σ (g • σ)) →
      ∃ g : G', (∃ c > 0, ∀ w : ℍ, c ≤ dist w (g • w)) ∧
        ∃ w : ℍ, dist σ w ≤ R ∧ dist w (g • w) ≤ δ)
    {G : Type*} [Group G] [MulAction G ℍ] {k : ℂ → ℂ} (L : G →* SL(2, ℂ)) (hL : Injective L)
    (c : SL(2, ℂ)) {σ : ℍ} {F : Set ℍ}
    (hk : DifferentiableOn ℂ k {z : ℂ | 0 < z.im}) (hki : InjOn k {z : ℂ | 0 < z.im})
    (hLden : ∀ (a : G) (w : ℍ), L a 1 0 * k w + L a 1 1 ≠ 0)
    (hLk : ∀ (a : G) (w : ℍ), moebiusMap (L a) (k w) = k ↑(a • w))
    (hM : ∀ a : G, ∃ M : SL(2, ℝ), ∀ w : ℍ, a • w = M • w)
    (hc : ∀ w : ℍ, c 1 0 * k w + c 1 1 ≠ 0) (hcV : ∀ w : ℍ, moebiusMap c (k w) ∈ V)
    (hcσ : moebiusMap c (k σ) = h τ) (hΓ : ∀ a : G, c * L a * c⁻¹ ∈ Γ)
    (hprecise : ∀ g ∈ Γ, ∀ w w' : ℍ, g 1 0 * moebiusMap c (k w) + g 1 1 ≠ 0 →
      moebiusMap g (moebiusMap c (k w)) = moebiusMap c (k w') → ∃ a : G, g = c * L a * c⁻¹)
    (hH : ∃ b ∈ H, ∀ a : G, b ≠ c * L a * c⁻¹) (hnc : ∃ a b : G, ¬Commute a b)
    (hF : IsFundamentalDomain G F (volume : Measure ℍ)) (hFA : volume F ≤ A)
    (hdeep : σ ∉ deepCusps G δ₀) :
    ∃ g : G, (∃ e > 0, ∀ w : ℍ, e ≤ dist w (g • w)) ∧
      ∃ w : ℍ, dist σ w ≤ R ∧ dist w (g • w) ≤ δ := by
  set f : G →* SL(2, ℂ) := (MulAut.conj c).toMonoidHom.comp L with hf
  have hfa : ∀ a, f a = c * L a * c⁻¹ := fun a => rfl
  have hfi : Injective f := (MulAut.conj c).injective.comp hL
  let e : G ≃* f.range := MonoidHom.ofInjective hfi
  have he : ∀ a : G, ((e a : f.range) : SL(2, ℂ)) = f a := fun a => rfl
  let act : MulAction f.range ℍ := MulAction.compHom ℍ e.symm.toMonoidHom
  have hsmul : ∀ (a : G) (w : ℍ), e a • w = a • w := fun a w => by
    show e.symm (e a) • w = a • w
    rw [e.symm_apply_apply]
  have hsmul' : ∀ (g : f.range) (w : ℍ), g • w = e.symm g • w := fun g w => rfl
  set k' : ℂ → ℂ := fun z => moebiusMap c (k z)
  have hk' : DifferentiableOn ℂ k' {z : ℂ | 0 < z.im} := fun z hz =>
    (hasDerivAt_moebiusMap (hc ⟨z, hz⟩)).differentiableAt.comp_differentiableWithinAt z (hk z hz)
  have hki' : InjOn k' {z : ℂ | 0 < z.im} := fun z hz w hw e =>
    hki hz hw (moebiusMap_injOn c (hc ⟨z, hz⟩) (hc ⟨w, hw⟩) e)
  have hden : ∀ (a : G) (w : ℍ), (f a) 1 0 * k' w + (f a) 1 1 ≠ 0 ∧
      moebiusMap (f a) (k' w) = k' ↑(a • w) := fun a w => by
    have h1 : (c * L a) 1 0 * k w + (c * L a) 1 1 ≠ 0 := by
      rw [denom_mul_complex (hLden a w), hLk]
      exact mul_ne_zero (hc _) (hLden a w)
    have h2 : (f a) 1 0 * k' w + (f a) 1 1 ≠ 0 := by
      have h3 := denom_mul_complex (g := f a) (h := c) (z := k w) (hc w)
      rw [show f a * c = c * L a by rw [hfa, inv_mul_cancel_right]] at h3
      exact left_ne_zero_of_mul (h3 ▸ h1)
    refine ⟨h2, ?_⟩
    rw [← moebiusMap_mul (f a) c (hc w), show f a * c = c * L a by rw [hfa, inv_mul_cancel_right],
      moebiusMap_mul c (L a) (hLden a w), hLk]
  have hnc' : ∃ a b : f.range, ¬Commute a b := by
    obtain ⟨a, b, hab⟩ := hnc
    exact ⟨e a, e b, fun h => hab (by simpa using h.map e.symm.toMonoidHom)⟩
  obtain ⟨g, ⟨e', he', hg⟩, w, hw, hgw⟩ := hplane f.range k' σ F
    (by rintro _ ⟨a, rfl⟩; exact hΓ a) hk' hki'
    (by rintro _ ⟨z, hz, rfl⟩; exact hcV ⟨z, hz⟩) hcσ
    (fun g w => by obtain ⟨a, rfl⟩ := e.surjective g; exact (hden a w).1)
    (fun g w => by obtain ⟨a, rfl⟩ := e.surjective g; rw [hsmul]; exact (hden a w).2)
    (fun g => by simpa only [hsmul'] using hM (e.symm g))
    (fun g hg w hd hmem => by
      obtain ⟨z, hz, hze⟩ := hmem
      obtain ⟨a, ha⟩ := hprecise g hg w ⟨z, hz⟩ hd hze.symm
      exact ⟨a, ha.symm⟩)
    (by
      obtain ⟨b, hb, hb'⟩ := hH
      exact ⟨b, hb, fun ⟨a, ha⟩ => hb' a ha.symm⟩)
    hnc'
    (hF.preimage_of_equiv (f := id) (Measure.QuasiMeasurePreserving.id _) (e := e)
      e.bijective fun a x => hsmul a x)
    hFA
    (fun g hg hinf => not_lt.1 fun hlt => hdeep ⟨e.symm g, fun h => hg (by
      rw [← e.apply_symm_apply g, h, map_one]), by simpa only [hsmul'] using hinf,
      by simpa only [hsmul'] using hlt⟩)
  exact ⟨e.symm g, ⟨e', he', fun v => by simpa only [hsmul'] using hg v⟩, w, hw,
    by simpa only [hsmul'] using hgw⟩

/-- Exceptional sets of the single discs have together at most the sum of their masses. -/
theorem tileMass_setOf_mem_le {J : Type*} [MeasurableSpace J] [MeasurableSingletonClass J]
    [Countable J] {h : J → ℂ → ℂ} {D : J → Set ℂ} {φ : J → ℂ → ℂ}
    (hh : ∀ k, DifferentiableOn ℂ (h k) {z : ℂ | 0 < z.im})
    (hinj : ∀ k, InjOn (h k) {z : ℂ | 0 < z.im}) (hD : ∀ k, MeasurableSet (D k))
    (hφ : ∀ k, Measurable (φ k)) {B : J → Set ℍ} (hB : ∀ k, MeasurableSet (B k)) :
    tileMass h D φ {q | q.2 ∈ B q.1} ≤
      ∑' k, ∫⁻ z in (fun τ : ℍ => h k τ) '' B k ∩ D k, ‖φ k z‖ₑ := by
  refine (tileMass_le_of_forall hh hinj hD hφ (S := fun k => (fun τ : ℍ => h k τ) '' B k)
    (fun k => (hB k).image_of_continuousOn_injOn (continuous_chart (hh k)).continuousOn
      fun a _ b _ e => UpperHalfPlane.ext (hinj k a.im_pos b.im_pos e))
    fun k σ hσ _ => mem_image_of_mem _ hσ).trans (le_of_eq ?_)
  simp only [inter_comm]

namespace CurveModel

variable {I J X : Type*} {𝒢 : GluingData I J} (Φ : CurveModel 𝒢 X)

/-- The points that a non-trivial element of the subgroup of their disc with translation length
zero moves less than `δ`. -/
def deepPoints (x : X) (δ : ℝ) : Set (J × ℍ) :=
  {q | ∃ g : Φ.sub q.1, g ≠ 1 ∧ (∀ c > 0, ∃ w, dist w (Φ.act x q.1 g w) < c) ∧
    dist q.2 (Φ.act x q.1 g q.2) < δ}

/-- An element of the subgroup that moves some point near `σ` little gives a short curve near
`σ`. -/
theorem exists_curve_of_short (hiso : ∀ x j g, Isometry (Φ.act x j g)) {x : X} {j : J}
    (g : Φ.sub j) (hg : IsLoxodromic (g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace))
    {σ w : ℍ} {R δ : ℝ} (hw : dist σ w ≤ R) (hgw : dist w (Φ.act x j g w) ≤ δ) :
    ∃ c, Φ.length x c ≤ δ ∧ Φ.Near x (2 * R + δ) (j, σ) c := by
  obtain ⟨⟨y, hy⟩, hsub⟩ := g
  refine ⟨GluingData.CurveElement.curve ⟨(j, y), hg, hy⟩,
    (Φ.length_le_elementLength x _).trans ((infDisplacement_le _ w).trans hgw),
    y, hg, hy, rfl, ?_⟩
  calc dist σ (Φ.act x j ⟨y, hy⟩ σ)
      ≤ dist σ w + dist w (Φ.act x j ⟨y, hy⟩ w) +
          dist (Φ.act x j ⟨y, hy⟩ w) (Φ.act x j ⟨y, hy⟩ σ) := dist_triangle4 _ _ _ _
    _ ≤ R + δ + R := add_le_add (add_le_add hw hgw)
        (by rw [(hiso x j _).dist_eq, dist_comm]; exact hw)
    _ = 2 * R + δ := by ring

variable [MetricSpace X] [MeasurableSpace J] {T : X → X} {Q : X → Type*}
  [∀ x, NormedAddCommGroup (Q x)] [∀ x, NormedSpace ℂ (Q x)] {θ : ∀ x, Q (T x) →ₗ[ℂ] Q x}

/-- **A short curve below a typical point.**  Suppose the deep cusps have small measure and, at
typical points whose point below is not deep in a cusp, an element of the disc below of positive
translation length moves some point at bounded distance very little.  Then below typical points
some curve as short as one likes passes at bounded distance. -/
theorem exists_short_step (m : ∀ x, Q x → Measure (J × ℍ)) (π : X → J × ℍ → J × ℍ)
    (hθ : ∀ x φ, ‖θ x φ‖ ≤ ‖φ‖)
    (hdown : ∀ x φ A, m (T x) φ (π x ⁻¹' A) ≤
      m x (θ x φ) A + ENNReal.ofReal (‖φ‖ - ‖θ x φ‖))
    (hiso : ∀ x j g, Isometry (Φ.act x j g))
    (hlox : ∀ x j (g : Φ.sub j), (∃ c > 0, ∀ w, c ≤ dist w (Φ.act x j g w)) →
      IsLoxodromic (g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace))
    (hcusp : ∀ κ > 0, ∃ δ₀ > 0, ∀ x (ψ : Q x), ‖ψ‖ ≤ 1 →
      m x ψ (Φ.deepPoints x δ₀) ≤ ENNReal.ofReal κ)
    {D : ℝ}
    (hplane : ∀ κ > 0, ∀ δ > 0, ∀ δ₀ > 0, ∃ R : ℝ, ∃ η > 0, ∀ x φ, dist x (T x) ≤ D →
      ‖φ‖ ≤ 1 → ‖φ‖ - ‖θ x φ‖ < η → ∃ B, m (T x) φ B ≤ ENNReal.ofReal κ ∧
        ∀ q ∉ B, π x q ∉ Φ.deepPoints x δ₀ → ∃ g : Φ.sub (π x q).1,
          (∃ c > 0, ∀ w, c ≤ dist w (Φ.act x (π x q).1 g w)) ∧
            ∃ w, dist (π x q).2 w ≤ R ∧ dist w (Φ.act x (π x q).1 g w) ≤ δ)
    {κ : ℝ} (hκ : 0 < κ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∃ η > 0, ∀ x φ, dist x (T x) ≤ D → ‖φ‖ ≤ 1 → ‖φ‖ - ‖θ x φ‖ < η →
      ∃ B, m (T x) φ B ≤ ENNReal.ofReal κ ∧
        ∀ q ∉ B, ∃ c, Φ.length x c < ε ∧ Φ.Near x R (π x q) c := by
  have hκ3 : 0 < κ / 3 := by linarith
  obtain ⟨δ₀, hδ₀, hdeep⟩ := hcusp (κ / 3) hκ3
  obtain ⟨R, η, hη, hplane⟩ := hplane (κ / 3) hκ3 (ε / 2) (half_pos hε) δ₀ hδ₀
  refine ⟨2 * R + ε / 2, min η (κ / 3), lt_min hη hκ3, fun x φ hx hφ hloss => ?_⟩
  obtain ⟨B, hB, hgood⟩ := hplane x φ hx hφ (hloss.trans_le (min_le_left _ _))
  refine ⟨B ∪ π x ⁻¹' Φ.deepPoints x δ₀, ?_, fun q hq => ?_⟩
  · refine (measure_union_le _ _).trans ((add_le_add hB ((hdown x φ _).trans
      (add_le_add (hdeep x _ ((hθ x φ).trans hφ))
        (ENNReal.ofReal_le_ofReal (hloss.le.trans (min_le_right _ _)))))).trans ?_)
    rw [← ENNReal.ofReal_add hκ3.le hκ3.le, ← ENNReal.ofReal_add hκ3.le (by linarith)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  obtain ⟨g, hg, w, hw, hgw⟩ := hgood q (fun h => hq (Or.inl h)) (fun h => hq (Or.inr h))
  obtain ⟨c, hc, hnear⟩ := Φ.exists_curve_of_short hiso g (hlox x _ g hg) hw hgw
  exact ⟨c, hc.trans_lt (half_lt_self hε), by rwa [Prod.mk.eta] at hnear⟩

end CurveModel

end Kleinian.Gluing
