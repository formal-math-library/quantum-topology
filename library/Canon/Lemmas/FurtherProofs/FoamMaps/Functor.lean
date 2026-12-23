/-
The map of a foam does not depend on the auxiliary data.
-/
import Canon.Lemmas.FurtherProofs.FoamMaps.CompositeEnds
import Canon.Lemmas.FurtherProofs.FoamMaps.CompositeLaw
import Canon.Lemmas.FurtherProofs.FoamMaps.ExistsData
import Canon.Lemmas.FurtherProofs.FoamMaps.ExistsGood
import Canon.Lemmas.FurtherProofs.FoamMaps.HomotopyLaw
import Canon.Lemmas.FurtherProofs.FoamMaps.Isotopic
import Canon.Lemmas.FurtherProofs.FoamMaps.SameEnds
import Canon.Lemmas.FurtherProofs.FoamMaps.Stack
import Canon.Lemmas.FurtherProofs.FoamMaps.Unit
import Canon.Lemmas.FurtherProofs.Webs.InducedMap

/-!
# The functor on foams

Good data on the cobordism of a foam give a map between the instanton homology groups of its ends.
The map does not depend on the data and is the same for isotopic foams: on both sides of the foam
there is room for a cylinder, on which the two data are made equal.  So the maps are a functor.

## Main results

* `FurtherProofs.FoamMaps.inducedMap_eq`: the map of a foam does not depend on the data.
* `FurtherProofs.FoamMaps.exists_functor`: **the functor**.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb FoamBifolds

noncomputable section

namespace FurtherProofs.FoamMaps

variable {K₀ K₁ K₂ : Web} {F F' : Foam K₀ K₁} {G : Foam K₁ K₂}
  {a : SharpData K₀} {b : SharpData K₁} {c : SharpData K₂} {ρ ρ' ρ₁ ρ₂ : ℝ → ℝ}

/-- Composites of good data. -/
private theorem exists_comp (h₁ : IsBallPath F a.radius b.radius ρ₁)
    (h₂ : IsBallPath G b.radius c.radius ρ₂) :
    ∃ ε > 0, ∃ l r ρ : ℝ → ℝ, IsEarlyTime ε l ∧ IsEarlyTime ε (fun t => 1 - r (1 - t)) ∧
      IsBallPath (Foam.stack G F) a.radius c.radius ρ ∧
      ∀ {X : FoamCobordism F a b ρ₁} {Y : FoamCobordism G b c ρ₂}, X.IsGood → Y.IsGood →
        ∃ (Z : FoamCobordism (Foam.stack G F) a c ρ) (h : Composite X Y Z),
          h.early = l ∧ h.late = r ∧ Z.IsGood ∧ Z.inducedMap = Y.inducedMap ∘ₗ X.inducedMap := by
  obtain ⟨ε, hε, l, r, ρ, hl, hr, hρ, hS, h⟩ := exists_stack h₁ h₂
  refine ⟨ε, hε, l, r, ρ, hl, hr, hρ, fun {X Y} hX hY => ?_⟩
  obtain ⟨Z, hZ, rfl, rfl, hm, -, h4⟩ := h X Y
  have h6 := h4 hX.isFoamMetric hY.isFoamMetric
  -- perturbations which begin after the neck
  obtain ⟨p₁, q₁, hX0, hX1⟩ := exists_isGoodUpTo X h₁ hX.convex hX.isFoamMetric 2
  obtain ⟨p₂, q₂, hY0, hY1⟩ := exists_isGoodUpTo Y h₂ hY.convex hY.isFoamMetric 2
  obtain ⟨p, q, hZ0, hZ1⟩ := exists_isGoodUpTo Z hρ Z.convex_domain h6 2
  replace hX1 : FoamCobordism.IsGood (X.perturb p₁ q₁) := ⟨hX.convex, hX.isFoamMetric, hX1⟩
  replace hY1 : FoamCobordism.IsGood (Y.perturb p₂ q₂) := ⟨hY.convex, hY.isFoamMetric, hY1⟩
  replace hZ1 : FoamCobordism.IsGood (Z.perturb p q) := ⟨Z.convex_domain, h6, hZ1⟩
  refine ⟨Z.perturb p q, hZ.perturb p q, rfl, rfl, hZ1, ?_⟩
  have h7 := (hX.chainMap_comp_differential h₁).2
  have h8 := (hY.chainMap_comp_differential h₂).2
  have h9 := (hX1.chainMap_comp_differential h₁).2
  have h10 := (hY1.chainMap_comp_differential h₂).2
  rw [CylinderCobordism.inducedMap_eq h7 h9 (hX.exists_homotopy hX1 h₁ fun p _ => .refl _ p),
    CylinderCobordism.inducedMap_eq h8 h10 (hY.exists_homotopy hY1 h₂ fun p _ => .refl _ p)]
  exact CylinderCobordism.inducedMap_comp h9 h10 (hZ1.chainMap_comp_differential hρ).2
    (hX1.exists_homotopy_comp hY1 hZ1 h₁ h₂ hρ
      (h := ({ hZ with } : Composite (X.perturb p₁ q₁) (Y.perturb p₂ q₂) (Z.perturb p q)))
      hε hl hr hS hm hX0 hY0 hZ0)

/-- **The map of a foam** does not depend on the auxiliary data, for isotopic foams. -/
theorem inducedMap_eq (h : F.IsIsotopic F') (hρ : IsBallPath F a.radius b.radius ρ)
    (hρ' : IsBallPath F' a.radius b.radius ρ') {X : FoamCobordism F a b ρ} (hX : X.IsGood)
    {Y : FoamCobordism F' a b ρ'} (hY : Y.IsGood) : X.inducedMap = Y.inducedMap := by
  obtain ⟨Y, hY, e⟩ := exists_isotopic h hρ hρ' hY
  rw [← CylinderCobordism.inducedMap_congr e]
  obtain ⟨σ, P, hσ, hP, hP0⟩ := exists_unit a
  obtain ⟨τ, Q, hτ, hQ, hQ0⟩ := exists_unit b
  have hP1 := CylinderCobordism.inducedMap_eq_id (hP.chainMap_comp_differential hσ).2 hP0
  have hQ1 := CylinderCobordism.inducedMap_eq_id (hQ.chainMap_comp_differential hτ).2 hQ0
  obtain ⟨ε, hε, l, r, ρ₁, hl, hr, hρ₁, h1⟩ := exists_comp hσ hρ
  obtain ⟨ε', hε', l', r', ρ₂, hl', hr', hρ₂, h2⟩ := exists_comp hρ₁ hτ
  obtain ⟨X₁, i1, i2, i3, i4, i5⟩ := h1 hP hX
  obtain ⟨Y₁, j1, j2, j3, j4, j5⟩ := h1 hP hY
  obtain ⟨X₂, k1, k2, k3, k4, k5⟩ := h2 i4 hQ
  obtain ⟨Y₂, m1, m2, m3, m4, m5⟩ := h2 j4 hQ
  rw [hP1, LinearMap.comp_id] at i5 j5
  rw [hQ1, LinearMap.id_comp] at k5 m5
  rw [← i5, ← k5, ← j5, ← m5]
  have h3 : ∃ δ > 0, ∀ p : CylinderSpace, p.1 < δ ∨ 1 - δ < p.1 →
      X₂.atlas.IsIsoAt Y₂.atlas id p := by
    have h3 : 0 < l' (l 1) := by
      have h3 := strictMono_of_deriv_pos hl'.deriv_pos
        (strictMono_of_deriv_pos hl.deriv_pos one_pos)
      rwa [hl.eq_self le_rfl, hl'.eq_self le_rfl] at h3
    refine ⟨min (l' (l 1)) (1 / 2), lt_min h3 one_half_pos, fun p hp => ?_⟩
    obtain hp | hp := hp
    · obtain ⟨t, ht⟩ : p.1 ∈ range (l' ∘ l) := by
        refine mem_range_of_exists_le_of_exists_ge (hl'.contDiff.continuous.comp
          hl.contDiff.continuous) ⟨min p.1 0, ?_⟩ ⟨1, (hp.trans_le (min_le_left _ _)).le⟩
        rw [Function.comp_apply, hl.eq_self (min_le_right _ _), hl'.eq_self (min_le_right _ _)]
        exact min_le_left _ _
      have h4 := k1.isIsoAt_early m1 (m2.trans k2.symm) (i1.isIsoAt_early j1 (j2.trans i2.symm)
        (.refl P.atlas (t, p.2)))
      rwa [k2, i2, show l' (l t) = p.1 from ht] at h4
    · obtain ⟨t, ht⟩ : p.1 ∈ range r' := by
        rw [hr'.range_late hε']
        exact lt_of_le_of_lt (by linarith [min_le_right (l' (l 1)) (1 / 2)]) hp
      have h4 := k1.isIsoAt_late m1 (m3.trans k3.symm) (.refl Q.atlas (t, p.2))
      rwa [k3, ht] at h4
  obtain ⟨δ, hδ, h3⟩ := h3
  obtain ⟨Z, hZ, hZ1, hZ2⟩ := exists_isIsoAt hρ₂ k4 m4 hδ h3
  rw [← CylinderCobordism.inducedMap_congr hZ1]
  exact CylinderCobordism.inducedMap_eq (hZ.chainMap_comp_differential hρ₂).2
    (m4.chainMap_comp_differential hρ₂).2 (hZ.exists_homotopy m4 hρ₂ hZ2)

/-- Metrics in normal coordinates with tetrahedral points are metrics of foams. -/
private theorem isFoamMetric_of_isTetrahedralAt {X : FoamCobordism F a b ρ}
    (h : ∀ p ∈ foamSharpSet F ρ, X.atlas.IsConicalAt p)
    (h' : ∀ q ∈ F.tetrahedralPoints, X.metric.IsTetrahedralAt F q) : IsFoamMetric X.metric :=
  ⟨fun p hp _ => h p hp, fun q hq => (h' q hq).imp fun _ h => ⟨h.1, h.2.1⟩⟩

/-- The data of a foam are good. -/
theorem isGood_goodCobordism (D : CobordismData F a b) :
    FoamCobordism.IsGood D.goodCobordism.1 :=
  have h := D.goodCobordism.2
  ⟨h.2.1, isFoamMetric_of_isTetrahedralAt h.2.2.1 h.2.2.2, h.1⟩

/-- **Data exist** for each foam. -/
theorem nonempty_cobordismData (F : Foam K₀ K₁) (a : SharpData K₀) (b : SharpData K₁) :
    Nonempty (CobordismData F a b) := by
  obtain ⟨ρ, X, hρ, h1, h2, h3⟩ := exists_foamCobordism F a b
  obtain ⟨p, q, -, h4⟩ := exists_isGoodUpTo X hρ h1 (isFoamMetric_of_isTetrahedralAt h2 h3) 0
  exact ⟨⟨ρ, hρ⟩, X.perturb p q, h4, h1, h2, h3⟩

/-- Isotopy is reflexive. -/
private theorem isIsotopic_refl (F : Foam K₀ K₁) : F.IsIsotopic F :=
  ⟨Prod.snd, Prod.snd, contDiff_snd.contDiffOn, contDiff_snd.contDiffOn,
    fun _ => ⟨mapsTo_id _, mapsTo_id _, fun _ _ => ⟨rfl, rfl, fun _ => rfl⟩⟩, fun _ _ => rfl,
    image_id _⟩

/-- **The functor.** -/
theorem exists_functor :
    ∃ J : ∀ {K₀ K₁ : Web}, Foam K₀ K₁ → ∀ (a : SharpData K₀) (b : SharpData K₁),
        a.homology →ₗ[ZMod 2] b.homology,
      (∀ {K₀ K₁ : Web} {F : Foam K₀ K₁} {a : SharpData K₀} {b : SharpData K₁} {ρ : ℝ → ℝ}
        {X : FoamCobordism F a b ρ}, IsBallPath F a.radius b.radius ρ → X.IsGood →
          X.inducedMap = J F a b) ∧
      (∀ (K₀ K₁ : Web) (F F' : Foam K₀ K₁), F.IsIsotopic F' →
        ∀ (a : SharpData K₀) (b : SharpData K₁), J F a b = J F' a b) ∧
      (∀ (K : Web) (a : SharpData K), J (Foam.cylinder K) a a = LinearMap.id) ∧
      ∀ (K₀ K₁ K₂ : Web) (G : Foam K₁ K₂) (F : Foam K₀ K₁) (a : SharpData K₀) (b : SharpData K₁)
        (c : SharpData K₂), J (Foam.stack G F) a c = J G b c ∘ₗ J F a b := by
  let D {K₀ K₁ : Web} (F : Foam K₀ K₁) (a : SharpData K₀) (b : SharpData K₁) :=
    (nonempty_cobordismData F a b).some
  have key {K₀ K₁ : Web} {F F' : Foam K₀ K₁} (h : F.IsIsotopic F') {a : SharpData K₀}
      {b : SharpData K₁} {σ : ℝ → ℝ} {Y : FoamCobordism F a b σ}
      (hσ : IsBallPath F a.radius b.radius σ) (hY : Y.IsGood) :
      Y.inducedMap = (D F' a b).goodCobordism.1.inducedMap :=
    inducedMap_eq h hσ (D F' a b).ball.2 hY (isGood_goodCobordism _)
  refine ⟨fun F a b => (D F a b).goodCobordism.1.inducedMap, key (isIsotopic_refl _),
    fun K₀ K₁ F F' h a b => key h (D F a b).ball.2 (isGood_goodCobordism _), fun K a => ?_,
    fun K₀ K₁ K₂ G F a b c => ?_⟩
  · obtain ⟨σ, P, hσ, hP, hP0⟩ := exists_unit a
    exact (key (isIsotopic_refl _) hσ hP).symm.trans
      (CylinderCobordism.inducedMap_eq_id (hP.chainMap_comp_differential hσ).2 hP0)
  · obtain ⟨ε, hε, l, r, σ, hl, hr, hσ, h⟩ := exists_comp (D F a b).ball.2 (D G b c).ball.2
    obtain ⟨Z, -, -, -, h1, h2⟩ := h (isGood_goodCobordism (D F a b)) (isGood_goodCobordism _)
    exact (key (isIsotopic_refl _) hσ h1).symm.trans h2

end FurtherProofs.FoamMaps
