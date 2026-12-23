/-
The completion of a deformed hyperbolic structure on a link complement is a cone manifold.
-/
import Canon.Lemmas.Hyperbolic.AxisFilling.Complement
import Canon.Lemmas.Hyperbolic.AxisFilling.Holonomy
import Canon.Lemmas.Hyperbolic.Branched.Volume
import Canon.Lemmas.Hyperbolic.LinkConeAngle

/-!
# The cone structure of a deformed hyperbolic structure

The complete metric that extends a deformed hyperbolic structure on a link complement over the
components of the link with parameter `a ≠ 0` is a cone manifold with the cone angles `2π|a|`, of
the same volume.

## Main result

* `Hyperbolic.IsDeformedLinkStructure.exists_isConeManifold`
-/

open Set Metric Topology Real

noncomputable section

namespace Hyperbolic.IsDeformedLinkStructure

open ConeModel deformedLinkVolume

variable {N : Type*} [TopologicalSpace N] {L : Set N} {a : ConnectedComponents L → ℝ}
  {m : MetricSpace ↥Lᶜ} {m' : MetricSpace ↥(cusps L a)ᶜ}

/-- The holonomy of a meridian gives a developing map about the component of the link. -/
theorem exists_axisDevelopment
    (htop : m'.toUniformSpace.toTopologicalSpace = instTopologicalSpaceSubtype)
    (hext : ∀ (x x' : ↥(cusps L a)ᶜ) (h : (x : N) ∈ Lᶜ) (h' : (x' : N) ∈ Lᶜ),
      m'.dist x x' = m.dist ⟨x, h⟩ ⟨x', h'⟩) (y : L) (ha : a (ConnectedComponents.mk y) ≠ 0)
    (h : HasMeridianHolonomy L m y (a (ConnectedComponents.mk y))) :
    ∃ (D : @AxisDevelopment _ m' {y | (y : N) ∈ L}) (s : ℝ),
      D.angle = 2 * π * |a (ConnectedComponents.mk y)| ∧ (D.chart (0, s) : N) = y := by
  obtain ⟨φ, dev, g, hyφ, htar, hL, hdev, hg0, hg1, hturn, hζ⟩ := h
  obtain ⟨ζ, hζc, hz, hζt⟩ := hζ ha
  have hr : ∀ v, φ (φ.symm v) = v := fun v => φ.right_inv (htar ▸ mem_univ v)
  have hsrc : ∀ v, φ.symm v ∈ φ.source := fun v => φ.map_target (htar ▸ mem_univ v)
  have hLv : ∀ v, φ.symm v ∈ L ↔ v.1 = 0 := fun v => by rw [hL _ (hsrc v), hr]
  have hφ : IsOpenEmbedding φ.symm := φ.symm.isOpenEmbedding htar
  have hcusp : ∀ v, φ.symm v ∈ (cusps L a)ᶜ := fun v => by
    rintro ⟨h1, h2⟩
    have hc : Continuous fun s : ℝ => (⟨φ.symm (0, s), (hLv _).2 rfl⟩ : L) :=
      (hφ.continuous.comp (by fun_prop)).subtype_mk _
    have hv : φ.symm (0, v.2) = φ.symm v := by rw [← (hLv v).1 h1]
    have hy : φ.symm (0, (φ y).2) = y := by
      rw [← (hL _ hyφ).1 y.2, Prod.mk.eta, φ.left_inv hyφ]
    have h3 := (isPreconnected_range hc).subset_connectedComponent
      (mem_range_self (φ y).2) (mem_range_self v.2)
    simp only [hv, hy] at h3
    rw [ConnectedComponents.coe_eq_coe'.2 h3] at h2
    exact ha h2
  let chart : ℂ × ℝ → ↥(cusps L a)ᶜ := fun v => ⟨φ.symm v, hcusp v⟩
  have hchart : @IsOpenEmbedding _ _ _ m'.toUniformSpace.toTopologicalSpace chart := by
    rw [htop]
    refine ⟨hφ.isEmbedding.codRestrict _ hcusp, ?_⟩
    have h1 : range chart = Subtype.val ⁻¹' range φ.symm := by
      ext x
      simp [chart, Subtype.ext_iff]
    rw [h1]
    exact hφ.isOpen_range.preimage continuous_subtype_val
  have hdev' : ∀ p : ℂ × ℝ, ∃ U ∈ 𝓝 p, ∀ q ∈ U, ∀ q' ∈ U, dist (dev q) (dev q') =
      m'.dist (chart (Complex.exp q.1, q.2)) (chart (Complex.exp q'.1, q'.2)) := fun p => by
    obtain ⟨U, hU, h⟩ := hdev p
    have hmem : ∀ q : ℂ × ℝ, φ.symm (Complex.exp q.1, q.2) ∈ Lᶜ := fun q h =>
      Complex.exp_ne_zero _ ((hLv _).1 h)
    exact ⟨U, hU, fun q hq q' hq' => (h q hq q' hq' ⟨_, hmem q⟩ ⟨_, hmem q'⟩ rfl rfl).trans
      (hext (chart _) (chart _) (hmem q) (hmem q')).symm⟩
  have ht : ∀ w s, (dev (w + 2 * π * Complex.I, s)).t = (dev (w, s)).t := fun w s => by
    rw [hturn]
    refine (smul_t_of_lower_left_eq_zero g hg0 _).trans ?_
    rw [hg1, Complex.normSq_eq_norm_sq, Complex.norm_exp]
    simp
  obtain ⟨D, hD1, hD2⟩ := @Hyperbolic.exists_axisDevelopment _ m' {y | (y : N) ∈ L} chart hchart hLv
    dev hdev' _ ha ζ hζc hz hζt ht
  refine ⟨D, (φ y).2, hD2, ?_⟩
  rw [hD1, ← (hL _ hyφ).1 y.2]
  exact φ.left_inv hyφ

/-- **The completion of a deformed hyperbolic structure is a cone manifold.** -/
theorem exists_isConeManifold [SecondCountableTopology ↥(cusps L a)ᶜ]
    (h : IsDeformedLinkStructure L a m) :
    ∃ m' : MetricSpace ↥(cusps L a)ᶜ,
      m'.toUniformSpace.toTopologicalSpace = instTopologicalSpaceSubtype ∧
      @CompleteSpace _ m'.toUniformSpace ∧
      (∀ (x x' : ↥(cusps L a)ᶜ) (h : (x : N) ∈ Lᶜ) (h' : (x' : N) ∈ Lᶜ),
        m'.dist x x' = m.dist ⟨x, h⟩ ⟨x', h'⟩) ∧
      @IsConeManifold _ m' {y | (y : N) ∈ L} (angle L a) ∧
      @deformedVolume.metricVolume _ m' = @deformedVolume.metricVolume _ m := by
  obtain ⟨-, ⟨hcone, hlen⟩, ⟨m', htop, hcomp, hext⟩, -, hmer⟩ := h
  let ι : ↥Lᶜ → ↥(cusps L a)ᶜ := fun x => ⟨x, fun ⟨h, _⟩ => x.2 h⟩
  have hι : Isometry ι := Isometry.of_dist_eq fun x x' => hext (ι x) (ι x') x.2 x'.2
  have hrange : range ι = {y : ↥(cusps L a)ᶜ | (y : N) ∈ L}ᶜ :=
    Subset.antisymm (range_subset_iff.2 fun x => x.2) fun y hy => ⟨⟨y, hy⟩, rfl⟩
  have h1 := isConeManifold_of_range_eq_compl (α := angle L a) hι hrange
    (fun x => hcone.1 x (notMem_empty x)) hlen fun y hy => by
      obtain ⟨D, s, h1, h2⟩ := exists_axisDevelopment htop hext ⟨y, hy⟩ (fun h => y.2 ⟨hy, h⟩)
        (hmer ⟨y, hy⟩)
      exact ⟨D, s, h1.trans (Eq.symm (dif_pos hy)), Subtype.ext h2⟩
  have h2 : @SecondCountableTopology _ m'.toUniformSpace.toTopologicalSpace := by
    rwa [htop]
  exact ⟨m', htop, hcomp, hext, h1, metricVolume_eq_of_range_eq_compl hι hrange h1⟩

end Hyperbolic.IsDeformedLinkStructure
