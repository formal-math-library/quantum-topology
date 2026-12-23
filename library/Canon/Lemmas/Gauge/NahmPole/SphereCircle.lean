/-
A solution with a Nahm pole whose linearisation is not smooth at the boundary in any gauge.
-/
import Canon.Lemmas.Gauge.NahmPole.GaugeInvariantClass
import Canon.Lemmas.Gauge.NahmPole.SphereCircle.Pole
import Canon.Lemmas.Gauge.NahmPole.SphereCircle.Profile
import Canon.Lemmas.FurtherTheorems.NahmPole.IndicialRoot

/-!
# The linearisation at a Nahm pole is not smooth up to the boundary

Let `L` be the gauge-fixed linearisation of the Kapustin–Witten equations at a solution with a Nahm
pole.  At the solution on the product of a sphere, a circle and an interval the one-form has terms
in `y log y`.  So the coefficients of `y L` have terms in `y² log y`, and no gauge transformation
removes them: `y L` is an elliptic uniformly degenerate operator, but not one with coefficients that
are smooth up to `y = 0`.

## Main result

* `KapustinWitten.exists_isNahmPole_not_smooth`.
-/

open Filter Set
open scoped Manifold ContDiff Topology Matrix Matrix.Norms.Frobenius

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace KapustinWitten

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {n : Type*} [Fintype n] [DecidableEq n] {G : Submonoid (Matrix n n ℂ)}
  {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G} {F F' : Fields P}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : W => TangentSpace (𝓡∂ 4) x)} {o : Manifold.Orientation (𝓡∂ 4) W}
  {φ ψ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)} {i j : P.ι}

namespace SphereCircle

/-- Let a constant tangential component of the one-form have the norm `c f(s)` at the height `s`
above a boundary point, with `f` the tangential coefficient of a profile.  Then in no gauge and in
no chart around that point `y L` has coefficients of class `C²` up to `y = 0`. -/
theorem IsProfile.not_exists {K : ℝ} {f h : ℝ → ℝ} (hf : IsProfile K f h)
    (hG : Gauge.IsCompactSimpleUnitaryGroup G) (hF : FurtherNotions.NahmPole.IsGaugeEquivalent F F')
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) (hi : φ.source ⊆ P.baseSet i) {p : W}
    (hp : p ∈ φ.source) (h0 : coords φ p 3 = 0) {v : Fin 4 → ℝ} {c : ℝ} (hc : 0 < c)
    (h1 : ∀ᶠ s in 𝓝[>] 0, ‖∑ μ, v μ • F.higgsIn φ i (coords φ p + Pi.single 3 s) μ‖ = c * f s)
    (hψ : IsOrientedChart o ψ) (hj : ψ.source ⊆ P.baseSet j) (hp' : p ∈ ψ.source) :
    ¬ ∃ L : (Coord → fieldValues G) → Coord → equationValues G,
      IsEllipticUniformlyDegenerateOn ψ L 2 ∧
        ∀ u : Coord → fieldValues G, ∀ z ∈ domain ψ, 0 < z 3 → DifferentiableAt ℝ u z →
          (L u z : Target (Matrix n n ℂ)) = scaledLinearization g F' ψ j u z := by
  rintro ⟨L, hL, hLF⟩
  obtain ⟨w, hw, he⟩ := exists_contDiffWithinAt_sq_norm_higgsIn hG (by norm_cast) hF hψ hj hL hLF
    hφ hi hp hp' v
  obtain ⟨U, hU, hUe⟩ := exists_isOpen_domain_eq φ
  let l (s : ℝ) : Coord := coords φ p + Pi.single 3 s
  have hl : ContDiff ℝ 2 l :=
    contDiff_const.add (ContinuousLinearMap.single ℝ (fun _ : Fin 4 => ℝ) 3).contDiff
  have hl0 : l 0 = coords φ p := by simp [l]
  have hl3 (s : ℝ) : l s 3 = s := by simp [l, h0]
  have hd : ∀ᶠ s in 𝓝[≥] 0, l s ∈ domain φ := by
    have h2 : ∀ᶠ s in 𝓝[≥] 0, l s ∈ U := hl.continuous.continuousWithinAt.eventually
      (hU.mem_nhds (hl0 ▸ (hUe ▸ coords_mem_domain hp : coords φ p ∈ U ∩ {z | 0 ≤ z 3}).1))
    filter_upwards [h2, self_mem_nhdsWithin] with s hs (h0 : 0 ≤ s)
    exact hUe ▸ ⟨hs, h0.trans_eq (hl3 s).symm⟩
  have hd' := nhdsWithin_mono _ Ioi_subset_Ici_self hd
  have hlt : Tendsto l (𝓝[>] 0) (𝓝[domain φ ∩ {z | 0 < z 3}] (coords φ p)) :=
    tendsto_nhdsWithin_iff.2 ⟨hl0 ▸ hl.continuous.continuousWithinAt.tendsto, by
      filter_upwards [hd', self_mem_nhdsWithin] with s hs (h0 : 0 < s)
      exact ⟨hs, h0.trans_eq (hl3 s).symm⟩⟩
  refine hf.not_contDiffWithinAt (w := fun s => (c ^ 2)⁻¹ * w (l s)) ?_
    (contDiffWithinAt_const.mul (((hl0.symm ▸ hw).comp 0 hl.contDiffWithinAt
      (mapsTo_preimage l _)).mono_of_mem_nhdsWithin hd))
  filter_upwards [h1, hlt.eventually he] with s hs hs'
  rw [hs', hl3, hs]
  field_simp

end SphereCircle

open FurtherNotions.NahmPole in
/-- **Smooth coefficients are false for solutions.** Let `G` be a compact simple Lie group and `t` a
principal `su(2)` triple in its Lie algebra.  There are a compact oriented Riemannian four-manifold
with boundary, a product near it, and a solution of the Kapustin–Witten equations with the Nahm pole
of `t` for which `y L`, the linearisation times the distance from the boundary, is not elliptic
uniformly degenerate with coefficients smooth up to `y = 0`: at no gauge equivalent solution, and in
no chart that meets the boundary, are they even of class `C²`. -/
theorem exists_isNahmPole_not_smooth (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    {t : Fin 3 → Matrix n n ℂ} (ht : Gauge.IsPrincipalTriple G t) :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
      (_ : IsManifold (𝓡∂ 4) ∞ W) (_ : CompactSpace W) (_ : T2Space W)
      (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
        (fun x : W => TangentSpace (𝓡∂ 4) x))
      (o : Manifold.Orientation (𝓡∂ 4) W) (P : Gauge.MatrixBundle.{0} (𝓡∂ 4) W G) (F : Fields P),
      ((𝓡∂ 4).boundary W).Nonempty ∧ IsProductNearBoundary g ∧ IsSolution g o F ∧
      IsNahmPole g o t F ∧ ∀ F' : Fields P, IsGaugeEquivalent F F' →
        ¬ IsEllipticUniformlyDegenerate P o (scaledLinearization g F') 2 ∧
        ∀ φ, IsOrientedChart o φ → (φ.source ∩ (𝓡∂ 4).boundary W).Nonempty →
          ∀ i : P.ι, φ.source ⊆ P.baseSet i →
            ¬ ∃ L : (Coord → fieldValues G) → Coord → equationValues G,
              IsEllipticUniformlyDegenerateOn φ L 2 ∧
              ∀ u : Coord → fieldValues G, ∀ z ∈ domain φ, 0 < z 3 → DifferentiableAt ℝ u z →
                (L u z : Target (Matrix n n ℂ)) = scaledLinearization g F' φ i u z := by
  obtain ⟨K, f, h, hf⟩ := SphereCircle.exists_isProfile
  have hlin : ∀ c, Fintype.linearCombination ℝ t c ∈ Gauge.lieAlgebra G := fun c => by
    rw [← Gauge.mem_span_lieAlgebra_iff hG.isClosed, Fintype.linearCombination_apply]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span (ht.1 a))
  obtain ⟨h01, h12, h20⟩ := ht.2.1
  have hq : _ ∈ (𝓡∂ 4).boundary SphereCircle.Space :=
    FurtherTheory.IntervalProduct.mem_boundary (.mk _ 0) (t := 0) (.inl rfl)
  have hnorm {p : SphereCircle.Space} (hp : p ∈ (𝓡∂ 4).boundary SphereCircle.Space) :=
    SphereCircle.exists_norm_higgsIn hf.pos hlin h01 h12 h20
      (FurtherTheorems.NahmPole.ne_zero_of_isPrincipalTriple hG ht) hf.contDiffOn_left
        hf.contDiffOn_right hf.symm_left hf.symm_right hf.pos_left hp
  refine ⟨SphereCircle.Space, _, _, inferInstance, inferInstance, inferInstance,
    SphereCircle.metric K hf.pos, SphereCircle.orientation, _,
    SphereCircle.fields K hlin hf.contDiffOn_left hf.contDiffOn_right, ⟨_, hq⟩, fun p _ => ?_,
    SphereCircle.isSolution_fields hf.pos hlin h01 h12 h20 _ _ hf.symm_left hf.symm_right
      hf.hasDerivAt_left hf.hasDerivAt_right,
    SphereCircle.isNahmPole_fields hf.pos hlin h01 h12 h20 _ _ hf.symm_left hf.symm_right
      hf.exists_bound, fun F' hF' => ⟨fun hell => ?_, fun ψ hψ ⟨p, hp', hb⟩ j hj => ?_⟩⟩
  · obtain ⟨s, φ, hpφ, hφ⟩ := SphereCircle.exists_isStandardChart p
    exact ⟨φ, hpφ, hφ.isProductChart hf.pos⟩
  · obtain ⟨φ, i, v, c, hp, hφ, hi, h0, hc, h1⟩ := hnorm hq
    exact hf.not_exists hG hF' hφ.1 hi hp h0 hc h1 hφ hi hp (hell φ hφ i hi)
  · obtain ⟨φ, i, v, c, hp, hφ, hi, h0, hc, h1⟩ := hnorm hb
    exact hf.not_exists hG hF' hφ.1 hi hp h0 hc h1 hψ hj hp'

end KapustinWitten
