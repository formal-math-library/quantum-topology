/-
Bundles over a product piece of a bifold which are products at late times.
-/
import Canon.Lemmas.FurtherProofs.FoamMaps.StaticSlice
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.CylinderSlices
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.IdentityLifts
import Canon.Lemmas.FurtherProofs.Orbifold.Official.OfBundle

/-!
# Bundles over product pieces are products

A bundle of quaternion algebras over the orbifold of a bifold is a product over each product piece:
the frames are carried along the time by parallel transport.  If it is the product with a given
bundle at late times, then there is an isomorphism which is the identity at later times.

## Main result

* `FurtherProofs.Orbifold.Official.IsPiece.exists_isCovered`
-/

open scoped Manifold ContDiff Quaternion
open Set InstantonWeb GaugeAnalysis
open FurtherProofs.InstantonKnot.Official (quaternionTurn_mul)

noncomputable section

namespace FurtherProofs.Orbifold.Official

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W] {R : Set W}
  [LindelofSpace W] [T2Space W] {A : BifoldAtlas 4 I W R} {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H' M] {S : Set M} [LindelofSpace M] [T2Space M] [Nonempty M]
  {A' : BifoldAtlas 3 J M S} {g : BifoldMetric A} {g' : BifoldMetric A'} {Θ : Set ℝ} {c : ℝ × M → W}
  {k : A'.Index → A.Index} {T : MetricFrame 𝓘(ℝ, Coord 4) (Bifold A) 4}
  {T' : MetricFrame 𝓘(ℝ, Coord 3) (Bifold A') 3} {F : QuaternionBundle T} {F' : QuaternionBundle T'}

private theorem map_mul_symm {U : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hU : ∀ a b, U (a * b) = U a * U b)
    (a b : ℍ[ℝ]) : U.symm (a * b) = U.symm a * U.symm b :=
  (LinearIsometryEquiv.symm_apply_eq _).2 (by simp [hU])

omit [LindelofSpace W] [T2Space W] [LindelofSpace M] [T2Space M] [Nonempty M] in
/-- The slices of a piece of an oriented bifold are oriented. -/
private theorem IsPiece.isOriented (h : IsPiece g g' Θ c k) {t : ℝ} (ht : t ∈ Θ)
    (ho : A.IsOriented) : A'.IsOriented := fun i j U ψ hψ r hr => by
  have h1 : jacobian (fun z => timeCons (z 0) (ψ (spacePart z))) (timeCons t r) =
      CylinderModel.blockOne (jacobian ψ r) := WebProductCylinder.jacobian_joinTime
    ((hψ.2.2.2.1.contDiffAt (hψ.1.mem_nhds hr)).differentiableAt (by simp))
  rw [← CylinderModel.det_blockOne, ← h1]
  exact ho _ _ _ _ (h.isLift hψ) (timeCons t r) ⟨ht, hr⟩

/-- A bundle over a product piece is isomorphic to a product. -/
private theorem IsPiece.exists_cylinder (h : IsPiece g g' Θ c k) (hΘ : Convex ℝ Θ) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Θ) (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i))
    (hA' : ∀ i, Convex ℝ (A'.domain i)) (ht : ∀ z ∈ R, F.IsTwistedAt z) :
    ∃ (G : QuaternionBundle (metricFrame g' (h.isOriented ht₀ ho) hA'))
      (n : ℝ × Bifold A' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]), (∀ q a b, n q (a * b) = n q a * n q b) ∧
        G.cylinder.IsCovered F.toMetricBundle h.map n := by
  obtain ⟨P, B, hB, U, hU, hUF⟩ := exists_bifoldBundle F g ho hA fun i x hx s hs hs1 hsx _ =>
    ht _ ((A.chart_mem_iff i x hx).2 fun h => hs1 (h s hs hsx))
  -- frames which are parallel along the time
  obtain ⟨P', τ, hτ, -, h0⟩ := FoamMaps.exists_temporal hB (K := {a | ∃ i, k i = a}) (by
    rintro _ ⟨i, rfl⟩
    exact ⟨_, _, h.isOpen, hΘ, A'.isOpen_domain i, h.domain_eq i⟩)
  have hB' := Marking.isConnection_carriedForm hτ hB
  obtain ⟨Q, hQ⟩ := h.exists_isPullBack (P := P') ht₀ fun i j x y hx hy e t ht => by
    obtain ⟨O, ψ, hO, hxO, hOi, rfl, hψj, hψ, hψe⟩ := A'.exists_lift i j x hx.1 y hy.1 e
    obtain ⟨f, hf⟩ := exists_isFrameChange P' (h.isLift ⟨hO, hOi, hψj, hψ, hψe⟩)
    have h1 {t : ℝ} (ht : t ∈ Θ) := hf.apply_eq (r := timeCons t x) ⟨ht, hxO⟩ (h.isFree_iff.2 hx.2)
    exact (h1 ht).symm.trans ((hf.timeCons_eq (θ := id) hB' (h0 _ ⟨i, rfl⟩) (h0 _ ⟨j, rfl⟩) hΘ ht
      ht₀ hxO).trans (h1 ht₀))
  have h1 := h.isCovered hQ ho hA (h.isOriented ht₀ ho) hA' hB'
    (h.isConnection_slicePart hQ ht₀ hB').2
  have h2 : (quaternionBundle g ho hA hB).IsCovered (quaternionBundle g ho hA hB').toMetricBundle
      (.refl _) (turn τ) := fun x _ => by
    obtain ⟨s, hs, W, h2⟩ := (isBundleMap_turn g ho hA hB hB' hτ hB
      (Marking.carries_carriedForm hτ)).exists_isCoveredLift x
    exact ⟨_, W, h2⟩
  have h3 : (quaternionBundle g ho hA hB').IsCovered F.toMetricBundle (.refl _)
      fun p => (turn τ p).symm.trans (U p) :=
    OpenPartialHomeomorph.refl_trans (.refl (Bifold A)) ▸ h2.symm.trans hUF
  refine ⟨_, _, fun q a b => ?_, OpenPartialHomeomorph.trans_refl h.map ▸ h1.trans h3⟩
  show U _ ((turn τ _).symm (pieceTurn P' k q (a * b))) = _
  rw [pieceTurn, quaternionTurn_mul, turn, map_mul_symm (quaternionTurn_mul _), hU]
  rfl

/-- **Bundles over product pieces** are products, by an isomorphism which is the identity at late
times if the bundle is a product there.  The late times are the large ones or, if `σ` is negative,
the small ones. -/
theorem IsPiece.exists_isCovered (h : IsPiece g g' Θ c k) (hΘ : Convex ℝ Θ) {σ : ℝ}
    (hσ : σ * σ = 1) (hσΘ : ∀ t, 2 < σ * t → t ∈ Θ) (ho : A.IsOriented)
    (hA : ∀ i, Convex ℝ (A.domain i)) (hA' : ∀ i, Convex ℝ (A'.domain i))
    (ht : ∀ z ∈ R, F.IsTwistedAt z)
    (hF : F'.cylinder.AgreesAlong F.toMetricBundle (h.map.restrOpen {q | 2 < σ * q.1}
      (isOpen_lt continuous_const (continuous_const.mul continuous_fst)))) :
    ∃ U : ℝ × Bifold A' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], (∀ q a b, U q (a * b) = U q a * U q b) ∧
      F'.cylinder.IsCovered F.toMetricBundle h.map U ∧
        ∀ q : ℝ × Bifold A', 5 / 2 ≤ σ * q.1 → U q = .refl ℝ ℍ[ℝ] := by
  -- a time which is always late, and the right one at late times
  let χ (t : ℝ) : ℝ := 3 * σ + Real.smoothTransition (4 * (σ * t) - 9) * (t - 3 * σ)
  have hχ1 {t : ℝ} (ht : 5 / 2 ≤ σ * t) : χ t = t := by
    simp [χ, Real.smoothTransition.one_of_one_le (show 1 ≤ 4 * (σ * t) - 9 by linarith)]
  have hχ2 (t : ℝ) : 2 < σ * χ t := by
    have h1 : σ * χ t = 3 + Real.smoothTransition (4 * (σ * t) - 9) * (σ * t - 3) := by
      linear_combination (3 - 3 * Real.smoothTransition (4 * (σ * t) - 9)) * hσ
    rcases le_or_gt (σ * t) (9 / 4) with ht | ht
    · rw [h1, Real.smoothTransition.zero_of_nonpos (by linarith)]
      norm_num
    · nlinarith [Real.smoothTransition.nonneg (4 * (σ * t) - 9),
        Real.smoothTransition.le_one (4 * (σ * t) - 9)]
  obtain ⟨G, n, hn, hG⟩ := h.exists_cylinder hΘ (hσΘ (χ 0) (hχ2 0)) ho hA hA' ht
  have hs {q : ℝ × Bifold A'} (hq : 2 < σ * q.1) : q ∈ h.map.source := ⟨hσΘ _ hq, mem_univ _⟩
  have h1 := (hF.isCovered.trans hG.symm).comp_time (j := .refl _) (θ := fun q => χ q.1)
    (g := .refl _) (fun p hp => ⟨mem_univ _, h.map.left_inv (hs hp.1.2)⟩) ?_
      fun p _ => ⟨⟨⟨hs (hχ2 p.1), hχ2 p.1⟩, h.map.map_source (hs (hχ2 p.1))⟩, rfl⟩
  · refine ⟨_, fun q a b => ?_, OpenPartialHomeomorph.refl_trans h.map ▸ h1.trans hG,
      fun q hq => ?_⟩
    · show n q ((n _).symm (a * b)) = _
      rw [map_mul_symm (hn _), hn]
      rfl
    · have h2 : χ q.1 = q.1 := hχ1 hq
      refine LinearIsometryEquiv.ext fun v => ?_
      show n q ((n (h.map.symm (h.map (χ q.1, q.2)))).symm v) = v
      rw [h2, h.map.left_inv (hs (by linarith))]
      exact (n q).apply_symm_apply v
  · have h2 : ContDiff ℝ ∞ χ := contDiff_const.add ((Real.smoothTransition.contDiff.comp
      (by fun_prop)).mul (contDiff_id.sub contDiff_const))
    exact h2.contMDiff.comp contMDiff_fst

end FurtherProofs.Orbifold.Official
