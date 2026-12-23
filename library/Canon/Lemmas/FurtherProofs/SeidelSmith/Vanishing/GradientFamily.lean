/-
The relative vanishing cycles of a fold for a Kähler metric as a smooth family.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Isotopy.ExactPath
import Canon.Lemmas.Knot.SphereTangents
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.Jet
import Canon.Lemmas.FurtherProofs.SeidelSmith.Vanishing.GradientCycles

/-!
# The vanishing cycles of a fold for a Kähler metric

At the times close to the collision the points that the gradient lines for a Kähler metric carry
into a subset `A` of the critical set form the image of `A × S²` under a smooth map, which depends
smoothly on the parameters too and pulls the primitive of the Kähler form back to that of `A`, up to
a differential.

## Main results

* `FurtherProofs.SeidelSmith.IsFoldGradient.exists_vanishingCycles`
-/

open EmbeddedKahler Filter Function Metric Set SeidelSmith SeidelSmith.Transport
open FurtherTheory.SymplecticKhovanov (fderiv_apply_eq_of_eqOn)
open scoped ContDiff InnerProductSpace Topology

noncomputable section

namespace FurtherProofs.SeidelSmith

/-- Maps that agree on a set near a point have the same derivatives along the image of a subset. -/
theorem fderiv_eq_of_mapsTo {V V' V₀ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup V'] [NormedSpace ℝ V'] [NormedAddCommGroup V₀] [NormedSpace ℝ V₀]
    {f g : V → V'} {Z : Set V} {ι : V₀ → V} {ι' : V₀ →L[ℝ] V} {x : V₀} (hι : HasFDerivAt ι ι' x)
    (hf : DifferentiableAt ℝ f (ι x)) (hg : DifferentiableAt ℝ g (ι x))
    (h : ∀ᶠ y in 𝓝 (ι x), y ∈ Z → f y = g y) {A : Set V₀} (hA : MapsTo ι A Z) (hx : x ∈ A) {w : V₀}
    (hw : w ∈ Submodule.span ℝ (tangentConeAt ℝ A x)) :
    fderiv ℝ f (ι x) (ι' w) = fderiv ℝ g (ι x) (ι' w) :=
  LinearMap.eqOn_span (f := ((fderiv ℝ f (ι x)).comp ι' : V₀ →ₗ[ℝ] V'))
    (g := (fderiv ℝ g (ι x)).comp ι') (fun _ hw => hf.hasFDerivAt.hasFDerivWithinAt.unique_on
      (hg.hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq (eventually_nhdsWithin_iff.2 h)
        (h.self_of_nhds (hA hx))) (tangentConeAt_mono hA.image_subset
          (hι.hasFDerivWithinAt.mapsTo_tangent_cone hw))) hw

/-- Maps that agree near a point on the products of points of `K` and the unit sphere have the same
derivatives along the subsets of `K` and the sphere. -/
theorem fderiv_eq_of_mem_tangent {P E V F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {G Φ : (P × E) × V → F} {K : Set (P × E)} {p : P}
    {k : E} {v : V} (hG : DifferentiableAt ℝ G ((p, k), v)) (hΦ : DifferentiableAt ℝ Φ ((p, k), v))
    (h : ∀ᶠ b in 𝓝 ((p, k), v), b ∈ K ×ˢ sphere (0 : V) 1 → G b = Φ b) {A : Set E}
    (hA : ∀ k ∈ A, (p, k) ∈ K) (hk : k ∈ A) (hv : v ∈ sphere (0 : V) 1) {k' : E}
    (hk' : k' ∈ tangent A k) {v' : V} (hv' : ⟪v, v'⟫_ℝ = 0) :
    fderiv ℝ G ((p, k), v) ((0, k'), v') = fderiv ℝ Φ ((p, k), v) ((0, k'), v') := by
  have h1 := fderiv_eq_of_mapsTo (ι := fun k => ((p, k), v))
    ((hasFDerivAt_prodMk_right p k).prodMk (hasFDerivAt_const v k)) hG hΦ h
    (fun k hk => ⟨hA k hk, hv⟩) hk hk'
  have h2 := fderiv_eq_of_mapsTo (hasFDerivAt_prodMk_right (p, k) v) hG hΦ h
    (fun v hv => ⟨hA k hk, hv⟩) hv (Submodule.subset_span
      ((Knot.BallCurve.mem_tangentConeAt_sphere_iff zero_lt_one hv).2
        (by rwa [sub_zero, real_inner_comm])))
  have h3 : (((0, k'), v') : (P × E) × V) = ((0, k'), 0) + (0, v') := by simp
  rw [h3, map_add, map_add]
  exact congrArg₂ _ h1 h2

/-- A property of the points of a compact set that holds near each of them for all small times holds
for all small times. -/
theorem exists_common_time {V : Type*} [PseudoMetricSpace V] {K : Set V} (hK : IsCompact K)
    {C : ℝ → V → Prop} (h : ∀ z₀ ∈ K, ∃ r > 0, ∀ τ ∈ Ioo 0 r, ∀ z ∈ K ∩ ball z₀ r, C τ z) :
    ∃ r > 0, ∀ τ ∈ Ioo 0 r, ∀ z ∈ K, C τ z := by
  suffices h1 : ∃ r > 0, ∀ τ ∈ Ioo 0 r, ∀ z ∈ K ∩ K, C τ z by rwa [inter_self] at h1
  refine hK.induction_on (p := fun S => ∃ r > 0, ∀ τ ∈ Ioo 0 r, ∀ z ∈ K ∩ S, C τ z)
    ⟨1, zero_lt_one, fun _ _ z hz => hz.2.elim⟩
    (fun S T hST ⟨r, hr, h⟩ => ⟨r, hr, fun τ hτ z hz => h τ hτ z ⟨hz.1, hST hz.2⟩⟩)
    (fun S T ⟨r, hr, h⟩ ⟨r', hr', h'⟩ => ⟨min r r', lt_min hr hr', fun τ hτ z hz => ?_⟩)
    fun z₀ hz₀ => ?_
  · exact hz.2.elim (fun hS => h τ ⟨hτ.1, hτ.2.trans_le (min_le_left _ _)⟩ z ⟨hz.1, hS⟩)
      fun hT => h' τ ⟨hτ.1, hτ.2.trans_le (min_le_right _ _)⟩ z ⟨hz.1, hT⟩
  · obtain ⟨r, hr, h⟩ := h z₀ hz₀
    exact ⟨_, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z₀ hr), r, hr, h⟩

namespace IsFoldGradient

variable {P E W : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {η : P × E → E →L[ℝ] ℝ} {g : P × E → W} {B : P → E →L[ℂ] E →L[ℂ] ℂ} {o : P → E} {ρ : P → ℝ}
  {κ : P × E → E} {N : P × E → E →L[ℂ] Fin 3 → ℂ} {K U : Set (P × E)} {Y : P × E → E}

/-- **The vanishing cycles of a fold form a smooth family**, at all times near that of the
collision. -/
theorem exists_vanishingCycles (hY : IsFoldGradient g B o η Y U) (h : IsFold g B o ρ κ N K)
    (hKU : K ⊆ U) {M r₀ : ℝ} (hM : 0 < M) (hr₀ : 0 < r₀)
    (hline : ∀ z ∈ K, ∀ τ ∈ Ioo 0 r₀, ∀ u, IsGradientLine g B o ρ Y z.1 (1 - τ) u →
      (∀ s ∈ Ico (1 - τ) 1, (z.1, u s) ∈ U) → Tendsto u (𝓝[<] 1) (𝓝 z.2) →
        ∀ s ∈ Ico (1 - τ) 1, ‖u s - z.2‖ ≤ M * (1 - s)) :
    ∃ r > 0, ∀ τ ∈ Ioo 0 r, ∃ (Ξ : (P × E) × EuclideanSpace ℝ (Fin 3) → E)
      (m : (P × E) × EuclideanSpace ℝ (Fin 3) → ℝ), ContDiff ℝ ∞ Ξ ∧ ContDiff ℝ ∞ m ∧
      ∀ p A, (∀ k ∈ A, (p, k) ∈ K) →
        {y | ∃ u : ℝ → E, u (1 - τ) = y ∧ IsGradientLine g B o ρ Y p (1 - τ) u ∧
          (∀ s ∈ Ico (1 - τ) 1, (p, u s) ∈ U) ∧ ∃ k ∈ A, Tendsto u (𝓝[<] 1) (𝓝 k)} =
          (fun x : E × EuclideanSpace ℝ (Fin 3) => Ξ ((p, x.1), x.2)) '' (A ×ˢ sphere 0 1) ∧
        InjOn (fun x : E × EuclideanSpace ℝ (Fin 3) => Ξ ((p, x.1), x.2)) (A ×ˢ sphere 0 1) ∧
        ∀ k ∈ A, ∀ v ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ∀ k' ∈ tangent A k, ∀ v',
          ⟪v, v'⟫_ℝ = 0 →
            (fderiv ℝ Ξ ((p, k), v) ((0, k'), v') = 0 → k' = 0 ∧ v' = 0) ∧
            η (p, Ξ ((p, k), v)) (fderiv ℝ Ξ ((p, k), v) ((0, k'), v')) =
              η (p, k) k' + fderiv ℝ m ((p, k), v) ((0, k'), v') := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  obtain ⟨R, hR, hloc⟩ := hY.exists_localCycles h hKU hM hr₀ hline
  obtain ⟨r, hr, hrK⟩ := exists_common_time h.isCompact hloc
  refine ⟨r, hr, fun τ hτ => ?_⟩
  have hτK := hrK τ hτ
  -- the point of the cycle and the value of the primitive
  have hF : ∀ a : (P × E) × EuclideanSpace ℝ (Fin 3), ∃ q, a ∈ K ×ˢ sphere 0 1 → R τ a q :=
    fun a => by
      by_cases ha : a ∈ K ×ˢ sphere 0 1
      · obtain ⟨Φ, -, hΦ, -⟩ := (hτK a.1 ha.1).2.2 a.2 ha.2
        exact ⟨_, fun _ => (hΦ.self_of_nhds ha.1 _).2 rfl⟩
      · exact ⟨0, fun h => absurd h ha⟩
  choose F hF using hF
  obtain ⟨G, hG, hGF⟩ := exists_contDiff_jet (0 : ℝ →L[ℝ] (P × E) × EuclideanSpace ℝ (Fin 3))
    (h.isCompact.prod (isCompact_sphere 0 1)).isClosed (h := F) (ξ := 0) fun a ha => by
      obtain ⟨Φ, hΦ, hΦR, -⟩ := (hτK a.1 ha.1).2.2 a.2 ha.2
      obtain ⟨U, hU, hUo, haU⟩ := _root_.mem_nhds_iff.1 (hΦ.and hΦR)
      exact ⟨U, Φ, hUo, haU, fun b hb => (hU hb).1.contDiffWithinAt, fun b hb =>
        ⟨(((hU hb.1).2 hb.2.1 _).1 (hF b hb.2)).symm, ContinuousLinearMap.comp_zero _⟩⟩
  have hGR : ∀ a ∈ K ×ˢ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ∀ q, R τ a q ↔ q = G a :=
    fun a ha q => by
      obtain ⟨Φ, -, hΦ, -⟩ := (hτK a.1 ha.1).2.2 a.2 ha.2
      have h1 := hΦ.self_of_nhds ha.1
      rw [(hGF a ha).1, (h1 _).1 (hF a ha), ← h1]
  refine ⟨fun a => (G a).1, fun a => (G a).2, hG.fst, hG.snd,
    fun p A hA => ⟨Subset.antisymm ?_ ?_, ?_, fun k hk v hv k' hk' v' hv' => ?_⟩⟩
  · rintro _ ⟨u, rfl, hu, huU, k, hk, hlim⟩
    obtain ⟨v, hv, σ, hσ⟩ := (hτK (p, k) (hA k hk)).1 u hu huU hlim
    have h1 := (hGR ((p, k), v) ⟨hA k hk, hv⟩ _).1 hσ
    exact ⟨(k, v), ⟨hk, hv⟩, by simp only [← h1]⟩
  · rintro _ ⟨⟨k, v⟩, ⟨hk, hv⟩, rfl⟩
    obtain ⟨u, hu, hl, huU, hlim⟩ := hR τ _ _ ((hGR ((p, k), v) ⟨hA k hk, hv⟩ _).2 rfl)
    exact ⟨u, hu, hl, huU, k, hk, hlim⟩
  · rintro ⟨k, v⟩ ⟨hk, hv⟩ ⟨k', v'⟩ ⟨hk', hv'⟩ heq
    obtain ⟨h1, rfl⟩ := (hτK (p, k) (hA k hk)).2.1 v hv (p, k') (hA k' hk') rfl v' hv' _ _
      ((hGR ((p, k), v) ⟨hA k hk, hv⟩ _).2 rfl) ((hGR ((p, k'), v') ⟨hA k' hk', hv'⟩ _).2 rfl) heq
    obtain rfl : k' = k := (Prod.ext_iff.1 h1).2
    rfl
  · obtain ⟨Φ, hΦ, hΦR, hΦd⟩ := (hτK (p, k) (hA k hk)).2.2 v hv
    have hd : fderiv ℝ G ((p, k), v) ((0, k'), v') = fderiv ℝ Φ ((p, k), v) ((0, k'), v') :=
      fderiv_eq_of_mem_tangent (hG.differentiable (by simp) _)
        (hΦ.self_of_nhds.differentiableAt (by simp)) (hΦR.mono fun b hb hbK =>
          (hb hbK.1 _).1 ((hGR b hbK _).2 rfl)) hA hk hv hk' hv'
    have hG0 : G ((p, k), v) = Φ ((p, k), v) :=
      (hΦR.self_of_nhds (hA k hk) _).1 ((hGR ((p, k), v) ⟨hA k hk, hv⟩ _).2 rfl)
    -- the retraction and the equations along the critical set
    have h1 : fderiv ℝ κ (p, k) (0, k') = k' := by
      have h2 := ((h.contDiff_retract.differentiable (by simp) (p, k)).hasFDerivAt.comp k
        (hasFDerivAt_prodMk_right p k))
      have h3 := fderiv_apply_eq_of_eqOn h2.differentiableAt differentiableAt_id
        (fun k hk => h.retract_eq _ (hA k hk)) hk hk'
      rwa [h2.fderiv, fderiv_id] at h3
    have h2 : slope g (p, k) k' = 0 := by
      have h2 := (h.differentiable p k).hasFDerivAt.restrictScalars ℝ
      have h3 := fderiv_apply_eq_of_eqOn h2.differentiableAt (differentiableAt_const (0 : W))
        (fun k hk => h.map_eq_zero _ (hA k hk)) hk hk'
      rwa [h2.fderiv, fderiv_const_apply] at h3
    obtain ⟨h3, h4⟩ := hΦd k' v' h1 h2
    have h5 := (hG.differentiable (by simp) ((p, k), v)).hasFDerivAt
    rw [h5.fst.fderiv, h5.snd.fderiv]
    simp only [ContinuousLinearMap.comp_apply, hd, hG0]
    exact ⟨h3 hv', h4⟩

end IsFoldGradient

end FurtherProofs.SeidelSmith

end
