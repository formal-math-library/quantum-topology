/-
Lifts with the turns of one system of circles have those of another with a torsion corner.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.TriangleClassOfCoordinates
import Canon.Lemmas.FurtherProofs.FloerNaturality.CornerTurns.TurnPairing
import Canon.Lemmas.FurtherProofs.LightFloer.Sutured.CountedSpinc.Phase

/-!
# Turns at a torsion corner

On a surface in a trivialised three-manifold a lift to spinors of a transverse field, off discs
about a basepoint and a tuple of common points of two systems of circles, gives a tangent field
without zeros there, that of normal coordinate one.  Horizontal lines of a positive band turn
against it as their normal coordinates do, up to the sign of the field at the surface.  So when
enough functions on the regions are balanced, as at a torsion generator of two systems with one
span, lifts with the turns beside the circles of the first system have those beside the circles of
the second.

## Main results

* `FurtherProofs.FloerNaturality.winds_normal_of_lineTurns`: turns of normal coordinates.
* `FurtherProofs.FloerNaturality.exists_isCornerDiscs`: small discs.
* `FurtherProofs.FloerNaturality.carriesTurns_of_balanced`: the turns of the second system.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric PoleDegree EulerVect HeegaardFloer HeegaardFloer.CurveFamily
  FloerAnalysis FloerAnalysis.Isotopy FloerAnalysis.SpinClass FloerAnalysis.SpinPairing
  ComplexConjugate

noncomputable section

namespace FurtherProofs.FloerNaturality

section Discs

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {a b : Fin g → Circle → S}
  {Γ Γ' : Fin g → ℝ × ℝ → S} {κ : Equiv.Perm (Fin g)} {x : Fin g → S} {z : S} {d r : ℝ}

/-- **Small discs** about the common points, for a given disc about the basepoint off the bands. -/
theorem exists_isCornerDiscs (hΓ : Sutured.CountedSpinc.IsBandFamily' a Γ)
    (hΓ' : Sutured.CountedSpinc.IsBandFamily' b Γ') (hxa : ∀ k, x k ∈ range (a k))
    (hxb : ∀ k, x k ∈ range (b (κ k))) (hd0 : 0 < d) (hd1 : d < 1) (hr : 0 < r)
    (hrt : closedBall (chartAt ℂ z z) r ⊆ (chartAt ℂ z).target)
    (hz : ∀ i (p : ℝ × ℝ), |p.2| < 1 → Γ i p ∉ (chartAt ℂ z).symm '' closedBall (chartAt ℂ z z) r ∧
      Γ' i p ∉ (chartAt ℂ z).symm '' closedBall (chartAt ℂ z z) r) :
    ∃ ρ, ρ none = r ∧ IsCornerDiscs Γ Γ' κ x z d ρ := by
  have hopen : ∀ {G : ℝ × ℝ → S}, IsBand G → IsOpen (G '' {p | |p.2| < d}) := fun hG =>
    hG.isOpen_image (isOpen_lt continuous_snd.abs continuous_const) fun p hp => lt_trans hp hd1
  have hmem : ∀ {G : ℝ × ℝ → S} {c : Circle → S}, (∀ s, G (s, 0) = c (Circle.exp s)) →
      ∀ y ∈ range c, y ∈ G '' {p | |p.2| < d} := by
    rintro G c hc _ ⟨w, rfl⟩
    obtain ⟨s, rfl⟩ := Circle.exp_surjective w
    exact ⟨(s, 0), by simpa using hd0, hc s⟩
  have hrad : ∀ k, ∃ ρ : ℝ, 0 < ρ ∧ closedBall (chartAt ℂ (x k) (x k)) ρ ⊆
      (chartAt ℂ (x k)).target ∩ (chartAt ℂ (x k)).symm ⁻¹'
        (Γ k '' {p | |p.2| < d} ∩ Γ' (κ k) '' {p | |p.2| < d}) := fun k =>
    nhds_basis_closedBall.mem_iff.1 (inter_mem
      ((chartAt ℂ (x k)).open_target.mem_nhds (mem_chart_target ℂ _))
      (((chartAt ℂ (x k)).continuousAt_symm (mem_chart_target ℂ _)).preimage_mem_nhds (by
        rw [(chartAt ℂ (x k)).left_inv (mem_chart_source ℂ _)]
        exact ((hopen (hΓ.isBand k)).inter (hopen (hΓ'.isBand (κ k)))).mem_nhds
          ⟨hmem (hΓ.core k) _ (hxa k), hmem (hΓ'.core (κ k)) _ (hxb k)⟩)))
  choose ρ hρ hρs using hrad
  have hsub : ∀ k, (chartAt ℂ (x k)).symm '' closedBall (chartAt ℂ (x k) (x k)) (ρ k) ⊆
      Γ k '' {p | |p.2| < d} ∩ Γ' (κ k) '' {p | |p.2| < d} := fun k =>
    image_subset_iff.2 ((hρs k).trans inter_subset_right)
  have hoff : ∀ k, Disjoint ((chartAt ℂ (x k)).symm '' closedBall (chartAt ℂ (x k) (x k)) (ρ k))
      ((chartAt ℂ z).symm '' closedBall (chartAt ℂ z z) r) := fun k =>
    disjoint_left.2 fun y hy hyz => by
      obtain ⟨⟨p, hp, rfl⟩, -⟩ := hsub k hy
      exact (hz k p (lt_trans hp hd1)).1 hyz
  refine ⟨fun k => k.elim r ρ, rfl, ?_, ?_, ?_, hsub, fun i p hp => hz i p (hp.trans_lt hd1)⟩
  · rintro (_ | k)
    exacts [hr, hρ k]
  · rintro (_ | k)
    exacts [hrt, (hρs k).trans inter_subset_left]
  · rintro (_ | k) (_ | l) hkl
    · exact absurd rfl hkl
    · exact (hoff l).symm
    · exact hoff k
    · refine disjoint_left.2 fun y hy hy' => ?_
      obtain ⟨⟨p, hp, rfl⟩, -⟩ := hsub k hy
      obtain ⟨⟨p', hp', e⟩, -⟩ := hsub l hy'
      exact hkl (congrArg some (hΓ.eq_of_apply_eq k l p p' (lt_trans hp hd1) (lt_trans hp' hd1)
        e.symm))

end Discs

variable {M : Type*} [TopologicalSpace M] [ChartedSpace R3 M] [IsManifold (𝓡 3) ∞ M]
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {ι : S → M}
  {L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ} {V : ∀ q : M, TangentSpace (𝓡 3) q} {τ : ℤ}
  (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι) (hLc : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2)
  (hτ : τ = 1 ∨ τ = -1)
  (hsign : ∀ p₀ : S, ∀ u ∈ (chartAt ℂ p₀).target,
    0 < (τ : ℝ) * surfaceTriple ι L V (chartAt ℂ p₀) u)
include hι hLc hτ hsign

/-- **Turns of normal coordinates.**  A horizontal line turns `τ` times as often in normal
coordinates as against the field of normal coordinate one. -/
theorem winds_normal_of_lineTurns {G : ℝ × ℝ → S} (hG : IsBand G) {r : M → ℂ × ℂ} {O : Set S}
    (hr : ContinuousOn (fun p => r (ι p)) O)
    (hrp : ∀ p ∈ O, IsSpinor (L (ι p) (V (ι p))) (r (ι p)) ∧ r (ι p) ≠ 0) {Y : S → ℂ}
    (hY : ∀ p ∈ O, normal (r (ι p)) (surfaceVel ι L p (Y p)) = 1) {h : ℝ} (hO : ∀ t, G (t, h) ∈ O)
    {n : ℤ} (H : LineTurns G Y h n) :
    Winds (fun t => normal (r (ι (G (t, h)))) (bandVel ι L G (t, h) (1, 0))) (τ * n) := by
  have := HeegaardFloer.SmoothEmbedding.isManifold_real S
  set η : ℝ → S := fun t => G (t, h)
  have hη : Continuous η := hG.contMDiff.continuous.comp (continuous_id.prodMk continuous_const)
  have hηp : Periodic η (2 * π) := fun t => hG.periodic t h
  have hY0 : ∀ p ∈ O, Y p ≠ 0 := fun p hp e => by
    have h1 := hY p hp
    rw [e, show surfaceVel ι L p 0 = 0 by
      simpa using surfaceVel_smul (ι := ι) (L := L) p 0 0] at h1
    simp [normal_eq] at h1
  have hYc : ∀ p₀ : S, ContinuousOn (fun θ => deriv (chartAt ℂ p₀ ∘ (chartAt ℂ (η θ)).symm)
      (chartAt ℂ (η θ) (η θ)) * Y (η θ)) (η ⁻¹' (chartAt ℂ p₀).source) := fun p₀ =>
    continuousOn_component_of_normal hι hLc hsign hη.continuousOn
      (hr.comp hη.continuousOn fun θ _ => hO θ) (fun θ _ => hrp _ (hO θ)) continuousOn_const
      (fun θ _ => hY _ (hO θ)) (IsManifold.chart_mem_maximalAtlas p₀) fun θ hθ => hθ
  have hsv : ∀ v : ℂ, Continuous fun θ => surfaceVel ι L (η θ) (v * Y (η θ)) := fun v =>
    continuousOn_univ.1 (continuousOn_surfaceVel hι hLc hη.continuousOn fun p₀ => by
      rw [univ_inter]
      exact (continuousOn_const.mul (hYc p₀)).congr fun θ _ => mul_left_comm _ v _)
  have hnc : ∀ v : ℂ, Continuous fun θ =>
      normal (r (ι (η θ))) (surfaceVel ι L (η θ) (v * Y (η θ))) :=
    fun v => Continuous.comp (g := fun p : (ℂ × ℂ) × (ℝ × ℂ) => normal p.1 p.2)
      (f := fun θ => (r (ι (η θ)), surfaceVel ι L (η θ) (v * Y (η θ)))) continuous_normal
      ((hr.comp_continuous hη hO).prodMk (hsv v))
  have hw := winds_linear_family
    (Φ := fun θ x => normal (r (ι (η θ))) (surfaceVel ι L (η θ) (x * Y (η θ))))
    (fun θ x y => by simp only [add_mul, surfaceVel_add, normal_add])
    (fun θ r x => by rw [smul_mul_assoc, surfaceVel_smul, normal_smul, Complex.real_smul])
    hnc (fun v θ => by simp only [hηp θ]) hτ
    (fun θ => by
      simp only [one_mul]
      exact normal_surfaceVel_det hι hsign (hrp _ (hO θ)) (hY0 _ (hO θ)))
    (k := 0) ⟨fun _ => 0, continuous_const, fun θ => by
      simpa using (hY _ (hO θ)).symm, by simp⟩ H fun θ => by
        have e := hG.bandDeriv_periodic_int 1 θ h
        simp only [Int.cast_one, one_mul] at e
        simp only [e, hG.periodic]
  rw [zero_add] at hw
  refine (congrArg (Winds · (τ * n)) (funext fun θ => ?_)).mp hw
  simp only [η]
  rw [div_mul_cancel₀ _ (hY0 _ (hO θ))]
  rfl

omit [IsManifold (𝓡 3) ∞ M] hLc in
/-- The sign of a positive band is that of the surface. -/
theorem eq_of_isPositiveAt {G : ℝ × ℝ → S} (hG : IsBand G) (hpos : IsPositiveAt G 0) {ξ : ℤ}
    (hξ1 : ξ = 1 ∨ ξ = -1)
    (hξ : ∀ p : ℝ × ℝ, |p.2| < 1 → 0 < (ξ : ℝ) * triple (L (ι (G p)) (V (ι (G p))))
      (bandVel ι L G p (1, 0)) (bandVel ι L G p (0, 1))) : ξ = τ := by
  have := HeegaardFloer.SmoothEmbedding.isManifold_real S
  have h1 := hξ (0, 0) (by simp)
  have h2 := surfaceTriple_sign hι hsign (G (0, 0))
  let A : ℂ →ₗ[ℝ] ℝ × ℂ :=
    { toFun := surfaceVel ι L (G (0, 0))
      map_add' := surfaceVel_add _
      map_smul' := surfaceVel_smul _ }
  have e : triple (L (ι (G (0, 0))) (V (ι (G (0, 0))))) (bandVel ι L G (0, 0) (1, 0))
      (bandVel ι L G (0, 0) (0, 1)) =
        (conj (bandDeriv G (0, 0) (1, 0)) * bandDeriv G (0, 0) (0, 1)).im *
          triple (L (ι (G (0, 0))) (V (ι (G (0, 0))))) (surfaceVel ι L (G (0, 0)) 1)
            (surfaceVel ι L (G (0, 0)) Complex.I) := triple_change _ A _ _
  have h3 : 0 < (conj (bandDeriv G (0, 0) (1, 0)) * bandDeriv G (0, 0) (0, 1)).im := by
    have := hG.bandArea_pos hpos (p := (0, 0)) (by simp)
    rw [HS.bandArea, show fderiv ℝ (fun r => chartAt ℂ (G (0, 0)) (G r)) (0, 0) =
      bandDeriv G (0, 0) from (hG.hasFDerivAt_bandDeriv (0, 0)).fderiv] at this
    simpa [signedArea, Complex.mul_im] using this
  rw [e] at h1
  rcases hξ1 with rfl | rfl <;> rcases hτ with rfl | rfl <;> push_cast at h1 h2 <;>
    first | rfl | nlinarith

omit hι hLc hτ hsign

/-- **Turns at a balanced corner.**  Lifts with the turns beside the circles of the first system
have those beside the circles of the second, numbered as the corner meets them. -/
theorem carriesTurns_of_balanced [CompactSpace S] {g : ℕ} {a b : Fin g → Circle → S}
    {Γ Γ' : Fin g → ℝ × ℝ → S} {κ : Equiv.Perm (Fin g)} {x : Fin g → S} {z : S} {ρ₀ : ℝ}
    (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι)
    (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)
    (hsa : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a i (Circle.exp θ))
    (hsb : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b i (Circle.exp θ))
    (hΓ : Sutured.CountedSpinc.IsBandFamily' a Γ) (hΓ' : Sutured.CountedSpinc.IsBandFamily' b Γ')
    (hxa : ∀ k, x k ∈ range (a k)) (hxb : ∀ k, x k ∈ range (b (κ k))) (hρ₀ : 0 < ρ₀)
    (hρt : closedBall (chartAt ℂ z z) ρ₀ ⊆ (chartAt ℂ z).target)
    (hz : ∀ i (p : ℝ × ℝ), |p.2| < 1 →
      Γ i p ∉ (chartAt ℂ z).symm '' closedBall (chartAt ℂ z z) ρ₀ ∧
        Γ' i p ∉ (chartAt ℂ z).symm '' closedBall (chartAt ℂ z z) ρ₀)
    (h₁ : ∀ k, ∃ A', HasBalancedDomain a b x z (Pi.single k 1) A')
    (h₂ : ∀ k, ∃ A, HasBalancedDomain a b x z A (Pi.single k 1)) :
    CarriesTurns ι Γ (Γ' ∘ κ) (fun _ _ => 0) ((chartAt ℂ z).symm '' ball (chartAt ℂ z z) ρ₀)ᶜ
      x := by
  intro L V τ hLc hτ hsign ξ ξ' hξ1 hξ'1 hξ hξ'
  have eξ : ∀ i, ξ i = τ := fun i =>
    eq_of_isPositiveAt hι hτ hsign (hΓ.isBand i) (hΓ.positive i) (hξ1 i) (hξ i)
  have eξ' : ∀ i, ξ' i = τ := fun i =>
    eq_of_isPositiveAt hι hτ hsign (hΓ'.isBand _) (hΓ'.positive _) (hξ'1 i) (hξ' i)
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with d hd
  obtain ⟨ρ, hρ, hD⟩ := exists_isCornerDiscs hΓ hΓ' hxa hxb hd.1 hd.2 hρ₀ hρt hz
  have hBo : ∀ k : Option (Fin g), IsOpen ((chartAt ℂ (k.elim z x)).symm ''
      ball (chartAt ℂ (k.elim z x) (k.elim z x)) (ρ k)) := fun k =>
    (chartAt ℂ (k.elim z x)).symm.isOpen_image_of_subset_source isOpen_ball
      (ball_subset_closedBall.trans (hD.subset_target k))
  set U : Set S := ⋃ k : Fin g, (chartAt ℂ (x k)).symm '' ball (chartAt ℂ (x k) (x k)) (ρ (some k))
  have hU : ∀ p, p ∈ U → ∃ k, p ∈ Γ k '' {p | |p.2| < d} ∩ Γ' (κ k) '' {p | |p.2| < d} := by
    intro p hp
    obtain ⟨k, hk⟩ := mem_iUnion.1 hp
    exact ⟨k, hD.subset_band k (image_mono ball_subset_closedBall hk)⟩
  have hPU : ((chartAt ℂ z).symm '' ball (chartAt ℂ z z) ρ₀)ᶜ \ U = (cornerDiscs x z ρ)ᶜ := by
    ext p
    simp [cornerDiscs, U, Set.iUnion_option, hρ]
  -- the lines miss the discs
  have hline : ∀ {c : Fin g → Circle → S} {G : Fin g → ℝ × ℝ → S},
      Sutured.CountedSpinc.IsBandFamily' c G → ∀ i k t (h : ℝ), d ≤ |h| → |h| < 1 →
      G i (t, h) ∉ G k '' {p | |p.2| < d} := by
    rintro c G hG i k t h hh hh1 ⟨p, hp, e⟩
    obtain rfl := hG.eq_of_apply_eq k i p (t, h) (lt_trans hp hd.2) hh1 e
    have := ((hG.isBand k).injective p (t, h) (lt_trans hp hd.2) hh1 e).1
    exact (show |p.2| < d from hp).not_ge (this ▸ hh)
  have habs : ∀ {s : ℤ} {e : ℝ}, s = 1 ∨ s = -1 → 0 ≤ e → |(s : ℝ) * e| = e := fun hs he => by
    rcases hs with rfl | rfl <;> simp [abs_of_nonneg he]
  refine ⟨U, isOpen_iUnion fun k => hBo (some k), ?_, fun i t e s he hs h => ?_,
    fun i t l e s _ he hs h => ?_, fun r hr hrp hside j s hs => ?_⟩
  · rintro _ ⟨k, rfl⟩
    exact mem_iUnion.2 ⟨k, _, mem_ball_self (hD.pos (some k)),
      (chartAt ℂ (x k)).left_inv (mem_chart_source ℂ _)⟩
  · obtain ⟨k, hk, -⟩ := hU _ h
    have := habs hs (hd.1.le.trans he.1)
    exact hline hΓ i k t _ (he.1.trans_eq this.symm) (by rw [this]; linarith [he.2]) hk
  · obtain ⟨k, -, hk⟩ := hU _ h
    have := habs hs (hd.1.le.trans he.1)
    rw [mul_zero, zero_add] at hk
    exact hline hΓ' (κ i) (κ k) t _ (he.1.trans_eq this.symm) (by rw [this]; linarith [he.2]) hk
  -- the field
  rw [hPU] at hr hrp
  have hr' : ContinuousOn (fun p => r (ι p)) (cornerDiscs x z ρ)ᶜ :=
    hr.comp hι.continuous.continuousOn (mapsTo_image _ _)
  have hrp' : ∀ p ∈ (cornerDiscs x z ρ)ᶜ, IsSpinor (L (ι p) (V (ι p))) (r (ι p)) ∧ r (ι p) ≠ 0 :=
    fun p hp => hrp _ (mem_image_of_mem _ hp)
  have hex : ∀ p ∈ (cornerDiscs x z ρ)ᶜ, ∃ y, normal (r (ι p)) (surfaceVel ι L p y) = 1 :=
    fun p hp => exists_normal_eq_one hι hsign (hrp' p hp)
  choose! Y₀ hY₀ using hex
  have hY₀c : ∀ ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S,
      ContinuousOn (TransverseField.component Y₀ ψ) (ψ.source ∩ (cornerDiscs x z ρ)ᶜ) :=
    fun ψ hψ => continuousOn_component_of_normal (P := id) hι hLc hsign continuousOn_id
      (hr'.mono inter_subset_right) (fun p hp => hrp' p hp.2) continuousOn_const
      (fun p hp => hY₀ p hp.2) hψ fun p hp => hp.1
  have hY₀0 : ∀ p ∈ (cornerDiscs x z ρ)ᶜ, Y₀ p ≠ 0 := fun p hp e => by
    have h1 := hY₀ p hp
    rw [e, show surfaceVel ι L p 0 = 0 by
      simpa using surfaceVel_smul (ι := ι) (L := L) p 0 0] at h1
    simp [normal_eq] at h1
  obtain ⟨m, hm⟩ := exists_winds_rim hD.pos hD.subset_target hD.disjoint hY₀c hY₀0
  have hO : ∀ k t (s : ℤ), s = 1 ∨ s = -1 → Γ k (t, s * d) ∈ (cornerDiscs x z ρ)ᶜ ∧
      Γ' k (t, s * d) ∈ (cornerDiscs x z ρ)ᶜ := fun k t s hs =>
    hD.notMem hd.2 hΓ hΓ' k (habs hs hd.1.le)
  have hlt : ∀ {s : ℤ}, s = 1 ∨ s = -1 → |(s : ℝ) * d| < 1 := fun hs =>
    (habs hs hd.1.le).trans_lt hd.2
  choose! v hv using fun k (s : ℤ) (hs : s = 1 ∨ s = -1) => exists_lineTurns (hΓ'.isBand k) hY₀c
    hY₀0 (hlt hs) fun t => (hO k t s hs).2
  have h := winds_normal_of_lineTurns hι hLc hτ hsign (hΓ'.isBand (κ j)) hr' hrp' hY₀
    (fun t => (hO (κ j) t s hs).2) (lineTurns_second ha hb hab hsa hsb hΓ hΓ' hxa hxb hd.1 hd.2 hD
      hY₀c hY₀0 hm hv (fun k s hs => ?_) h₁ h₂ (κ j) hs)
  · rw [eξ', mul_comm s, ← mul_neg]
    exact h
  -- the turns beside the first circles
  obtain ⟨n, hn⟩ := exists_lineTurns (hΓ.isBand k) hY₀c hY₀0 (hlt hs) fun t => (hO k t s hs).1
  have e := (winds_normal_of_lineTurns hι hLc hτ hsign (hΓ.isBand k) hr' hrp' hY₀
    (fun t => (hO k t s hs).1) hn).unique (hside k s hs)
  rw [eξ] at e
  have : n = -s := by rcases hτ with rfl | rfl <;> linarith
  exact this ▸ hn

end FurtherProofs.FloerNaturality
