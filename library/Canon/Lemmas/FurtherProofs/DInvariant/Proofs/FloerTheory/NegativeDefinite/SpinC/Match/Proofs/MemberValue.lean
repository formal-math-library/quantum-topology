import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Match.BandRegions
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Match.MemberArcs
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Match.TangentField
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Geometry.Proofs.MemberFrame
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Match.Proofs.MemberDiscs
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Match.RegionGeometry
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Match.RegionsValue
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Match.ZeroTurns

/-!
# The numbers at a member from its pairing

At a member of a pushed frame choose a vector field of the surface without zeros on the circles
and discs about the short arcs, small enough for the pairing to be read at band points.  The
glued fields of the member then differ from the compatible fields only in the discs, so the
numbers of the middle circles, weighted by the jumps of a periodic domain, are minus the sign of
the surface times the pairing.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_band_orientation`: one orientation
  of a strip.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.exists_member_value`: the numbers at
  a member. -/

noncomputable section

open Set Function Filter Topology Metric Manifold AlgebraicTopology SingularSimplex HeegaardFloer
  HeegaardFloer.CurveFamily HeegaardFloer.ModelDisk Manifold3 Manifold3.TunnelFilling
  HeegaardFloer.IsGeneratorSpinClass PoleDegree EulerVect FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.DInvariant.FloerAnalysis.Surgery FloerAnalysis.Surgery.TriangleFrame
  FloerAnalysis.Winding FloerAnalysis.Isotopy FloerAnalysis.SpinClass
  FloerAnalysis.SpinClass.LowerFlow FloerAnalysis.Diag

open Canon (coreCircle)

open scoped Manifold ContDiff Real ComplexConjugate

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open _root_.FloerTheory.NegativeDefinite

open FurtherProofs.DInvariant

/-- **One orientation of a strip.** -/
theorem exists_band_orientation {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {G : ℝ × ℝ → S} (hG : IsBand G) :
    ∃ o : ℤ, (o = 1 ∨ o = -1) ∧ ∀ p : ℝ × ℝ, |p.2| < 1 →
      0 < (o : ℝ) * (conj (bandDeriv G p (1, 0)) * bandDeriv G p (0, 1)).im := by
  have := HeegaardFloer.SmoothEmbedding.isManifold_real S
  set f : ℝ × ℝ → ℝ := fun p => (conj (bandDeriv G p (1, 0)) * bandDeriv G p (0, 1)).im
  set T : Set (ℝ × ℝ) := {p | |p.2| < 1}
  have hne : ∀ p ∈ T, f p ≠ 0 := fun p hp => by
    have h := signedArea_unit_ne_zero (hG.bandDeriv_injective hp)
    contrapose! h
    simp [f, signedArea] at h ⊢
    linarith
  have hloc : ∀ p₀, ∃ g : ℝ × ℝ → ℝ, ContinuousAt g p₀ ∧
      ∀ᶠ p in 𝓝 p₀, ∃ c, 0 < c ∧ g p = c * f p := fun p₀ => by
    set ψ := chartAt ℂ (G p₀)
    have hψ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (G p₀)
    set U : Set (ℝ × ℝ) := G ⁻¹' ψ.source
    have hU : IsOpen U := ψ.open_source.preimage hG.contMDiff.continuous
    have hc : ∀ v, ContinuousOn (fun p => fderiv ℝ (ψ ∘ G) p v) U := fun v =>
      (((contMDiffOn_iff_contDiffOn.1
        ((contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (n := ∞) (x := G p₀)).comp hG.contMDiff.contMDiffOn
          subset_rfl)).continuousOn_fderiv_of_isOpen hU (by simp))).clm_apply continuousOn_const
    refine ⟨fun p => (conj (fderiv ℝ (ψ ∘ G) p (1, 0)) * fderiv ℝ (ψ ∘ G) p (0, 1)).im, ?_, ?_⟩
    · have h := fun v => (hc v).continuousAt (hU.mem_nhds (mem_chart_source ℂ (G p₀)))
      exact Complex.continuous_im.continuousAt.comp
        ((Complex.continuous_conj.continuousAt.comp (h _)).mul (h _))
    filter_upwards [hU.mem_nhds (mem_chart_source ℂ (G p₀))] with p hp
    set d := deriv (ψ ∘ (chartAt ℂ (G p)).symm) (chartAt ℂ (G p) (G p))
    have hd : d ≠ 0 := ChartChange.deriv_ne_zero (IsManifold.chart_mem_maximalAtlas _) hψ
      (mem_chart_source ℂ _) hp
    have hfd : ∀ v, fderiv ℝ (ψ ∘ G) p v = d * bandDeriv G p v := fun v => by
      have h := ((ChartChange.hasStrictDerivAt (IsManifold.chart_mem_maximalAtlas (G p)) hψ
        (mem_chart_source ℂ _) hp).hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp p
          (hG.hasFDerivAt_bandDeriv p)
      have e : ψ ∘ G =ᶠ[𝓝 p] (ψ ∘ (chartAt ℂ (G p)).symm) ∘ (chartAt ℂ (G p) ∘ G) := by
        filter_upwards [((chartAt ℂ (G p)).open_source.preimage hG.contMDiff.continuous).mem_nhds
          (mem_chart_source ℂ (G p))] with q hq
        simp only [comp_apply]
        rw [(chartAt ℂ (G p)).left_inv hq]
      rw [(h.congr_of_eventuallyEq e).fderiv]
      simp [mul_comm, d, ψ]
    refine ⟨Complex.normSq d, Complex.normSq_pos.2 hd, ?_⟩
    simp only [f, hfd, map_mul]
    rw [show conj d * conj (bandDeriv G p (1, 0)) * (d * bandDeriv G p (0, 1)) =
      (Complex.normSq d : ℂ) * (conj (bandDeriv G p (1, 0)) * bandDeriv G p (0, 1)) by
        rw [Complex.normSq_eq_conj_mul_self]; ring, Complex.im_ofReal_mul]
  have hopen : ∀ σ : ℝ, IsOpen {p | 0 < σ * f p} := fun σ => isOpen_iff_eventually.2 fun p hp => by
    obtain ⟨g, hg, hgf⟩ := hloc p
    obtain ⟨c, hc, e⟩ := hgf.self_of_nhds
    have h0 : 0 < σ * g p := by rw [e, mul_left_comm]; exact mul_pos hc hp
    filter_upwards [(hg.const_mul σ).eventually (eventually_gt_nhds h0), hgf]
      with q hq ⟨c', hc', e'⟩
    rw [e', mul_left_comm] at hq
    exact (mul_pos_iff_of_pos_left hc').1 hq
  have hT : IsPreconnected T :=
    (show T = LinearMap.snd ℝ ℝ ℝ ⁻¹' Ioo (-1) 1 by ext p; simp [T, abs_lt]) ▸
      ((convex_Ioo (-1 : ℝ) 1).linear_preimage (LinearMap.snd ℝ ℝ ℝ)).isPreconnected
  rcases hT.subset_or_subset (hopen 1) (hopen (-1))
    (Set.disjoint_left.2 fun p h₁ h₂ => by simp only [mem_ofPred_eq] at h₁ h₂; linarith)
    (fun p hp => (lt_or_gt_of_ne (hne p hp)).symm.imp (fun h => by simpa using h)
      (fun h => by simpa using h)) with h | h
  · exact ⟨1, Or.inl rfl, fun p hp => by simpa [f] using h hp⟩
  · exact ⟨-1, Or.inr rfl, fun p hp => by simpa [f] using h hp⟩

/-- A height in a closed strip is between the middle and the edge on its side. -/
theorem mem_uIcc_zero_of_side {y h₀ : ℝ} (hy : |y| ≤ h₀) {s : ℤ} (hs : s = 1 ∨ s = -1)
    (hpos : 0 ≤ (s : ℝ) * y) : y ∈ uIcc 0 ((s : ℝ) * h₀) := by
  have := abs_le.1 hy
  rcases hs with rfl | rfl <;> simp only [Int.cast_one, Int.cast_neg, one_mul, neg_one_mul,
    neg_nonneg] at hpos ⊢ <;> rw [mem_uIcc]
  exacts [Or.inl ⟨hpos, this.2⟩, Or.inr ⟨this.1, hpos⟩]

/-- Four sides of which three add up to the fourth include both sides. -/
theorem exists_side_nonneg {f : Fin 4 → ℤ} (hf : ∀ Q, f Q = 1 ∨ f Q = -1)
    (h0 : f 0 + f 1 + f 2 - f 3 = 0) (y : ℝ) : ∃ Q, 0 ≤ (f Q : ℝ) * y := by
  by_contra! hneg
  have h₀ := hneg 0
  have h₁ := hneg 1
  have h₂ := hneg 2
  rcases hf 0 with e₀ | e₀ <;> rcases hf 1 with e₁ | e₁ <;> rcases hf 2 with e₂ | e₂ <;>
    rcases hf 3 with e₃ | e₃ <;> rw [e₀, e₁, e₂, e₃] at h0 <;>
    first
      | omega
      | (rw [e₀] at h₀; rw [e₁] at h₁; rw [e₂] at h₂; push_cast at h₀ h₁ h₂; linarith)

/-- A coordinate of a point of small discs about centres, read in one of disjoint discs, is near
the centre of that disc. -/
theorem norm_sub_lt_of_mem_iUnion_image_ball {X : Type*} [TopologicalSpace X] {ι' : Type*}
    {e : ι' → OpenPartialHomeomorph X ℂ} (he : ∀ k, closedBall (0 : ℂ) 1 ⊆ (e k).target)
    (hd : Pairwise fun j k => Disjoint (closedDisc e j) (closedDisc e k)) {x : ι' → ℂ}
    {ρ : ι' → ℝ} (hx : ∀ k, ‖x k‖ + ρ k ≤ 1) {k : ι'} {u : ℂ} (hu : ‖u‖ ≤ 1)
    (hmem : (e k).symm u ∈ ⋃ l, (e l).symm '' ball (x l) (ρ l)) : ‖u - x k‖ < ρ k := by
  obtain ⟨l, u', hu', he'⟩ := mem_iUnion.1 hmem
  have hu'₁ : u' ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_ball, dist_eq_norm] at hu'
    rw [mem_closedBall_zero_iff]
    linarith [norm_le_norm_add_norm_sub' u' (x l), hx l]
  obtain rfl : l = k := by
    by_contra hne
    exact (Set.disjoint_left.1 (hd hne)) ⟨u', hu'₁, he'⟩ ⟨u, mem_closedBall_zero_iff.2 hu, rfl⟩
  obtain rfl : u' = u := (e l).symm.injOn (he _ hu'₁) (he _ (mem_closedBall_zero_iff.2 hu)) he'
  rwa [mem_ball, dist_eq_norm] at hu'

section

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- The turns of the velocities of circles are those of the middle lines of their bands. -/
theorem winds_bandDeriv_of_velocity {d : ℕ} {A : Fin d → Circle → S} (hA : IsCurveFamily A)
    {G : Fin d → ℝ × ℝ → S} (hG : ∀ k, IsBand (G k))
    (hG0 : ∀ k t, A k (Circle.exp t) = G k (t, 0)) {Yf : S → ℂ} {T : Fin d → ℤ}
    (hT : ∀ k, Winds (fun t => velocity (A k) (Circle.exp t) / Yf (A k (Circle.exp t))) (T k))
    (k : Fin d) : Winds (fun t => bandDeriv (G k) (t, 0) (1, 0) / Yf (G k (t, 0))) (T k) := by
  simpa only [velocity_eq_bandDeriv (q := fun t => (t, (0 : ℝ))) (hA.contMDiff k)
    ((hG k).contMDiff.mdifferentiableAt (by simp))
    ((hasDerivAt_id _).prodMk (hasDerivAt_const _ (0 : ℝ))) (hG0 k), hG0] using hT k

/-- A band of orientation `o` has the sign `τ * o` with a field to the side `τ` of the surface. -/
theorem sign_eq_mul_orientation {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {ι : S → M}
    (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι) {L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ}
    {w : ∀ q : M, TangentSpace (𝓡 3) q} {τ ξ o : ℤ} (hτ : τ = 1 ∨ τ = -1)
    (hξ : ξ = 1 ∨ ξ = -1) (ho : o = 1 ∨ o = -1)
    (hsign : ∀ p₀ : S, ∀ u ∈ (chartAt ℂ p₀).target,
      0 < (τ : ℝ) * surfaceTriple ι L w (chartAt ℂ p₀) u)
    {G : ℝ × ℝ → S} {p : ℝ × ℝ}
    (hor : 0 < (o : ℝ) * (conj (bandDeriv G p (1, 0)) * bandDeriv G p (0, 1)).im)
    (hpos : 0 < (ξ : ℝ) *
      triple (L (ι (G p)) (w (ι (G p)))) (bandVel ι L G p (1, 0)) (bandVel ι L G p (0, 1))) :
    ξ = τ * o := by
  rw [triple_bandVel hι] at hpos
  have hT := hsign (G p) _ (mem_chart_target ℂ _)
  rcases hτ with rfl | rfl <;> rcases hξ with rfl | rfl <;> rcases ho with rfl | rfl <;>
    push_cast at hpos hor hT ⊢ <;> norm_num at hpos hor hT ⊢ <;> nlinarith

end

namespace SpinC

open _root_.FloerTheory.NegativeDefinite.SpinC

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  [ConnectedSpace S] {n : ℕ} {F : TriangleFrame S n} {a m : ℕ} {w ε : ℝ}
  {M N : BordismB.ClosedOrientedManifold 3} {U : Type} [TopologicalSpace U] [T2Space U]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U] [IsManifold (𝓡 4) ∞ U] {W : BordismB M N}
  {ι : U → W.carrier} {flow : ℝ → U → U} {V : U → EuclideanSpace ℝ (Fin 4)} {bs : ℂ × ℂ → U}
  {p : U} {κ : M.carrier → U} {κ' : N.carrier → U} {oU : Manifold.Orientation (𝓡 4) U}
  {C : EuclideanHalfSpace 1 × M.carrier → W.carrier}
  {C' : EuclideanHalfSpace 1 × N.carrier → W.carrier}
  [Nonempty M.carrier] [Nonempty N.carrier]
  {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {oY : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1}
  {T : Knot.Tube K} {p₀ q₀ r₀ s₀ p₁ q₁ r₁ s₁ : ℤ}

/-- **The numbers at a member.**  The glued fields of a member restrict to the classes of its
generators and the numbers of its middle circles, weighted by the jumps of a periodic domain,
sum to minus the sign of the surface times its pairing. -/
theorem exists_member_value (hfl : IsSaddleFlow W ι flow V bs p κ κ' oU C C')
    (F₀ : Filling oY T p₀ q₀ r₀ s₀ M.carrier M.orientation)
    (F₁ : Filling oY T p₁ q₁ r₁ s₁ N.carrier N.orientation)
    (hcore : F₀.coreCircle = coreCircle (lowFoot flow κ bs))
    (hcross : ∀ y, F₁.e y = crossMap flow κ κ' (F₀.e y))
    (FM : InstantonFloer.Closed.OrientedFrame M.orientation)
    (FN : InstantonFloer.Closed.OrientedFrame N.orientation) (g : Metric4 W.carrier)
    {χ : Fin n → EuclideanSpace ℝ (Fin 3) → Y} (hχ : IsTunnelCharts T.closedTube χ) {X₀ : Type}
    [TopologicalSpace X₀] [T2Space X₀] [CompactSpace X₀]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X₀] [IsManifold (𝓡 2) ∞ X₀]
    {oX : Manifold.Orientation (𝓡 2) X₀} {Col : X₀ × ℝ → Y}
    (hCol : SurfaceCollar oY T χ oX Col) (Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X₀) {a₀ θ₀ R₀ : ℝ}
    (H : IsTriangleCoordinates T χ (level Col ∘ Φ) a₀ θ₀ R₀ F.band F.torus)
    (hαD : ∀ k, Bridge.BoundsSingularDisc (tunnelExterior T χ)
      ((level Col ∘ Φ) '' range (F.lower k)))
    {τ : ℤ} (hτ : τ = 1 ∨ τ = -1)
    (hsign : ∀ {d : ℕ} (A B : Fin d → Circle → M.carrier)
      (v : ∀ x : M.carrier, TangentSpace (𝓡 3) x),
      IsCompatibleField (F₀.lowerBody χ) (F₀.upperBody χ) A B v →
      ∀ q : S, ∀ y ∈ (chartAt ℂ q).target,
        0 < (τ : ℝ) * surfaceTriple (F₀.extend ∘ level Col ∘ Φ)
          (fun x => frameMap FM.isFrame x) v (chartAt ℂ q) y)
    -- the member
    (h : IsPush F a w) (ha : 0 < a) (hm : m ≤ a) (hε : 0 < ε) (hε' : ε ≤ 1) (hεw : 4 * ε ≤ w)
    {j : ℕ} (hj : j ≤ a)
    (hT : IsPointedTriple (h.frame ha hm).lower (h.frame ha hm).meridianSystem
      ((h.frame ha hm).middleSystem hε hε') (pushPoint F w a j))
    {x y v : SymmetricProductSpace S (n + 1)}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S (n + 1))}
    (hu : IsWhitneyTriangle (HeegaardFloer.torus (range ∘ (h.frame ha hm).lower))
      (HeegaardFloer.torus (range ∘ (h.frame ha hm).meridianSystem))
      (HeegaardFloer.torus (range ∘ (h.frame ha hm).middleSystem hε hε')) x y v u)
    {vc : Fin (n + 1) → ℝ → ℝ}
    (hvc : IsBoundaryLift ((h.frame ha hm).middleSystem hε hε') u (π / 2) π vc)
    (i : Equiv.Perm (Fin (n + 1))) {α β φ φ' u₀ u₁ w₀ w₁ wc : Fin (n + 1) → ℝ}
    (hlen : ∀ k, |β k - α k| < 2 * π)
    (htun : ∀ l : Fin n, ∀ r ∈ uIcc (α l.castSucc) (β l.castSucc),
      (h.frame ha hm).lower (i l.castSucc) (Circle.exp r) ∈ F.band l '' {q | |q.2| < 1})
    (hlast : ∀ l : Fin n, ∀ r ∈ uIcc (α (Fin.last n)) (β (Fin.last n)),
      (h.frame ha hm).lower (i (Fin.last n)) (Circle.exp r) ∉ F.band l '' {q | |q.2| < 1})
    (hclean : ∀ k, ∀ r ∈ uIcc (α k) (β k), r ≠ α k →
      (h.frame ha hm).lower (i k) (Circle.exp r) ∉ circleSet (h.frame ha hm).meridianSystem)
    (hk : ∀ k,
      (∀ r ∈ uIcc (vc k (π / 2)) (wc k), (h.frame ha hm).middleSystem hε hε' k (Circle.exp r)
        ∉ circleSet (h.frame ha hm).meridianSystem) ∧
      (∀ r ∈ uIcc (wc k) (vc k π), (h.frame ha hm).middleSystem hε hε' k (Circle.exp r)
        ∉ circleSet (h.frame ha hm).lower) ∧
      (∀ r ∈ uIcc (wc k) (vc k π), r ≠ vc k π →
        (h.frame ha hm).middleSystem hε hε' k (Circle.exp r)
          ∉ circleSet (h.frame ha hm).meridianSystem) ∧
      (h.frame ha hm).lower (i k) (Circle.exp (α k)) =
        (h.frame ha hm).meridianSystem k (Circle.exp (φ k)) ∧
      (h.frame ha hm).lower (i k) (Circle.exp (β k)) =
        (h.frame ha hm).middleSystem hε hε' k (Circle.exp (vc k (π / 2))) ∧
      (h.frame ha hm).middleSystem hε hε' k (Circle.exp (vc k π)) =
        (h.frame ha hm).meridianSystem k (Circle.exp (φ' k)) ∧
      (u₀ k - α k) * (u₁ k - α k) < 0 ∧ (w₀ k - β k) * (w₁ k - β k) < 0 ∧
      (∀ r ∈ uIcc (u₀ k) (u₁ k), r ≠ α k → (h.frame ha hm).lower (i k) (Circle.exp r) ∉
        circleSet (h.frame ha hm).meridianSystem ∪
          circleSet ((h.frame ha hm).middleSystem hε hε')) ∧
      (∀ r ∈ uIcc (w₀ k) (w₁ k), r ≠ β k → (h.frame ha hm).lower (i k) (Circle.exp r) ∉
        circleSet (h.frame ha hm).meridianSystem ∪
          circleSet ((h.frame ha hm).middleSystem hε hε')) ∧
      (0 < (wc k - vc k π) *
          (conj (velocity ((h.frame ha hm).middleSystem hε hε' k) (Circle.exp (vc k π))) *
            velocity ((h.frame ha hm).meridianSystem k) (Circle.exp (φ' k))).im ↔
        0 < (u₁ k - α k) *
          (conj (velocity ((h.frame ha hm).lower (i k)) (Circle.exp (α k))) *
            velocity ((h.frame ha hm).meridianSystem k) (Circle.exp (φ k))).im) ∧
      0 < (u₁ k - α k) * (β k - α k) ∧ 0 < (w₁ k - β k) * (β k - α k))
    -- the generators
    {sx : Manifold.VectorFieldClass (𝓡 3) M.carrier}
    {sy : Manifold.VectorFieldClass (𝓡 3) N.carrier}
    (hsx : ∃ q : Fin (n + 1) → S, SymmetricProductSpace.mk q =
        SymmetricProductSpace.mk (fun k => (h.frame ha hm).lower (i k) (Circle.exp (α k))) ∧
      IsGeneratorSpinClass (F₀.lowerBody χ) (F₀.upperBody χ)
        (fun k => (F₀.extend ∘ level Col ∘ Φ) ∘ (h.frame ha hm).lower k)
        (fun k => (F₀.extend ∘ level Col ∘ Φ) ∘ (h.frame ha hm).meridianSystem k)
        ((F₀.extend ∘ level Col ∘ Φ) (pushPoint F w a j))
        ((F₀.extend ∘ level Col ∘ Φ) ∘ q) sx)
    (hsy : ∃ q : Fin (n + 1) → S, SymmetricProductSpace.mk q =
        SymmetricProductSpace.mk (fun k => (h.frame ha hm).lower (i k) (Circle.exp (β k))) ∧
      IsGeneratorSpinClass (F₁.lowerBody χ) (F₁.upperBody χ)
        (fun k => (F₁.extend ∘ level Col ∘ Φ) ∘ (h.frame ha hm).lower k)
        (fun k => (F₁.extend ∘ level Col ∘ Φ) ∘ (h.frame ha hm).middleSystem hε hε' k)
        ((F₁.extend ∘ level Col ∘ Φ) (pushPoint F w a j))
        ((F₁.extend ∘ level Col ∘ Φ) ∘ q) sy)
    -- the domain and the pairing
    {P : S → ℤ} {pa pb pc : Fin (n + 1) → ℤ}
    (hP : HasPeriodicBoundary (h.frame ha hm).lower (h.frame ha hm).meridianSystem
      ((h.frame ha hm).middleSystem hε hε') (pushPoint F w a j) P pa pb pc) {l : ℤ}
    (hl : HasTriangleChernPairing (pushPoint F w a j) (Quot.mk _ ⟨u, hu⟩ :
      TriangleClass (HeegaardFloer.torus (range ∘ (h.frame ha hm).lower))
        (HeegaardFloer.torus (range ∘ (h.frame ha hm).meridianSystem))
        (HeegaardFloer.torus (range ∘ (h.frame ha hm).middleSystem hε hε')) x y v) P l)
    {ιM : C(S, M.carrier)} (hι : ∀ q, ιM q = (F₀.extend ∘ level Col ∘ Φ) q)
    (hoff : ∀ q, ιM q ∉ (traceModelOfFlow hfl FM FN).core)
    (hc : ∀ k, Continuous ((h.frame ha hm).middleSystem hε hε' k)) :
    ∃ S₀ : AlmostComplexPair W.orientation,
      RestrictsTo M.orientation (fun q => W.inCollar (0, q)) S₀.spinC sx ∧
      RestrictsTo N.orientation (fun q => W.outCollar (0, q)) S₀.spinC sy ∧
      ∀ (ψ : singularCochain W.carrier ℚ 2)
        (η : singularCochain S₀.Pairs ℚ 1)
        (ζM : singularCochain M.carrier ℚ 1) (ξ : singularCochain N.carrier ℚ 1)
        (B : singularChain (unitInterval × Circle) 2),
        singularCoboundary ℚ W.carrier ℚ 2 ψ = 0 →
        IsPairPrimitive S₀ ψ η →
        singularCoboundary ℚ M.carrier ℚ 1 ζM = singularCochainMap ℚ ℚ 2 W.inEnd ψ →
        singularCoboundary ℚ N.carrier ℚ 1 ξ = singularCochainMap ℚ ℚ 2 W.outEnd ψ →
        singularChainBoundary _ 2 B = Finsupp.single (ofPath (loopPath (annulusRim 1))) 1 -
          Finsupp.single (ofPath (loopPath (annulusRim 0))) 1 →
        ∑ k, (pc k : ℚ) * (traceModelOfFlow hfl FM FN).bandNumber ψ ζM ξ B
          (ιM.comp ⟨(h.frame ha hm).middleSystem hε hε' k, hc k⟩) (fun _ => hoff _) =
            -(τ : ℚ) * l := by
  classical
  set G := h.frame ha hm
  set z := pushPoint F w a j
  obtain ⟨-, hatta, hattb, hattc, hpab, hpac, hpbc, htriple⟩ := id hT
  have hA := Diag.isCurveFamily_of_isSmoothEmbedding hatta.1 hatta.2.1
  have hB := Diag.isCurveFamily_of_isSmoothEmbedding hattb.1 hattb.2.1
  have hC := Diag.isCurveFamily_of_isSmoothEmbedding hattc.1 hattc.2.1
  have hab : Crosses G.lower G.meridianSystem := fun i' j' s t e' h0 =>
    hpab i' j' s t e' (by simp [crossingSign, h0])
  have hac : Crosses G.lower (G.middleSystem hε hε') := fun i' j' s t e' h0 =>
    hpac i' j' s t e' (by simp [crossingSign, h0])
  have hbc : Crosses G.meridianSystem (G.middleSystem hε hε') := fun i' j' s t e' h0 =>
    hpbc i' j' s t e' (by simp [crossingSign, h0])
  have hno : ∀ {i' j' k' : Fin (n + 1)} {r s t : Circle}, G.lower i' r = G.meridianSystem j' s →
      G.meridianSystem j' s ≠ G.middleSystem hε hε' k' t := fun {i' j' k' r s t} e e' =>
    (Set.ext_iff.1 htriple (G.meridianSystem j' s)).1
      ⟨⟨mem_iUnion.2 ⟨i', r, e⟩, mem_iUnion.2 ⟨j', s, rfl⟩⟩, mem_iUnion.2 ⟨k', t, e'.symm⟩⟩
  have hzA : ∀ k, z ∉ range (G.lower k) := fun k hk' => hatta.2.2.2 (mem_iUnion.2 ⟨k, hk'⟩)
  have hzB : ∀ k, z ∉ range (G.meridianSystem k) := fun k hk' =>
    hattb.2.2.2 (mem_iUnion.2 ⟨k, hk'⟩)
  have hzC : ∀ k, z ∉ range (G.middleSystem hε hε' k) := fun k hk' =>
    hattc.2.2.2 (mem_iUnion.2 ⟨k, hk'⟩)
  have hzoff : z ∈ offTriple G.lower G.meridianSystem (G.middleSystem hε hε') := fun h' =>
    h'.elim (fun h'' => h''.elim hatta.2.2.2 hattb.2.2.2) hattc.2.2.2
  -- the parameters
  obtain ⟨v₀, v₁, z₀, z₁, hv₀, hv₁, hz₀, hz₁, hspan, hub, huc, hwc, hstr, hxarc, hvarc, hside⟩ :=
    exists_shrunk_straddles (e := fun k => G.lower (i k)) (B := circleSet G.meridianSystem)
      (C := circleSet (G.middleSystem hε hε'))
      (fun k h' => by
        obtain ⟨k', t, e'⟩ := mem_iUnion.1 h'
        exact hno (hk k).2.2.2.1 ((hk k).2.2.2.1.symm.trans e'.symm))
      hlen hclean (fun k => (hk k).2.2.2.2.2.2.1) (fun k => (hk k).2.2.2.2.2.2.2.1)
      (fun k => (hk k).2.2.2.2.2.2.2.2.1) (fun k => (hk k).2.2.2.2.2.2.2.2.2.1)
      (fun k => (hk k).2.2.2.2.2.2.2.2.2.2.2.1) (fun k => (hk k).2.2.2.2.2.2.2.2.2.2.2.2)
  -- the bands
  obtain ⟨Γa, hΓa, hΓa₀, hΓaz, hΓad⟩ := exists_coreBands hA
    (fun k => (hatta.1 k).contMDiff.comp contMDiff_circleExp) hzA
  obtain ⟨ρ, hερ, hρ, harc, hxG, hyG, hzG⟩ := exists_memberHeight h ha hm hε hε' hεw hj i htun
    hlast (fun k => (hk k).2.2.2.1) fun k => (hk k).2.2.2.2.1
  obtain ⟨Γb, hΓb, hΓb₀, hΓbe, hΓbn⟩ := exists_graphBands (Γ := F.band) hB
    (fun k => (hattb.1 k).contMDiff.comp contMDiff_circleExp) hzB F.isBand
    (i₀ := Fin.castSucc) (Fin.castSucc_injective n) (k := fun _ _ => 0)
    (fun _ => contDiff_const) (fun _ _ => rfl) (b := fun _ => ρ - ε) (fun _ => sub_pos.2 hερ)
    (fun _ _ => by rw [abs_zero, zero_add]; linarith) fun l t =>
      meridianSystem_castSucc_exp G l t
  obtain ⟨Γc, hΓc, hΓc₀, hΓce, hΓcn⟩ := exists_graphBands (Γ := F.band) hC
    (fun k => (hattc.1 k).contMDiff.comp contMDiff_circleExp) hzC F.isBand
    (i₀ := Fin.castSucc) (Fin.castSucc_injective n) (k := fun _ θ => ε * Real.sin θ)
    (fun _ => contDiff_const.mul Real.contDiff_sin) (fun _ θ => by simp)
    (b := fun _ => ρ - ε) (fun _ => sub_pos.2 hερ)
    (fun _ θ => by
      rw [abs_mul, abs_of_pos hε]
      linarith [mul_le_of_le_one_right hε.le (Real.abs_sin_le_one θ)]) fun l t =>
      middleSystem_castSucc_exp G hε hε' l t
  choose o ho hor using fun k => exists_band_orientation (hΓa k)
  -- the field and the small heights
  obtain ⟨ZY, Yf, ind, Ta, Tb, Tc, hZY, hYc, hY0, hind, hTa, hTb, hTc⟩ := exists_field_off_triple
    hA hB hC hab hac hbc (fun _ _ _ _ _ _ => hno) hzoff
  obtain ⟨δ, hδ, hchern⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (eventually_chern_band hT hu hvc (fun k => (hk k).1) (fun k => (hk k).2.1)
      (fun k => (hk k).2.2.1) (i := i) (j := fun k => k) (fun k => (hk k).2.2.2.1)
      (fun k => (hk k).2.2.2.2.1) (fun k => (hk k).2.2.2.2.2.1)
      (u₀ := v₀) (u₁ := v₁) (w₀ := z₀) (w₁ := z₁)
      (fun k => (hstr k).1) (fun k => (hstr k).2) hxarc hvarc
      (fun k => (hk k).2.2.2.2.2.2.2.2.2.2.1.trans (hside k _).symm)
      hΓa hΓa₀ (o := o) (fun k t => hor k (t, 0) (by simp))
      (fun q hq => (hZY q hq).1) hYc hY0 hind hTa hTb hTc hP hl)
  have hPz : P z = 0 := hP.2.1
  -- the discs
  obtain ⟨e, q, xM, xN, ρd, cM, cN, c₀₃, hh, ha₀, Hh₀, sa, sb, sc, ⟨hh₀, hhδ⟩, ⟨ha₀0, ha₀4⟩,
      ⟨hH0, hH4⟩, he, hdisj, hZd, ⟨hez, hxMz, hxNz⟩, hesome, hρd, hqoff, hqz, hqsome, hcM, hcM0,
      hcM1, hcN, hc03, hc0, hc3, hc03c, hsgn, hsum, hclear, hcentre⟩ :=
    exists_regionGeometry hA hB hC hab hac hΓa hΓb hΓc hΓa₀ hΓb₀ hΓc₀ hΓad
      hzoff hΓaz hZY i (fun k => ⟨_, (hk k).2.2.2.1.symm⟩) (fun k => ⟨_, (hk k).2.2.2.2.1.symm⟩)
      hv₀ hv₁ hz₀ hz₁ hspan hub huc hwc hδ hPz
  -- the neighbourhoods
  set Wn : Set S := ⋃ k, openDisc e k
  set Wx : Set S := ⋃ k, (e k).symm '' ball (xM k) (ρd k)
  set Wy : Set S := ⋃ k, (e k).symm '' ball (xN k) (ρd k)
  have hball : ∀ {x : ℂ} {r : ℝ}, ‖x‖ + r ≤ 1 → ball x r ⊆ closedBall (0 : ℂ) 1 :=
    fun {x r} hr u hu => by
      rw [mem_ball, dist_eq_norm] at hu
      rw [mem_closedBall_zero_iff]
      linarith [norm_le_norm_add_norm_sub' u x]
  have hopen : ∀ k {x : ℂ} {r : ℝ}, ‖x‖ + r ≤ 1 → IsOpen ((e k).symm '' ball x r) :=
    fun k x r hr => (e k).symm.isOpen_image_of_subset_source isOpen_ball
      ((hball hr).trans (he k))
  have hWno : IsOpen Wn := isOpen_iUnion fun k => hopen k (by simp)
  have hWxo : IsOpen Wx := isOpen_iUnion fun k => hopen k (hρd k).2.1
  have hWyo : IsOpen Wy := isOpen_iUnion fun k => hopen k (hρd k).2.2
  -- the member
  obtain ⟨hΨι, wM, wN, hwM, hwN, uM, huM, uN, huN, -, -, hagree, hagx, hagy,
      ⟨ξa, ξc, ξc', d, hd, -, hdd₀, hξ1, hlines, hξtr, hsa', hsc', -, hsc''⟩,
      P₀, J, hP₀, Z, Hh, R, Tl, eh, hlow, hup, hrx, hry, -, hZoff, hPoff, hjoin, hR, hTl,
      heh, hlift⟩ :=
    exists_joinData_at_member hfl F₀ F₁ hcore hcross FM FN g hχ hCol Φ H hαD h ha hm hε hε' hT i
      hlen (fun k => (hk k).2.2.2.1) (fun k => (hk k).2.2.2.2.1) hρ harc hxG hyG hzG
      (bd := fun _ => ρ - ε) (fun _ => sub_pos.2 hερ) (fun _ => by linarith) hΓb hΓc hΓb₀ hΓc₀
      hΓbe hΓce hΓbn hΓcn hΓa hΓa₀
      hΓaz hΓad hWno
      (mem_iUnion.2 ⟨none, 0, mem_ball_self one_pos, hez⟩)
      (fun k r hr => mem_iUnion.2 ⟨_, (hesome k).2.2 r hr⟩) hWxo hWyo
      (mem_iUnion.2 ⟨none, 0, by rw [hxMz]; exact mem_ball_self (hρd _).1, hez⟩)
      (mem_iUnion.2 ⟨none, 0, by rw [hxNz]; exact mem_ball_self (hρd _).1, hez⟩)
      (fun k => mem_iUnion.2 ⟨some k, _, mem_ball_self (hρd _).1, (hesome k).1⟩)
      (fun k => mem_iUnion.2 ⟨some k, _, mem_ball_self (hρd _).1, (hesome k).2.1⟩)
      (lt_min ha₀0 hH0) hsx hsy
  set Ψ := fillingChange F₁ F₀
  set ι₁ := F₁.extend ∘ level Col ∘ Φ
  refine ⟨pairOfFields W.orientation g (TraceModel.gluedFields J hP₀), hrx, hry,
    fun ψ η ζM ξN B hψ hη hζM hξN hB' => ?_⟩
  have hιeq : ⇑ιM = Ψ ∘ ι₁ := funext fun q => (hι q).trans (congrFun hΨι q).symm
  have hsM : ∀ q : S, ∀ y ∈ (chartAt ℂ q).target, 0 < (τ : ℝ) * surfaceTriple (Ψ ∘ ι₁)
      (fun x => frameMap FM.isFrame x) wM (chartAt ℂ q) y := by
    have h' := hsign _ _ wM hwM
    rwa [← hΨι] at h'
  obtain ⟨hιs, hι₁s, -, hsurf⟩ :=
    memberSurface_spec hfl F₀ F₁ hcore hcross FM FN hχ hCol Φ hwM hwN hτ hsM
  set yM : S → ℝ × ℂ := tangentValue (Ψ ∘ ι₁) (fun x => frameMap FM.isFrame x) Yf
  set yN : S → ℝ × ℂ := tangentValue ι₁ (fun x => frameMap FN.isFrame x) Yf
  have hYc' : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S,
      ContinuousOn (TransverseField.component Yf φ) (φ.source ∩ (↑ZY : Set S)ᶜ) := hYc
  have hnotW : ∀ q, (∀ k, q ∉ openDisc e k) → q ∉ Wn := fun q hq h' =>
    (mem_iUnion.1 h').elim hq
  have hZd' : ∀ k u, ‖u‖ ≤ 1 → (e k).symm u ∉ ZY := fun k u hu' h' =>
    hZd _ h' k ⟨u, mem_closedBall_zero_iff.2 hu', rfl⟩
  -- the strips and the discs over the lines
  have hOa : ∀ k t y, |y| ≤ ha₀ → Γa k (t, y) ∈ (↑ZY : Set S)ᶜ := fun k t y hy => by
    obtain ⟨Q, hQ⟩ := exists_side_nonneg (fun Q => (hsgn Q k).1) (hsum k).1 y
    exact ((hclear Γa ha₀ sa xM cM Q (Or.inl (Or.inl rfl)) k t).1 y
      (mem_uIcc_zero_of_side hy (hsgn Q k).1 hQ)).1
  have hOb : ∀ k t y, |y| ≤ Hh₀ → Γb k (t, y) ∈ (↑ZY : Set S)ᶜ := fun k t y hy => by
    obtain ⟨Q, hQ⟩ := exists_side_nonneg (fun Q => (hsgn Q k).2.1) (hsum k).2.1 y
    exact ((hclear Γb Hh₀ sb xM cM Q (Or.inl (Or.inr rfl)) k t).1 y
      (mem_uIcc_zero_of_side hy (hsgn Q k).2.1 hQ)).1
  have hOc : ∀ k t y, |y| ≤ Hh₀ → Γc k (t, y) ∈ (↑ZY : Set S)ᶜ := fun k t y hy => by
    obtain ⟨Q, hQ, hQ'⟩ : ∃ Q, (Q = 1 ∨ Q = 2) ∧ 0 ≤ (sc Q k : ℝ) * y := by
      have e : (sc 2 k : ℝ) = -sc 1 k := by
        exact_mod_cast eq_neg_of_add_eq_zero_right (hsum k).2.2
      rcases le_total 0 ((sc 1 k : ℝ) * y) with h' | h'
      · exact ⟨1, Or.inl rfl, h'⟩
      · exact ⟨2, Or.inr rfl, by rw [e, neg_mul]; linarith⟩
    exact ((hclear Γc Hh₀ sc xN cN Q (Or.inr ⟨rfl, hQ⟩) k t).1 y
      (mem_uIcc_zero_of_side hy (hsgn Q k).2.2 hQ')).1
  obtain ⟨hdiscM, hdiscN⟩ := exists_memberDiscs hfl F₀ F₁ hcore hcross FM FN hχ hCol Φ hA hB hC hwM
    hwN hτ hsM huM huN hΓa hΓb hΓc hΓa₀ hΓb₀ hΓc₀ hd hlines hsa' hsc' hsc''
    (ha₀ := ha₀) (hb₀ := Hh₀) (hc₀ := Hh₀) ⟨hdd₀.trans (min_le_left _ _), ha₀4⟩
    ⟨hdd₀.trans (min_le_right _ _), hH4⟩ ⟨hdd₀.trans (min_le_right _ _), hH4⟩ hYc'
    (fun q hq => hY0 q hq) hOa hOb hOc (winds_bandDeriv_of_velocity hA hΓa hΓa₀ hTa)
    (winds_bandDeriv_of_velocity hB hΓb hΓb₀ hTb) (winds_bandDeriv_of_velocity hC hΓc hΓc₀ hTc)
  -- the orientation is the sign
  have hξo : ∀ k, ξa k = τ * o k := fun k =>
    sign_eq_mul_orientation hιs hτ (hξ1 k).1 (ho k) hsM (hor k (0, 0) (by simp))
      (hξtr k (0, 0) (by simp) _ _ (Or.inl rfl))
  -- the formula
  have hval := TraceModel.sum_bandNumber_eq_regions hη hψ
    (isPositive_traceModelOfFlow hfl FM FN).1 (isPositive_traceModelOfFlow hfl FM FN).2
    (fun q => ⟨(traceModelOfFlow_inEnd hfl FM FN q).1, (traceModelOfFlow_inEnd hfl FM FN q).2.1,
      (traceModelOfFlow_inEnd hfl FM FN q).2.2.1⟩)
    (fun q => ⟨(traceModelOfFlow_outEnd hfl FM FN q).1, (traceModelOfFlow_outEnd hfl FM FN q).2.1,
      (traceModelOfFlow_outEnd hfl FM FN q).2.2.1⟩)
    (notMem_points_traceModelOfFlow hfl FM FN J hP₀).1
    (notMem_points_traceModelOfFlow hfl FM FN J hP₀).2 hζM hξN hB'
    (ιM := ιM) (ιN := ι₁) hι₁s.continuous hoff
    (fun q σ => by rw [hιeq]; exact hPoff σ q)
    (fun q => by
      rw [hι]
      exact (surface_traceModelOfFlow hfl FM FN F₀ F₁ hcore hcross (hCol.mem_complement _)).2.1)
    (yM := yM) (yN := yN) (fun q => by rw [hιeq]; exact ((hsurf q).2.2 Yf).1)
    (B := ↑ZY ∪ {q | uM (Ψ (ι₁ q)) ≠ wM (Ψ (ι₁ q))})
    (B' := ↑ZY ∪ {q | uN (ι₁ q) ≠ wN (ι₁ q)})
    ((continuousOn_tangentValue hιs (continuous_frameMap FM.isFrame) hYc').mono
      (compl_subset_compl.2 subset_union_left))
    (fun q hq r => by
      rw [mem_union, not_or, mem_ofPred_eq, not_not] at hq
      rw [hιeq, hlow]
      show yM q ≠ r • frameMap FM.isFrame _ (uM (Ψ (ι₁ q)))
      rw [hq.2]
      exact (((hsurf q).2.2 Yf).2 (hY0 q hq.1) r).1)
    ((continuousOn_tangentValue hι₁s (continuous_frameMap FN.isFrame) hYc').mono
      (compl_subset_compl.2 subset_union_left))
    (fun q hq r => by
      rw [mem_union, not_or, mem_ofPred_eq, not_not] at hq
      rw [hup]
      show yN q ≠ r • frameMap FN.isFrame _ (uN (ι₁ q))
      rw [hq.2]
      exact (((hsurf q).2.2 Yf).2 (hY0 q hq.1) r).2)
    hA hB hC hab hac hbc hP he hdisj (Zs := ZY)
    (fun q hq => (hZY q hq).1) hZd
    (fun q hq hout => hq.resolve_right fun h' => h' (hagree q (hnotW q hout)).1)
    (fun q hq hout => hq.resolve_right fun h' => h' (hagree q (hnotW q hout)).2)
    (fun f hf => exists_memberLift hfl F₀ F₁ hcore hcross FM FN hχ hCol Φ hwM hwN hτ hsM J hZoff
      hjoin hR hTl heh hlift hYc' hY0 (ιM := ιM) (congrFun hιeq) hoff f
      fun u => ⟨hnotW _ (hf u).1, (hf u).2⟩)
    (τ := τ) (ind := ind)
    (fun q hq => by
      have hfar : (⋂ k, (closedDisc e k)ᶜ) ∈ 𝓝 q := Filter.iInter_mem.2 fun k =>
        ((isCompact_closedBall _ _).image_of_continuousOn
          ((e k).continuousOn_symm.mono (he k))).isClosed.isOpen_compl.mem_nhds (hZd q hq k)
      rw [hιeq]
      refine eventually_disc_zero hιs (continuous_frameMap FM.isFrame) hτ hsM
        J.continuous_lowerMap ?_ ?_ (hind q hq)
      · filter_upwards [hfar] with x' hx'
        rw [hlow]
        show frameMap FM.isFrame _ (uM (Ψ (ι₁ x'))) = frameMap FM.isFrame _ (wM (Ψ (ι₁ x')))
        rw [(hagree x' (hnotW x' fun k h' =>
          mem_iInter.1 hx' k (image_mono ball_subset_closedBall h'))).1]
      · rw [eventually_nhdsWithin_iff]
        filter_upwards [(chartAt ℂ q).open_source.mem_nhds (mem_chart_source ℂ q),
          (ZY.erase q).finite_toSet.isClosed.isOpen_compl.mem_nhds (x := q) (by simp)]
          with x' hx₁ hx₂ hne
        have hx₃ : x' ∉ ZY := fun h' => hx₂ (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hne, h'⟩))
        exact (hYc _ (IsManifold.chart_mem_maximalAtlas q)).continuousAt
          (((chartAt ℂ q).open_source.sdiff ZY.finite_toSet.isClosed).mem_nhds ⟨hx₁, hx₃⟩))
    hqoff (fun k => (hρd k).2.1) (fun k => (hρd k).2.2)
    (fun k u hu' hmem => hmem.elim (fun h' => absurd h' (hZd' k u hu')) fun h' =>
      norm_sub_lt_of_mem_iUnion_image_ball he hdisj (fun k => (hρd k).2.1) hu'
        (not_not.1 fun h'' => h' (hagx _ h'')))
    (fun k u hu' hmem => hmem.elim (fun h' => absurd h' (hZd' k u hu')) fun h' =>
      norm_sub_lt_of_mem_iUnion_image_ball he hdisj (fun k => (hρd k).2.2) hu'
        (not_not.1 fun h'' => h' (hagy _ h'')))
    cM cN c₀₃ hcM hcM0 hcM1 hcN hc03 hc0 hc3 hc03c hΓa hΓb hΓc hΓa₀
    hΓb₀ hΓc₀ ha₀0 (by linarith) ho hor hξo (by rw [hιeq, hlow]; exact hdiscM)
    (by rw [hup]; exact hdiscN) (fun Q k => (hsgn Q k).1)
    (fun Q k => (hsgn Q k).2.1) (fun Q k => (hsgn Q k).2.2) (fun k => (hsum k).1)
    (fun k => (hsum k).2.1) (fun k => (hsum k).2.2) hclear hcentre
  rw [hval]
  have hl' := hchern ⟨hh₀, hhδ⟩
  have hpts : ∑ k, ((P ((e k).symm (q 0 k)) : ℚ) + P ((e k).symm (q 1 k)) +
      P ((e k).symm (q 2 k)) - P ((e k).symm (q 3 k))) =
      ∑ k, ((P (Γa (i k) (v₀ k, hh)) : ℚ) + P (Γa (i k) (z₁ k, -hh)) +
        P (Γa (i k) (z₀ k, hh)) - P (Γa (i k) (v₁ k, hh))) := by
    rw [Fintype.sum_option]
    simp [hqz, hPz, hqsome]
  rw [hpts, hl']
  push_cast
  rfl

end SpinC

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
