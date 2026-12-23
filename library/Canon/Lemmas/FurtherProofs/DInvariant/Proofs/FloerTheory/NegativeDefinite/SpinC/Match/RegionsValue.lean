import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Match.BandLineValue
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Match.Squashed
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Match.SurfaceCochain

/-!
# The numbers from the regions

Squash the surface of a triple from four families of centres, three weighted by one and one by
minus one, so that for each circle the weighted sides of the lines cancel; the first and last are
joined by paths that avoid the third family.  The lines beside the first two families bound discs
in `M` and those beside the third in `N`, with the turns of the sides.  Then the numbers of the
circles of the third family, weighted by the jumps of a periodic domain, are minus the sign of the
surface times the index and turn terms plus the weighted values of the domain at the centres.

## Main results

*
  `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.TraceModel.sum_bandNumber_eq_regions`:
  the formula. -/

open Set Function Metric Filter AlgebraicTopology FloerAnalysis FloerAnalysis.SpinClass
  FloerAnalysis.Isotopy EulerVect PoleDegree SingularSimplex HeegaardFloer HeegaardFloer.CurveFamily
  HeegaardFloer.ModelDisk

open scoped Manifold ContDiff Topology Real ComplexConjugate

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.TraceModel

open _root_.FloerTheory.NegativeDefinite _root_.FloerTheory.NegativeDefinite.SpinC
  _root_.FloerTheory.NegativeDefinite.SpinC.TraceModel

open FurtherProofs.DInvariant

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X} {g : Metric4 X}
  {M N : Type} [TopologicalSpace M] [TopologicalSpace N] [T1Space M] {D : TraceModel X M N}
  {P₀ : Finset (ℝ × M)} {F : D.JoinData (P₀ : Set (ℝ × M))}
  {hP₀ : ∀ q ∈ P₀, q.2 ∉ D.core → (𝓡∂ 4).IsInteriorPoint (D.phasePoint q)}
  {ψ : singularCochain X ℚ 2} {jM : C(M, X)} {jN : C(N, X)}
  {η : singularCochain (pairOfFields oX g (gluedFields F hP₀)).Pairs ℚ 1}
  {ζM : singularCochain M ℚ 1} {ξN : singularCochain N ℚ 1}
  {C : singularChain (unitInterval × Circle) 2}
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {n : ℕ} {a b c : Fin n → Circle → S} {z : S} {P : S → ℤ} {ja jb jc : Fin n → ℤ}
  {κ : Type} [Fintype κ] {e : κ → OpenPartialHomeomorph S ℂ}

/-- **The numbers from the regions.** -/
theorem sum_bandNumber_eq_regions
    (h : IsPairPrimitive (pairOfFields oX g (gluedFields F hP₀)) ψ η)
    (hψ : singularCoboundary ℚ X ℚ 2 ψ = 0)
    (hlow : D.lower.IsPositive oX) (hup : D.upper.IsPositive oX)
    (hfM : ∀ p, jM p ∈ D.lower.domain ∧ D.lower.base (jM p) = p ∧ D.lower.time (jM p) = 0)
    (hfN : ∀ p, jN p ∈ D.upper.domain ∧ D.upper.base (jN p) = p ∧ D.upper.time (jN p) = 0)
    (hin : ∀ p, jM p ∉ (gluedFields F hP₀).points) (hout : ∀ p, jN p ∉ (gluedFields F hP₀).points)
    (hζM : singularCoboundary ℚ M ℚ 1 ζM = singularCochainMap ℚ ℚ 2 jM ψ)
    (hξ : singularCoboundary ℚ N ℚ 1 ξN = singularCochainMap ℚ ℚ 2 jN ψ)
    (hC : singularChainBoundary _ 2 C = Finsupp.single (ofPath (loopPath (annulusRim 1))) 1 -
      Finsupp.single (ofPath (loopPath (annulusRim 0))) 1)
    -- the surface and the fields
    {ιM : C(S, M)} {ιN : S → N} (hιN : Continuous ιN) (hoff : ∀ p, ιM p ∉ D.core)
    (hιP : ∀ p σ, (σ, ιM p) ∉ P₀) (hacross : ∀ p, D.across (ιM p) = ιN p)
    {yM yN : S → ℝ × ℂ} (htr : ∀ p, D.transfer (ιM p) (yM p) = yN p) {B B' : Set S}
    (hyM : ContinuousOn yM Bᶜ) (hnM : ∀ p ∉ B, ∀ r : ℝ, yM p ≠ r • F.lowerMap (ιM p))
    (hyN : ContinuousOn yN B'ᶜ) (hnN : ∀ p ∉ B', ∀ r : ℝ, yN p ≠ r • F.upperMap (ιN p))
    -- the triple and the discs
    (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hc : IsCurveFamily c) (hab : Crosses a b)
    (hac : Crosses a c) (hbc : Crosses b c) (hP : HasPeriodicBoundary a b c z P ja jb jc)
    (he : ∀ k, closedBall (0 : ℂ) 1 ⊆ (e k).target)
    (hd : Pairwise fun j k => Disjoint (closedDisc e j) (closedDisc e k))
    {Zs : Finset S} (hZoff : ∀ p ∈ Zs, p ∈ offTriple a b c)
    (hZd : ∀ p ∈ Zs, ∀ k, p ∉ closedDisc e k)
    (hB : ∀ p ∈ B, (∀ k, p ∉ openDisc e k) → p ∈ Zs)
    (hB' : ∀ p ∈ B', (∀ k, p ∉ openDisc e k) → p ∈ Zs)
    (hlift : ∀ f : C(Circle, S), (∀ w, (∀ k, f w ∉ openDisc e k) ∧ f w ∉ Zs) →
      ∃ (Sb : C(unitInterval × Circle, ℂ × ℂ)) (k : ℤ),
        (∀ p, IsSpinor (F.joining (D.phase (D.band (ιM.comp f) (fun _ => hoff _) p))
          (ιM (f p.2))) (Sb p) ∧ Sb p ≠ 0) ∧
        Winds (fun θ => normal (Sb (0, Circle.exp θ)) (yM (f (Circle.exp θ)))) k ∧
        Winds (fun θ => normal (Sb (1, Circle.exp θ)) (yM (f (Circle.exp θ)))) k)
    -- the zeros
    {τ : ℤ} {ind : S → ℤ}
    (hzero : ∀ p ∈ Zs, ∀ᶠ r : ℝ in 𝓝[>] 0,
      ∃ (d : C(closedBall (0 : ℂ) 1, M)) (s : closedBall (0 : ℂ) 1 → ℂ × ℂ),
      (∀ w, d (discRim w) = ιM (coordCircle p r w)) ∧ Continuous s ∧
      (∀ u, IsSpinor (F.lowerMap (d u)) (s u) ∧ s u ≠ 0) ∧
      Winds (fun θ => normal (s (discRim (Circle.exp θ)))
        (yM (coordCircle p r (Circle.exp θ)))) (τ * ind p))
    -- the centres
    {q : Fin 4 → κ → ℂ} (hqoff : ∀ Q k, (e k).symm (q Q k) ∈ offTriple a b c)
    {xM xN : κ → ℂ} {ρ : κ → ℝ} (hxM : ∀ k, ‖xM k‖ + ρ k ≤ 1) (hxN : ∀ k, ‖xN k‖ + ρ k ≤ 1)
    (hBM : ∀ k u, ‖u‖ ≤ 1 → (e k).symm u ∈ B → ‖u - xM k‖ < ρ k)
    (hBN : ∀ k u, ‖u‖ ≤ 1 → (e k).symm u ∈ B' → ‖u - xN k‖ < ρ k)
    (cM cN : Fin 4 → C(unitInterval, κ → ℂ)) (c₀₃ : C(unitInterval, κ → ℂ))
    (hcM : ∀ Q τ k, ‖cM Q τ k‖ < 1) (hcM0 : ∀ Q, cM Q 0 = xM) (hcM1 : ∀ Q, cM Q 1 = q Q)
    (hcN : ∀ Q, Q = 1 ∨ Q = 2 → (∀ τ k, ‖cN Q τ k‖ < 1) ∧ cN Q 0 = xN ∧ cN Q 1 = q Q)
    (hc₀₃ : ∀ τ k, ‖c₀₃ τ k‖ < 1) (hc₀ : c₀₃ 0 = q 0) (hc₃ : c₀₃ 1 = q 3)
    (hc₀₃c : ∀ i w τ k, c i w ≠ (e k).symm (c₀₃ τ k))
    -- the lines
    {Γa Γb Γc : Fin n → ℝ × ℝ → S} (hΓa : ∀ i, IsBand (Γa i)) (hΓb : ∀ i, IsBand (Γb i))
    (hΓc : ∀ i, IsBand (Γc i)) (hΓa₀ : ∀ i t, a i (Circle.exp t) = Γa i (t, 0))
    (hΓb₀ : ∀ i t, b i (Circle.exp t) = Γb i (t, 0))
    (hΓc₀ : ∀ i t, c i (Circle.exp t) = Γc i (t, 0)) {ha₀ hb₀ hc₀' : ℝ} (hh₀ : 0 < ha₀)
    (hh₁ : ha₀ < 1)
    {ξa ξb ξc Ta Tb Tc : Fin n → ℤ} {o : Fin n → ℤ} (ho : ∀ i, o i = 1 ∨ o i = -1)
    (hor : ∀ i (p : ℝ × ℝ), |p.2| < 1 →
      0 < (o i : ℝ) * (conj (bandDeriv (Γa i) p (1, 0)) * bandDeriv (Γa i) p (0, 1)).im)
    (hξo : ∀ i, ξa i = τ * o i)
    (hdiscM : ∀ (G : Fin n → ℝ × ℝ → S) (h₀ : ℝ) (ξ T : Fin n → ℤ),
      (G, h₀, ξ, T) ∈ ({(Γa, ha₀, ξa, Ta), (Γb, hb₀, ξb, Tb)} : Set _) →
      ∀ i, ∀ s : ℤ, s = 1 ∨ s = -1 →
      ∃ (d : C(closedBall (0 : ℂ) 1, M)) (sd : closedBall (0 : ℂ) 1 → ℂ × ℂ),
        (∀ θ, d (discRim (Circle.exp θ)) = ιM (G i (θ, s * h₀))) ∧ Continuous sd ∧
        (∀ u, IsSpinor (F.lowerMap (d u)) (sd u) ∧ sd u ≠ 0) ∧
        Winds (fun θ => normal (sd (discRim (Circle.exp θ))) (yM (G i (θ, s * h₀))))
          (-(s * ξ i) - τ * T i))
    (hdiscN : ∀ i, ∀ s : ℤ, s = 1 ∨ s = -1 →
      ∃ (d : C(closedBall (0 : ℂ) 1, N)) (sd : closedBall (0 : ℂ) 1 → ℂ × ℂ),
        (∀ θ, d (discRim (Circle.exp θ)) = ιN (Γc i (θ, s * hc₀'))) ∧ Continuous sd ∧
        (∀ u, IsSpinor (F.upperMap (d u)) (sd u) ∧ sd u ≠ 0) ∧
        Winds (fun θ => normal (sd (discRim (Circle.exp θ))) (yN (Γc i (θ, s * hc₀'))))
          (-(s * ξc i) - τ * Tc i))
    -- the sides
    {sa sb sc : Fin 4 → Fin n → ℤ} (hsa : ∀ Q i, sa Q i = 1 ∨ sa Q i = -1)
    (hsb : ∀ Q i, sb Q i = 1 ∨ sb Q i = -1) (hsc : ∀ Q i, sc Q i = 1 ∨ sc Q i = -1)
    (hsa₀ : ∀ i, sa 0 i + sa 1 i + sa 2 i - sa 3 i = 0)
    (hsb₀ : ∀ i, sb 0 i + sb 1 i + sb 2 i - sb 3 i = 0) (hsc₀ : ∀ i, sc 1 i + sc 2 i = 0)
    (hclear : ∀ (G : Fin n → ℝ × ℝ → S) (h₀ : ℝ) (s : Fin 4 → Fin n → ℤ) (x : κ → ℂ)
      (cp : Fin 4 → C(unitInterval, κ → ℂ)) (Q : Fin 4),
      (G, h₀, s, x, cp) ∈ ({(Γa, ha₀, sa, xM, cM), (Γb, hb₀, sb, xM, cM)} : Set _) ∨
        ((G, h₀, s, x, cp) = (Γc, hc₀', sc, xN, cN) ∧ (Q = 1 ∨ Q = 2)) → ∀ i t,
      (∀ v ∈ uIcc 0 ((s Q i : ℝ) * h₀), G i (t, v) ∉ Zs ∧ ∀ k, G i (t, v) ≠ (e k).symm (q Q k)) ∧
      ∀ k, (∀ r, G i (t, (s Q i : ℝ) * h₀) ≠ (e k).symm (cp Q r k)) ∧
        ∀ u, ‖u - x k‖ < ρ k → ‖u‖ ≤ 1 → G i (t, (s Q i : ℝ) * h₀) ≠ (e k).symm u)
    (hcentre : ∀ Q k, P ((e k).symm (q Q k)) = 0 ∨ ∃ i,
      (e k).symm (q Q k) ∈ Γa i '' (univ ×ˢ Ioo (-ha₀) ha₀) ∧
      (∀ p ∈ Zs, p ∉ Γa i '' (univ ×ˢ Icc (-ha₀) ha₀)) ∧
      (∀ l, l ≠ k → (e l).symm (q Q l) ∉ Γa i '' (univ ×ˢ Icc (-ha₀) ha₀)) ∧
      ∀ s : ℤ, s = 1 ∨ s = -1 → ∀ t l, (∀ r, Γa i (t, s * ha₀) ≠ (e l).symm (cM Q r l)) ∧
        ∀ u, ‖u - xM l‖ < ρ l → ‖u‖ ≤ 1 → Γa i (t, s * ha₀) ≠ (e l).symm u) :
    ∑ i, (jc i : ℚ) * D.bandNumber ψ ζM ξN C (ιM.comp ⟨c i, hc.continuous i⟩) (fun _ => hoff _) =
      -(τ : ℚ) * (∑ p ∈ Zs, (ind p : ℚ) * P p + ∑ i, (ja i : ℚ) * Ta i +
        ∑ i, (jb i : ℚ) * Tb i + ∑ i, (jc i : ℚ) * Tc i +
        ∑ k, ((P ((e k).symm (q 0 k)) : ℚ) + P ((e k).symm (q 1 k)) + P ((e k).symm (q 2 k)) -
          P ((e k).symm (q 3 k)))) := by
  classical
  obtain ⟨φ, hφ, hdisc, hband⟩ := exists_surfaceCochain h hlow hup hfM hfN hin hout hζM hξ hC ιM
    hιP hyM hnM
  set Λ : Fin n → ℚ := fun i =>
    D.bandNumber ψ ζM ξN C (ιM.comp ⟨c i, hc.continuous i⟩) (fun _ => hoff _)
  have hq : ∀ Q k, ‖q Q k‖ < 1 := fun Q k => hcM1 Q ▸ hcM Q 1 k
  have hnot : ∀ p ∈ offTriple a b c, ∀ i w, a i w ≠ p ∧ b i w ≠ p ∧ c i w ≠ p := fun p hp i w => by
    refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> simp [offTriple, Manifold3.circleSet] at hp
    exacts [hp.1.1 i w rfl, hp.1.2 i w rfl, hp.2 i w rfl]
  -- the squashed circles of the third family
  have hgc : ∀ Q i, ∃ g : C(Circle, ↥Bᶜ), ∀ w, (g w : S) = squash e (q Q) (c i w) := fun Q i => by
    obtain ⟨sq, hsq⟩ := exists_squashMap he hd (hq Q)
      (E := (Zs : Set S) ∪ range fun k => (e k).symm (q Q k)) (fun k => Or.inr ⟨k, rfl⟩)
      (fun p hp hk => Or.inl (hB p hp hk))
      fun k u hu => notMem_of_norm_eq_one he hd (Zs := (Zs : Set S)) hZd hB k hu
    exact ⟨sq.comp ⟨fun w => ⟨c i w, fun hw => hw.elim (fun hw => (hnot _ (hZoff _ hw) i w).2.2 rfl)
      fun ⟨k, hk⟩ => (hnot _ (hqoff Q k) i w).2.2 hk.symm⟩, (hc.continuous i).subtype_mk _⟩,
      fun w => hsq _⟩
  choose gc hgc using hgc
  set vc : Fin 4 → Fin n → ℚ := fun Q i => loopValue φ (gc Q i)
  have hvc : ∀ Q i (g' : C(Circle, ↥Bᶜ)), (∀ w, (g' w : S) = squash e (q Q) (c i w)) →
      loopValue φ g' = vc Q i := fun Q i g' hg' => congrArg (loopValue φ)
    (ContinuousMap.ext fun w => Subtype.ext ((hg' w).trans (hgc Q i w).symm))
  have hexp : ∀ {f f' : Circle → S}, (∀ t : ℝ, f (Circle.exp t) = f' (Circle.exp t)) → f = f' :=
    fun hf => funext fun w => by obtain ⟨t, rfl⟩ := Circle.exp_surjective w; exact hf t
  have hvc₁₂ : ∀ Q, Q = 1 ∨ Q = 2 → ∀ i,
      vc Q i = Λ i + ((sc Q i * ξc i + τ * Tc i : ℤ) : ℚ) := fun Q hQ i => by
    obtain ⟨hcn, hcn0, hcn1⟩ := hcN Q hQ
    obtain ⟨d, sd, hdr, hsd, hsdn, hm⟩ := hdiscN i (sc Q i) (hsc Q i)
    obtain ⟨γ, ℓ, H, hγ, hℓ, hH⟩ := exists_line_homotopy (hΓc i) 0 ((sc Q i : ℝ) * hc₀')
    have hcl := hclear Γc hc₀' sc xN cN Q (Or.inr ⟨rfl, hQ⟩) i
    have hmem : ∀ r : unitInterval,
        (1 - (r : ℝ)) * 0 + r * ((sc Q i : ℝ) * hc₀') ∈ uIcc 0 ((sc Q i : ℝ) * hc₀') := fun r => by
      rw [← segment_eq_uIcc]
      exact ⟨1 - r, r, by linarith [r.2.2], r.2.1, by ring, rfl⟩
    have hHp : ∀ p, ∃ t, ∃ v ∈ uIcc 0 ((sc Q i : ℝ) * hc₀'), H p = Γc i (t, v) := fun p => by
      obtain ⟨t, ht⟩ := Circle.exp_surjective p.2
      exact ⟨t, _, hmem p.1, by rw [show p = (p.1, Circle.exp t) from Prod.ext rfl ht.symm, hH]⟩
    have e₁ : γ = ⟨c i, hc.continuous i⟩ := DFunLike.ext' (hexp fun t => by
      rw [hγ]; exact (hΓc₀ i t).symm)
    subst e₁
    refine (loopValue_squash_band (F := F) (ιN := ιN) (yN := yN) (x := xN) (q := q Q) he hd
      (Zs := (Zs : Set S)) hZd hfM hfN hψ hζM hξ hC hoff hband hB' hlift hyN hιN hacross htr
      F.continuous_upperMap hnN (cN Q) hcn hcn0 hcn1 hxN hBN H
      (fun p => by obtain ⟨t, v, hv, ep⟩ := hHp p; rw [ep]; exact ((hcl t).1 v hv).1)
      (fun p k => by obtain ⟨t, v, hv, ep⟩ := hHp p; rw [ep]; exact ((hcl t).1 v hv).2 k)
      (fun w r k => by
        obtain ⟨t, rfl⟩ := Circle.exp_surjective w
        rw [hℓ]
        exact ((hcl t).2 k).1 r)
      (fun w k u h₁ h₂ => by
        obtain ⟨t, rfl⟩ := Circle.exp_surjective w
        rw [hℓ]
        exact ((hcl t).2 k).2 u h₁ h₂)
      (d := d) (fun w => by obtain ⟨t, rfl⟩ := Circle.exp_surjective w; rw [hdr, hℓ]) hsd hsdn
      (m := -(sc Q i * ξc i) - τ * Tc i) (by simpa only [hℓ] using hm) (gc Q i) (hgc Q i)).trans ?_
    show Λ i - _ = _
    push_cast
    ring
  have hvc₀₃ : ∀ i, vc 0 i = vc 3 i := fun i =>
    loopValue_squash_move he hd (Zs := (Zs : Set S)) hZd hB hφ c₀₃ hc₀₃
      (γ := ⟨c i, hc.continuous i⟩) (fun w hw => (hnot _ (hZoff _ hw) i w).2.2 rfl)
      (fun w r k => hc₀₃c i w r k) (fun w => by rw [hc₀]; exact hgc 0 i w)
      fun w => by rw [hc₃]; exact hgc 3 i w
  -- lines of the first two families
  have hline : ∀ (G : Fin n → ℝ × ℝ → S) (h₀ : ℝ) (s : Fin 4 → Fin n → ℤ) (ξ T : Fin n → ℤ)
      (u : Fin n → Circle → S), (∀ i, IsBand (G i)) →
      (∀ i t, u i (Circle.exp t) = G i (t, 0)) → (∀ Q i, s Q i = 1 ∨ s Q i = -1) →
      (G, h₀, ξ, T) ∈ ({(Γa, ha₀, ξa, Ta), (Γb, hb₀, ξb, Tb)} : Set _) →
      (G, h₀, s, xM, cM) ∈ ({(Γa, ha₀, sa, xM, cM), (Γb, hb₀, sb, xM, cM)} : Set _) →
      ∀ Q i (g' : C(Circle, ↥Bᶜ)), (∀ w, (g' w : S) = squash e (q Q) (u i w)) →
        loopValue φ g' = ((s Q i * ξ i + τ * T i : ℤ) : ℚ) := by
    intro G h₀ s ξ T u hG hu hs h₁ h₂ Q i g' hg'
    obtain ⟨d, sd, hdr, hsd, hsdn, hm⟩ := hdiscM G h₀ ξ T h₁ i (s Q i) (hs Q i)
    have hcl := hclear G h₀ s xM cM Q (Or.inl h₂) i
    rw [loopValue_squash_line he hd (Zs := (Zs : Set S)) hZd hB hφ hdisc (q := q Q) (x := xM)
      (cM Q) (hcM Q) (hcM0 Q) (hcM1 Q) hxM hBM (hG i) (fun t => (hcl t).1) (fun t => (hcl t).2)
      hdr hsd hsdn hm g' fun t => by rw [hg', hu]]
    push_cast
    ring
  have hva := hline Γa ha₀ sa ξa Ta a hΓa hΓa₀ hsa (Or.inl rfl) (Or.inl rfl)
  have hvb := hline Γb hb₀ sb ξb Tb b hΓb hΓb₀ hsb (Or.inr rfl) (Or.inr rfl)
  -- the relation for each family of centres
  have hrel : ∀ Q, ∑ i, (ja i : ℚ) * ((sa Q i * ξa i + τ * Ta i : ℤ) : ℚ) +
      ∑ i, (jb i : ℚ) * ((sb Q i * ξb i + τ * Tb i : ℤ) : ℚ) + ∑ i, (jc i : ℚ) * vc Q i =
      ∑ p ∈ Zs, (P p : ℚ) * (-(τ * ind p : ℤ) : ℚ) +
        ∑ k, (P ((e k).symm (q Q k)) : ℚ) * (-2 * τ : ℚ) := by
    intro Q
    refine sum_periodic_squash_eq ha hb hc hab hac hbc hP he hd (hq Q) (hqoff Q) hZoff hZd hB hφ
      (hva Q) (hvb Q) (hvc Q) (fun p hp => ?_) fun k => ?_
    · have hnin : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ w : Circle, ∀ k, coordCircle p r w ∉ openDisc e k := by
        have hO : (⋂ k, (closedDisc e k)ᶜ) ∈ 𝓝 p := Filter.iInter_mem.2 fun k =>
          (((isCompact_closedBall _ _).image_of_continuousOn
            ((e k).continuousOn_symm.mono (he k))).isClosed.isOpen_compl.mem_nhds (hZd p hp k))
        obtain ⟨r₁, hr₁, hsub⟩ := nhds_basis_closedBall.mem_iff.1
          (((chartAt ℂ p).continuousAt_symm (mem_chart_target ℂ p)).preimage_mem_nhds
            (by rw [(chartAt ℂ p).left_inv (mem_chart_source ℂ p)]; exact hO))
        filter_upwards [Ioc_mem_nhdsGT hr₁] with r hr w k hk
        exact mem_iInter.1 (hsub (show chartAt ℂ p p + r * (w : ℂ) ∈ closedBall _ r₁ by
          simpa [Complex.norm_real, abs_of_pos hr.1, Circle.norm_coe] using hr.2)) k
            (image_mono ball_subset_closedBall hk)
      filter_upwards [hzero p hp, hnin] with r hr hn g' hg'
      obtain ⟨d, s, hdr, hs, hsn, hm⟩ := hr
      have hgw : ∀ w, (g' w : S) = coordCircle p r w := fun w => by
        rw [hg', squash_of_notMem he hd (hq Q) (hn w)]
      exact hdisc g' d (fun w => by rw [hdr, hgw]) s hs hsn _ (by simpa only [hgw] using hm)
    · refine (hcentre Q k).imp id ?_
      rintro ⟨i, hmem, hZi, hli, hlines⟩
      have hside : ∀ s : ℤ, s = 1 ∨ s = -1 → ∀ g' : C(Circle, ↥Bᶜ),
          (∀ t : ℝ, (g' (Circle.exp t) : S) = squash e (q Q) (Γa i (t, s * ha₀))) →
          loopValue φ g' = ((s * ξa i + τ * Ta i : ℤ) : ℚ) := by
        intro s hs g' hg'
        obtain ⟨d, sd, hdr, hsd, hsdn, hm⟩ := hdiscM Γa ha₀ ξa Ta (Or.inl rfl) i s hs
        have hsv : (s : ℝ) * ha₀ = ha₀ ∨ (s : ℝ) * ha₀ = -ha₀ := by
          rcases hs with rfl | rfl <;> simp
        have hsI : (s : ℝ) * ha₀ ∈ Icc (-ha₀) ha₀ := by
          rcases hsv with e₀ | e₀ <;> rw [e₀] <;> constructor <;> linarith
        rw [loopValue_squash_line he hd (Zs := (Zs : Set S)) hZd hB hφ hdisc (q := q Q) (x := xM)
          (cM Q) (hcM Q) (hcM0 Q) (hcM1 Q) hxM hBM (hΓa i) (y₀ := (s : ℝ) * ha₀)
          (fun t v hv => ?_) (hlines s hs) hdr hsd hsdn hm g' hg']
        · push_cast
          ring
        rw [uIcc_self, mem_singleton_iff] at hv
        subst hv
        refine ⟨fun hz => hZi _ hz ⟨_, ⟨mem_univ _, hsI⟩, rfl⟩, fun l hl => ?_⟩
        by_cases hlk : l = k
        · subst hlk
          obtain ⟨⟨t', v'⟩, ⟨-, hv'⟩, e'⟩ := hmem
          have := ((hΓa i).injective (t', v') (t, (s : ℝ) * ha₀)
            (abs_lt.2 ⟨by linarith [hv'.1], by linarith [hv'.2]⟩)
            (abs_lt.2 ⟨by linarith [hsI.1], by linarith [hsI.2]⟩) (e'.trans hl.symm)).1
          simp only at this
          rcases hsv with e₀ | e₀ <;> rw [e₀] at this <;> linarith [hv'.1, hv'.2]
        · exact hli l hlk ⟨_, ⟨mem_univ _, hsI⟩, hl⟩
      refine ⟨Γa i, o i, ha₀, ((-1 * ξa i + τ * Ta i : ℤ) : ℚ), ((1 * ξa i + τ * Ta i : ℤ) : ℚ),
        hΓa i, ho i, hor i, hh₀, hh₁, hmem, hZi, hli,
        fun g' hg' => hside (-1) (Or.inr rfl) g' (by simpa using hg'),
        fun g' hg' => hside 1 (Or.inl rfl) g' (by simpa using hg'), ?_⟩
      rw [hξo i]
      push_cast
      ring
  -- the weighted sum
  have h0 := hrel 0
  have h1 := hrel 1
  have h2 := hrel 2
  have h3 := hrel 3
  have hA : ∀ (j s : Fin n → ℤ) (S' : Fin 4 → Fin n → ℤ) (T : Fin n → ℤ),
      (∀ i, S' 0 i + S' 1 i + S' 2 i - S' 3 i = 0) →
      ∑ i, (j i : ℚ) * ((S' 0 i * s i + τ * T i : ℤ) : ℚ) +
        ∑ i, (j i : ℚ) * ((S' 1 i * s i + τ * T i : ℤ) : ℚ) +
        ∑ i, (j i : ℚ) * ((S' 2 i * s i + τ * T i : ℤ) : ℚ) -
        ∑ i, (j i : ℚ) * ((S' 3 i * s i + τ * T i : ℤ) : ℚ) =
      2 * τ * ∑ i, (j i : ℚ) * T i := fun j s S' T hS => by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hS' : (S' 0 i : ℚ) + S' 1 i + S' 2 i - S' 3 i = 0 := by exact_mod_cast hS i
    push_cast
    linear_combination ((j i : ℚ) * s i) * hS'
  have eA := hA ja ξa sa Ta hsa₀
  have eB := hA jb ξb sb Tb hsb₀
  have eC : ∑ i, (jc i : ℚ) * vc 0 i + ∑ i, (jc i : ℚ) * vc 1 i + ∑ i, (jc i : ℚ) * vc 2 i -
      ∑ i, (jc i : ℚ) * vc 3 i = 2 * ∑ i, (jc i : ℚ) * Λ i +
        2 * τ * ∑ i, (jc i : ℚ) * Tc i := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hS' : (sc 1 i : ℚ) + sc 2 i = 0 := by exact_mod_cast hsc₀ i
    rw [hvc₀₃ i, hvc₁₂ 1 (Or.inl rfl) i, hvc₁₂ 2 (Or.inr rfl) i]
    push_cast
    linear_combination ((jc i : ℚ) * ξc i) * hS'
  have eZ : ∑ p ∈ Zs, (P p : ℚ) * (-(τ * ind p : ℤ) : ℚ) =
      -(τ : ℚ) * ∑ p ∈ Zs, (ind p : ℚ) * P p := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by push_cast; ring
  simp only [← Finset.sum_mul] at h0 h1 h2 h3
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [eZ] at h0 h1 h2 h3
  linarith

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.TraceModel
