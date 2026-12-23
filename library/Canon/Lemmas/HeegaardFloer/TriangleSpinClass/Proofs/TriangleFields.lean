/-
The fields of a triangle and the first Chern class of its Spin^c structure.
-/
import Canon.Lemmas.HeegaardFloer.TriangleSpinClass.CirclePrimitives
import Canon.Lemmas.HeegaardFloer.TriangleSpinClass.EndMatch
import Canon.Lemmas.HeegaardFloer.TriangleSpinClass.HandlebodySheet
import Canon.Lemmas.HeegaardFloer.TriangleSpinClass.Proofs.RightHanded
import Canon.Lemmas.HeegaardFloer.TriangleSpinClass.TupleSpinors

/-!
# The fields of a triangle

An almost complex structure that keeps the planes normal to the gradient-like fields off the flow
lines of a triangle gives spinors over the product of the first handlebody with the interval, and
these give fields of the tuples of the first edge of the triangle.  The first Chern class of the
structure has primitives on the handlebodies that differ along the circles of the other two families
by the turns of these circles against the fields.

## Main results

* `FloerAnalysis.TriangleSpinClass.IsPlacement.exists_isTupleField`: the fields and the primitives.
-/

open scoped Manifold ContDiff Real Topology
open HeegaardFloer HeegaardFloer.IsGeneratorSpinClass Manifold Set Function PoleDegree
open FloerAnalysis.IND FloerAnalysis.TransverseField FloerAnalysis.SpinClass
open FloerAnalysis.SpinPairing

noncomputable section

namespace FloerAnalysis.TriangleSpinClass

/-- A continuous function on an embedded space extends to the whole space, continuous on the
image. -/
theorem exists_continuousOn_eq {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [TopologicalSpace γ] [Nonempty γ] {i : β → α} (hi : Topology.IsEmbedding i) {s : β → γ}
    (hs : Continuous s) : ∃ s' : α → γ, ContinuousOn s' (range i) ∧ ∀ b, s' (i b) = s b := by
  refine ⟨i.extend s fun _ => Classical.arbitrary γ, continuousOn_iff_continuous_domRestrict.2
    ((hs.comp hi.toHomeomorph.symm.continuous).congr ?_), hi.injective.extend_apply s _⟩
  rintro ⟨-, b, rfl⟩
  exact (congrArg s (hi.toHomeomorph.symm_apply_apply b)).trans
    (hi.injective.extend_apply s _ b).symm

variable {M N X : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N]
  [T2Space N] [CompactSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [Nonempty S] {G G' d : ℕ} {oM : Manifold.Orientation (𝓡 3) M}
  {oN : Manifold.Orientation (𝓡 3) N} {oX : Manifold.Orientation (𝓡∂ 4) X} {U V₂ : Set M}
  {U' V' : Set N} {ι : S → M} {ι' : S → N} {c : M × unitInterval → X} {j : N → X}
  {a b g : Fin d → Circle → S} {z : S} {x y v : SymmetricProductSpace S d}
  {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ g)) x y v}
  {s : SpinCStructure oX}

omit [CompactSpace M] [CompactSpace N] [Nonempty S] in
/-- **The primitives from the turns of a field.**  Along the loops `l k` and `l' k` near the circles
of the two families the gradient-like fields `w` and `w'` are the normals of the sheets, and a field
`V` of the surface turns `-1` times on the second handlebodies. -/
theorem IsPlacement.hasCirclePrimitives (H : IsPlacement oM oN U U' ι ι' c j)
    (h : IsSurfaceComplexStructure oM G U V₂ ι) (h' : IsSurfaceComplexStructure oN G' U' V' ι')
    {f : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    {hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ} (ho : IsRightHanded oM hf)
    {f' : Fin 3 → (x : N) → TangentSpace (𝓡 3) x}
    {hf' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f' univ} (ho' : IsRightHanded oN hf')
    {d₁ d₂ : ℕ} {a₁ b₁ : Fin d₁ → Circle → M} {w : ∀ q : M, TangentSpace (𝓡 3) q}
    (hw : IsCompatibleField U V₂ a₁ b₁ w) {a₂ b₂ : Fin d₂ → Circle → N}
    {w' : ∀ q : N, TangentSpace (𝓡 3) q} (hw' : IsCompatibleField U' V' a₂ b₂ w')
    {J : AlmostComplexPair oX} {φ : AlgebraicTopology.relativeCocycles ℤ X ℤ (∅ : Set X) 2}
    (hφ : J.IsChernClass (Submodule.Quotient.mk φ))
    -- the sheets
    {nA : U × unitInterval → ℝ × ℂ} {sA : U × unitInterval → ℂ × ℂ}
    (hA : IsSheet J (fun a : U × unitInterval => c (a.1, a.2))
      (fun a => sheetFrame f (fun q => c (q, a.2)) a.1) nA sA) {nB : V₂ → ℝ × ℂ} {sB : V₂ → ℂ × ℂ}
    (hB : IsSheet J (fun a : V₂ => c (a, 0)) (fun a => sheetFrame f (fun q => c (q, 0)) a) nB sB)
    {nC : V' → ℝ × ℂ} {sC : V' → ℂ × ℂ}
    (hC : IsSheet J (fun a : V' => j a) (fun a => sheetFrame f' j a) nC sC)
    -- the loops and the normals
    {l l' b₀ g₀ : Fin d → C(Circle, S)} (hl : ∀ k, (l k).Homotopic (b₀ k))
    (hl' : ∀ k, (l' k).Homotopic (g₀ k)) (hU : ∀ p, ι p ∈ U) (hV₂ : ∀ p, ι p ∈ V₂)
    (hV' : ∀ p, ι' p ∈ V')
    (hnA : ∀ k s, nA (⟨_, hU (l k s)⟩, 0) = SpinClass.frameMap hf _ (w (ι (l k s))))
    (hnB : ∀ k s, nB ⟨_, hV₂ (l k s)⟩ = SpinClass.frameMap hf _ (w (ι (l k s))))
    (hnA' : ∀ k s, nA (⟨_, hU (l' k s)⟩, 1) = SpinClass.frameMap hf _ (w (ι (l' k s))))
    (hnC : ∀ k s, nC ⟨_, hV' (l' k s)⟩ = SpinClass.frameMap hf' _ (w' (ι' (l' k s))))
    -- the turns
    {V : S → ℂ} (hV : IsContinuousField V) {β γ : Fin d → ℤ}
    (hkA : ∀ k, Winds (fun θ => normal (sA (⟨_, hU (l k (Circle.exp θ))⟩, 0))
      (surfaceVel ι (SpinClass.frameMap hf) (l k (Circle.exp θ)) (V (l k (Circle.exp θ))))) (β k))
    (hkB : ∀ k, Winds (fun θ => normal (sB ⟨_, hV₂ (l k (Circle.exp θ))⟩)
      (surfaceVel ι (SpinClass.frameMap hf) (l k (Circle.exp θ)) (V (l k (Circle.exp θ))))) (-1))
    (hkA' : ∀ k, Winds (fun θ => normal (sA (⟨_, hU (l' k (Circle.exp θ))⟩, 1))
      (surfaceVel ι (SpinClass.frameMap hf) (l' k (Circle.exp θ)) (V (l' k (Circle.exp θ))))) (γ k))
    (hkC : ∀ k, Winds (fun θ => normal (sC ⟨_, hV' (l' k (Circle.exp θ))⟩)
      (surfaceVel ι' (SpinClass.frameMap hf') (l' k (Circle.exp θ))
        (V (l' k (Circle.exp θ))))) (-1)) :
    HasCirclePrimitives (fun σ => (φ.1 σ : ℚ)) c j U V₂ V' ι ι' (fun k => b₀ k) (fun k => g₀ k)
      (β + 1) (γ + 1) := by
  have hsign := surfaceTriple_pos h hw ho
  have hv : ∀ l : C(Circle, S), Continuous fun s =>
      surfaceVel ι (SpinClass.frameMap hf) (l s) (V (l s)) := fun l =>
    continuousOn_univ.1 (continuousOn_surfaceVel h.contMDiff (SpinClass.continuous_frameMap hf)
      l.continuous.continuousOn fun p₀ => (hV _ (IsManifold.chart_mem_maximalAtlas p₀)).comp
        l.continuous.continuousOn fun s hs => hs.2)
  have hv' : ∀ l : C(Circle, S), Continuous fun s =>
      surfaceVel ι' (SpinClass.frameMap hf') (l s) (V (l s)) := fun l =>
    continuousOn_univ.1 (continuousOn_surfaceVel h'.contMDiff (SpinClass.continuous_frameMap hf')
      l.continuous.continuousOn fun p₀ => (hV _ (IsManifold.chart_mem_maximalAtlas p₀)).comp
        l.continuous.continuousOn fun s hs => hs.2)
  have key := hasCirclePrimitives_of_winds hφ hU hV₂ hV' h.contMDiff.continuous
    h'.contMDiff.continuous (H.apply_surface h') hA hB hC hl hl' (fun k => hv (l k))
    (fun k => hv (l k)) (fun k => hv (l' k)) (fun k => hv' (l' k)) (fun k s => ?_) (fun k s => ?_)
    hkA hkB hkA' hkC
  · have e : ∀ k : Fin d → ℤ, (k - fun _ => -1) = k + 1 := fun k => funext fun _ => by simp
    rwa [e, e] at key
  · have hn := hB.isNormal ⟨_, hV₂ (l k s)⟩
    rw [hnB] at hn
    rw [hnA, hnB]
    exact isMatched_self h.contMDiff (fun p₀ u hu => hsign p₀ hu) hn _
  · have hn := hC.isNormal ⟨_, hV' (l' k s)⟩
    rw [hnC] at hn
    rw [hnA', hnC]
    exact H.isMatched_end h h' ho ho' hw hw' (l' k s) (V (l' k s)) hn

/-- **The fields of a triangle.**  An almost complex structure that keeps the planes off the flow
lines of a triangle gives fields of the tuples of its first edge, and primitives of its first Chern
class on the handlebodies, whose differences along the circles of the other two families are the
turns of these circles against the fields plus one. -/
theorem IsPlacement.exists_isTupleField (H : IsPlacement oM oN U U' ι ι' c j)
    (h : IsSurfaceComplexStructure oM G U V₂ ι) (h' : IsSurfaceComplexStructure oN G' U' V' ι')
    (hT : IsPointedTriple a b g z)
    (hs : IsTriangleSpinClass oM oN s c j U V₂ U' V' ι ι' a b g z ψ)
    {V : S → ℂ} (hV : IsContinuousField V) (hPa : PointsTo a (fun _ => 1) V)
    (hPb : PointsTo b (fun _ => 1) V) (hPc : PointsTo g (fun _ => 1) V) {Φ : ℝ → S → S}
    (hΦ : IsPush Φ V) {u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ g)) x y v u)
    (hψ : Quot.mk _ ⟨u, hu⟩ = ψ) {va : Fin d → ℝ → ℝ}
    (hva : IsBoundaryLift a u (-(π / 2)) (π / 2) va) :
    ∃ (Y : ℝ → S → ℂ) (β γ : Fin d → ℤ) (J : AlmostComplexPair oX)
      (φ : AlgebraicTopology.relativeCocycles ℤ X ℤ (∅ : Set X) 2),
      IsTupleField V Φ a z (fun t k => a k (Circle.exp (va k (π * t - π / 2)))) Y ∧
      (∀ k, IsPushedTurn V Φ (Y 0) (b k) (β k)) ∧ (∀ k, IsPushedTurn V Φ (Y 1) (g k) (γ k)) ∧
      J.spinC = s ∧ J.IsChernClass (Submodule.Quotient.mk φ) ∧
      HasCirclePrimitives (fun σ => (φ.1 σ : ℚ)) c j U V₂ V' ι ι' b g (β + 1) (γ + 1) := by
  obtain ⟨w, w', hw, hw', hS⟩ := hs
  have : ConnectedSpace M := h.isHeegaardSplitting.connectedSpace
  have : ConnectedSpace N := h'.isHeegaardSplitting.connectedSpace
  obtain ⟨f, hf, ho⟩ := exists_isRightHanded oM
  obtain ⟨f', hf', ho'⟩ := exists_isRightHanded oN
  have hsign := surfaceTriple_pos h hw ho
  have hsign' := surfaceTriple_pos h' hw' ho'
  -- the sets where the normals are needed, and an almost complex structure
  let b₀ : Fin d → C(Circle, S) := fun k => ⟨b k, (hT.2.2.1.1 k).contMDiff.continuous⟩
  let g₀ : Fin d → C(Circle, S) := fun k => ⟨g k, (hT.2.2.2.1.1 k).contMDiff.continuous⟩
  obtain ⟨l, l', A, B, C, hl, hl', ⟨hA, hAl⟩, ⟨hB, hBu⟩, ⟨hC, hCu⟩, hlm, hlm', hF, hY⟩ :=
    H.exists_isTupleField_of_spinors h h' hT (SpinClass.continuous_frameMap hf)
      (SpinClass.injective_frameMap hf) hw (fun p₀ u hu => hsign p₀ hu)
      (SpinClass.continuous_frameMap hf') (SpinClass.injective_frameMap hf') hw'
      (fun p₀ u hu => hsign' p₀ hu) hV hPa hPb hPc hΦ hu hva (b₀ := b₀) (g₀ := g₀)
      (fun _ => rfl) fun _ => rfl
  have hcA : IsClosed (c '' A) := (hA.isCompact.image_of_continuousOn fun a ha =>
    (H.regular a.1 (hAl a ha) a.2).1.continuousAt.continuousWithinAt).isClosed
  obtain ⟨J, rfl, hJp, hJA, hJC⟩ := hS u hu hψ _ (isOpen_compl_iff.2 ((hcA.union
      (hB.isCompact.image H.isBoundaryPiece_zero.1.continuous).isClosed).union
      (hC.isCompact.image H.isBoundaryPiece.1.continuous).isClosed)) hF
  -- the sheets
  obtain ⟨nA, sA, hSA, hnA⟩ := exists_isSheet_lower hw h.isHeegaardSplitting.union_eq_univ ho
    H.regular hJp hA fun a ha ha' => hJA a.1 a.2 (.inr ha') (not_not.2 (.inl (.inl ⟨a, ha, rfl⟩)))
  obtain ⟨nB, sB, hSB, hnB⟩ := exists_isSheet_upper hw h.isHeegaardSplitting.union_eq_univ ho
    H.isBoundaryPiece_zero hB fun q hq =>
      hJA q 0 (.inl rfl) (not_not.2 (.inl (.inr ⟨q, hq, rfl⟩)))
  obtain ⟨nC, sC, hSC, hnC⟩ := exists_isSheet_upper hw' h'.isHeegaardSplitting.union_eq_univ ho'
    H.isBoundaryPiece hC fun q hq => hJC q (not_not.2 (.inr ⟨q, hq, rfl⟩))
  -- the spinors, extended
  obtain ⟨sA', hsA', hsA⟩ := exists_continuousOn_eq
    (i := fun a : U × unitInterval => ((a.1 : M), a.2))
    (Topology.IsEmbedding.subtypeVal.prodMap .id) hSA.continuous_lift
  obtain ⟨sB', hsB', hsB⟩ := exists_continuousOn_eq .subtypeVal hSB.continuous_lift
  obtain ⟨sC', hsC', hsC⟩ := exists_continuousOn_eq .subtypeVal hSC.continuous_lift
  have hspA : ∀ a ∈ A, IsSpinor (SpinClass.frameMap hf a.1 (w a.1)) (sA' a) ∧ sA' a ≠ 0 :=
    fun a ha => by
      have h1 := hsA (⟨a.1, hAl a ha⟩, a.2)
      have h2 := hSA.isSpinor (⟨a.1, hAl a ha⟩, a.2)
      rwa [hnA _ ha, ← h1] at h2
  have hspB : ∀ q ∈ B, IsSpinor (SpinClass.frameMap hf q (w q)) (sB' q) ∧ sB' q ≠ 0 :=
    fun q hq => by
      have h1 := hsB ⟨q, hBu hq⟩
      have h2 := hSB.isSpinor ⟨q, hBu hq⟩
      rwa [hnB _ hq, ← h1] at h2
  have hspC : ∀ q ∈ C, IsSpinor (SpinClass.frameMap hf' q (w' q)) (sC' q) ∧ sC' q ≠ 0 :=
    fun q hq => by
      have h1 := hsC ⟨q, hCu hq⟩
      have h2 := hSC.isSpinor ⟨q, hCu hq⟩
      rwa [hnC _ hq, ← h1] at h2
  obtain ⟨Y, β, γ, hY, hβ, hγ, hkA, hkB, hkA', hkC⟩ := hY sA' sB' sC'
    (hsA'.mono fun a ha => ⟨(⟨a.1, hAl a ha⟩, a.2), rfl⟩) hspA
    (hsB'.mono fun q hq => ⟨⟨q, hBu hq⟩, rfl⟩) hspB (hsC'.mono fun q hq => ⟨⟨q, hCu hq⟩, rfl⟩) hspC
  -- the primitives
  obtain ⟨x, hx, -⟩ := J.existsUnique_isChernClass
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact ⟨Y, β, γ, J, φ, hY, hβ, hγ, rfl, hx, H.hasCirclePrimitives h h' ho ho' hw hw' hx hSA hSB hSC
    hl hl' (fun p => (h.range_eq.le ⟨p, rfl⟩).1) (fun p => (h.range_eq.le ⟨p, rfl⟩).2)
    (fun p => (h'.range_eq.le ⟨p, rfl⟩).2) (fun k s => hnA _ (hlm k s).1)
    (fun k s => hnB _ (hlm k s).2) (fun k s => hnA _ (hlm' k s).1) (fun k s => hnC _ (hlm' k s).2)
    hV (by simpa only [← hsA] using hkA) (by simpa only [← hsB] using hkB)
    (by simpa only [← hsA] using hkA') (by simpa only [← hsC] using hkC)⟩

end FloerAnalysis.TriangleSpinClass

end
