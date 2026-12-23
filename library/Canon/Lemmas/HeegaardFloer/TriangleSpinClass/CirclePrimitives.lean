/-
Primitives of the first Chern class on three handlebodies.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Lambda.ClosedDomain
import Canon.Lemmas.HeegaardFloer.TriangleSpinClass.SheetTurn

/-!
# Primitives of the first Chern class on three handlebodies

Let the product of a handlebody with the interval, and two further handlebodies at its ends, be
sheets of an almost complex structure.  On each of them the first Chern class has a primitive.
Along a circle of the common surface two of these primitives differ by the difference of the turns
of a tangent vector on the two sheets.

## Main definitions

* `FloerAnalysis.TriangleSpinClass.HasCirclePrimitives`: a two-cocycle has primitives on the
  handlebodies with given differences along the circles.

## Main results

* `FloerAnalysis.TriangleSpinClass.hasCirclePrimitives_of_winds`: the differences from turns.
-/

open scoped Manifold ContDiff
open Set Function AlgebraicTopology PoleDegree FloerAnalysis.SpinClass FloerTheory.NegativeDefinite
open FloerAnalysis.IsCobordismMap

noncomputable section

namespace FloerAnalysis.TriangleSpinClass

variable {X M N S : Type} [TopologicalSpace X] [TopologicalSpace M] [TopologicalSpace N]
  [TopologicalSpace S] {d : ℕ} {c : M × unitInterval → X} {j : N → X} {U V : Set M} {V' : Set N}
  {ι : S → M} {ι' : S → N}

/-- The two-cochain `ψ` has primitives on the product of the handlebody `U` with the interval, on
the handlebody `V` at the time `0` and on the handlebody `V'`.  Along the circles `b k`, at the time
`0`, the first two differ by `β k`, and along the circles `g k`, at the time `1`, the first and the
third differ by `γ k`. -/
def HasCirclePrimitives (ψ : singularCochain X ℚ 2) (c : M × unitInterval → X) (j : N → X)
    (U V : Set M) (V' : Set N) (ι : S → M) (ι' : S → N) (b g : Fin d → Circle → S)
    (β γ : Fin d → ℤ) : Prop :=
  ∃ (GA : C(U × unitInterval, X)) (GB : C(V, X)) (GC : C(V', X))
    (ζA : singularCochain (U × unitInterval) ℚ 1) (ζB : singularCochain V ℚ 1)
    (ζC : singularCochain V' ℚ 1), (∀ a, GA a = c (a.1, a.2)) ∧ (∀ a, GB a = c (a, 0)) ∧
    (∀ a, GC a = j a) ∧ IsPrimitiveAlong ψ GA ζA ∧ IsPrimitiveAlong ψ GB ζB ∧
    IsPrimitiveAlong ψ GC ζC ∧
    (∀ k (l : C(Circle, U × unitInterval)) (l' : C(Circle, V)),
      (∀ z, ((l z).1 : M) = ι (b k z) ∧ (l z).2 = 0 ∧ (l' z : M) = ι (b k z)) →
        loopValue ζA l - loopValue ζB l' = β k) ∧
    ∀ k (l : C(Circle, U × unitInterval)) (l' : C(Circle, V')),
      (∀ z, ((l z).1 : M) = ι (g k z) ∧ (l z).2 = 1 ∧ (l' z : N) = ι' (g k z)) →
        loopValue ζA l - loopValue ζC l' = γ k

variable [T2Space X] [CompactSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X} {J : AlmostComplexPair oX}
  {φ : relativeCocycles ℤ X ℤ (∅ : Set X) 2}

/-- **The differences of the primitives** along the circles are those of the turns of tangent
vectors along homotopic loops. -/
theorem hasCirclePrimitives_of_winds (hφ : J.IsChernClass (Submodule.Quotient.mk φ))
    (hU : ∀ p, ι p ∈ U) (hV : ∀ p, ι p ∈ V) (hV' : ∀ p, ι' p ∈ V') (hι : Continuous ι)
    (hι' : Continuous ι') (hj : ∀ p, j (ι' p) = c (ι p, 1))
    -- the sheets
    {ℓA : ∀ a : U × unitInterval, ℝ × ℂ →L[ℝ] TangentSpace (𝓡∂ 4) (c (a.1, a.2))}
    {nA : U × unitInterval → ℝ × ℂ} {sA : U × unitInterval → ℂ × ℂ}
    (hA : IsSheet J (fun a : U × unitInterval => c (a.1, a.2)) ℓA nA sA)
    {ℓB : ∀ a : V, ℝ × ℂ →L[ℝ] TangentSpace (𝓡∂ 4) (c (a, 0))} {nB : V → ℝ × ℂ} {sB : V → ℂ × ℂ}
    (hB : IsSheet J (fun a : V => c (a, 0)) ℓB nB sB)
    {ℓC : ∀ a : V', ℝ × ℂ →L[ℝ] TangentSpace (𝓡∂ 4) (j a)} {nC : V' → ℝ × ℂ} {sC : V' → ℂ × ℂ}
    (hC : IsSheet J (fun a : V' => j a) ℓC nC sC)
    -- the loops
    {b g b₀ g₀ : Fin d → C(Circle, S)} (hb : ∀ k, (b k).Homotopic (b₀ k))
    (hg : ∀ k, (g k).Homotopic (g₀ k))
    -- the tangent vectors
    {yA yB yA' yC : Fin d → Circle → ℝ × ℂ} (hyA : ∀ k, Continuous (yA k))
    (hyB : ∀ k, Continuous (yB k)) (hyA' : ∀ k, Continuous (yA' k)) (hyC : ∀ k, Continuous (yC k))
    (hAB : ∀ k z, IsMatched (J.J (c (ι (b k z), 0))) (ℓA (⟨_, hU (b k z)⟩, 0))
      (nA (⟨_, hU (b k z)⟩, 0)) (yA k z) (ℓB ⟨_, hV (b k z)⟩) (nB ⟨_, hV (b k z)⟩) (yB k z))
    (hAC : ∀ k z, IsMatched (J.J (c (ι (g k z), 1))) (ℓA (⟨_, hU (g k z)⟩, 1))
      (nA (⟨_, hU (g k z)⟩, 1)) (yA' k z) (ℓC ⟨_, hV' (g k z)⟩) (nC ⟨_, hV' (g k z)⟩) (yC k z))
    {kA kB kA' kC : Fin d → ℤ}
    (hkA : ∀ k, Winds (fun θ => normal (sA (⟨_, hU (b k (Circle.exp θ))⟩, 0))
      (yA k (Circle.exp θ))) (kA k))
    (hkB : ∀ k, Winds (fun θ => normal (sB ⟨_, hV (b k (Circle.exp θ))⟩)
      (yB k (Circle.exp θ))) (kB k))
    (hkA' : ∀ k, Winds (fun θ => normal (sA (⟨_, hU (g k (Circle.exp θ))⟩, 1))
      (yA' k (Circle.exp θ))) (kA' k))
    (hkC : ∀ k, Winds (fun θ => normal (sC ⟨_, hV' (g k (Circle.exp θ))⟩)
      (yC k (Circle.exp θ))) (kC k)) :
    HasCirclePrimitives (fun σ => (φ.1 σ : ℚ)) c j U V V' ι ι' (fun k => b₀ k) (fun k => g₀ k)
      (kA - kB) (kA' - kC) := by
  obtain ⟨η, hη⟩ := exists_isPairPrimitive J hφ φ rfl
  let lo (t : unitInterval) : C(S, U × unitInterval) :=
    ⟨fun p => (⟨ι p, hU p⟩, t), (hι.subtype_mk _).prodMk continuous_const⟩
  let up : C(S, V) := ⟨fun p => ⟨ι p, hV p⟩, hι.subtype_mk _⟩
  let up' : C(S, V') := ⟨fun p => ⟨ι' p, hV' p⟩, hι'.subtype_mk _⟩
  have hrim {Z : Type} [TopologicalSpace Z] (f : C(S, Z)) {l l₀ : C(Circle, S)}
      (K : l.Homotopy l₀) : (f.comp K.toContinuousMap).comp (SpinC.annulusRim 0) = f.comp l :=
    ContinuousMap.ext fun z => congrArg f (K.apply_zero z)
  have hrim' {Z : Type} [TopologicalSpace Z] (f : C(S, Z)) {l l₀ : C(Circle, S)}
      (K : l.Homotopy l₀) : (f.comp K.toContinuousMap).comp (SpinC.annulusRim 1) = f.comp l₀ :=
    ContinuousMap.ext fun z => congrArg f (K.apply_one z)
  refine ⟨⟨_, hA.continuous⟩, ⟨_, hB.continuous⟩, ⟨_, hC.continuous⟩, _, _, _, fun _ => rfl,
    fun _ => rfl, fun _ => rfl, hA.coboundary hη, hB.coboundary hη, hC.coboundary hη,
    fun k l l' hl => ?_, fun k l l' hl => ?_⟩
  · obtain ⟨K⟩ := hb k
    obtain rfl : l = (lo 0).comp (b₀ k) := ContinuousMap.ext fun z =>
      Prod.ext (Subtype.ext (hl z).1) (hl z).2.1
    obtain rfl : l' = up.comp (b₀ k) := ContinuousMap.ext fun z => Subtype.ext (hl z).2.2
    have h1 := IsPrimitiveAlong.loopValue_sub_eq (hA.coboundary hη) (hB.coboundary hη)
      (G := (lo 0).comp K.toContinuousMap) (G' := up.comp K.toContinuousMap) fun _ => rfl
    rw [hrim (lo 0) K, hrim up K, hrim' (lo 0) K, hrim' up K] at h1
    rw [← h1, hA.loopValue_sub hB hη ((lo 0).comp (b k)) (up.comp (b k)) (hyA k) (hyB k) (hAB k)
      (hkA k) (hkB k)]
    simp
  · obtain ⟨K⟩ := hg k
    obtain rfl : l = (lo 1).comp (g₀ k) := ContinuousMap.ext fun z =>
      Prod.ext (Subtype.ext (hl z).1) (hl z).2.1
    obtain rfl : l' = up'.comp (g₀ k) := ContinuousMap.ext fun z => Subtype.ext (hl z).2.2
    have h1 := IsPrimitiveAlong.loopValue_sub_eq (hA.coboundary hη) (hC.coboundary hη)
      (G := (lo 1).comp K.toContinuousMap) (G' := up'.comp K.toContinuousMap) fun _ => (hj _).symm
    rw [hrim (lo 1) K, hrim up' K, hrim' (lo 1) K, hrim' up' K] at h1
    rw [← h1, hA.loopValue_sub hC hη ((lo 1).comp (g k)) (up'.comp (g k)) (hyA' k) (hyC k) (hAC k)
      (hkA' k) (hkC k)]
    simp

omit [T2Space X] [CompactSpace X] in
/-- The value of the first Chern class on a closed domain is that of a representing cocycle. -/
theorem hasChernValue_of_linearCombination_eq (hφ : J.IsChernClass (Submodule.Quotient.mk φ))
    {F A B C : Set X} {a b g : Fin d → Circle → X} {ja jb jc : Fin d → ℤ} {ζ : singularChain X 2}
    (hζ : IsClosedDomain F A B C a b g ja jb jc ζ) {l : ℤ}
    (h : Finsupp.linearCombination ℤ (fun σ => (φ.1 σ : ℚ)) ζ = l) :
    HasChernValue J.spinC ζ l := by
  refine ⟨?_, J, φ, rfl, hφ, ?_⟩
  · obtain ⟨p, -, u, -, v, -, w, -, -, -, -, hp, rfl⟩ := hζ
    rw [map_sub, hp, sub_self]
  · have h1 : Finsupp.linearCombination ℤ (fun σ => (φ.1 σ : ℚ)) ζ =
        ((Finsupp.linearCombination ℤ φ.1 ζ : ℤ) : ℚ) := by
      simp [Finsupp.linearCombination_apply, Finsupp.sum]
    exact_mod_cast h.symm.trans h1

end FloerAnalysis.TriangleSpinClass

end
