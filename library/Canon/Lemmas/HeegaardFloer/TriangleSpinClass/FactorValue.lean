/-
The first Chern class of a twisted structure on a closed domain.
-/
import Canon.Lemmas.HeegaardFloer.TriangleSpinClass.CirclePrimitives
import Canon.Lemmas.HeegaardFloer.TriangleSpinClass.Placement
import Canon.Lemmas.HeegaardFloer.TriangleSpinClass.SheetFactor

/-!
# The first Chern class of a twisted structure on a closed domain

Let two almost complex structures agree on the product of the first handlebody of a Heegaard triple
with the interval, and let the lifts of their sheets over the two other handlebodies differ at the
surface by factors.  The values of their first Chern classes on a closed domain differ by twice the
degrees of these factors along the circles of the second and the third family.

## Main result

* `FloerAnalysis.TriangleSpinClass.IsPlacement.linearCombination_twist`: the difference.
-/

open Set Function AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.TriangleSpinClass

open FloerTheory.NegativeDefinite SpinClass EulerVect IsCobordismMap

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X} {J J' : AlmostComplexPair oX}

variable [T2Space X] [CompactSpace X] {M N S : Type} [TopologicalSpace M]
  [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  [TopologicalSpace S] {oM : Manifold.Orientation (𝓡 3) M} {oN : Manifold.Orientation (𝓡 3) N}
  {U V : Set M} {U' V' : Set N} {ι : S → M} {ι' : S → N} {c : M × unitInterval → X} {j : N → X}
  {φ φ' : relativeCocycles ℤ X ℤ (∅ : Set X) 2}
  {ℓA : ∀ a : U × unitInterval, ℝ × ℂ →L[ℝ] TangentSpace (𝓡∂ 4) (c (a.1, a.2))}
  {nA : U × unitInterval → ℝ × ℂ} {sA : U × unitInterval → ℂ × ℂ}
  {ℓB : ∀ a : V, ℝ × ℂ →L[ℝ] TangentSpace (𝓡∂ 4) (c (a, 0))} {nB nB' : V → ℝ × ℂ}
  {sB sB' : V → ℂ × ℂ} {ℓC : ∀ a : V', ℝ × ℂ →L[ℝ] TangentSpace (𝓡∂ 4) (j a)}
  {nC nC' : V' → ℝ × ℂ} {sC sC' : V' → ℂ × ℂ} {d : ℕ}

/-- **The first Chern class of a twisted structure.**  Let two structures agree on the product of
the first handlebody with the interval, and let the lifts of their sheets over the two other
handlebodies differ at the surface by factors.  Then their values on a closed domain differ by
twice the sum of the jumps times the degrees of the factors. -/
theorem IsPlacement.linearCombination_twist (H : IsPlacement oM oN U U' ι ι' c j)
    (hU : IsClosed U) (hι : Continuous ι) (hι' : Continuous ι') (hιU : ∀ p, ι p ∈ U)
    (hιV : ∀ p, ι p ∈ V) (hιV' : ∀ p, ι' p ∈ V') (hj : ∀ p, j (ι' p) = c (ι p, 1))
    (hφ : J.IsChernClass (Submodule.Quotient.mk φ))
    (hφ' : J'.IsChernClass (Submodule.Quotient.mk φ'))
    (hA : IsSheet J (fun a : U × unitInterval => c (a.1, a.2)) ℓA nA sA)
    (hJ : ∀ q ∈ U, ∀ t, J'.J (c (q, t)) = J.J (c (q, t)))
    (hp : ∀ q ∈ U, ∀ t, c (q, t) ∉ J'.punctures)
    (hB : IsSheet J (fun a : V => c (a, 0)) ℓB nB sB)
    (hB' : IsSheet J' (fun a : V => c (a, 0)) ℓB nB' sB')
    (hC : IsSheet J (fun a : V' => j a) ℓC nC sC) (hC' : IsSheet J' (fun a : V' => j a) ℓC nC' sC')
    {u u' : C(S, Circle)}
    (hu : ∀ (a : V) p, (a : M) = ι p → nB' a = nB a ∧ sB' a = (u p * (sB a).1, u p * (sB a).2))
    (hu' : ∀ (a : V') p, (a : N) = ι' p → nC' a = nC a ∧ sC' a = (u' p * (sC a).1, u' p * (sC a).2))
    {b g : Fin d → C(Circle, S)} {F A B C : Set X} (hF : F ⊆ c '' (U ×ˢ univ))
    (hFA : A ⊆ c '' (U ×ˢ univ)) (hFB : B ⊆ (fun q => c (q, 0)) '' V) (hFC : C ⊆ j '' V')
    {a' : Fin d → Circle → X} {ja jb jc : Fin d → ℤ} {ζ : singularChain X 2}
    (hζ : IsClosedDomain F A B C a' (fun k s => c (ι (b k s), 0)) (fun k s => c (ι (g k s), 1))
      ja jb jc ζ) :
    Finsupp.linearCombination ℤ φ'.1 ζ = Finsupp.linearCombination ℤ φ.1 ζ -
      2 * (∑ k, jb k * Circle.degree (u.comp (b k)) +
        ∑ k, jc k * Circle.degree (u'.comp (g k))) := by
  have := isCompact_iff_compactSpace.1 hU.isCompact
  obtain ⟨η, hη⟩ := exists_isPairPrimitive J hφ φ rfl
  obtain ⟨η', hη'⟩ := exists_isPairPrimitive J' hφ' φ' rfl
  have hA' : IsSheet J' (fun a : U × unitInterval => c (a.1, a.2)) ℓA nA sA :=
    ⟨hA.continuous_frame, hA.injective, fun a => hp a.1 a.1.2 a.2, hA.continuous_normal,
      fun a => hJ a.1 a.1.2 a.2 ▸ hA.isNormal a, hA.continuous_lift, hA.isSpinor⟩
  let lo (t : unitInterval) (k : C(Circle, S)) : C(Circle, U × unitInterval) :=
    ⟨fun w => (⟨ι (k w), hιU _⟩, t), by fun_prop⟩
  let up (k : C(Circle, S)) : C(Circle, V) := ⟨fun w => ⟨ι (k w), hιV _⟩, by fun_prop⟩
  let up' (k : C(Circle, S)) : C(Circle, V') := ⟨fun w => ⟨ι' (k w), hιV' _⟩, by fun_prop⟩
  have hjA : Injective fun a : U × unitInterval => c (a.1, a.2) := fun x y hxy => by
    have h1 := H.injOn (.inr x.1.2) (.inr y.1.2) hxy
    exact Prod.ext (Subtype.ext (Prod.ext_iff.1 h1).1) (Prod.ext_iff.1 h1).2
  have key {J : AlmostComplexPair oX} {φ : relativeCocycles ℤ X ℤ (∅ : Set X) 2}
      {η : singularCochain J.Pairs ℚ 1} (hη : IsPairPrimitive J (fun σ => (φ.1 σ : ℚ)) η)
      {nB : V → ℝ × ℂ} {sB : V → ℂ × ℂ} {nC : V' → ℝ × ℂ} {sC : V' → ℂ × ℂ}
      (hA : IsSheet J (fun a : U × unitInterval => c (a.1, a.2)) ℓA nA sA)
      (hB : IsSheet J (fun a : V => c (a, 0)) ℓB nB sB)
      (hC : IsSheet J (fun a : V' => j a) ℓC nC sC) :
      ((Finsupp.linearCombination ℤ φ.1 ζ : ℤ) : ℚ) =
        ∑ k, (jb k : ℚ) * (loopValue η (hA.section.comp (lo 0 (b k))) -
          loopValue η (hB.section.comp (up (b k)))) +
        ∑ k, (jc k : ℚ) * (loopValue η (hA.section.comp (lo 1 (g k))) -
          loopValue η (hC.section.comp (up' (g k)))) := by
    have h1 := linearCombination_eq_of_isClosedDomain (ψ := fun σ => (φ.1 σ : ℚ))
      (j := ⟨_, hA.continuous⟩) (j' := ⟨_, hB.continuous⟩) (j'' := ⟨_, hC.continuous⟩)
      (hA.continuous.isClosedEmbedding hjA).isEmbedding
      (H.isBoundaryPiece_zero.2.1.isEmbedding.comp .subtypeVal)
      (H.isBoundaryPiece.2.1.isEmbedding.comp .subtypeVal) (hA.coboundary hη) (hB.coboundary hη)
      (hC.coboundary hη)
      (hF.trans (image_subset_iff.2 fun x hx => ⟨(⟨x.1, hx.1⟩, x.2), rfl⟩))
      (hFA.trans (image_subset_iff.2 fun x hx => ⟨(⟨x.1, hx.1⟩, x.2), rfl⟩))
      (hFB.trans (image_subset_iff.2 fun x hx => ⟨⟨x, hx⟩, rfl⟩))
      (hFC.trans (image_subset_iff.2 fun x hx => ⟨⟨x, hx⟩, rfl⟩)) hζ
      (b₀ := fun k => lo 0 (b k)) (c₀ := fun k => lo 1 (g k)) (b₁ := fun k => up (b k))
      (c₁ := fun k => up' (g k)) (fun k w => rfl) (fun k w => rfl) (fun k w => rfl)
      (fun k w => hj _)
    simp only [loopValue_map] at h1
    rw [← h1]
    simp [Finsupp.linearCombination_apply, Finsupp.sum]
  have h1 := key hη hA hB hC
  have h2 := key hη' hA' hB' hC'
  have h3 (k) := hA.loopValue_sub_twist hA' hB hB' hη hη' (lo 0 (b k)) (up (b k)) (fun _ => rfl)
    (fun z => hJ _ (hιU _) 0) (u.comp (b k)) fun z => hu _ _ rfl
  have h4 (k) := hA.loopValue_sub_twist hA' hC hC' hη hη' (lo 1 (g k)) (up' (g k)) (fun _ => hj _)
    (fun z => hJ _ (hιU _) 1) (u'.comp (g k)) fun z => hu' _ _ rfl
  simp only [h3, h4, mul_sub, Finset.sum_sub_distrib] at h2
  have h5 : ((Finsupp.linearCombination ℤ φ'.1 ζ : ℤ) : ℚ) =
      ((Finsupp.linearCombination ℤ φ.1 ζ - 2 * (∑ k, jb k * Circle.degree (u.comp (b k)) +
        ∑ k, jc k * Circle.degree (u'.comp (g k))) : ℤ) : ℚ) := by
    rw [h2]
    push_cast
    rw [h1]
    simp only [mul_sub, Finset.sum_sub_distrib, mul_add, Finset.mul_sum]
    ring_nf
  exact_mod_cast h5

end FloerAnalysis.TriangleSpinClass
