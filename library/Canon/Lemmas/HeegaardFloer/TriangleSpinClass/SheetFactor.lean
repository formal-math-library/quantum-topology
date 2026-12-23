/-
Sheets of almost complex structures that agree along a loop.
-/
import Canon.Lemmas.HeegaardFloer.TriangleSpinClass.SheetTurn
import Canon.Lemmas.Topology.CircleDegree

/-!
# Sheets whose lifts differ by a factor

Two almost complex structures of a four-manifold that agree along a loop have the same differences
of the values of their primitives by pairs there.  So if the lifts of two sheets for the structures
differ by a factor along the loop, then the values differ by twice the degree of the factor.

## Main results

* `FloerTheory.NegativeDefinite.IsPairPrimitive.loopValue_sub_eq_of_J_eq`: structures that agree.
* `FloerAnalysis.TriangleSpinClass.IsSheet.loopValue_sub_twist`: lifts that differ by a factor.
-/

open Set Function Bundle AlgebraicTopology FloerAnalysis PoleDegree ComparisonTheorems.QuadraticLinking
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerTheory.NegativeDefinite

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X} {S S' : AlmostComplexPair oX}
  {ψ ψ' : singularCochain X ℚ 2} {η : singularCochain S.Pairs ℚ 1}
  {η' : singularCochain S'.Pairs ℚ 1}

/-- Coordinates of independent pairs in one another have a determinant. -/
theorem coordDet_ne_zero_of_injective {x : X} (hx : x ∉ S.punctures) {v w : TangentSpace (𝓡∂ 4) x}
    {c : (ℂ × ℂ) × (ℂ × ℂ)}
    (h : Injective (S.complexComb (S.complexComb v w c.1) (S.complexComb v w c.2))) :
    coordDet c ≠ 0 := fun h0 => by
  have h0 : c.1.1 * c.2.2 - c.1.2 * c.2.1 = 0 := h0
  have h1 (y : ℂ × ℂ) (hy : y.1 • c.1 + y.2 • c.2 = 0) : y = 0 := h (by
    rw [complexComb_comb S hx, hy, map_zero, map_zero])
  have h2 := h1 (c.2.2, -c.1.2) (Prod.ext (by simpa [mul_comm, ← sub_eq_add_neg] using h0)
    (by simp; ring))
  have h3 := h1 (c.2.1, -c.1.1) (Prod.ext (by simp; ring) (by simp; linear_combination -h0))
  have h4 := h1 (1, 0) (by
    simp only [Prod.mk_eq_zero, neg_eq_zero] at h2 h3
    exact Prod.ext (by simp [h3.2]) (by simp [h2.2]))
  simp at h4

/-- **Structures that agree along a loop** have the same differences of the values of their
primitives by pairs. -/
theorem IsPairPrimitive.loopValue_sub_eq_of_J_eq (h : IsPairPrimitive S ψ η)
    (h' : IsPairPrimitive S' ψ' η')
    {f g : C(Circle, S.Pairs)} {f' g' : C(Circle, S'.Pairs)} (hf : ∀ z, f z ∈ S.independentPairs)
    (hg : ∀ z, g z ∈ S.independentPairs) (hp : ∀ z, (g z).1.proj = (f z).1.proj)
    (hff : ∀ z, (f' z).1 = (f z).1) (hgg : ∀ z, (g' z).1 = (g z).1)
    (hJ : ∀ z, S'.J (f z).1.proj = S.J (f z).1.proj) :
    loopValue η' g' - loopValue η' f' = loopValue η g - loopValue η f := by
  have hc (f : C(Circle, S.Pairs)) :
      Continuous (fun z => (⟨(f z).1.proj, (f z).1.2.1⟩ : TangentBundle (𝓡∂ 4) X)) ∧
        Continuous fun z => (⟨(f z).1.proj, (f z).1.2.2⟩ : TangentBundle (𝓡∂ 4) X) := by
    have h1 := (FiberBundle.Prod.isInducing_diag (EuclideanSpace ℝ (Fin 4))
      (TangentSpace (𝓡∂ 4) : X → Type) (EuclideanSpace ℝ (Fin 4))
      (TangentSpace (𝓡∂ 4) : X → Type)).continuous.comp (continuous_subtype_val.comp f.continuous)
    exact ⟨h1.fst, h1.snd⟩
  have hpt : ∀ (t : TotalSpace (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))
      fun x : X => TangentSpace (𝓡∂ 4) x × TangentSpace (𝓡∂ 4) x) (x : X), t.proj = x →
        ∃ y, ⟨x, y⟩ = t := by
    rintro ⟨_, y⟩ _ rfl
    exact ⟨y, rfl⟩
  choose y hy using fun z => hpt (g z).1 (f z).1.proj (hp z)
  have hi (z) := (mem_independentPairs_iff_injective S _).1 (hf z)
  obtain ⟨c₁, hc₁, h₁⟩ := TriangleSpinClass.exists_complexComb_eq (w := fun z => (y z).1) (hc f).1
    (hc f).2 ((hc g).1.congr fun z => by rw [← hy]) (fun z => (f z).2) hi
  obtain ⟨c₂, hc₂, h₂⟩ := TriangleSpinClass.exists_complexComb_eq (w := fun z => (y z).2) (hc f).1
    (hc f).2 ((hc g).2.congr fun z => by rw [← hy]) (fun z => (f z).2) hi
  have hgc (z) : (g z).1 = ⟨(f z).1.proj, (S.complexComb (f z).1.2.1 (f z).1.2.2 (c₁ z),
      S.complexComb (f z).1.2.1 (f z).1.2.2 (c₂ z))⟩ := by rw [h₁, h₂, ← hy]
  have h0 (z) : coordDet (c₁ z, c₂ z) ≠ 0 := coordDet_ne_zero_of_injective (f z).2 (by
    have h3 := (mem_independentPairs_iff_injective S _).1 (hg z)
    rw [hgc] at h3
    exact h3)
  obtain ⟨k, hk⟩ := SpinClass.exists_winds
    (g := fun θ => coordDet (c₁ (Circle.exp θ), c₂ (Circle.exp θ)))
    (by fun_prop) (fun θ => h0 _) fun θ => by simp
  rw [h.turn f g hf (fun θ => (c₁ (Circle.exp θ), c₂ (Circle.exp θ))) (fun θ => hgc _) k hk]
  refine h'.turn f' g' (fun z => ?_) (fun θ => (c₁ (Circle.exp θ), c₂ (Circle.exp θ))) (fun θ => ?_)
    k hk
  · rw [mem_independentPairs_iff_injective, hff, AlmostComplexPair.complexComb, hJ]
    exact hi z
  · rw [hgg, hff, hgc]
    simp only [AlmostComplexPair.complexComb, hJ]

end FloerTheory.NegativeDefinite

namespace FloerAnalysis.TriangleSpinClass

open FloerTheory.NegativeDefinite SpinClass EulerVect

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X} {S S' : AlmostComplexPair oX}
  {ψ ψ' : singularCochain X ℚ 2} {η : singularCochain S.Pairs ℚ 1}
  {η' : singularCochain S'.Pairs ℚ 1}
  {A B : Type} [TopologicalSpace A] [TopologicalSpace B] {p : A → X} {q : B → X}
  {ℓ : ∀ a, ℝ × ℂ →L[ℝ] TangentSpace (𝓡∂ 4) (p a)} {k : ∀ b, ℝ × ℂ →L[ℝ] TangentSpace (𝓡∂ 4) (q b)}
  {n : A → ℝ × ℂ} {m m' : B → ℝ × ℂ} {s : A → ℂ × ℂ} {t t' : B → ℂ × ℂ}

/-- **A twisted sheet.**  Let two structures agree along a common loop of two sheets, and let the
lifts of the second sheet for the two structures differ there by a factor.  Then the difference of
the values changes by twice the degree of the factor. -/
theorem IsSheet.loopValue_sub_twist (hA : IsSheet S p ℓ n s) (hA' : IsSheet S' p ℓ n s)
    (hB : IsSheet S q k m t) (hB' : IsSheet S' q k m' t') (hη : IsPairPrimitive S ψ η)
    (hη' : IsPairPrimitive S' ψ' η') (α : C(Circle, A)) (β : C(Circle, B))
    (hαβ : ∀ z, q (β z) = p (α z)) (hJ : ∀ z, S'.J (p (α z)) = S.J (p (α z)))
    (u : C(Circle, Circle))
    (hu : ∀ z, m' (β z) = m (β z) ∧ t' (β z) = (u z * (t (β z)).1, u z * (t (β z)).2)) :
    loopValue η' (hA'.section.comp α) - loopValue η' (hB'.section.comp β) =
      loopValue η (hA.section.comp α) - loopValue η (hB.section.comp β) - 2 * Circle.degree u := by
  have hy : Continuous fun z => spinorRotation (t (β z)) (0, 1) :=
    hB.continuous_spinorRotation.comp β.continuous
  have hk : Winds (fun θ => normal (t' (β (Circle.exp θ)))
      (spinorRotation (t (β (Circle.exp θ))) (0, 1))) (2 * Circle.degree u) := by
    obtain ⟨F, hF⟩ := Circle.exists_lift u
    have hr (θ : ℝ) := normal_spinorRotation_pos (hB.isSpinor (β (Circle.exp θ))).2
    have hc : Continuous fun θ : ℝ => t (β (Circle.exp θ)) :=
      hB.continuous_lift.comp (β.continuous.comp Circle.exp.continuous)
    refine ⟨fun θ => Real.log ((Complex.normSq (t (β (Circle.exp θ))).1 +
      Complex.normSq (t (β (Circle.exp θ))).2) ^ 2) + 2 * (F θ * Complex.I), ?_, fun θ => ?_, ?_⟩
    · have h1 : Continuous fun θ : ℝ => (Complex.normSq (t (β (Circle.exp θ))).1 +
          Complex.normSq (t (β (Circle.exp θ))).2) ^ 2 :=
        ((Complex.continuous_normSq.comp hc.fst).add (Complex.continuous_normSq.comp hc.snd)).pow 2
      exact (Complex.continuous_ofReal.comp (h1.log fun θ => (hr θ).ne')).add (by fun_prop)
    · beta_reduce
      rw [(hu _).2, normal_mul, normal_spinorRotation, Complex.exp_add, ← Complex.ofReal_exp,
        Real.exp_log (hr θ), two_mul, Complex.exp_add, ← Circle.coe_exp, hF, mul_comm, ← sq]
    · have h1 := Circle.lift_add_two_pi F.continuous hF 0
      rw [zero_add] at h1
      simp only [Circle.exp_two_pi, Circle.exp_zero, h1]
      push_cast
      ring
  have h1 := hη.loopValue_sub_eq_of_J_eq hη' (f := hA.section.comp α) (g := hB.section.comp β)
    (f' := hA'.section.comp α) (g' := hB'.pairAlong β hy) (fun _ => hA.section_mem _)
    (fun _ => hB.section_mem _) hαβ (fun _ => rfl) (fun z => ?_) hJ
  · rw [hB'.loopValue_section hη' β hy hk]
    push_cast
    linear_combination -h1
  · exact TotalSpace.ext rfl (heq_of_eq (Prod.ext (congrArg (k (β z)) (hu z).1) rfl))

end FloerAnalysis.TriangleSpinClass
