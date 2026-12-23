/-
The image of a cycle under two triangle maps whose product has two labels.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Plus.Jumps
import Canon.Lemmas.FloerAnalysis.SURG.Plus.LevelBridge
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.Proofs.LabelledParts
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.Proofs.LabelledSums

/-!
# A product with two labels

Let four families of circles have data with the usual ends, also for sums with a label.  Let the
product of two cycles of the last three families be one generator with two neighbouring labels, and
let the points that give the label be joined off the first, the third and the last family.  If the
first cycle takes a cycle `v` of the first two families to a chain of one degree modulo `N`, up to
boundaries, and the degree of an image changes with its label by a number that `N` does not divide,
then the product takes `v` to a boundary.

## Main results

* `FurtherProofs.OpenBook.discSum_eq_single_of_isPreconnected`: discs without a label.
* `FurtherProofs.OpenBook.vecMul_mem_range_of_ends`: the statement above.
-/

open Function Set FloerAnalysis FloerAnalysis.Weighted FloerAnalysis.Degeneration HeegaardFloer
open HeegaardFloer.CurveFamily Manifold3
open scoped Manifold Matrix

noncomputable section

namespace FurtherProofs.OpenBook

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {α β γ δ : Fin d → Circle → S} {w : Fin 3 → S}
  {Jab Jbc Jcd Jac Jbd Jad : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {K₁ K₂ K₃ K₄ : ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {Jr : ℝ × ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

/-- **The labelled sum of discs** is a number where the labelled points are joined off the
circles. -/
theorem discSum_eq_single_of_isPreconnected (hα : IsCurveFamily α) (hβ : IsCurveFamily β)
    (hαβ : Crosses α β) (hoff : ∀ i, w i ∈ offCurves (range ∘ α) (range ∘ β)) {x y : Gen α β}
    (hfin : (support (discWeight labelValue α β w Jab (x := x) (y := y))).Finite)
    (h0 : ∀ (t : Disc α β Jab x y) i n,
      IsClassMultiplicity (range ∘ α) (range ∘ β) (w i) t.1.1 n → 0 ≤ n)
    {Z : Set S} (hZ : IsPreconnected Z) (hZ' : Z ⊆ (circleSet α ∪ circleSet β)ᶜ) (hw₁ : w 1 ∈ Z)
    (hw₂ : w 2 ∈ Z) : discSum labelValue α β w Jab x y = AddMonoidAlgebra.single 0
      (DiscLevels.count α β (w 0) Jab x y 0) :=
  discSum_labelValue_eq_single hα hβ hαβ hoff hfin h0 fun φ i j _ _ hi hj => by
    obtain ⟨f, hf, -, -, hm⟩ := Surgery.Plus.exists_discDomain hα hβ φ
    have h := fun {p : S} (hp : p ∈ Z) => not_or.1 (hZ' hp)
    rw [(hm _ (h hw₁).1 (h hw₁).2 i).1 hi, (hm _ (h hw₂).1 (h hw₂).2 j).1 hj,
      Surgery.Plus.eq_of_isPreconnected hf hZ hZ' hw₁ hw₂, sub_self]

/-- **Two labels in the product.** -/
theorem vecMul_mem_range_of_ends (hα : IsCurveFamily α) (hβ : IsCurveFamily β)
    (hγ : IsCurveFamily γ) (hδ : IsCurveFamily δ) (hαβ : Crosses α β) (hβγ : Crosses β γ)
    (hγδ : Crosses γ δ) (hαγ : Crosses α γ) (hβδ : Crosses β δ) (hαδ : Crosses α δ)
    [Fintype (Gen α β)] [Fintype (Gen β γ)] [Fintype (Gen γ δ)] [Fintype (Gen α γ)]
    [Fintype (Gen β δ)] [Fintype (Gen α δ)] [DecidableEq (Gen β δ)]
    (h₁ : TriangleEnds labelValue α β γ w Jab Jbc Jac K₁)
    (h₂ : TriangleEnds labelValue α γ δ w Jac Jcd Jad K₂)
    (h₄ : TriangleEnds labelValue α β δ w Jab Jbd Jad K₄)
    (hR : RectangleEnds labelValue α β γ δ w Jab Jbc Jcd Jad K₁ K₂ K₃ K₄ Jr)
    {θ₁ : Gen β γ} {θ₂ : Gen γ δ} {θ₃ : Gen β δ}
    (c₁ : ∀ y, discSum labelValue β γ w Jbc θ₁ y = 0)
    (c₂ : ∀ z, discSum labelValue γ δ w Jcd θ₂ z = 0)
    (hprod : ∀ q, triangleSum labelValue β γ δ w K₃ θ₁ θ₂ q =
      if q = θ₃ then AddMonoidAlgebra.single 0 1 + AddMonoidAlgebra.single 1 1 else 0)
    {Z : Set S} (hZ : IsPreconnected Z) (hZ' : Z ⊆ (circleSet α ∪ circleSet γ ∪ circleSet δ)ᶜ)
    (hw₁ : w 1 ∈ Z) (hw₂ : w 2 ∈ Z)
    {M : Gen α γ → ℤ} {M' : Gen α δ → ℤ} {N : ℕ}
    (hM : ∀ x y, DiscLevels.count α γ (w 0) Jac x y 0 ≠ 0 → M x = M y + 1)
    (hM' : ∀ x y, DiscLevels.count α δ (w 0) Jad x y 0 ≠ 0 → M' x = M' y + 1)
    {v : Gen α β → ZMod 2} {m k : Gen α β → ℤ}
    (hv : ∀ y, ∑ x, v x * DiscLevels.count α β (w 0) Jab x y 0 = 0)
    (hmk : ∀ x y (φ : Cls α β x y) i j, v x ≠ 0 → IsMaslovIndex (range ∘ α) (range ∘ β) φ 1 →
      IsClassMultiplicity (range ∘ α) (range ∘ β) (w 0) φ 0 →
      IsClassMultiplicity (range ∘ α) (range ∘ β) (w 1) φ i →
      IsClassMultiplicity (range ∘ α) (range ∘ β) (w 2) φ j → i - j = m x - k y)
    {a b e e' : ℤ} (he : ¬ (N : ℤ) ∣ e) (hee : e' = e ∨ e' = -e)
    (hT : ∀ x p (ψ : TriangleClass (torus (range ∘ α)) (torus (range ∘ β)) (torus (range ∘ γ))
        x.1 θ₁.1 p.1) i j, v x ≠ 0 → IsTriangleIndex (range ∘ α) (range ∘ β) (range ∘ γ) ψ 0 →
      IsTriangleMultiplicity (w 0) ψ 0 → IsTriangleMultiplicity (w 1) ψ i →
      IsTriangleMultiplicity (w 2) ψ j → M p = a + (i - j - m x) * e)
    (hT' : ∀ x p (ψ : TriangleClass (torus (range ∘ α)) (torus (range ∘ β)) (torus (range ∘ δ))
        x.1 θ₃.1 p.1) i j, v x ≠ 0 → IsTriangleIndex (range ∘ α) (range ∘ β) (range ∘ δ) ψ 0 →
      IsTriangleMultiplicity (w 0) ψ 0 → IsTriangleMultiplicity (w 1) ψ i →
      IsTriangleMultiplicity (w 2) ψ j → M' p = b + (i - j - m x) * e')
    {κ : ZMod N} {t u : Gen α γ → ZMod 2} (ht : ∀ p, t p ≠ 0 → (M p : ZMod N) = κ)
    (htu : ∀ p, ∑ x, v x * triangleLevelCount (range ∘ α) (range ∘ β) (range ∘ γ) (w 0) K₁ x.1 θ₁.1
      p.1 0 - t p = ∑ p', u p' * DiscLevels.count α γ (w 0) Jac p' p 0) :
    ∃ u' : Gen α δ → ZMod 2, ∀ p, ∑ x, v x * triangleLevelCount (range ∘ α) (range ∘ β) (range ∘ δ)
      (w 0) K₄ x.1 θ₃.1 p.1 0 = ∑ p', u' p' * DiscLevels.count α δ (w 0) Jad p' p 0 := by
  have hacd : ∀ {p : Gen α γ} {p' : Gen α δ} (ψ : TriangleClass (torus (range ∘ α))
      (torus (range ∘ γ)) (torus (range ∘ δ)) p.1 θ₂.1 p'.1) i j, IsTriangleMultiplicity (w 1) ψ i →
      IsTriangleMultiplicity (w 2) ψ j → i - j = 0 := fun ψ i j hi hj => by
    obtain ⟨f, hf, hm⟩ := Surgery.Plus.exists_triangleDomain hα hγ hδ ψ
    have h := fun {p : S} (hp : p ∈ Z) => (not_or.1 (hZ' hp)).imp_left not_or.1
    rw [(hm _ (h hw₁).1.1 (h hw₁).1.2 (h hw₁).2 i).1 hi,
      (hm _ (h hw₂).1.1 (h hw₂).1.2 (h hw₂).2 j).1 hj, Surgery.Plus.eq_of_isPreconnected
        (Surgery.Plus.constant_of_isTriangleDomain hf) hZ hZ' hw₁ hw₂, sub_self]
  have eF : ∀ p z, triangleSum labelValue α γ δ w K₂ p θ₂ z = AddMonoidAlgebra.single 0
      (triangleLevelCount (range ∘ α) (range ∘ γ) (range ∘ δ) (w 0) K₂ p.1 θ₂.1 z.1 0) :=
    fun p z => triangleSum_labelValue_eq_single h₂ hα hγ hδ hαγ hγδ hαδ fun ψ i j _ _ hi hj =>
      hacd ψ i j hi hj
  have eD : ∀ p p', discSum labelValue α γ w Jac p p' = AddMonoidAlgebra.single 0
      (DiscLevels.count α γ (w 0) Jac p p' 0) := fun p p' =>
    discSum_eq_single_of_isPreconnected hα hγ hαγ (fun i => mem_offCurves_of_notMem
      (fun k => (h₂.off i k).1) fun k => (h₂.off i k).2.1) (h₂.finite_ab p p') (h₂.nonneg_ab p p')
      hZ (hZ'.trans (compl_subset_compl.2 subset_union_left)) hw₁ hw₂
  have eD' : ∀ p p', discSum labelValue α δ w Jad p p' = AddMonoidAlgebra.single 0
      (DiscLevels.count α δ (w 0) Jad p p' 0) := fun p p' =>
    discSum_eq_single_of_isPreconnected hα hδ hαδ (fun i => mem_offCurves_of_notMem
      (fun k => (h₂.off i k).1) fun k => (h₂.off i k).2.2) (h₂.finite_ac p p') (h₂.nonneg_ac p p')
      hZ (hZ'.trans (compl_subset_compl.2 (union_subset_union_left _ subset_union_left))) hw₁ hw₂
  have eD₁ : ∀ x, v x ≠ 0 → ∀ y, discSum labelValue α β w Jab x y = AddMonoidAlgebra.single
      (m x - k y) (DiscLevels.count α β (w 0) Jab x y 0) := fun x hx y =>
    discSum_labelValue_eq_single hα hβ hαβ (fun i => mem_offCurves_of_notMem
      (fun k => (h₁.off i k).1) fun k => (h₁.off i k).2.1) (h₁.finite_ab x y) (h₁.nonneg_ab x y)
      fun φ i j => hmk x y φ i j hx
  suffices h : v ᵥ* Matrix.of (fun x p => triangleLevelCount (range ∘ α) (range ∘ β) (range ∘ δ)
      (w 0) K₄ x.1 θ₃.1 p.1 0) ∈ LinearMap.range (Matrix.of fun p p' : Gen α δ =>
        DiscLevels.count α δ (w 0) Jad p p' 0).vecMulLinear by
    obtain ⟨u', hu'⟩ := h
    exact ⟨u', fun p => (congrFun hu' p).symm⟩
  refine vecMul_mem_range_of_labels (M := M) (M' := M') (N := N)
    (D₁ := Matrix.of fun x y => discSum labelValue α β w Jab x y)
    (T := Matrix.of fun x p => triangleSum labelValue α β γ w K₁ x θ₁ p)
    (T' := Matrix.of fun x p => triangleSum labelValue α β δ w K₄ x θ₃ p)
    (K := Matrix.of fun x p => rectangleSum labelValue α β γ δ w Jr x θ₁ θ₂ p)
    (F := Matrix.of fun p z => triangleLevelCount (range ∘ α) (range ∘ γ) (range ∘ δ) (w 0) K₂ p.1
      θ₂.1 z.1 0)
    (D := Matrix.of fun p p' => DiscLevels.count α γ (w 0) Jac p p' 0)
    (δ := Matrix.of fun x y => DiscLevels.count α β (w 0) Jab x y 0)
    (t := Matrix.of fun x p => triangleLevelCount (range ∘ α) (range ∘ β) (range ∘ γ) (w 0) K₁ x.1
      θ₁.1 p.1 0)
    (v := v) (m := m) (k := k) (a := a) (b := b) (w := t) (u := u)
    (fun x z => ?_) ?_ hM hM' eD₁ (funext hv) he hee (fun x hx p r hr => ?_) (fun x hx p r hr => ?_)
    (fun x p => sum_coeff_triangleSum h₁ hα hβ hγ hαβ hβγ hαγ)
    (fun x p => sum_coeff_triangleSum h₄ hα hβ hδ hαβ hβδ hαδ) ht (funext htu)
  · have := triangleSum_assoc hα hβ hγ hδ hαβ hβγ hγδ hαγ hβδ hαδ hR x θ₁ θ₂ z
    simp only [eF, eD', hprod, c₁, c₂, zero_mul, Finset.sum_const_zero, add_zero, ite_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
    exact this
  · ext p z
    have := triangleSum_leibniz hα hγ hδ hαγ hγδ hαδ h₂ p θ₂ z
    simp only [eF, eD, eD', c₂, zero_mul, Finset.sum_const_zero, add_zero,
      AddMonoidAlgebra.single_mul_single] at this
    have h0 := congrArg (fun y => y.coeff 0) this
    simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_single,
      Finsupp.single_eq_same] at h0
    exact h0.symm
  · obtain ⟨ψ, i, h0, hw0, hi, hj⟩ := exists_class_of_coeff_ne_zero h₁ hr
    simpa using hT x p ψ _ _ hx h0 hw0 hi hj
  · obtain ⟨ψ, i, h0, hw0, hi, hj⟩ := exists_class_of_coeff_ne_zero h₄ hr
    simpa using hT' x p ψ _ _ hx h0 hw0 hi hj

end FurtherProofs.OpenBook

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
