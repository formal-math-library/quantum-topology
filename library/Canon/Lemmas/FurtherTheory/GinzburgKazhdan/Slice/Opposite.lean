/-
Brackets of functions on the group at opposite tangent vectors.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Slice.Poisson
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Twist

/-!
# Opposite brackets in the bundle over a Kostant slice

Let `θ` be an involution of `G` with `θ f = -f` that is `-1` on the Kostant slice `S` of a principal
triple `(e, h, f)`.  If the differentials of functions on the group at one point are opposite to
the images under `θ` of those at another point, then so are the brackets in `G × S`.

## Main results

* `FurtherTheory.GinzburgKazhdan.exists_lie_lie_eq`: the form `s ⁅·, ·⁆` represents linear forms on
  the image of `ad f`.
* `FurtherTheory.GinzburgKazhdan.bundlePoisson_add_eq_zero`: the statement above.
-/

noncomputable section

open ComplexAlgebraicGroup HopfAlgebra GarsideBaxter.MooreTachikawa LieAlgebra WithConv

namespace FurtherTheory.GinzburgKazhdan

variable {G : ComplexAlgebraicGroup} [IsSemisimple ℂ G.LieAlg] {e h f : G.LieAlg}
  (hehf : IsPrincipalSl2Triple e h f)

include hehf in
/-- At a point `s` of the slice each linear form is represented on the image of `ad f` by the form
`s ⁅·, ·⁆`. -/
theorem exists_lie_lie_eq {s : Module.Dual ℂ G.LieAlg} (hs : s ∈ kostantSlice hehf)
    (D : Module.Dual ℂ G.LieAlg) :
    ∃ u : G.LieAlg, ∀ w : G.LieAlg, s ⁅⁅f, u⁆, ⁅f, w⁆⁆ = D ⁅f, w⁆ := by
  let I := LinearMap.range (ad ℂ G.LieAlg f)
  let B : I →ₗ[ℂ] Module.Dual ℂ I :=
    { toFun := fun x ↦ s ∘ₗ ad ℂ G.LieAlg x.1 ∘ₗ I.subtype
      map_add' := fun x y ↦ LinearMap.ext fun z ↦ by simp
      map_smul' := fun c x ↦ LinearMap.ext fun z ↦ by simp }
  have hB : Function.Injective B := by
    refine (injective_iff_map_eq_zero B).2 ?_
    rintro ⟨_, u, rfl⟩ h0
    exact Subtype.ext (lie_eq_zero_of_mem_kostantSlice hehf hs fun w ↦
      LinearMap.congr_fun h0 ⟨⁅f, w⁆, w, rfl⟩)
  obtain ⟨⟨_, u, rfl⟩, hu⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K := ℂ) (V := I)).symm).1 hB (D ∘ₗ I.subtype)
  exact ⟨u, fun w ↦ LinearMap.congr_fun hu ⟨⁅f, w⁆, w, rfl⟩⟩

variable [Algebra.Smooth ℂ G.functions] {θ : GroupInvolution G}

omit [IsSemisimple ℂ G.LieAlg] in
/-- The derivative of a translate of a function on the group, as a linear form. -/
theorem unitDerivative_mul (g : PointGroup G) (φ : G.functions) (y : G.LieAlg) :
    (unitDerivative y fun h : PointGroup G ↦ (g * h).ofConv φ) =
      (PointDerivation.toForm ℂ G.functions).flip (leftShift g.ofConv φ) y :=
  unitDerivative_eq (fun _ ↦ (apply_leftShift _ _ _).symm) y

/-- **Opposite brackets.**  Functions on the group whose differentials at `g'` are opposite to the
images under `θ` of those at `g` have opposite brackets there. -/
theorem bundlePoisson_add_eq_zero (hθf : θ.lie f = -f)
    (hθ : ∀ s ∈ kostantSlice hehf, ∀ x, s (θ.lie x) = -s x) {φ φ' ψ ψ' : G.functions}
    {g g' : PointGroup G}
    (hψ : ∀ y, (unitDerivative y fun h ↦ (g' * h).ofConv ψ) =
      -unitDerivative (θ.lie y) fun h ↦ (g * h).ofConv φ)
    (hψ' : ∀ y, (unitDerivative y fun h ↦ (g' * h).ofConv ψ') =
      -unitDerivative (θ.lie y) fun h ↦ (g * h).ofConv φ') (s : kostantSlice hehf) :
    ((bundlePoisson hehf).bracket (bundleMap _ (baseFunction φ))
        (bundleMap _ (baseFunction φ'))).1 (g, s) +
      ((bundlePoisson hehf).bracket (bundleMap _ (baseFunction ψ))
        (bundleMap _ (baseFunction ψ'))).1 (g', s) = 0 := by
  obtain ⟨u, hu⟩ := exists_lie_lie_eq hehf s.2
    ((PointDerivation.toForm ℂ G.functions).flip (leftShift g.ofConv φ))
  have hθw : ∀ w, ⁅f, -θ.lie w⁆ = θ.lie ⁅f, w⁆ := fun w ↦ by
    rw [θ.lie_bracket, hθf, neg_lie, lie_neg]
  rw [bundlePoisson_baseFunction hehf (u := u) (fun w ↦ by rw [hu, unitDerivative_mul]),
    bundlePoisson_baseFunction hehf (u := -θ.lie u) fun w ↦ ?_, hψ', hθw, θ.lie_lie, neg_neg,
    neg_add_cancel]
  rw [hψ, unitDerivative_mul, ← hθw, ← hu, hθw, hθw, ← θ.lie_lie ⁅f, w⁆, ← θ.lie_bracket,
    hθ _ s.2, θ.lie_lie]

end FurtherTheory.GinzburgKazhdan

end
