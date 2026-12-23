/-
The limit of the closing map on the holonomy of the braid slab of a plat.
-/
import Canon.Lemmas.Kontsevich.Plat.Smallness
import Canon.Lemmas.Kontsevich.Plat.Dilate
import Canon.Lemmas.Kontsevich.Plat.WordModelBraid
import Canon.Lemmas.StrandChord.PlatClosureRegularise

/-!
# The limit of the closing map on the holonomy of the braid slab of a plat

For a family of link pictures with parameter `ε`, the term of degree `m` of the Kontsevich
integral has, in the limit `ε → 0⁺`, the same values as `(2πi)⁻ᵐ` times the closing map of the
part of degree `m` of the holonomy between two levels (`Kontsevich.Plat.tendsto_term_of_isMorseLike`).
This file computes the limit of the latter when the holonomy between the levels, written with
the chords divided by `2πi`, is known up to a negligible family.

* `Kontsevich.Plat.tendsto_kappa_holBetween_of_asympEq`: if the dilated holonomy is
  asymptotically equal to a family `T` whose part of degree `m` has a fixed image `v` under the
  closing map, the limit is `v`.  The family `T` need not converge.
* `Kontsevich.Plat.tendsto_kappa_holBetween_comb`: the plat case.  Here `T ε` is the braid
  representation of the Knizhnik–Zamolodchikov associator on the braid of a word, between the
  regularising factors `exp (s ε • ∑ (N - 1 - j) • C_j)`, and the closing map of the pictures is
  the closing map of the plat; the regularising factors die under the closing map, and the
  limit is the term of degree `m` of the plat closure `StrandChord.Plat.comb` of the word.
* `Kontsevich.Plat.isTempered_holBetween_of_asympEq_regularised`: in the plat case the holonomy
  between the levels is tempered when the exponent `s ε` is.
-/

open Filter Topology StrandChord KZAssociator Braid

noncomputable section

namespace Kontsevich

namespace Plat

open LinkInvariance Invariance

variable {k : ℕ}

/-- **The limit of the closing map on the holonomy of a slab.**  Let the holonomy between the
levels `b` and `a` of the pictures of a family, dilated by `(2πi)⁻¹`, be asymptotically equal,
as the parameter `ε` tends to `0⁺`, to a family `T`, and let the closing map take the part of
degree `m` of `T ε` to a fixed element `v` for small `ε`.  Then `(2πi)⁻ᵐ` times the image under
the closing map of the part of degree `m` of the holonomy converges to `v`, against every linear
functional. -/
theorem tendsto_kappa_holBetween_of_asympEq (F : LinkPictureFamily k) {a b : ℝ}
    {T : ℝ → CompletedChordAlgebra ℂ (Fin F.c)}
    (h : AsympEq (ChordAlgebra.degreePart ℂ (Fin F.c))
      (fun ε => dilate (ChordAlgebra.degreePart ℂ (Fin F.c))
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ (F.toPictureFamily.holBetween ε a b)) T)
    (m : ℕ) {v : ChordDiagram.ReducedSpace ℂ k}
    (hT : ∀ᶠ ε in 𝓝[>] 0, LinkInvariance.kappa ℂ (F.pic ε)
      (GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin F.c)) m (T ε)) = v)
    (ℓ : ChordDiagram.ReducedSpace ℂ k →ₗ[ℂ] ℂ) :
    Tendsto (fun ε => ℓ (((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ m •
      LinkInvariance.kappa ℂ (F.pic ε)
        (GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin F.c)) m
          (F.toPictureFamily.holBetween ε a b)))) (𝓝[>] 0) (𝓝 (ℓ v)) := by
  -- the closing map does not depend on the parameter
  let κ : ChordAlgebra ℂ (Fin F.c) →ₗ[ℂ] ChordDiagram.ReducedSpace ℂ k :=
    LinkInvariance.kappa ℂ (F.pic 0)
  have h1 : Tendsto (fun ε => ℓ (κ (GradedCompletion.component _ m
      (dilate (ChordAlgebra.degreePart ℂ (Fin F.c)) (2 * (Real.pi : ℂ) * Complex.I)⁻¹
        (F.toPictureFamily.holBetween ε a b) - T ε)))) (𝓝[>] 0) (𝓝 0) :=
    IsNegligible.tendsto_apply h κ ℓ m
  have h2 := h1.add (tendsto_const_nhds (x := ℓ v))
  rw [zero_add] at h2
  refine h2.congr' ?_
  filter_upwards [hT] with ε hε
  have hε' : κ (GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin F.c)) m (T ε)) = v :=
    hε
  show ℓ (κ (GradedCompletion.component _ m
      (dilate (ChordAlgebra.degreePart ℂ (Fin F.c)) (2 * (Real.pi : ℂ) * Complex.I)⁻¹
        (F.toPictureFamily.holBetween ε a b) - T ε))) + ℓ v =
    ℓ (((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ m •
      κ (GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin F.c)) m
        (F.toPictureFamily.holBetween ε a b)))
  rw [map_sub, map_sub, map_sub, hε', component_dilate, map_smul, sub_add_cancel]

variable {n : ℕ}

/-- **The limit of the closing map on the holonomy of the braid slab of a plat.**  Let `W` be a
braid word on `2 * n` strands with braid `β` and permutation `τ`, let `θ` name the edges of the
pictures of a family by the places on top of the word, so that the closing map of the pictures
is the closing map of the plat of `τ` with the base pairs `f`, and let the holonomy between the
levels `b` and `a`, dilated by `(2πi)⁻¹`, be asymptotically equal to the braid representation of
the Knizhnik–Zamolodchikov associator on `β` between the regularising factors
`exp (s ε • ∑ (2 * n - 1 - j) • C_j)` on top and its inverse, permuted by `τ`, at the bottom.
Then `(2πi)⁻ᵐ` times the image under the closing map of the part of degree `m` of the holonomy
converges, against every linear functional, to the term of degree `m` of the plat closure of
the word. -/
theorem tendsto_kappa_holBetween_comb (F : LinkPictureFamily k)
    (hΦ : IsAssociator ℂ kzAssociator) (W : List (Fin (2 * n - 1) × Bool)) (f : Fin k → Fin n)
    (θ : Fin F.c → Option (Fin (2 * n)))
    (hθ : ∀ y : ChordAlgebra ℂ (Fin (2 * n)),
      LinkInvariance.kappa ℂ (F.pic 0) (ChordAlgebra.pull ℂ θ y) =
        StrandChord.Plat.kappa ℂ
          (BraidGroup.toPerm (2 * n) (BraidGroup.mk (2 * n) (FreeGroup.mk W))) f y)
    {a b : ℝ} {s : ℝ → ℂ}
    (h : AsympEq (ChordAlgebra.degreePart ℂ (Fin F.c))
      (fun ε => dilate (ChordAlgebra.degreePart ℂ (Fin F.c))
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ (F.toPictureFamily.holBetween ε a b))
      fun ε => CompletedChordAlgebra.pull ℂ θ
        (expS (regGen (1 : Equiv.Perm (Fin (2 * n)))) (s ε) *
          (braidRep hΦ (2 * n) (BraidGroup.mk (2 * n) (FreeGroup.mk W))).left.val *
          CompletedChordAlgebra.permute ℂ
            (BraidGroup.toPerm (2 * n) (BraidGroup.mk (2 * n) (FreeGroup.mk W)))
            (expS (regGen (1 : Equiv.Perm (Fin (2 * n)))) (-s ε))))
    (m : ℕ) (ℓ : ChordDiagram.ReducedSpace ℂ k →ₗ[ℂ] ℂ) :
    Tendsto (fun ε => ℓ (((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ m •
      LinkInvariance.kappa ℂ (F.pic ε)
        (GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin F.c)) m
          (F.toPictureFamily.holBetween ε a b)))) (𝓝[>] 0)
      (𝓝 (ℓ ((StrandChord.Plat.comb hΦ W f) m).1)) := by
  refine tendsto_kappa_holBetween_of_asympEq F h m (Eventually.of_forall fun ε => ?_) ℓ
  have h1 : ∀ Y : CompletedChordAlgebra ℂ (Fin (2 * n)),
      GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin F.c)) m
        (CompletedChordAlgebra.pull ℂ θ Y) =
      ChordAlgebra.pull ℂ θ
        (GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin (2 * n))) m Y) :=
    fun Y => GradedCompletion.component_map _ _ m Y
  show (LinkInvariance.kappa ℂ (F.pic 0) :
      ChordAlgebra ℂ (Fin F.c) →ₗ[ℂ] ChordDiagram.ReducedSpace ℂ k)
    (GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin F.c)) m
      (CompletedChordAlgebra.pull ℂ θ _)) = _
  rw [h1, hθ, expS_regGen_one, expS_regGen_one,
    StrandChord.Plat.kappa_component_regularise, ← StrandChord.Plat.kappaC_apply]
  rfl

/-- In the plat case the holonomy between the two levels is tempered, when the exponent `s ε` of
the regularising factors is a tempered function of `ε`, such as `log ε`. -/
theorem isTempered_holBetween_of_asympEq_regularised (F : LinkPictureFamily k)
    (θ : Fin F.c → Option (Fin (2 * n))) (τ : Equiv.Perm (Fin (2 * n)))
    (X : CompletedChordAlgebra ℂ (Fin (2 * n))) {a b : ℝ} {s : ℝ → ℂ} (hs : s ∈ tempered)
    (h : AsympEq (ChordAlgebra.degreePart ℂ (Fin F.c))
      (fun ε => dilate (ChordAlgebra.degreePart ℂ (Fin F.c))
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ (F.toPictureFamily.holBetween ε a b))
      fun ε => CompletedChordAlgebra.pull ℂ θ
        (expS (regGen (1 : Equiv.Perm (Fin (2 * n)))) (s ε) * X *
          CompletedChordAlgebra.permute ℂ τ
            (expS (regGen (1 : Equiv.Perm (Fin (2 * n)))) (-s ε)))) :
    IsTempered (ChordAlgebra.degreePart ℂ (Fin F.c))
      fun ε => F.toPictureFamily.holBetween ε a b := by
  have hneg : (fun ε => -s ε) ∈ tempered := tempered.neg_mem hs
  have hT : IsTempered (ChordAlgebra.degreePart ℂ (Fin F.c))
      fun ε => CompletedChordAlgebra.pull ℂ θ
        (expS (regGen (1 : Equiv.Perm (Fin (2 * n)))) (s ε) * X *
          CompletedChordAlgebra.permute ℂ τ
            (expS (regGen (1 : Equiv.Perm (Fin (2 * n)))) (-s ε))) :=
    isTempered_pull θ (((isTempered_expS _ hs).mul (isTempered_const X)).mul
      (isTempered_permute τ (isTempered_expS _ hneg)))
  have h1 := (h.isTempered hT).dilate (2 * (Real.pi : ℂ) * Complex.I)
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  refine h1.congr' (Eventually.of_forall fun ε => ?_)
  show F.toPictureFamily.holBetween ε a b = dilate _ (2 * (Real.pi : ℂ) * Complex.I)
    (dilate _ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ (F.toPictureFamily.holBetween ε a b))
  rw [dilate_dilate, mul_inv_cancel₀ hpi, dilate_one]

end Plat

end Kontsevich

end
