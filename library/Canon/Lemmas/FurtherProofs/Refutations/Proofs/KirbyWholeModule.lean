/-
The printed comparison of Kirby-coloured Khovanov homology with the whole skein lasagna module:
a counterexample in Lean to our formal reading.
-/
import Canon.FoamCategories.Kirby.LasagnaModule.Proofs.WholeModule
import Canon.Lemmas.Kirby.TubeTrace

/-!
# Kirby-coloured homology is not the whole skein lasagna module

Theorem C in the introduction of Hogancamp, Rose and Wedrich compares two bigraded vector spaces for
every framed oriented link `L = L₁ ∪ L₂` of the 3-sphere: the homology of `L` whose components in
`L₂` carry the Kirby colour, and the `gl₂` skein lasagna module of the ball with handles along `L₂`,
with boundary link `L₁`.  It says that they are isomorphic.  They are not.

**The witness.**  Let `L₁` be empty and `L₂` the trivial knot with framing `-1`.  The lasagna module
splits by the classes in `H₂ = ℤ` of the surfaces.  In bidegree `(0, 1)` it has a line at each of
the classes `1` and `-1`, so its dimension is at least two.  The Kirby colour has one half for each
parity; the even half contributes nothing there and the odd one a line, so the dimension of the
coloured homology is one.

What the body of the paper proves (Theorem 6.8) is the comparison of one class for each parity, and
this is true: it is part of `FoamCat.KirbyColour.kirbyColouredKhR_eq_skeinModule_proved`, together
with the shifts between the classes of one parity.

## Main result

* `FurtherProofs.not_kirbyColouredKhR_equiv_skeinModule`: **the printed claim, as we read and formalise it, fails in Lean.**
-/

open CategoryTheory FoamCat.KirbyColour Lasagna
open scoped Manifold ContDiff
open Metric

namespace FurtherProofs

/-- **Theorem C of Hogancamp, Rose and Wedrich, as we read and formalise it, fails in Lean.**
Let `A` be `gl₂` Khovanov–Rozansky homology over a field of characteristic zero.  It is not true that for every
framed oriented link `L` of the 3-sphere and every set `L₁` of its components, the `f i` being the
others, the homology of `L` with one strand on `L₁` and the Kirby colour on the others is
isomorphic, as a bigraded space, to the skein lasagna module of the 2-handlebody `W` of the others,
whose boundary link is `L₁` seen in the boundary of `W`. -/
theorem not_kirbyColouredKhR_equiv_skeinModule {k : Type} [Field k] [CharZero k]
    {A : Theory.{0} k 2} (hA : A.IsKhRTwo) :
    ¬ ∀ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
      (L₁ : Finset (Fin n)) (m : ℕ) (f : Fin m ↪ Fin n), Set.range f = (L₁ : Set (Fin n))ᶜ →
      ∀ T : Knot.Tube L.toLink, L.IsFramedBy T →
      ∀ (W : Type) [TopologicalSpace W] [T2Space W] [ChartedSpace (EuclideanHalfSpace 4) W]
        [IsManifold (𝓡∂ 4) ∞ W] (o : Manifold.Orientation (𝓡∂ 4) W)
        (g : EuclideanSpace ℝ (Fin 4) → W) (η : Fin m → ℂ × ℂ → W),
        IsHandleMaps o (T.relabel f fun _ => false) g η →
      ∀ bd : OrientedFramedLink (𝓡∂ 4) W,
        (cable T (fun i => if i ∈ L₁ then 1 else 0, 0)).IsMappedTo
          (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => g x) bd →
      ∀ H : GradedObject (ℤ × ℤ) (ModuleCat.{0} k), IsKirbyColouredKhR A L H L₁ →
        ∀ p, Nonempty (H p ≃ₗ[k] ↥(SkeinModule.gradedPiece A o bd p)) := by
  intro claim
  obtain ⟨L, H, T, W, _, _, _, _, o, g, η, hH, hT, hW, p, hp⟩ :=
    exists_isKirbyColouredKhR_not_equiv_gradedPiece hA
  have hf : Set.range (Function.Embedding.refl (Fin 1)) = ((∅ : Finset (Fin 1)) : Set _)ᶜ := by
    rw [Finset.coe_empty, Set.compl_empty]
    exact Set.range_id
  refine (claim 1 L ∅ 1 (Function.Embedding.refl _) hf T hT W o g η hW
    (OrientedFramedLink.empty (𝓡∂ 4) W) ⟨?_, ?_⟩ H hH p).elim hp.false
  · refine Set.image_eq_empty.2 (Set.eq_empty_of_forall_notMem ?_)
    rintro _ ⟨⟨i, a | a⟩, -⟩ <;> exact absurd a.isLt (by simp)
  · refine Set.image_eq_empty.2 (Set.eq_empty_of_forall_notMem ?_)
    rintro _ ⟨⟨i, a | a⟩, -⟩ <;> exact absurd a.isLt (by simp)

end FurtherProofs

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
