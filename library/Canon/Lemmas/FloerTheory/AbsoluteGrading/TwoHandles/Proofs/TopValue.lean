/-
The degree of the top generator of two systems paired in any numbering.
-/
import Canon.HeegaardFloer.AbsoluteGrading
import Canon.Lemmas.FloerTheory.AbsoluteGrading.TwoHandles.Proofs.SubordinateValue
import Canon.Lemmas.FloerAnalysis.CONT.Family.Matching
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.PlusTransport

/-!
# The value at the top in any numbering

When the pairs of a subordinate position are in normal form, a degree that the moves keep is half
the number of the bands at the top generator, in whatever way the circles are numbered.

## Main results

* `FloerTheory.AbsoluteGrading.exists_hasDegreeDifference_of_isTop`: the top is above every
  generator.
* `FloerTheory.AbsoluteGrading.two_mul_eq_top`: the value.
-/

open Set Function Manifold3 HeegaardFloer FloerAnalysis FloerAnalysis.Isotopy
  FloerAnalysis.FlavourLevels
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.AbsoluteGrading

/-- From a top generator the degree drops to every other one. -/
theorem exists_hasDegreeDifference_of_isTop {D : PointedDiagram} (hk : D.k = 1) {m : Fin D.k}
    {θ : D.Generator}
    (h : IsTopIntersectionPoint (range ∘ D.lower) (range ∘ D.upper) (D.w m) θ.1) (y : D.Generator) :
    ∃ d : ℤ, 0 ≤ d ∧ D.HasDegreeDifference θ y d := by
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  obtain ⟨φ, μ, n, hμ, hn, hpos⟩ := h.2 y.1 y.2
  exact ⟨_, hpos, φ, μ, fun _ => n, hμ, fun i => Subsingleton.elim m i ▸ hn, by
    simp [degreeDrop, maslovDifference, hk]⟩

/-- A reordering of the upper circles keeps the relative degrees and the basepoints. -/
theorem hasDegreeDifference_reorder_iff {B : PointedDiagram} (σ : Equiv.Perm (Fin B.d))
    (hc : IsDiagramFamily B (B.upper ∘ σ)) (hx : CurveFamily.Crosses B.lower (B.upper ∘ σ))
    (g : B.Generator ≃ (withCircles (isDiagramFamily_lower B) hc hx).Generator)
    (hg : ∀ x, (g x).1 = x.1) (x y : B.Generator) (m : ℤ) :
    (withCircles (isDiagramFamily_lower B) hc hx).HasDegreeDifference (g x) (g y) m ↔
      B.HasDegreeDifference x y m := by
  refine hasDegreeDifference_iff_of_biholomorphism (D := B)
    (D' := withCircles (isDiagramFamily_lower B) hc hx)
    (σ := Diffeomorph.refl 𝓘(ℂ) B.Surface ∞) rfl ?_ (image_id _) g
    (fun _ z q hz => (hg z).trans hz) x y m
  exact (σ.surjective.range_comp fun j => range (B.upper j)).symm

/-- **The value at the top.**  Twice the degree is the number of translates. -/
theorem two_mul_eq_top {δ : PointedDegree}
    (hclasses : ∀ (E : PointedDiagram), E.k = 1 → ∀ (x y : E.Generator) (m : ℤ),
      IsTorsionAt E x → E.HasDegreeDifference x y m → δ E x - δ E y = m)
    (hdiffeo : ∀ (E E' : PointedDiagram) (e : E.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ E'.Surface),
      E.k = 1 → E.IsPointedDiffeomorphism E' e → ∀ (h : E'.d = E.d) (x : E.Generator)
        (y : E'.Generator) (q : Fin E.d → E.Surface), x.1 = SymmetricProductSpace.mk q →
        y.1 = SymmetricProductSpace.mk (fun i => e (q (Fin.cast h i))) → IsTorsionAt E x →
        δ E' y = δ E x)
    (hdual : ∀ (E : PointedDiagram), E.k = 1 → ∀ x : (Duality.dual E).Generator,
      IsTorsionAt E (Duality.dualGenerator E x) →
        δ (Duality.dual E) x = -δ E (Duality.dualGenerator E x))
    {B : PointedDiagram}
    (hk : B.k = 1) (σ : Equiv.Perm (Fin B.d)) (L : Finset (Fin B.d))
    (hne : ∀ i j, j ≠ σ i → Disjoint (range (B.lower i)) (range (B.upper j)))
    (honce : ∀ i ∈ L, (range (B.lower i) ∩ range (B.upper (σ i))).ncard = 1)
    (hband : ∀ i ∉ L, ∃ G : ℝ × ℝ → B.Surface, IsBand G ∧
      (∀ p : ℝ × ℝ, |p.2| < 1 →
        G p ∉ range B.w ∪ (otherCircles B.lower ∅ i ∪ otherCircles B.upper ∅ (σ i))) ∧
      range (B.lower i) = (range fun s => G (s, 0)) ∧
      range (B.upper (σ i)) = range fun s => G (s, lensHeight s))
    {θ : B.Generator} {m : Fin B.k}
    (htop : IsTopIntersectionPoint (range ∘ B.lower) (range ∘ B.upper) (B.w m) θ.1)
    (ht : IsTorsionAt B θ) : 2 * δ B θ = (B.d : ℚ) - (L.card : ℚ) := by
  have hcs : circleSet (B.upper ∘ σ) = circleSet B.upper :=
    σ.surjective.iUnion_comp fun j => range (B.upper j)
  have hc : IsDiagramFamily B (B.upper ∘ σ) :=
    { isSmoothEmbedding := fun i => B.upper_isSmoothEmbedding (σ i)
      disjoint := fun i j hij => B.upper_disjoint (σ.injective.ne hij)
      w_notMem := fun k => by rw [hcs]; exact (isDiagramFamily_upper B).w_notMem k
      component := by rw [hcs]; exact (isDiagramFamily_upper B).component }
  have hx : CurveFamily.Crosses B.lower (B.upper ∘ σ) := fun i j => B.transverse i (σ j)
  set D := withCircles (isDiagramFamily_lower B) hc hx
  have htorus : torus (range ∘ (B.upper ∘ σ)) = torus (range ∘ B.upper) := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨p ∘ σ.symm, fun i => ?_, ?_⟩
      · have := hp (σ.symm i)
        simpa using this
      · exact (SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨σ, funext fun i => by simp⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p ∘ σ, fun i => hp (σ i),
        (SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨σ.symm, funext fun i => by simp⟩⟩
  let g : B.Generator ≃ D.Generator := Equiv.setCongr (by
    show _ = torus (range ∘ B.lower) ∩ torus (range ∘ (B.upper ∘ σ))
    rw [htorus])
  have hiff := hasDegreeDifference_reorder_iff σ hc hx g fun _ => rfl
  have htD : IsTorsionAt D (g θ) := fun n hn => ht n ((hiff θ θ n).1 hn)
  have hid : B.IsPointedDiffeomorphism D (Diffeomorph.refl 𝓘(ℝ, ℂ) B.Surface ∞) := by
    refine ⟨fun q _ => ?_, rfl, (σ.surjective.range_comp fun j => range (B.upper j)).symm,
      image_id _⟩
    rw [show ((Diffeomorph.refl 𝓘(ℝ, ℂ) B.Surface ∞ : B.Surface → B.Surface)) = id from rfl,
      mfderiv_id]
    show 0 < (ContinuousLinearMap.id ℝ ℂ).det
    simp [ContinuousLinearMap.det]
  obtain ⟨q, -, hq⟩ := θ.2.1
  rw [← hdiffeo B D (Diffeomorph.refl 𝓘(ℝ, ℂ) B.Surface ∞) hk hid rfl θ (g θ) q
    hq.symm hq.symm ht]
  refine two_mul_eq_of_normalForm (D := D) hk (hclasses D hk)
    (fun e he a b r => hdiffeo D (Duality.dual D) e hk he rfl a b r)
    (hdual D hk) (fun i j hij => hne i (σ j) (σ.injective.ne hij.symm)) L honce (fun i hi => ?_)
    (θ := g θ) (fun y => ?_) htD
  · obtain ⟨G, hG, hoff, hl, hu⟩ := hband i hi
    refine ⟨G, hG, fun p hp h => hoff p hp (h.imp_right (Or.imp_right ?_)), hl, hu⟩
    rintro (h | h)
    · exact absurd h (notMem_empty _)
    · obtain ⟨j, hj, hjG⟩ := mem_iUnion₂.1 h
      exact Or.inr (mem_iUnion₂.2 ⟨σ j, σ.injective.ne hj, hjG⟩)
  · obtain ⟨y, rfl⟩ := g.surjective y
    obtain ⟨d, hd, h⟩ := exists_hasDegreeDifference_of_isTop hk htop y
    exact ⟨d, hd, (hiff θ y d).2 h⟩

end FloerTheory.AbsoluteGrading
