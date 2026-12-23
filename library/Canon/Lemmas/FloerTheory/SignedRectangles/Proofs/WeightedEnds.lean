/-
The signs over a fibre of the configurations of weighted rectangle counts add up to zero.
-/
import Canon.Lemmas.FloerTheory.SignedRectangles.ClassEnds
import Canon.Lemmas.FloerTheory.TriangleLevels.WeightedFibres
import Canon.Lemmas.FloerAnalysis.SURG.Plus.Proofs.RectangleEnds

/-!
# Signed ends over the fibres of weighted counts

The configurations of the weighted counts of rectangles that splice to a class are the six kinds of
ends of the class for the selection of all discs, triangles and rectangles of their indices.  So
when finitely many lie over a class that coordinates orient, and each forms an end directed by its
sign, the signs over the class add up to zero in every commutative ring (Ozsváth and Szabó,
*Holomorphic disks and topological invariants for closed three-manifolds*, Theorem 8.16, with
signs).

## Main results

* `FloerTheory.SignedRectangles.finsum_rectangleGlue_fibre_eq_zero`: the sum over a class.
-/

open Set Filter Topology HeegaardFloer FloerAnalysis
open FloerTheory.TriangleLevels (finsum_subtype_sum)
open scoped Manifold

noncomputable section

namespace FloerTheory.SignedRectangles

variable {n : ℕ} {D : MultiDiagram n} {i j l o : Fin n} {J : Fin n → Fin n → D.PathOn}
  {Jr : ℝ × ℂ → ∀ q : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q}
  {K₁ K₂ K₃ K₄ : D.FamilyOn} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {e : SymmetricProductSpace D.Surface D.d → W} {he : IsEmbedding e}
  {x : D.Generator i j} {y : D.Generator j l} {z : D.Generator l o} {v : D.Generator i o}
  {k : D.RectClass x y z v}

/-- **The signs over a class add up to zero.**  Let the finitely many configurations over the class
`k` be its ends, in coordinates that orient its rectangles, each directed by its sign whichever
disc represents an orbit.  Then the signs add up to zero in every commutative ring. -/
theorem finsum_rectangleGlue_fibre_eq_zero (hij : i < j) (hjl : j < l) (hlo : l < o)
    (h : D.HasEndsOver he (D.indexSelection i j l o) J Jr K₁ K₂ K₃ K₄ k)
    [hfin : Finite {t // Weighted.rectangleGlue (D.curve i) (D.curve j) (D.curve l) (D.curve o)
      (J i j) (J j l) (J l o) (J i o) K₁ K₂ K₃ K₄ Jr (x := x) (y := y) (z := z) (v := v) t = k}]
    {C : Set (Set ↥(rectangleModuli Jr k) × (↥(rectangleModuli Jr k) → ℝ))}
    (hC : GLUB.IsOrientingFamily C)
    {σ : Weighted.RectangleConfigurations (D.curve i) (D.curve j) (D.curve l) (D.curve o)
      (J i j) (J j l) (J l o) (J i o) K₁ K₂ K₃ K₄ Jr x y z v → ℤ}
    (hupper : letI : MetricSpace (SymmetricProductSpace D.Surface D.d) := he.comapMetricSpace e
      ∀ t : UpperEnds D (D.indexSelection i j l o) k K₁ K₂,
        IsSignedEnd C (neckEndSet (fun a : ↥(rectangleModuli Jr k) => a.1.2) (fun a => a.1.1)
          t.1.2.1.2.1 t.1.2.2.2.1) (σ (.inl (.inl (.inl (.inl (.inl t.1)))))))
    (hlower : letI : MetricSpace (SymmetricProductSpace D.Surface D.d) := he.comapMetricSpace e
      ∀ t : LowerEnds D (D.indexSelection i j l o) k K₃ K₄,
        IsSignedEnd C (lowerNeckEndSet (fun a : ↥(rectangleModuli Jr k) => a.1.2)
          (fun a => a.1.1) t.1.2.1.2.1 (turnedUpperTriangle t.1.2.2.2.1))
          (σ (.inl (.inl (.inl (.inl (.inr t.1)))))))
    (hfirst : letI : MetricSpace (SymmetricProductSpace D.Surface D.d) := he.comapMetricSpace e
      ∀ t : FirstEnds D (D.indexSelection i j l o) J Jr k, ∀ u ∈ t.1.2.1.2.1,
        IsSignedEnd C (vertexEndSet (fun a : ↥(rectangleModuli Jr k) => a.1.2) (fun a => a.1.1) 0
          t.1.2.2.2.1.1 t.1.2.2.2.1.2 (Duality.halfTurn u))
          (σ (.inl (.inl (.inl (.inr t.1))))))
    (hsecond : letI : MetricSpace (SymmetricProductSpace D.Surface D.d) := he.comapMetricSpace e
      ∀ t : SecondEnds D (D.indexSelection i j l o) J Jr k, ∀ u ∈ t.1.2.1.2.1,
        IsSignedEnd C (vertexEndSet (fun a : ↥(rectangleModuli Jr k) => a.1.2) (fun a => a.1.1) 1
          t.1.2.2.2.1.1 t.1.2.2.2.1.2 (Duality.halfTurn u))
          (σ (.inl (.inl (.inr t.1)))))
    (hthird : letI : MetricSpace (SymmetricProductSpace D.Surface D.d) := he.comapMetricSpace e
      ∀ t : ThirdEnds D (D.indexSelection i j l o) J Jr k, ∀ u ∈ t.1.2.1.2.1,
        IsSignedEnd C (vertexEndSet (fun a : ↥(rectangleModuli Jr k) => a.1.2) (fun a => a.1.1) 2
          t.1.2.2.2.1.1 t.1.2.2.2.1.2 (Duality.halfTurn u)) (σ (.inl (.inr t.1))))
    (hlast : letI : MetricSpace (SymmetricProductSpace D.Surface D.d) := he.comapMetricSpace e
      ∀ t : LastEnds D (D.indexSelection i j l o) J Jr k, ∀ u ∈ t.1.2.2.2.1,
        IsSignedEnd C (vertexEndSet (fun a : ↥(rectangleModuli Jr k) => a.1.2) (fun a => a.1.1) 3
          t.1.2.1.2.1.1 t.1.2.1.2.1.2 u) (σ (.inr t.1)))
    (R : Type*) [CommRing R] :
    ∑ᶠ t : {t // Weighted.rectangleGlue (D.curve i) (D.curve j) (D.curve l) (D.curve o)
      (J i j) (J j l) (J l o) (J i o) K₁ K₂ K₃ K₄ Jr (x := x) (y := y) (z := z) (v := v) t = k},
      (σ t.1 : R) = 0 := by
  let S := fun t => Weighted.rectangleGlue (D.curve i) (D.curve j) (D.curve l) (D.curve o)
    (J i j) (J j l) (J l o) (J i o) K₁ K₂ K₃ K₄ Jr (x := x) (y := y) (z := z) (v := v) t = k
  have : Finite {t // S t} := hfin
  have part : ∀ {T : Type} (f : T → _), Function.Injective f → Finite {t // S (f t)} := fun f hf =>
    Finite.of_injective (fun t => (⟨f t.1, t.2⟩ : {t // S t})) fun _ _ hab =>
      Subtype.ext (hf (congrArg Subtype.val hab))
  have g₅ := part (fun t => Sum.inl t) Sum.inl_injective
  have g₄ := part (fun t => Sum.inl (Sum.inl t)) (Sum.inl_injective.comp Sum.inl_injective)
  have g₃ := part (fun t => Sum.inl (Sum.inl (Sum.inl t)))
    (Sum.inl_injective.comp (Sum.inl_injective.comp Sum.inl_injective))
  have g₂ := part (fun t => Sum.inl (Sum.inl (Sum.inl (Sum.inl t))))
    (Sum.inl_injective.comp (Sum.inl_injective.comp (Sum.inl_injective.comp Sum.inl_injective)))
  have f₁ : Finite (UpperEnds D (D.indexSelection i j l o) k K₁ K₂) :=
    part (fun t => Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl t))))) fun _ _ h => by
      simpa using h
  have f₂ : Finite (LowerEnds D (D.indexSelection i j l o) k K₃ K₄) :=
    part (fun t => Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr t))))) fun _ _ h => by
      simpa using h
  have f₃ : Finite (FirstEnds D (D.indexSelection i j l o) J Jr k) :=
    part (fun t => Sum.inl (Sum.inl (Sum.inl (Sum.inr t)))) fun _ _ h => by simpa using h
  have f₄ : Finite (SecondEnds D (D.indexSelection i j l o) J Jr k) :=
    part (fun t => Sum.inl (Sum.inl (Sum.inr t))) fun _ _ h => by simpa using h
  have f₅ : Finite (ThirdEnds D (D.indexSelection i j l o) J Jr k) :=
    part (fun t => Sum.inl (Sum.inr t)) fun _ _ h => by simpa using h
  have f₆ : Finite (LastEnds D (D.indexSelection i j l o) J Jr k) :=
    part (fun t => Sum.inr t) fun _ _ h => by simpa using h
  have key := sum_sign_class_ends_eq_zero hij hjl hlo h hC hupper hlower hfirst hsecond hthird
    hlast
  have h₁ := (@finsum_subtype_sum ℤ _ _ _ (fun t => S (.inl (.inl (.inl (.inl t))))) f₁ f₂
    fun t => σ (.inl (.inl (.inl (.inl t))))).2
  have h₂ := (@finsum_subtype_sum ℤ _ _ _ (fun t => S (.inl (.inl (.inl t)))) g₂ f₃
    fun t => σ (.inl (.inl (.inl t)))).2
  have h₃ := (@finsum_subtype_sum ℤ _ _ _ (fun t => S (.inl (.inl t))) g₃ f₄
    fun t => σ (.inl (.inl t))).2
  have h₄ := (@finsum_subtype_sum ℤ _ _ _ (fun t => S (.inl t)) g₄ f₅ fun t => σ (.inl t)).2
  have h₅ := (@finsum_subtype_sum ℤ _ _ _ S g₅ f₆ σ).2
  rw [h₄, h₃, h₂, h₁] at h₅
  have hmap := ((Int.castRingHom R : ℤ →+* R).toAddMonoidHom).map_finsum
    (f := fun t : {t // S t} => σ t.1) (Set.toFinite _)
  refine hmap.symm.trans ?_
  rw [h₅]
  exact (congrArg _ key).trans (map_zero _)

end FloerTheory.SignedRectangles

end
