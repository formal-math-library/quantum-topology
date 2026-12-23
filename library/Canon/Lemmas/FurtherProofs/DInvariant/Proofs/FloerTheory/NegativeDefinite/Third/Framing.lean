import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Third.Count

/-!
# The rational framing

In a rational homology sphere the classes of the parallel and of the meridian of a tube are
proportional in the first rational homology of the exterior.  Their ratio `a`, the meridian read
clockwise, is the rational framing; when it is not negative no homomorphism to the integers has
values of one sign on the meridian and the parallel.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_rationalFraming`: the number `a`.
-/

open scoped Manifold ContDiff

open AddSubgroup Manifold3 FurtherProofs.DInvariant.Manifold3 SingularCochain SingularSimplex

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open FurtherProofs.DInvariant

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {oM : Manifold.Orientation (𝓡 3) M} {K : Knot.Link (𝓡 3) M 1} {T : Knot.Tube K}

/-- **The rational framing.**  Every closed rational cochain of the exterior has on the parallel
`a` times its value on the clockwise meridian, and if `0 ≤ a` then no homomorphism from the first
homology of the complement has values of one sign on the meridian and the parallel. -/
theorem exists_rationalFraming (hM : IsRationalHomologySphere (𝓡 3) M)
    (hT : T.PreservesOrientation oM) :
    ∃ a : ℚ,
      (∀ g ∈ oneCocycles ↥T.exterior ℚ, ∀ (y : ↥T.exterior) (l m : Path y y),
        (∀ t : unitInterval, (l t : M) = T 0 (2 * Real.pi * t, 1)) →
        (∀ t : unitInterval,
          (m t : M) = T 0 (0, Complex.exp (-(2 * Real.pi * t) * Complex.I))) →
        g (ofPath l) = a * g (ofPath m)) ∧
      (0 ≤ a →
        ∀ π : Additive (Abelianization (FundamentalGroup K.complement (T.basePoint 0))) →+ ℤ,
          π (torusClass T 0 1) * π (torusClass T 1 0) ≤ 0) := by
  have := hM.2.2.2.2.1
  have := hM.2.2.1
  have := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) M
  have : PathConnectedSpace K.complement :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_complement_of_tube T)
  have eM : firstHomologyOrder M = (zmultiples (torusClass T 1 0)).index :=
    T.firstHomologyOrder_eq_index hT (T.torusLoop 0 1 0) fun t => by
      rw [T.coe_torusLoop]
      simp
  have hn : (zmultiples (torusClass T 1 0)).index ≠ 0 := by
    rw [← eM, firstHomologyOrder]
    exact Nat.card_ne_zero.2 ⟨⟨0⟩, hM.2.2.2.2.2⟩
  obtain ⟨j, hj⟩ := mem_zmultiples_iff.1
    (nsmul_index_mem (zmultiples (torusClass T 1 0)) (torusClass T 0 1))
  set n := (zmultiples (torusClass T 1 0)).index
  have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hn
  refine ⟨-(j : ℚ) / n, fun g hg y l m hl hm => ?_, fun ha π => ?_⟩
  · -- the cocycle gives a homomorphism on the first homology of the complement
    have hy : T.exteriorRetraction (T.basePoint 0) = y :=
      Subtype.ext ((T.shrink_of_mem_exterior le_rfl (T.apply_mem_exterior_iff.2 (by simp))).trans
        (by
          have h := hl 0
          rw [l.source] at h
          rw [h]
          simp))
    subst hy
    let f : Additive (Abelianization (FundamentalGroup K.complement (T.basePoint 0))) →+ ℚ :=
      MonoidHom.toAdditiveLeft (Abelianization.lift
        ((AddMonoidHom.toMultiplicativeRight (loopHom _ ⟨g, hg⟩)).comp
          (FundamentalGroup.map T.exteriorRetraction (T.basePoint 0))))
    have hf : ∀ (p q : ℤ) (c : Path (T.exteriorRetraction (T.basePoint 0))
        (T.exteriorRetraction (T.basePoint 0))),
        (∀ t, T.exteriorRetraction (T.torusLoop 0 p q t) = c t) →
          f (torusClass T p q) = g (ofPath c) := fun p q c hc => by
      refine (loopHom_apply (T.exteriorRetraction (T.basePoint 0)) ⟨g, hg⟩ _).trans ?_
      exact congrArg (fun r => g (ofPath r)) (Path.ext (funext hc))
    have hret : ∀ (p q : ℤ) (t : unitInterval),
        ((T.exteriorRetraction (T.torusLoop 0 p q t) : ↥T.exterior) : M) =
          T 0 (q * (2 * Real.pi * t), Complex.exp (p * (2 * Real.pi * t) * Complex.I)) :=
      fun p q t => T.shrink_of_mem_exterior le_rfl (T.apply_mem_exterior_iff.2 (by
        rw [Complex.norm_exp]
        simp))
    have hfl : f (torusClass T 0 1) = g (ofPath l) :=
      hf 0 1 l fun t => Subtype.ext ((hret 0 1 t).trans (by simp [hl t]))
    have hfm : f (torusClass T (-1) 0) = g (ofPath m) :=
      hf (-1) 0 m fun t => Subtype.ext ((hret (-1) 0 t).trans (by simp [hm t, neg_mul]))
    have hneg : torusClass T (-1) 0 = -torusClass T 1 0 := by
      rw [torusClass, T.fromPath_torusLoop 0 (-1) 0, zpow_zero, mul_one, zpow_neg_one, map_inv,
        ofMul_inv]
    have hrel : (n : ℚ) * f (torusClass T 0 1) = j * f (torusClass T 1 0) := by
      simpa using (congrArg f hj).symm
    rw [← hfl, ← hfm, hneg, map_neg]
    field_simp
    linear_combination hrel
  · have hrel : (n : ℤ) * π (torusClass T 0 1) = j * π (torusClass T 1 0) := by
      simpa using (congrArg π hj).symm
    have hj0 : j ≤ 0 := by
      rw [le_div_iff₀ (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)), zero_mul, neg_nonneg] at ha
      exact_mod_cast ha
    have hn0 : (0 : ℤ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    refine nonpos_of_mul_nonpos_right (le_of_eq_of_le ?_ (mul_nonpos_of_nonpos_of_nonneg hj0
      (mul_self_nonneg (π (torusClass T 1 0))))) hn0
    rw [← mul_assoc, hrel, mul_assoc]

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite
