/-
The product of a framed manifold with a half-interval is a Cartesian product.
-/
import Canon.HigherFusion.GappedBoundary.BoundaryTheory.HalfInterval

/-!
# The product with a half-interval is Cartesian

* `FurtherNotions.HalfInterval.timesHalfInterval_eq_image`: the framed manifold
  `HigherFusion.timesHalfInterval k i c I M` is the image of the tangent vectors of the
  half-interval and those of `M`, the coordinate of the former having the number `i` in the frame.
* `FurtherNotions.HalfInterval.insertTriple_injective`: the pairs are determined by their image.
-/

open Bundle HigherBord HigherFusion

namespace FurtherNotions.HalfInterval

variable {n : ℕ}

/-- The tangent vector of the product with a half-interval given by a tangent vector `w` of the
framed manifold and the tangent vector `u` of the half-interval at its point `s`. The direction of
the half-interval has the number `k`, the height over its end `c` comes first among the coordinates
of `ℝ^∞`, and `u` is the coordinate number `i` in the frame. -/
def insertTriple (k i : Fin (n + 1)) (c s u : ℝ)
    (w : GraphInf (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))
      n 0) :
    GraphInf (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) 0 :=
  (((fun l => Nat.casesOn l (s - c) w.1.1.1, k.insertNth s w.1.1.2.1, w.1.1.2.2),
      (fun l => Nat.casesOn l u w.1.2.1, k.insertNth u w.1.2.2)),
    ⟨PUnit.unit, WithLp.toLp 2 (i.insertNth (α := fun _ => ℝ) u
      (show EuclideanSpace ℝ (Fin n) from w.2.snd))⟩)

/-- Without the components along the half-interval this tangent vector is `w`. -/
theorem dropHalfInterval_insertTriple (k i : Fin (n + 1)) (c s u : ℝ)
    (w : GraphInf (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))
      n 0) :
    dropHalfInterval k (putLast i (insertTriple k i c s u w)) = w := by
  refine Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext ?_ rfl)) (Prod.ext rfl ?_))
    (TotalSpace.ext rfl (heq_of_eq ?_))
  · exact Fin.removeNth_insertNth (α := fun _ => ℝ) k s w.1.1.2.1
  · exact Fin.removeNth_insertNth (α := fun _ => ℝ) k u w.1.2.2
  · ext l
    simp [dropHalfInterval, insertTriple]

/-- A tangent vector of the half-interval and one of the framed manifold are determined by the one
that they give. -/
theorem insertTriple_injective (k i : Fin (n + 1)) (c : ℝ) :
    Function.Injective fun p : (ℝ × ℝ) × GraphInf (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n 0 =>
        insertTriple k i c p.1.1 p.1.2 p.2 := by
  rintro ⟨⟨s, u⟩, w⟩ ⟨⟨s', u'⟩, w'⟩ h
  have hs := congrFun (congrArg (fun z => z.1.1.2.1) h) k
  have hu := congrFun (congrArg (fun z => z.1.2.2) h) k
  have hw := congrArg (fun z => dropHalfInterval k (putLast i z)) h
  simp only [dropHalfInterval_insertTriple] at hw
  simp only [insertTriple, Fin.insertNth_apply_same] at hs hu
  rw [hs, hu, hw]

/-- **The product with a half-interval is Cartesian.** The tangent vectors of the product of `M`
with the half-interval from `c` on, over the box of the intervals `I`, are those given by the
tangent vectors of `M` and those of the half-interval. In the constant framing the coordinate along
the half-interval has the number `i` and those of `M` have the other numbers in their order. -/
theorem timesHalfInterval_eq_image (k i : Fin (n + 1)) (c : ℝ) {K' : Fin (n + 1) → ℕ}
    (I : ∀ i, IntSimplex (K' i) 0)
    (M : Set (GraphInf (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))
      n 0)) :
    timesHalfInterval k i c I M = {z | z.1.1.2 ∈ boxFamily I} ∩
      (fun p => insertTriple k i c p.1.1 p.1.2 p.2) '' ((Set.Ici c ×ˢ Set.univ) ×ˢ M) := by
  have hlast : ∀ z : GraphInf (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) 0,
      GraphInf.lastCoord (putLast i z) = (show EuclideanSpace ℝ (Fin (n + 1)) from z.2.snd) i :=
    fun z => by simp [GraphInf.lastCoord]
  ext z
  constructor
  · rintro ⟨h0, hb, hx, hv, hl, hd⟩
    rw [hlast] at hl
    refine ⟨hb, ⟨⟨z.1.1.2.1 k, z.1.2.2 k⟩, _⟩, ⟨⟨sub_nonneg.1 (hx ▸ h0), trivial⟩, hd⟩, ?_⟩
    refine Prod.ext (Prod.ext (Prod.ext ?_ (Prod.ext ?_ rfl)) (Prod.ext ?_ ?_))
      (TotalSpace.ext rfl (heq_of_eq ?_))
    · exact funext fun l => by cases l; exacts [hx.symm, rfl]
    · exact Fin.insertNth_self_removeNth (α := fun _ => ℝ) k z.1.1.2.1
    · exact funext fun l => by cases l; exacts [hv.symm, rfl]
    · exact Fin.insertNth_self_removeNth (α := fun _ => ℝ) k z.1.2.2
    · ext l
      rcases Fin.eq_self_or_eq_succAbove i l with rfl | ⟨l, rfl⟩
      · simpa [insertTriple] using hl.symm
      · simp [insertTriple, Fin.removeNth]
  · rintro ⟨hb, ⟨⟨s, u⟩, w⟩, ⟨⟨hs, -⟩, hw⟩, rfl⟩
    refine ⟨sub_nonneg.2 hs, hb, ?_, ?_, ?_, ?_⟩
    · simp [insertTriple]
    · simp [insertTriple]
    · rw [hlast]
      simp [insertTriple]
    · exact (dropHalfInterval_insertTriple k i c s u w).symm ▸ hw

end FurtherNotions.HalfInterval
