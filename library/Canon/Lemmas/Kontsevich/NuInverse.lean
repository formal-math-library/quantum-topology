/-
The inverse, for the connected sum, of the framed Kontsevich integral of a knot among the chord
diagrams with support a circle.
-/
import Canon.Lemmas.Kontsevich.Nu
import Canon.Lemmas.Jacobi.OfClosedSpaceDegree
import Canon.Lemmas.Jacobi.SupportConnSumLaws
import Canon.Lemmas.Jacobi.SupportConnSumCancel
import Canon.Lemmas.Jacobi.SupportReindex

/-!
# Inverting a Kontsevich integral among chord diagrams with support a circle

The framed Kontsevich integral of a knot is a series of closed Jacobi diagrams that begins with
the empty diagram. Read term by term among the chord diagrams with support a circle, where
components of the dashed graph without univalent vertices are allowed, it has exactly one inverse
for the connected sum: the inverse among the closed diagrams, read the same way.

* `Kontsevich.exists_connSum_inverse_framedIntegral`: there is an inverse.
* `Kontsevich.connSum_inverse_framedIntegral_eq`: it is the inverse among the closed diagrams.
-/

open scoped Manifold
open Finset

noncomputable section

namespace Jacobi.SupportSpace

open ListedDiagram

variable (k : Type*) [CommRing k] {X Y : Type}

/-- Renaming the components of a support along a bijection is injective: renaming them back is a
left inverse. -/
theorem reindex_injective (closed : X → Bool) (e : Y ≃ X) :
    Function.Injective (reindex (k := k) closed e) := by
  have back : ∀ cl : X → Bool, cl = closed → ∃ c : SupportSpace k cl →ₗ[k] SupportSpace k closed,
      ∀ F, c (of k cl F) = of k closed F := by
    rintro cl rfl
    exact ⟨LinearMap.id, fun _ => rfl⟩
  obtain ⟨c, hc⟩ := back ((closed ∘ e) ∘ e.symm) (funext fun x => by simp)
  have h : (c.comp (reindex (k := k) (closed ∘ e) e.symm)).comp (reindex (k := k) closed e)
      = LinearMap.id := hom_ext fun F => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, reindex_of, reindex_of, hc,
      LinearMap.id_apply]
    refine of_iso ⟨Equiv.refl F.V, Equiv.refl F.L, ?_, fun x => ?_⟩
    · have h : Equiv.sumCongr (Equiv.prodCongr (Equiv.refl F.V) (Equiv.refl (Fin 3)))
          (Equiv.refl F.L) = Equiv.refl _ := by
        ext a; rcases a with ⟨v, i⟩ | l <;> rfl
      rw [h, Diagram.map_refl]
    · have hl : ((F.comap e).comap e.symm).legs x = F.legs x := by
        change F.legs (e (e.symm x)) = F.legs x
        rw [e.apply_symm_apply]
      rw [hl]
      split_ifs
      · simpa using List.IsRotated.refl (F.legs x)
      · simp
  exact Function.LeftInverse.injective (g := fun a => c (reindex (k := k) (closed ∘ e) e.symm a))
    fun a => DFunLike.congr_fun h a

/-- Forgetting the empty family of the other components of a circle is injective. -/
theorem forgetUnit_injective {X' : Type} (closed' : X' → Bool) :
    Function.Injective (forgetUnit k closed') :=
  reindex_injective k _ _

/-- Forgetting the empty family of the other components sends the empty diagram to the empty
diagram. -/
theorem forgetUnit_of_empty {X' : Type} (closed' : X' → Bool) :
    forgetUnit k closed' (of k _ (ListedDiagram.empty ({x : Unit // x ≠ ()} ⊕ X')))
      = of k closed' (ListedDiagram.empty X') :=
  (forgetUnit_of k closed' _).trans rfl

end Jacobi.SupportSpace

namespace Kontsevich

open Jacobi ChordDiagram

variable (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
  (w : Fin 1 → ℤ)

/-- The connected sums of the terms of a series of closed diagrams with the terms of another, of
complementary degrees, read among the chord diagrams with support a circle, add up to the term of
their product. -/
theorem sum_connSumAlong_ofClosedSpace
    (a b : GradedCompletion (TangleSpace.degreePart ℂ (fun _ : Unit => SiteKind.circle))) (n : ℕ) :
    ∑ p ∈ antidiagonal n, SupportSpace.forgetUnit ℂ (fun _ : Unit => true)
        (SupportSpace.connSumAlong ℂ (fun _ : Unit => true) () ()
          (SupportSpace.ofClosedSpace ℂ (GradedCompletion.component _ p.1 a))
          (SupportSpace.ofClosedSpace ℂ (GradedCompletion.component _ p.2 b)))
      = SupportSpace.ofClosedSpace ℂ (GradedCompletion.component _ n (a * b)) := by
  rw [GradedCompletion.component_mul, map_sum]
  refine sum_congr rfl fun p _ => ?_
  exact SupportSpace.forgetUnit_connSumAlong_ofTangle (k := ℂ)
    (closed' := fun _ : Unit => true) (c' := ()) (Or.inr rfl) _ _

/-- The framed Kontsevich integral of a knot, read among the chord diagrams with support a
circle, begins with the diagram with empty dashed graph. -/
theorem ofClosedSpace_component_zero_framedIntegral :
    SupportSpace.ofClosedSpace ℂ
        (GradedCompletion.component _ 0 (ofCompletedChordSpace ℂ (framedIntegral K w)))
      = SupportSpace.of ℂ (fun _ : Unit => true) (ListedDiagram.empty Unit) := by
  rw [component_ofCompletedChordSpace, framedIntegral_apply_zero, ofChordSpace_one,
    ClosedSpace.one_def, SupportSpace.ofClosedSpace_of]
  rfl

/-- The inverse among the closed diagrams, read among the chord diagrams with support a circle,
is an inverse there. -/
theorem sum_connSumAlong_framedIntegral_ringInverse (n : ℕ) :
    ∑ p ∈ antidiagonal n, SupportSpace.forgetUnit ℂ (fun _ : Unit => true)
        (SupportSpace.connSumAlong ℂ (fun _ : Unit => true) () ()
          (SupportSpace.ofClosedSpace ℂ
            (GradedCompletion.component _ p.1 (ofCompletedChordSpace ℂ (framedIntegral K w))))
          (SupportSpace.ofClosedSpace ℂ (GradedCompletion.component _ p.2
            (Ring.inverse (ofCompletedChordSpace ℂ (framedIntegral K w))))))
      = if n = 0 then SupportSpace.of ℂ (fun _ : Unit => true) (ListedDiagram.empty Unit)
        else 0 := by
  rw [sum_connSumAlong_ofClosedSpace,
    Ring.mul_inverse_cancel _ (isUnit_ofCompletedChordSpace ℂ (isUnit_framedIntegral K w)),
    GradedCompletion.component_one]
  split_ifs with h
  · rw [ClosedSpace.one_def, SupportSpace.ofClosedSpace_of]
    rfl
  · exact map_zero _

/-- An equation between sums of connected sums of series may be checked after forgetting the
empty family of the other components of the first circle. -/
theorem sum_connSumAlong_eq_unit_iff (x y : ℕ → SupportSpace ℂ (fun _ : Unit => true)) (n : ℕ) :
    ∑ p ∈ antidiagonal n, SupportSpace.connSumAlong ℂ (fun _ : Unit => true) () () (x p.1) (y p.2)
      = (if n = 0 then
          SupportSpace.of ℂ (Sum.elim (fun _ : {x : Unit // x ≠ ()} => true) (fun _ : Unit => true))
            (ListedDiagram.empty ({x : Unit // x ≠ ()} ⊕ Unit))
        else 0) ↔
    ∑ p ∈ antidiagonal n, SupportSpace.forgetUnit ℂ (fun _ : Unit => true)
        (SupportSpace.connSumAlong ℂ (fun _ : Unit => true) () () (x p.1) (y p.2))
      = if n = 0 then SupportSpace.of ℂ (fun _ : Unit => true) (ListedDiagram.empty Unit)
        else 0 := by
  rw [← map_sum, ← (SupportSpace.forgetUnit_injective ℂ (fun _ : Unit => true)).eq_iff]
  split_ifs
  · rw [SupportSpace.forgetUnit_of_empty]
  · rw [map_zero]

/-- The framed Kontsevich integral of a knot has an inverse for the connected sum among the
series of chord diagrams with support a circle. -/
theorem exists_connSum_inverse_framedIntegral :
    ∃ x : SupportSpace.Completed ℂ (fun _ : Unit => true), ∀ n,
      ∑ p ∈ antidiagonal n, SupportSpace.connSumAlong ℂ (fun _ : Unit => true) () ()
        ((Submodule.span ℂ (TangleSpace.relators ℂ (fun _ : Unit => SiteKind.circle))).liftQ
          (Finsupp.lift (SupportSpace ℂ (fun _ : Unit => true)) ℂ (TangleDiagram Unit)
            (fun D => SupportSpace.of ℂ (fun _ : Unit => true) D.toSupport))
          (SupportSpace.span_relators_le_ker_lift_toSupport ℂ)
          (GradedCompletion.component (TangleSpace.degreePart ℂ (fun _ : Unit => SiteKind.circle))
            p.1 (ofCompletedChordSpace ℂ (framedIntegral K w))))
        (x.1 p.2)
      = if n = 0 then
          SupportSpace.of ℂ (Sum.elim (fun _ : {x : Unit // x ≠ ()} => true) (fun _ : Unit => true))
            (ListedDiagram.empty ({x : Unit // x ≠ ()} ⊕ Unit))
        else 0 := by
  refine ⟨⟨fun d => SupportSpace.ofClosedSpace ℂ (GradedCompletion.component _ d
      (Ring.inverse (ofCompletedChordSpace ℂ (framedIntegral K w)))),
    fun d => SupportSpace.ofClosedSpace_mem_degreePart ℂ
      (GradedCompletion.component_mem d _)⟩, fun n => ?_⟩
  simp only [SupportSpace.liftQ_toSupport_eq]
  exact (sum_connSumAlong_eq_unit_iff
    (fun i => SupportSpace.ofClosedSpace ℂ
      (GradedCompletion.component _ i (ofCompletedChordSpace ℂ (framedIntegral K w))))
    (fun i => SupportSpace.ofClosedSpace ℂ (GradedCompletion.component _ i
      (Ring.inverse (ofCompletedChordSpace ℂ (framedIntegral K w))))) n).2
    (sum_connSumAlong_framedIntegral_ringInverse K w n)

/-- A series that is an inverse of the framed Kontsevich integral of a knot among the chord
diagrams with support a circle is the inverse among the closed diagrams, read there. -/
theorem connSum_inverse_framedIntegral_eq {x : ℕ → SupportSpace ℂ (fun _ : Unit => true)}
    (h : ∀ n, ∑ p ∈ antidiagonal n, SupportSpace.connSumAlong ℂ (fun _ : Unit => true) () ()
        ((Submodule.span ℂ (TangleSpace.relators ℂ (fun _ : Unit => SiteKind.circle))).liftQ
          (Finsupp.lift (SupportSpace ℂ (fun _ : Unit => true)) ℂ (TangleDiagram Unit)
            (fun D => SupportSpace.of ℂ (fun _ : Unit => true) D.toSupport))
          (SupportSpace.span_relators_le_ker_lift_toSupport ℂ)
          (GradedCompletion.component (TangleSpace.degreePart ℂ (fun _ : Unit => SiteKind.circle))
            p.1 (ofCompletedChordSpace ℂ (framedIntegral K w))))
        (x p.2)
      = if n = 0 then
          SupportSpace.of ℂ (Sum.elim (fun _ : {x : Unit // x ≠ ()} => true) (fun _ : Unit => true))
            (ListedDiagram.empty ({x : Unit // x ≠ ()} ⊕ Unit))
        else 0) (d : ℕ) :
    x d = SupportSpace.ofClosedSpace ℂ (GradedCompletion.component _ d
      (Ring.inverse (ofCompletedChordSpace ℂ (framedIntegral K w)))) := by
  simp only [SupportSpace.liftQ_toSupport_eq] at h
  refine congrFun (SupportSpace.eq_of_sum_connSumAlong_eq ℂ
    (z := fun i => SupportSpace.ofClosedSpace ℂ
      (GradedCompletion.component _ i (ofCompletedChordSpace ℂ (framedIntegral K w))))
    (y' := fun i => SupportSpace.ofClosedSpace ℂ (GradedCompletion.component _ i
      (Ring.inverse (ofCompletedChordSpace ℂ (framedIntegral K w)))))
    (ofClosedSpace_component_zero_framedIntegral K w) fun n => ?_) d
  exact ((sum_connSumAlong_eq_unit_iff
    (fun i => SupportSpace.ofClosedSpace ℂ
      (GradedCompletion.component _ i (ofCompletedChordSpace ℂ (framedIntegral K w)))) x n).1
    (h n)).trans (sum_connSumAlong_framedIntegral_ringInverse K w n).symm

end Kontsevich

end
