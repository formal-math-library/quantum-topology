/-
Time reversal of families of embedded bordisms, in the proofs and officially.
-/
import Canon.CobordismGeneral.Values.Proofs.Reverse.Family
import Canon.Lemmas.Links2.Proofs.HigherBordism.Families
import Canon.Published2.BordismFamily.Reversal

/-!
# Time reversal of families of embedded bordisms

In the proofs a family is made of finitely many disjoint families of bordisms over the topological
simplex.  Reversing one time of it reverses this time in each of the official families whose
restrictions to the topological simplex are its parts.  Without parameters every part is such a
restriction.

## Main results

* `Published2.Links.BordismFamily.toGrid_reverse`: the intervals of a reversed family.
* `Published2.Links.BordismFamily.restrictStd_reverse`: the points of a reversed family.
* `Published2.Links.BordismFamily.reverseFamily_iff`: the parts of a reversed family.
* `Published2.Links.BordismFamily.exists_part_eq`: without parameters all parts are official.
-/

open Canon.Bordism HigherBord Published2.BordismFamily

namespace Published2.Links.BordismFamily

variable {r n d l m : ℕ} {k : Fin d → ℕ} (i : Fin d)

/-- The intervals of the official time reversal, over the topological simplex, are those that the
proofs reverse. -/
theorem toGrid_reverse (σ : PBordSimplex r n d k l) :
    toGrid (reverse i σ).I = CobordismGeneral.Values.reverseGrid i (toGrid σ.I) := by
  funext j
  by_cases h : j = i
  · subst h
    simp [toGrid, reverse, CobordismGeneral.Values.reverseGrid]
    rfl
  · simp [toGrid, reverse, CobordismGeneral.Values.reverseGrid, Function.update_of_ne h]

/-- The times of a reflected point are those with the sign of one of them changed. -/
theorem reversePoint_eq (p : Point d l) : CobordismGeneral.Values.reversePoint i p =
    ((p.1.1, Function.update p.1.2 i (-p.1.2 i)), p.2) := by
  refine Prod.ext (Prod.ext rfl (funext fun j => ?_)) rfl
  by_cases h : j = i
  · subst h
    simp [CobordismGeneral.Values.reversePoint]
  · simp [CobordismGeneral.Values.reversePoint, CobordismGeneral.Values.timeSign_of_ne i h,
      Function.update_of_ne h]

/-- The points of the official time reversal, over the topological simplex, are those that the
proofs reflect. -/
theorem restrictStd_reverse (σ : PBordSimplex r n d k l) :
    restrictStd (Total.toInf '' (reverse i σ).M) =
      CobordismGeneral.Values.reversePoint i ⁻¹' restrictStd (Total.toInf '' σ.M) := by
  ext p
  rw [Set.mem_preimage, reversePoint_eq]
  constructor
  · rintro ⟨x, hx, h⟩
    refine ⟨_, hx, ?_⟩
    rw [Prod.ext_iff, Prod.ext_iff] at h
    obtain ⟨h₁, h₂, h₃⟩ := h
    refine Prod.ext h₁ (Prod.ext ?_ h₃)
    change Function.update x.2.1 i (-x.2.1 i) = _
    rw [show x.2.1 = p.1.2 from h₂]
  · rintro ⟨y, hy, h⟩
    rw [Prod.ext_iff, Prod.ext_iff] at h
    obtain ⟨h₁, h₂, h₃⟩ := h
    refine ⟨reverseCoordinate i y, ?_, Prod.ext h₁ (Prod.ext ?_ h₃)⟩
    · change reverseCoordinate i (reverseCoordinate i y) ∈ σ.M
      rwa [reverseCoordinate_reverseCoordinate]
    · change Function.update y.2.1 i (-y.2.1 i) = _
      rw [show y.2.1 = Function.update p.1.2 i (-p.1.2 i) from h₂]
      simp

/-- **Time reversal of the parts.**  An official family of bordisms restricts to a part of a family
of disjoint bordisms of the proofs exactly when its time reversal restricts to the same part of the
reversed family.  This holds for every direction of time. -/
theorem reverseFamily_iff (τ : Canon.Bordism.BordismFamily d m k l) (β : Fin m)
    (σ : PBordSimplex r n d k l) :
    (toGrid (reverse i σ).I = (CobordismGeneral.Values.reverseFamily i τ).intervals ∧
      restrictStd (Total.toInf '' (reverse i σ).M) =
        (CobordismGeneral.Values.reverseFamily i τ).part β) ↔
      toGrid σ.I = τ.intervals ∧ restrictStd (Total.toInf '' σ.M) = τ.part β := by
  rw [toGrid_reverse, restrictStd_reverse]
  refine and_congr ?_ ?_
  · exact (Function.LeftInverse.injective
      (CobordismGeneral.Values.reverseGrid_reverseGrid (k := k) (l := l) i)).eq_iff
  · exact (Set.preimage_injective.2 (Function.LeftInverse.surjective
      (CobordismGeneral.Values.reversePoint_reversePoint (l := l) i))).eq_iff

/-- Without parameters each part of a family of disjoint bordisms of the proofs is the restriction
of an official bordism. -/
theorem exists_part_eq (τ : Canon.Bordism.BordismFamily d m k 0) (β : Fin m) :
    ∃ (r : ℕ) (σ : PBordSimplex r d d k 0),
      toGrid σ.I = τ.intervals ∧ restrictStd (Total.toInf '' σ.M) = τ.part β := by
  have h := τ.isBordismFamily β
  obtain ⟨r, h₀, hM⟩ := h.exists_chart
  exact ⟨r, HigherBordism.exists_pbordSimplex ⟨h.mem_box, h₀, hM, h.isClosed, h.proper, h.bounded,
    h.submersive⟩⟩

end Published2.Links.BordismFamily
