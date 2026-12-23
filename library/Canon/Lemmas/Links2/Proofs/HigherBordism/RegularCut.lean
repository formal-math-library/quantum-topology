import Canon.CobordismLow.Structured.Proofs.Cuts.InsertField
import Canon.Lemmas.Links2.Proofs.HigherBordism.Families
import Canon.Published2.BordismFamily.RegularCut

/-!
# Regular cuts

In the proofs on cobordisms of low dimension a family of bordisms can be cut at an interval of times
in a direction `i` when at the points over the interval its members are submersed onto the times in
the directions from `i` on.  This is the official regularity of the cut, for the set of these
directions and with a condition on the time in the direction `i` alone, of each member of the
family.

## Main results

* `Published2.Links.RegularCut.exists_forall_isBordismFamilyOfDimIn`: a family lies in some `ℝ^r`.
* `Published2.Links.RegularCut.isRegularCut_iff`: the comparison.
-/

open Set Canon.Bordism HigherBord
open Canon (TopologicalSimplex)

noncomputable section

namespace Published2.Links.RegularCut

variable {n m l r : ℕ} {k : Fin n → ℕ}

/-- The member over a parameter of a family in `ℝ^r × ℝ^n`, as an official family over a point. -/
def member (r : ℕ) (M : Set (Point n l)) (s : TopologicalSimplex l) : Set (Total r n 0) :=
  {x | inclPoint r ((x.1, x.2.1), s) ∈ M}

/-- All parts of a family of bordisms lie in one `ℝ^r × ℝ^n`. -/
theorem exists_forall_isBordismFamilyOfDimIn (σ : BordismFamily n m k l) :
    ∃ r, ∀ β, IsBordismFamilyOfDimIn n r σ.intervals (σ.part β) := by
  choose N hN using σ.toOfDim.isBordismFamily
  exact ⟨Finset.univ.sup N, fun β => (hN β).mono (Finset.le_sup (Finset.mem_univ β))⟩

/-- The members of a family are official bordisms. -/
theorem exists_pbordSimplex_member {I : IntervalGrid k l} {M : Set (Point n l)}
    (h : IsBordismFamilyOfDimIn n r I M) (s : TopologicalSimplex l) :
    ∃ τ : PBordSimplex r n n k 0, τ.M = member r M s := by
  have hP : IsParamFamilyIn n r (ParamGrid.ofIntervalGrid I) M :=
    ⟨h.mem_box, h.eq_zero, h.isFibrewiseSubmanifold, h.isClosed, h.bounded, h.submersive⟩
  have hs := hP.pull (.const (TopologicalSimplex 0) s)
  obtain ⟨τ, -, hτ⟩ := HigherBordism.exists_pbordSimplex
    (I := (ParamGrid.pull (ParamGrid.ofIntervalGrid I) (.const _ s)).toIntervalGrid)
    ⟨hs.mem_box, hs.eq_zero, hs.isFibrewiseSubmanifold, hs.isClosed,
      fun _ hK hKB => isCompact_of_isClosed_of_bounded hs.isClosed hs.bounded hK hKB, hs.bounded,
      hs.submersive⟩
  refine ⟨τ, Set.ext fun x => ?_⟩
  let a : TopologicalSimplex 0 := stdSimplex.vertex (S := ℝ) (0 : Fin 1)
  have hx : (x.1, x.2.1, stdToExt a) = x := Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _))
  have h0 := Set.ext_iff.1 (inclPoint_preimage_restrictStd τ.M) ((x.1, x.2.1), a)
  rw [hτ] at h0
  exact hx ▸ h0.symm

/-- The tangent space of a member is officially the vertical tangent space of the family. -/
theorem verticalTangent_eq_map {I : IntervalGrid k l} {M : Set (Point n l)}
    (h : IsBordismFamilyOfDimIn n r I M) {s : TopologicalSimplex l} {x : Total r n 0}
    (hx : x ∈ member r M s) :
    verticalTangent M (inclPoint r ((x.1, x.2.1), s)) =
      (verticalSpace (member r M s) x).map (inclLinear n r).toLinearMap := by
  obtain ⟨τ, hτ⟩ := exists_pbordSimplex_member h s
  rw [verticalTangent_inclPoint h.eq_zero, ← hτ, ← span_tangentConeAt_eq_verticalSpace (hτ ▸ hx)
    (τ.submersion x (hτ ▸ hx)), hτ]
  rfl

/-- **Regular cuts.**  Let `σ` be a family of bordisms in `ℝ^r × ℝ^n`.  An interval of times in the
direction `i` is a regular cut of `σ` in the proofs exactly when for each part and each parameter
the member is officially cut regularly in the directions from `i` on, at all points whose time in
the direction `i` lies in the interval. -/
theorem isRegularCut_iff (σ : BordismFamily n m k l)
    (h : ∀ β, IsBordismFamilyOfDimIn n r σ.intervals (σ.part β)) (i : Fin n) (c : ℚ × ℚ) :
    CobordismLow.Cuts.IsRegularCut σ i c ↔ ∀ β s,
      BordismFamily.IsRegularCut (member r (σ.part β) s) (Ici i)
        fun j _ => {t | j.1 = i → t ∈ Icc (c.1 : ℝ) c.2} := by
  constructor
  · intro H β s x hx hc t
    obtain ⟨e, he, hew⟩ := H (inclPoint r ((x.1, x.2.1), s)) (mem_iUnion.2 ⟨β, hx⟩)
      (hc ⟨i, self_mem_Ici⟩ rfl) fun j => if hj : i ≤ j then t ⟨j, hj⟩ else 0
    rw [← BordismFamily.verticalTangent_part (a := .mk l) σ hx, verticalTangent_eq_map (h β) hx]
      at he
    obtain ⟨v, hv, rfl⟩ := he
    exact ⟨v, hv, fun j => (hew j j.2).trans (dif_pos j.2)⟩
  · intro H p hp hpc w
    obtain ⟨β, hβ⟩ := mem_iUnion.1 hp
    obtain ⟨q, rfl⟩ := exists_inclPoint ((h β).eq_zero p hβ)
    let x : Total r n 0 := (q.1.1, q.1.2, ExtSimplex.vertex 0)
    obtain ⟨v, hv, hvt⟩ := H β q.2 x hβ (fun j hj => by rw [hj]; exact hpc) fun j => w j
    refine ⟨inclLinear n r v, ?_, fun j hj => hvt ⟨j, hj⟩⟩
    rw [← BordismFamily.verticalTangent_part (a := .mk l) σ hβ]
    exact (verticalTangent_eq_map (h β) (x := x) hβ).ge ⟨v, hv, rfl⟩

end Published2.Links.RegularCut
