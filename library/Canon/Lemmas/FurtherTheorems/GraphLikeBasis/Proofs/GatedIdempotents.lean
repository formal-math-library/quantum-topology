/-
Jones-Wenzl idempotents under a matching of the lines with the outer legs of a petal.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.DoorSpan
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.GatedTangles
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.StripStates

/-!
# Jones-Wenzl idempotents under gated matchings

The legs of a petal without inner strands are joined to a cable by straight strands on the left and
by any matching on the right.  Under this the Jones-Wenzl idempotent of the cable is zero, unless
the strands on the right are straight, too.

## Main results

* `FurtherTheorems.GraphLikeBasis.diagram_gatedMatching_id`: straight strands on both sides.
* `FurtherTheorems.GraphLikeBasis.sum_jonesWenzl_comp_gatedMatching`: the other matchings.
* `FurtherTheorems.GraphLikeBasis.repr_sum_jonesWenzl_id`: the idempotent has the coefficient one at
  the straight strands.
-/

noncomputable section

open CategoryTheory
open TemperleyLiebB hiding TLCat
open Canon (PlanarMatching TLCat)
open Canon.TL (basis diagram)
open TemperleyLiebB.Diagram (toMatching)

namespace FurtherTheorems.GraphLikeBasis

/-- The number of the upper points of a matching gets another name. -/
theorem cast_eq_iff {m n k : ℕ} (h : n = k) {D : PlanarMatching m k} {E : PlanarMatching m n} :
    D.cast rfl h.symm = E ↔ D = E.cast rfl h := by
  subst h
  rfl

/-- Straight strands between points counted otherwise. -/
theorem id_cast_partner {n k : ℕ} (h : n = k) (x : Fin n ⊕ Fin n) :
    ((PlanarMatching.id n).cast rfl h).partner (x.map id (Fin.cast h)) =
      x.swap.map id (Fin.cast h) := by
  subst h
  rcases x with i | i <;> rfl

/-- A petal without inner strands is joined to the lines by straight strands if those on the right
are straight. -/
theorem gatedMatching_id (c : ℕ) : gatedMatching c 0 (PlanarMatching.id c) =
    (PlanarMatching.id (c + c)).cast rfl (petalSize_single c) := by
  refine matching_ext (funext fun x => ?_)
  obtain ⟨z, rfl⟩ := (gateEquiv c 0).surjective x
  rw [gatedMatching_partner]
  have h := id_cast_partner (petalSize_single c)
  obtain ((i | r) | (i | i)) := z
  · exact (h (.inl (Fin.castAdd c i))).symm
  · induction r using Fin.addCases with
    | left r =>
      refine Eq.trans ?_ (h (.inr (Fin.castAdd c r))).symm
      simp only [Sum.map_inl, innerPartner, Sum.elim_inr, Fin.addCases_left]
      rfl
    | right r => exact r.elim0
  · exact (h (.inl (Fin.natAdd c i))).symm
  · exact (h (.inr (Fin.natAdd c i))).symm

/-- The matching on the right is determined by the whole. -/
theorem gatedMatching_injective (c j : ℕ) : Function.Injective (gatedMatching c j) := by
  intro D E h
  refine matching_ext (funext fun z => Sum.inr_injective ((gateEquiv c j).injective ?_))
  exact ((gatedMatching_partner D (.inr z)).symm.trans (by rw [h])).trans
    (gatedMatching_partner E (.inr z))

variable (δ : ℂ)

/-- The morphism of a matching whose upper points are counted otherwise. -/
theorem diagram_cast {m n k : ℕ} (h : n = k) (D : PlanarMatching m n) :
    diagram δ (D.cast rfl h) = diagram δ D ≫ eqToHom (congrArg (TLCat.of δ) h) := by
  subst h
  exact (Category.comp_id _).symm

/-- Straight strands between points counted otherwise. -/
theorem diagram_id_cast {n k : ℕ} (h : n = k) :
    diagram δ ((PlanarMatching.id n).cast rfl h) = eqToHom (congrArg (TLCat.of δ) h) :=
  (diagram_cast δ h _).trans (Category.id_comp _)

/-- Straight strands on both sides of a petal without inner strands. -/
theorem diagram_gatedMatching_id (c : ℕ) :
    diagram δ (gatedMatching c 0 (PlanarMatching.id c)) = eqToHom (of_petalSize δ c) := by
  rw [gatedMatching_id, diagram_id_cast]

variable {δ}

/-- **Other matchings** on the right of a petal without inner strands are killed by the Jones-Wenzl
idempotent of the cable. -/
theorem sum_jonesWenzl_comp_gatedMatching {c : ℕ}
    (hΔ : ∀ l : ℕ, l < c + c → (Polynomial.Chebyshev.S ℂ l).eval δ ≠ 0) {D : PlanarMatching c c}
    (hD : D ≠ PlanarMatching.id c) :
    (∑ E, (TL.basis ℂ δ (c + c)).repr (jonesWenzl ℂ δ (c + c)) E • diagram δ (toMatching E)) ≫
      diagram δ (gatedMatching c 0 D) = 0 := by
  have h : (basis δ (c + c) (c + c)).repr
      (diagram δ ((gatedMatching c 0 D).cast rfl (petalSize_single c).symm))
      (PlanarMatching.id (c + c)) = 0 :=
    Finsupp.single_eq_of_ne fun h => hD (gatedMatching_injective c 0
      (((cast_eq_iff _).1 h.symm).trans (gatedMatching_id c).symm))
  have h' := sum_jonesWenzl_comp hΔ
    (diagram δ ((gatedMatching c 0 D).cast rfl (petalSize_single c).symm))
  rw [h, zero_smul, diagram_cast, ← Category.assoc] at h'
  exact (cancel_mono _).1 (h'.trans Limits.zero_comp.symm)

/-- The Jones-Wenzl idempotents have the coefficient one at the straight strands. -/
theorem repr_sum_jonesWenzl_id (δ : ℂ) (m : ℕ) :
    (basis δ m m).repr (∑ E, (TL.basis ℂ δ m).repr (jonesWenzl ℂ δ m) E • diagram δ (toMatching E))
      (PlanarMatching.id m) = 1 := by
  obtain ⟨J, hJ⟩ : ∃ J : TemperleyLiebB.TLCat.obj ℂ δ m ⟶ TemperleyLiebB.TLCat.obj ℂ δ m,
    J = jonesWenzl ℂ δ m := ⟨_, rfl⟩
  rw [← reading_eq_sum hJ]
  exact (congrArg (TL.eps ℂ δ m) hJ).trans (eps_jonesWenzl δ m)

end FurtherTheorems.GraphLikeBasis

end
