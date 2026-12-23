/-
The bidegrees of the symmetrised homology of a cable are independent.
-/
import Canon.Lasagna.CablingSystem
import Canon.Lemmas.Lasagna.CabledHomology.AnnulusEuler

/-!
# The symmetrised homology of a cable is graded

Braid cobordisms keep the bidegree, so the symmetrised homology of a cable is the direct sum of its
bidegrees.

## Main results

* `FurtherNotions.CablingSystem.exists_projection`: the projection onto a bidegree.
* `FurtherNotions.CablingSystem.existsUnique_lift`: the universal property.
* `FurtherNotions.CablingSystem.iSupIndep_gradedPiece`: the bidegrees are independent.
-/

open scoped Manifold DirectSum
open Metric Lasagna

noncomputable section

namespace FurtherNotions.CablingSystem

universe v w

variable {R : Type w} [CommRing R] {N m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}

/-- For every bidegree the symmetrised homology of a cable has a map that fixes the classes of this
bidegree and kills those of the others. -/
theorem exists_projection (A : Theory.{v} R N) (T : Knot.Tube L)
    (k : (Fin m → ℕ) × (Fin m → ℕ)) (p : ℤ × ℤ) :
    ∃ π : SymmetrizedCable A T k →ₗ[R] SymmetrizedCable A T k, ∀ d v,
      π (SymmetrizedCable.mk A T k (DirectSum.of (fun q => A.space (cable T k) q) d v)) =
        if d = p then SymmetrizedCable.mk A T k (DirectSum.of (fun q => A.space (cable T k) q) d v)
        else 0 := by
  let S := Submodule.span R (cableBraidRelators A T k)
  let π : (⨁ d, A.space (cable T k) d) →ₗ[R] ⨁ d, A.space (cable T k) d :=
    DirectSum.toModule R _ _ fun d =>
      if d = p then DirectSum.lof R (ℤ × ℤ) (fun q => A.space (cable T k) q) d else 0
  have hπ : ∀ d v, π (DirectSum.of (fun q => A.space (cable T k) q) d v) =
      if d = p then DirectSum.of (fun q => A.space (cable T k) q) d v else 0 := fun d v => by
    refine ((congrArg π (DirectSum.lof_eq_of R _ _ _ _).symm).trans
      (DirectSum.toModule_lof R _ _)).trans ?_
    split_ifs
    · exact DirectSum.lof_eq_of R _ _ _ _
    · rfl
  have hS : S ≤ S.comap π := by
    refine Submodule.span_le.2 ?_
    rintro r ⟨b, E, d, v, hE, rfl⟩
    have hd : (E.surface.degree N fun _ : Unit => d) = d := by
      simp [Surface.degree, hE.eulerCharacteristic_eq]
    have hr := Submodule.subset_span (R := R) (s := cableBraidRelators A T k) ⟨b, E, d, v, hE, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, map_sub, hπ, hπ]
    by_cases h : d = p
    · rwa [if_pos h, if_pos (hd.trans h)]
    · rw [if_neg h, if_neg fun h' => h (hd.symm.trans h'), sub_zero]
      exact S.zero_mem
  refine ⟨S.mapQ S π hS, fun d v => ((S.mapQ_apply S π _).trans
    (congrArg Submodule.Quotient.mk (hπ d v))).trans ?_⟩
  split_ifs
  · rfl
  · exact Submodule.Quotient.mk_zero _

/-- **The universal property**: a map of the homology of the cable that braid cobordisms do not
change factors in one way through the symmetrised homology. -/
theorem existsUnique_lift {M : Type*} [AddCommGroup M] [Module R M] (A : Theory.{v} R N)
    (T : Knot.Tube L) (k : (Fin m → ℕ) × (Fin m → ℕ))
    (f : (⨁ d, A.space (cable T k) d) →ₗ[R] M)
    (hf : ∀ (b : CableBraid k) (E : Diagram (fun _ : Unit => cable T k) (cable T k)),
      E.IsBraid T b → ∀ (d : ℤ × ℤ) (v : A.space (cable T k) d),
        f (DirectSum.of (fun p => A.space (cable T k) p) (E.surface.degree N fun _ => d)
          (A.evaluate E (fun _ => d) fun _ => v)) =
          f (DirectSum.of (fun p => A.space (cable T k) p) d v)) :
    ∃! g : SymmetrizedCable A T k →ₗ[R] M, g.comp (SymmetrizedCable.mk A T k) = f := by
  refine ⟨Submodule.liftQ _ f (Submodule.span_le.2 ?_), Submodule.liftQ_mkQ _ _ _, fun g hg =>
    Submodule.linearMap_qext _ (hg.trans (Submodule.liftQ_mkQ _ _ _).symm)⟩
  rintro r ⟨b, E, d, v, hE, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hf b E hE, sub_self]

/-- The bidegrees of the symmetrised homology of a cable are independent. -/
theorem iSupIndep_gradedPiece (A : Theory.{v} R N) (T : Knot.Tube L)
    (k : (Fin m → ℕ) × (Fin m → ℕ)) :
    iSupIndep fun p => SymmetrizedCable.gradedPiece A T k p := by
  intro p
  obtain ⟨π, hπ⟩ := exists_projection A T k
    (p.1, p.2 + ((N : ℤ) - 1) * ∑ i, ((k.1 i : ℤ) + k.2 i))
  rw [Submodule.disjoint_def]
  intro x hx hx'
  have hfix : π x = x := by
    obtain ⟨_, ⟨v, rfl⟩, rfl⟩ := hx
    rw [DirectSum.lof_eq_of]
    exact (hπ _ v).trans (if_pos rfl)
  have hkill : ⨆ (q) (_ : q ≠ p), SymmetrizedCable.gradedPiece A T k q ≤ LinearMap.ker π :=
    iSup₂_le fun q hq => by
      rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
      rw [DirectSum.lof_eq_of]
      refine (hπ _ v).trans (if_neg fun h => ?_)
      rw [Prod.mk.injEq, add_left_inj] at h
      exact hq (Prod.ext h.1 h.2)
  exact hfix.symm.trans (hkill hx')

end FurtherNotions.CablingSystem

end
