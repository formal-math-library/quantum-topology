/-
The maps of the cabling system keep the shifted bidegree.
-/
import Canon.Lemmas.Lasagna.CablingSystem.Composite
import Canon.Lemmas.Lasagna.CabledHomology.AnnulusEuler

/-!
# The bidegree of the cabling system

With the quantum degree of `L(k⁺, k⁻)` moved by `1 - N` for each parallel, a dotted annulus keeps
the bidegree, since its surface has Euler characteristic `-1` and adds two parallels; so do all
maps of the cabling system.

## Main results

* `Lasagna.SymmetrizedCable.mk_of_mem_gradedPiece`: the bidegree of a class.
* `Lasagna.IsAnnulusComposite.map_gradedPiece_le`: the maps keep it.
-/

open scoped Manifold DirectSum
open Metric

noncomputable section

namespace Lasagna

universe v w

variable {R : Type w} [CommRing R] {N m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {A : Theory.{v} R N} {T : Knot.Tube L}

/-- The shifted bidegree of a class of the cable. -/
theorem SymmetrizedCable.mk_of_mem_gradedPiece (k : (Fin m → ℕ) × (Fin m → ℕ)) {d p : ℤ × ℤ}
    (v : A.space (cable T k) d)
    (h : d + (0, (1 - (N : ℤ)) * ∑ i, ((k.1 i : ℤ) + k.2 i)) = p) :
    SymmetrizedCable.mk A T k (DirectSum.of (fun q => A.space (cable T k) q) d v) ∈
      SymmetrizedCable.gradedPiece A T k p := by
  have hd : (p.1, p.2 + ((N : ℤ) - 1) * ∑ i, ((k.1 i : ℤ) + k.2 i)) = d := by
    subst h
    ext
    · simp
    · simp only [Prod.snd_add]
      ring
  unfold SymmetrizedCable.gradedPiece
  rw [hd]
  exact Submodule.mem_map_of_mem ⟨v, DirectSum.lof_eq_of R _ _ _ _⟩

/-- The maps of the cabling system keep the shifted bidegree. -/
theorem IsAnnulusComposite.map_gradedPiece_le {k k' : (Fin m → ℕ) × (Fin m → ℕ)}
    {f : SymmetrizedCable A T k →ₗ[R] SymmetrizedCable A T k'} (hf : IsAnnulusComposite f)
    (p : ℤ × ℤ) :
    (SymmetrizedCable.gradedPiece A T k p).map f ≤ SymmetrizedCable.gradedPiece A T k' p := by
  induction hf with
  | refl => simp
  | @annulus l' i f g _ hg ih =>
    rw [Submodule.map_comp]
    refine (Submodule.map_mono ih).trans ?_
    rintro _ ⟨_, ⟨_, ⟨v, rfl⟩, rfl⟩, rfl⟩
    obtain ⟨E, x, -, hE, hval⟩ := hg
    rw [DirectSum.lof_eq_of, hval]
    refine SymmetrizedCable.mk_of_mem_gradedPiece _ _ ?_
    have hsum : ∑ j, (((addPair l' i).1 j : ℤ) + (addPair l' i).2 j) =
        ∑ j, ((l'.1 j : ℤ) + l'.2 j) + 2 := by
      simp [addPair, Finset.sum_add_distrib, Pi.single_apply]
      ring
    refine Prod.ext ?_ ?_
    · simp [Surface.degree, Fintype.sum_option]
    · simp only [Surface.degree, hE.eulerCharacteristic_eq, hsum, Prod.snd_add,
        Fintype.sum_option, Fintype.univ_ofSubsingleton, Finset.sum_singleton, Option.elim_none,
        Option.elim_some]
      ring

end Lasagna

end
