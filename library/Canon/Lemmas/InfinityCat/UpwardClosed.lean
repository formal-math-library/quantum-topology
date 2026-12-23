import Canon.AlgebraicTopology.Quasicategory.LeftFibration
import Canon.InfinityCat.FullSubcomplex
import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct
import Mathlib.AlgebraicTopology.SimplicialSet.Horn

/-!
# Full simplicial subsets closed under targets of edges

The inclusion of the full simplicial subset on a set of vertices that contains the target of
every edge starting in it is a left fibration.

## Main result

* `InfinityCat.leftFibrations_fullSubcomplex_ι`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet

namespace InfinityCat

/-- The inclusion of a full simplicial subset closed under targets of edges is a left fibration. -/
theorem leftFibrations_fullSubcomplex_ι {X : SSet.{u}} (P : Set (X _⦋0⦌))
    (h : ∀ x y, Edge x y → x ∈ P → y ∈ P) : leftFibrations (fullSubcomplex X P).ι := by
  rintro _ _ _ ⟨⟩
  rename_i n i hi
  refine ⟨fun {a b} sq => ?_⟩
  have hhorn : ∀ y : (Δ[n + 1] : SSet.{u}) _⦋0⦌, y ∈ (Λ[n + 1, i]).obj (op ⦋0⦌) →
      b.app _ y ∈ P := fun y hy => by
    have e : b.app _ y = (a.app (op ⦋0⦌) ⟨y, hy⟩).1 :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w (op ⦋0⦌)) ⟨y, hy⟩).symm
    rw [e]
    simpa using (a.app (op ⦋0⦌) ⟨y, hy⟩).2 (𝟙 _)
  have hall : ∀ y : (Δ[n + 1] : SSet.{u}) _⦋0⦌, b.app _ y ∈ P := fun y => by
    by_cases hy : y ∈ (Λ[n + 1, i]).obj (op ⦋0⦌)
    · exact hhorn y hy
    rw [mem_horn_iff, not_not] at hy
    have hcard : ∀ j, j = stdSimplex.asOrderHom y 0 ∨ j = i := fun j => by
      rcases Set.eq_univ_iff_forall.1 hy j with ⟨l, rfl⟩ | hj
      · exact Or.inl (congrArg _ (Subsingleton.elim (α := Fin 1) l 0))
      · exact Or.inr hj
    obtain rfl : n = 0 := by
      by_contra hn
      have h0 := hcard 0
      have h1 := hcard 1
      have h2 := hcard (Fin.last (n + 1))
      simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one', Fin.val_last] at h0 h1 h2
      rw [Nat.mod_eq_of_lt (by omega : 1 < n + 2)] at h1
      omega
    obtain rfl : i = 0 := by
      have : i.val < 1 := hi
      apply Fin.ext
      simp
      omega
    obtain rfl : y = stdSimplex.obj₀Equiv.symm 1 := by
      apply stdSimplex.obj₀Equiv.injective
      rw [Equiv.apply_symm_apply]
      have h1 := (hcard 1).resolve_right (by simp)
      exact h1.symm
    refine h (b.app _ (stdSimplex.obj₀Equiv.symm 0)) _
      (Edge.mk (b.app _ (stdSimplex.objEquiv.symm (𝟙 _))) ?_ ?_) (hhorn _ ?_)
    · exact (NatTrans.naturality_apply b (SimplexCategory.δ (1 : Fin 2)).op _).symm.trans
        (congrArg (b.app _) (stdSimplex.obj₀Equiv.injective rfl))
    · exact (NatTrans.naturality_apply b (SimplexCategory.δ (0 : Fin 2)).op _).symm.trans
        (congrArg (b.app _) (stdSimplex.obj₀Equiv.injective rfl))
    · rw [mem_horn_iff]
      intro hu
      rcases Set.eq_univ_iff_forall.1 hu 1 with ⟨l, hl⟩ | h'
      · exact Fin.zero_ne_one hl
      · exact Fin.zero_ne_one h'.symm
  refine CommSq.HasLift.mk' ⟨Subcomplex.lift b ?_, ?_, Subcomplex.lift_ι _ _⟩
  · rintro d _ ⟨z, rfl⟩ v
    rw [← NatTrans.naturality_apply]
    exact hall _
  · refine (cancel_mono (fullSubcomplex _ P).ι).1 ((Category.assoc _ _ _).trans ?_)
    exact (congrArg (_ ≫ ·) (Subcomplex.lift_ι _ _)).trans sq.w.symm

end InfinityCat
